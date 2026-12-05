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

public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_1604_01936.AutomorphismBlocks
public import Papers.arxiv_1604_01936.MatrixBlockFamilies

import Mathlib.Data.ZMod.Basic

/-!
# Automorphism Groups of `X_n` and `X_{n-1}` (`arXiv:1604.01936v1`)

This module characterizes the projective automorphism groups `Aut(X_n)` (`0 ≤ n` for
`projHypersurfaceAut`, `1 ≤ n` for `projLocusStab`) and `Aut(X_{n-1})` (`1 ≤ n` for
`projHypersurfaceAut`, `2 ≤ n` for `projLocusStab`) from §3 (Theorem 1.5,
`Thesis.tex:104-105`) of Thanh Hoai Hoang, *"Degeneration of Fermat hypersurfaces in positive
characteristic"* (`arXiv:1604.01936v1`) under standard Lean axioms. For `n = 1`, `X_0^1`
(`x_1 x_0^q = 0`) is non-squarefree with support `{[1 : 0], [0 : 1]}`, so `projLocusStab`
strictly contains `projHypersurfaceAut` and includes the anti-diagonal coset `[swapGL 0 1]`.

## Main declarations

- `Papers.arxiv_1604_01936.mem_projHypersurfaceAut_normalFormMatrix_self_iff`,
  `Papers.arxiv_1604_01936.mem_projLocusStab_normalFormMatrix_self_iff`:
  exact characterization of `Aut(X_n)`.
- `Papers.arxiv_1604_01936.mem_projHypersurfaceAut_normalFormMatrix_sub_one_iff`,
  `Papers.arxiv_1604_01936.mem_projLocusStab_normalFormMatrix_sub_one_iff`:
  exact characterization of `Aut(X_{n-1})` (`1 ≤ n` for `projHypersurfaceAut`, `2 ≤ n` for
  `projLocusStab`).
- `Papers.arxiv_1604_01936.mem_projLocusStab_normalFormMatrix_one_zero_iff`,
  `Papers.arxiv_1604_01936.exists_projLocusStab_not_hypersurfaceAut_one_zero`,
  `Papers.arxiv_1604_01936.autSubOne_n_eq_one_counterexample_witness_zmod2`:
  exact `n = 1` point-set stabilizer characterization (diagonal ∪ anti-diagonal) and
  counterexample showing `Thesis.tex:105` fails for `projLocusStab` at `n = 1`.
-/

public section

namespace Papers.arxiv_1604_01936

open scoped Matrix LinearAlgebra.Projectivization

section TopAndSubOneAutomorphisms

/-- Exact characterization of `Aut(X_n)` inside `projHypersurfaceAut` (Theorem 1.5,
`Thesis.tex:104`). -/
theorem mem_projHypersurfaceAut_normalFormMatrix_self_iff {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ}
    (g : Matrix.ProjGenLinGroup (Fin (n + 1)) k) :
    g ∈ projHypersurfaceAut (hermitianPoly (p ^ e) (normalFormMatrix k n n)) ↔
      ∃ (T : GL (Fin n) k) (u : Fin n → k) (lam : kˣ),
        (T : Matrix (Fin n) (Fin n) k)ᵀ *
            frobMatrix (p ^ e) (T : Matrix (Fin n) (Fin n) k) = lam.1 • 1 ∧
          g = Matrix.ProjGenLinGroup.mk (autTopBlockGL T u) := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hW_row_last : ∀ j : Fin (n + 1), normalFormMatrix k n n (Fin.last n) j = 0 :=
    normalFormMatrix_row_s k (le_refl n)
  have hW_col_last := normalFormMatrix_last_col k (le_refl n)
  have hW_sub : ∀ x y : Fin n, normalFormMatrix k n n x.castSucc y.castSucc =
      if x = y then (1 : k) else 0 := fun x y ↦ by
    simp [normalFormMatrix_apply, x.isLt, Fin.castSucc_inj]
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  rw [mk_mem_projHypersurfaceAut_hermitianPoly_iff p he]
  constructor
  · rintro ⟨δ, hM⟩
    obtain ⟨c, δ', hmk, hM0, hM_last, hM'⟩ :=
      gl_last_col_zero_of_hermitian_normalFormMatrix p he (le_refl n) M δ hM
    let M₀ := M * Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) c⁻¹
    let Tmat : Matrix (Fin n) (Fin n) k :=
      Matrix.of fun i j ↦ (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i.castSucc j.castSucc
    let u : Fin n → k :=
      fun j ↦ (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (Fin.last n) j.castSucc
    have hM₀_eq : (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) = autTopBlockMat Tmat u := by
      ext i j
      by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n
      · simp [autTopBlockMat_apply, hi, hj, Tmat]
      · have hj' : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
        subst hj'; rw [autTopBlockMat_apply, dite_eq_left hi, dite_eq_right (by simp)]
        exact hM0 i hi
      · have hi' : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
        subst hi'; simp [autTopBlockMat_apply, hj, u]
      · have hi' : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
        have hj' : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
        subst hi' hj'; rw [autTopBlockMat_apply, dite_eq_right (by simp), dite_eq_right (by simp)]
        exact hM_last
    have hT_det : Tmat.det ≠ 0 := by
      rw [← det_autTopBlockMat Tmat u, ← hM₀_eq]; exact M₀.det.ne_zero
    let T : GL (Fin n) k := Matrix.GeneralLinearGroup.mkOfDetNeZero Tmat hT_det
    refine ⟨T, u, δ', ?_, ?_⟩
    · ext i j
      have hent := congrArg
        (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦ A i.castSucc j.castSucc) hM'
      rw [Matrix.mul_assoc] at hent
      simp only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply,
        Fin.sum_univ_castSucc, hW_row_last, hW_col_last, zero_mul, Finset.sum_const_zero,
        mul_zero, add_zero] at hent
      have hlhs : (∑ x : Fin n,
          (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) x.castSucc i.castSucc *
            ∑ y : Fin n, (normalFormMatrix k n n x.castSucc y.castSucc *
              (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) y.castSucc j.castSucc ^ (p ^ e))) =
          ((T : Matrix (Fin n) (Fin n) k)ᵀ *
            frobMatrix (p ^ e) (T : Matrix (Fin n) (Fin n) k)) i j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        rw [Finset.sum_eq_single x]
        · rw [hW_sub x x, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_mul]
          simp [T, Tmat]
        · intro y _ hyx
          rw [hW_sub x y, ite_eq_right_iff.mpr (fun h ↦ (hyx h.symm).elim), zero_mul]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      rw [hlhs, Matrix.smul_apply, hW_sub i j] at hent
      simpa [Matrix.one_apply, smul_eq_mul] using hent
    · rw [← hmk]; congr 1; ext i j
      rw [coe_autTopBlockGL]; exact congrFun (congrFun hM₀_eq i) j
  · rintro ⟨T, u, lam, hT, hmk⟩
    have hM : (autTopBlockGL T u : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *
        normalFormMatrix k n n *
        frobMatrix (p ^ e) (autTopBlockGL T u : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
        lam.1 • normalFormMatrix k n n := by
      ext a b
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply, coe_autTopBlockGL,
        Fin.sum_univ_castSucc, hW_row_last, hW_col_last, zero_mul, Finset.sum_const_zero,
        mul_zero, add_zero]
      by_cases ha : (a : ℕ) < n
      · let a₀ : Fin n := ⟨a, ha⟩
        by_cases hb : (b : ℕ) < n
        · let b₀ : Fin n := ⟨b, hb⟩
          have hent := congrArg (fun A : Matrix (Fin n) (Fin n) k ↦ A a₀ b₀) hT
          simp only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hent
          rw [show a = a₀.castSucc from Fin.ext rfl, show b = b₀.castSucc from Fin.ext rfl,
            Matrix.smul_apply, smul_eq_mul, hW_sub a₀ b₀, ← hent]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [autTopBlockMat_castSucc_castSucc]
          congr 1
          rw [Finset.sum_eq_single x]
          · rw [hW_sub x x, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_mul]
          · intro y _ hyx
            rw [hW_sub x y, ite_eq_right_iff.mpr (fun h ↦ (hyx h.symm).elim), zero_mul]
          · intro hx; exact (hx (Finset.mem_univ x)).elim
        · have hb' : b = Fin.last n := Fin.ext (by have := b.isLt; simp; omega)
          subst hb'; rw [Matrix.smul_apply, hW_col_last, smul_zero]
          refine Finset.sum_eq_zero fun x _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦
            by rw [autTopBlockMat_castSucc_last, zero_pow hq.ne', mul_zero])
      · have ha' : a = Fin.last n := Fin.ext (by have := a.isLt; simp; omega)
        subst ha'; rw [Matrix.smul_apply, hW_row_last, smul_zero]
        exact Finset.sum_eq_zero fun x _ ↦ by rw [autTopBlockMat_castSucc_last, zero_mul]
    have hmem : Matrix.ProjGenLinGroup.mk (autTopBlockGL T u) ∈
        projHypersurfaceAut (hermitianPoly (p ^ e) (normalFormMatrix k n n)) :=
      (mk_mem_projHypersurfaceAut_hermitianPoly_iff p he _ _).mpr ⟨lam, hM⟩
    rw [← hmk] at hmem
    exact (mk_mem_projHypersurfaceAut_hermitianPoly_iff p he _ _).mp hmem

/-- Exact characterization of `Aut(X_n)` as point-set stabilizer `projLocusStab` for `1 ≤ n`
over an algebraically closed field (Theorem 1.5, `Thesis.tex:104`). -/
theorem mem_projLocusStab_normalFormMatrix_self_iff {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    (g : Matrix.ProjGenLinGroup (Fin (n + 1)) k) :
    g ∈ projLocusStab (hermitianPoly (p ^ e) (normalFormMatrix k n n)) ↔
      ∃ (T : GL (Fin n) k) (u : Fin n → k) (lam : kˣ),
        (T : Matrix (Fin n) (Fin n) k)ᵀ *
            frobMatrix (p ^ e) (T : Matrix (Fin n) (Fin n) k) = lam.1 • 1 ∧
          g = Matrix.ProjGenLinGroup.mk (autTopBlockGL T u) := by
  by_cases hn2 : 2 ≤ n
  · have heq := projHypersurfaceAut_eq_projLocusStab_of_squarefree (Nat.le_add_left 1 (p ^ e))
      (isHomogeneous_hermitianPoly (p ^ e) (normalFormMatrix k n n))
      (squarefree_hermitianPoly_normalFormMatrix p he hn2 (le_refl n))
    rw [← heq]; exact mem_projHypersurfaceAut_normalFormMatrix_self_iff p he g
  · have hn1 : n = 1 := by omega
    subst hn1
    have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
    rw [← mem_projHypersurfaceAut_normalFormMatrix_self_iff p he g]
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
    rw [mem_projLocusStab_iff, ← hermitianLocus_def,
      hermitianLocus_normalFormMatrix_one_one hq, Set.image_singleton,
      Set.singleton_eq_singleton_iff, mk_mem_projHypersurfaceAut_hermitianPoly_iff p he]
    have hact : Matrix.ProjGenLinGroup.mk M • basePoint k 1 = basePoint k 1 ↔
        (M : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by
      nth_rw 1 [basePoint_def]
      rw [Projectivization.PGL.mk_smul_mk, mk_eq_basePoint_iff]
      change (∀ j : Fin 2, (j : ℕ) < 1 →
          ((M : Matrix (Fin 2) (Fin 2) k) *ᵥ Pi.single (Fin.last 1) (1 : k)) j = 0) ↔ _
      constructor
      · intro h
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 0 (by decide)
      · intro h01 j hj
        have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h01
    rw [hact]
    constructor
    · intro h01
      have hM00 : (M : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := by
        intro h0
        apply Matrix.GeneralLinearGroup.det_ne_zero M
        rw [Matrix.det_fin_two, h0, h01, zero_mul, zero_mul, sub_self]
      refine ⟨Units.mk0 ((M : Matrix (Fin 2) (Fin 2) k) 0 0 ^ (p ^ e + 1))
        (pow_ne_zero _ hM00), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, normalFormMatrix_apply,
          h01, zero_pow hq.ne', pow_succ']
    · rintro ⟨δ, hM⟩
      have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k ↦ A 1 1) hM
      simp only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply,
        Fin.sum_univ_succ, normalFormMatrix_apply, Matrix.smul_apply, smul_eq_mul] at h11
      simp at h11
      exact h11.elim id And.left

private lemma autSubOne_extract_of_hermitian {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {e n : ℕ} (_he : 0 < e) (hn : 1 ≤ n)
    (Mmat : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (hdetM : Mmat.det ≠ 0) (δ' : kˣ)
    (hM0 : ∀ i : Fin (n + 1), (i : ℕ) < n → Mmat i (Fin.last n) = 0)
    (hM_last : Mmat (Fin.last n) (Fin.last n) = 1)
    (hM' : Mmatᵀ * normalFormMatrix k n (n - 1) * frobMatrix (p ^ e) Mmat =
      δ'.1 • normalFormMatrix k n (n - 1)) :
    ∃ (T : GL (Fin (n - 1)) k) (β : kˣ),
      (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k)ᵀ *
          frobMatrix (p ^ e) (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) =
        (β.1 ^ (p ^ e)) • 1 ∧
      Mmat = autSubOneBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) β.1 := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hW_inl_inl : ∀ x y : Fin (n - 1),
      normalFormMatrix k n (n - 1) ⟨x, by omega⟩ ⟨y, by omega⟩ =
        if x = y then (1 : k) else 0 := fun x y ↦ by
    simp [normalFormMatrix_apply, x.isLt, Fin.ext_iff]
  have hW_inl_mid := fun x : Fin (n - 1) ↦ nf_inl_mid k (s := n - 1) x
  have hW_mid_any : ∀ y : Fin (n + 1),
      normalFormMatrix k n (n - 1) ⟨n - 1, by omega⟩ y = 0 :=
    normalFormMatrix_row_s k (Nat.sub_le n 1)
  have hW_last_inl := fun j₀ : Fin (n - 1) ↦ nf_last_inl k (le_refl (n - 1)) j₀
  have hW_last_mid := nf_last_mid k hn (le_refl (n - 1))
  have hW_col_last := normalFormMatrix_last_col k (Nat.sub_le n 1)
  obtain ⟨hmid_inl, hβpow⟩ :=
    extract_mid_row_of_hermitian hq hn (le_refl (n - 1)) Mmat δ' hM0 hM_last hM'
  let βval : k := Mmat ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
  have hβ0 : βval ≠ 0 := fun h0 ↦
    δ'.ne_zero (by simpa [βval, h0, zero_pow hq.ne'] using hβpow.symm)
  let β : kˣ := Units.mk0 βval hβ0
  let Tmat : Matrix (Fin (n - 1)) (Fin (n - 1)) k :=
    Matrix.of fun i j ↦ Mmat ⟨i, by omega⟩ ⟨j, by omega⟩
  let a : Fin (n - 1) → k := fun i ↦ Mmat ⟨i, by omega⟩ ⟨n - 1, by omega⟩
  let cvec : Fin (n - 1) → k := fun j ↦ Mmat (Fin.last n) ⟨j, by omega⟩
  let e₀ : k := Mmat (Fin.last n) ⟨n - 1, by omega⟩
  have hT_det : Tmat.det ≠ 0 := by
    have hdet_eq := det_block_last_one_sub hn Mmat Tmat a βval
      (fun i ↦ hM0 _ i.isLt) hM_last (fun _ _ ↦ rfl) (fun _ ↦ rfl) hmid_inl rfl
    intro h0; rw [h0, zero_mul] at hdet_eq; exact hdetM hdet_eq
  have hMW_inl_inl : ∀ i x : Fin (n - 1),
      (Mmatᵀ * normalFormMatrix k n (n - 1)) ⟨i, by omega⟩ ⟨x, by omega⟩ = Tmat x i :=
    fun i x ↦ by
      rw [Matrix.mul_apply, sum_fin_succ_split3 hn]
      simp only [Matrix.transpose_apply, hW_mid_any, hW_last_inl, mul_zero, add_zero]
      rw [Finset.sum_eq_single x]
      · rw [hW_inl_inl x x, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]; rfl
      · intro y _ hyx
        rw [hW_inl_inl y x, ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim), mul_zero]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
  have hMW_inl_mid : ∀ i : Fin (n - 1),
      (Mmatᵀ * normalFormMatrix k n (n - 1)) ⟨i, by omega⟩ ⟨n - 1, by omega⟩ = cvec i :=
    fun i ↦ by
      rw [Matrix.mul_apply, sum_fin_succ_split3 hn]
      simp only [Matrix.transpose_apply, hW_inl_mid, hW_mid_any, hW_last_mid, mul_zero,
        Finset.sum_const_zero, zero_add, mul_one]; rfl
  have hMW_mid_inl : ∀ x : Fin (n - 1),
      (Mmatᵀ * normalFormMatrix k n (n - 1)) ⟨n - 1, by omega⟩ ⟨x, by omega⟩ = a x :=
    fun x ↦ by
      rw [Matrix.mul_apply, sum_fin_succ_split3 hn]
      simp only [Matrix.transpose_apply, hW_mid_any, hW_last_inl, mul_zero, add_zero]
      rw [Finset.sum_eq_single x]
      · rw [hW_inl_inl x x, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
      · intro y _ hyx
        rw [hW_inl_inl y x, ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim), mul_zero]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
  have hMW_mid_mid :
      (Mmatᵀ * normalFormMatrix k n (n - 1)) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = e₀ := by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn]
    simp only [Matrix.transpose_apply, hW_inl_mid, hW_mid_any, hW_last_mid, mul_zero,
      Finset.sum_const_zero, zero_add, mul_one]; rfl
  have hMW_col_last : ∀ r : Fin (n + 1),
      (Mmatᵀ * normalFormMatrix k n (n - 1)) r (Fin.last n) = 0 := fun r ↦ by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ by rw [hW_col_last x, mul_zero]
  have ha_zero : a = 0 := by
    have haT : (frobMatrix (p ^ e) Tmat)ᵀ *ᵥ a = 0 := by
      rw [Matrix.mulVec_transpose]; ext j
      have hent := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
        A ⟨n - 1, by omega⟩ ⟨j, by omega⟩) hM'
      rw [Matrix.smul_apply, hW_mid_any, smul_zero, Matrix.mul_apply, sum_fin_succ_split3 hn]
        at hent
      simp only [hMW_mid_inl, hMW_col_last, frobMatrix_apply, hmid_inl j, zero_pow hq.ne',
        mul_zero, zero_mul, add_zero] at hent
      dsimp only [Tmat]
      simpa only [Matrix.vecMul, dotProduct, frobMatrix_apply, Matrix.of_apply,
        Pi.zero_apply] using hent
    have hTq_det : ((frobMatrix (p ^ e) Tmat)ᵀ).det ≠ 0 := by
      rw [Matrix.det_transpose, det_frobMatrix p e]; exact pow_ne_zero _ hT_det
    exact Matrix.eq_zero_of_mulVec_eq_zero hTq_det haT
  have ha_val : ∀ x : Fin (n - 1), Mmat ⟨x, by omega⟩ ⟨n - 1, by omega⟩ = 0 :=
    fun x ↦ congrFun ha_zero x
  have hc_zero : ∀ i : Fin (n - 1), cvec i = 0 := fun i ↦ by
    have hent := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
      A ⟨i, by omega⟩ ⟨n - 1, by omega⟩) hM'
    rw [Matrix.smul_apply, hW_inl_mid i, smul_zero, Matrix.mul_apply,
      sum_fin_succ_split3 hn] at hent
    simp only [hMW_inl_mid, hMW_col_last, frobMatrix_apply, ha_val, zero_pow hq.ne', mul_zero,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero] at hent
    rw [show Mmat ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ^ (p ^ e) = δ'.1 from hβpow] at hent
    exact (mul_eq_zero.mp hent).resolve_right δ'.ne_zero
  have he0_zero : e₀ = 0 := by
    have hent := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
      A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) hM'
    rw [Matrix.smul_apply, hW_mid_any, smul_zero, Matrix.mul_apply,
      sum_fin_succ_split3 hn] at hent
    simp only [hMW_mid_mid, hMW_col_last, frobMatrix_apply, ha_val, zero_pow hq.ne', mul_zero,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero] at hent
    rw [show Mmat ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ^ (p ^ e) = δ'.1 from hβpow] at hent
    exact (mul_eq_zero.mp hent).resolve_right δ'.ne_zero
  let T : GL (Fin (n - 1)) k := Matrix.GeneralLinearGroup.mkOfDetNeZero Tmat hT_det
  refine ⟨T, β, ?_, ?_⟩
  · ext i j
    have hent := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
      A ⟨i, by omega⟩ ⟨j, by omega⟩) hM'
    rw [Matrix.smul_apply, hW_inl_inl i j, smul_eq_mul, Matrix.mul_apply,
      sum_fin_succ_split3 hn] at hent
    simp only [hMW_inl_inl, hMW_col_last, frobMatrix_apply, hmid_inl j, zero_pow hq.ne',
      mul_zero, zero_mul, add_zero] at hent
    rw [show δ'.1 = β.1 ^ (p ^ e) from hβpow.symm] at hent
    dsimp only [Tmat] at hent
    simp only [Matrix.of_apply] at hent
    rw [show (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) = Tmat from rfl]
    dsimp only [Tmat]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hent
  · ext r c
    rcases fin_split3_cases hn r with ⟨r₀, rfl⟩ | rfl | rfl <;>
      rcases fin_split3_cases hn c with ⟨c₀, rfl⟩ | rfl | rfl
    · rw [autSubOne_inl_inl]; rfl
    · rw [autSubOne_inl_mid]; exact ha_val r₀
    · rw [autSubOne_inl_last]; exact hM0 _ (by simp; omega)
    · rw [autSubOne_mid_inl]; exact hmid_inl c₀
    · rw [autSubOne_mid_mid]; rfl
    · rw [autSubOne_mid_last]; exact hM0 _ (by simp; omega)
    · rw [autSubOne_last_inl]; exact hc_zero c₀
    · rw [autSubOne_last_mid]; exact he0_zero
    · rw [autSubOne_last_last]; exact hM_last

private lemma autSubOne_hermitian_eq {k : Type*} [Field k] {q n : ℕ} (hq : 0 < q) (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) (β : k)
    (hT : Tᵀ * frobMatrix q T = (β ^ q) • 1) :
    (autSubOneBlockMat hn T β)ᵀ * normalFormMatrix k n (n - 1) *
      frobMatrix q (autSubOneBlockMat hn T β) = (β ^ q) • normalFormMatrix k n (n - 1) := by
  have hW_inl_inl : ∀ x y : Fin (n - 1),
      normalFormMatrix k n (n - 1) ⟨x, by omega⟩ ⟨y, by omega⟩ =
        if x = y then (1 : k) else 0 := fun x y ↦ by
    simp [normalFormMatrix_apply, x.isLt, Fin.ext_iff]
  have hW_inl_mid := fun x : Fin (n - 1) ↦ nf_inl_mid k (s := n - 1) x
  have hW_mid_any : ∀ y : Fin (n + 1),
      normalFormMatrix k n (n - 1) ⟨n - 1, by omega⟩ y = 0 :=
    normalFormMatrix_row_s k (Nat.sub_le n 1)
  have hW_last_inl := fun j₀ : Fin (n - 1) ↦ nf_last_inl k (le_refl (n - 1)) j₀
  have hW_last_mid := nf_last_mid k hn (le_refl (n - 1))
  have hW_col_last := normalFormMatrix_last_col k (Nat.sub_le n 1)
  have hMW_inl_inl : ∀ i x : Fin (n - 1),
      ((autSubOneBlockMat hn T β)ᵀ * normalFormMatrix k n (n - 1))
        ⟨i, by omega⟩ ⟨x, by omega⟩ = T x i := fun i x ↦ by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn]
    simp only [Matrix.transpose_apply, hW_mid_any, hW_last_inl, mul_zero, add_zero]
    rw [Finset.sum_eq_single x]
    · rw [hW_inl_inl x x, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one,
        autSubOne_inl_inl]
    · intro y _ hyx; rw [hW_inl_inl y x, ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim), mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  have hMW_mid_inl : ∀ x : Fin (n - 1),
      ((autSubOneBlockMat hn T β)ᵀ * normalFormMatrix k n (n - 1))
        ⟨n - 1, by omega⟩ ⟨x, by omega⟩ = 0 := fun x ↦ by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn]
    simp only [Matrix.transpose_apply, autSubOne_inl_mid, hW_mid_any, hW_last_inl, zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero]
  have hMW_last_inl : ∀ x : Fin (n - 1),
      ((autSubOneBlockMat hn T β)ᵀ * normalFormMatrix k n (n - 1))
        (Fin.last n) ⟨x, by omega⟩ = 0 := fun x ↦ by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn]
    simp only [Matrix.transpose_apply, autSubOne_inl_last, hW_mid_any, hW_last_inl, zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero]
  have hMW_last_mid :
      ((autSubOneBlockMat hn T β)ᵀ * normalFormMatrix k n (n - 1))
        (Fin.last n) ⟨n - 1, by omega⟩ = 1 := by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn]
    simp only [Matrix.transpose_apply, autSubOne_inl_last, hW_mid_any, autSubOne_last_last,
      hW_last_mid, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, mul_one]
  have hMW_col_last : ∀ r : Fin (n + 1),
      ((autSubOneBlockMat hn T β)ᵀ * normalFormMatrix k n (n - 1)) r (Fin.last n) = 0 :=
    fun r ↦ by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ by rw [hW_col_last x, mul_zero]
  ext r c
  rw [Matrix.mul_apply, sum_fin_succ_split3 hn, Matrix.smul_apply, smul_eq_mul]
  rcases fin_split3_cases hn c with ⟨c₀, rfl⟩ | rfl | rfl
  · rcases fin_split3_cases hn r with ⟨r₀, rfl⟩ | rfl | rfl
    · simp only [hMW_inl_inl, hMW_col_last, frobMatrix_apply, autSubOne_inl_inl,
        autSubOne_mid_inl, zero_pow hq.ne', mul_zero, zero_mul, add_zero, hW_inl_inl]
      have hent := congrArg (fun A : Matrix (Fin (n - 1)) (Fin (n - 1)) k ↦ A r₀ c₀) hT
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, frobMatrix_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] using hent
    · simp only [hMW_mid_inl, hMW_col_last, frobMatrix_apply, autSubOne_mid_inl, zero_pow hq.ne',
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero, hW_mid_any]
    · simp only [hMW_last_inl, hMW_col_last, frobMatrix_apply, autSubOne_mid_inl,
        zero_pow hq.ne', zero_mul, mul_zero, Finset.sum_const_zero, add_zero, hW_last_inl]
  · simp only [frobMatrix_apply, autSubOne_inl_mid, autSubOne_mid_mid, hMW_col_last,
      zero_pow hq.ne', mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    rcases fin_split3_cases hn r with ⟨r₀, rfl⟩ | rfl | rfl
    · rw [Matrix.mul_apply, sum_fin_succ_split3 hn]
      simp only [Matrix.transpose_apply, hW_inl_mid, hW_mid_any, autSubOne_last_inl, hW_last_mid,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    · rw [Matrix.mul_apply, sum_fin_succ_split3 hn]
      simp only [Matrix.transpose_apply, hW_inl_mid, hW_mid_any, autSubOne_last_mid, hW_last_mid,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    · rw [hMW_last_mid, hW_last_mid, one_mul, mul_one]
  · simp only [frobMatrix_apply, autSubOne_inl_last, autSubOne_mid_last, hMW_col_last,
      zero_pow hq.ne', mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hW_col_last]

/-- Exact characterization of `Aut(X_{n-1})` inside `projHypersurfaceAut` for `1 ≤ n`
(Theorem 1.5, `Thesis.tex:105`). -/
theorem mem_projHypersurfaceAut_normalFormMatrix_sub_one_iff {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    (g : Matrix.ProjGenLinGroup (Fin (n + 1)) k) :
    g ∈ projHypersurfaceAut (hermitianPoly (p ^ e) (normalFormMatrix k n (n - 1))) ↔
      ∃ (T : GL (Fin (n - 1)) k) (β : kˣ),
        (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k)ᵀ *
            frobMatrix (p ^ e) (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) =
          (β.1 ^ (p ^ e)) • 1 ∧
        g = Matrix.ProjGenLinGroup.mk (autSubOneBlockGL hn T β) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  rw [mk_mem_projHypersurfaceAut_hermitianPoly_iff p he]
  constructor
  · rintro ⟨δ, hM⟩
    obtain ⟨c, δ', hmk, hM0, hM_last, hM'⟩ :=
      gl_last_col_zero_of_hermitian_normalFormMatrix p he (Nat.sub_le n 1) M δ hM
    let M₀ := M * Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) c⁻¹
    obtain ⟨T, β, hT, hM₀_eq⟩ := autSubOne_extract_of_hermitian p he hn
      (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) M₀.det.ne_zero δ' hM0 hM_last hM'
    refine ⟨T, β, hT, ?_⟩
    rw [← hmk]; congr 1; ext i j
    rw [coe_autSubOneBlockGL]; exact congrFun (congrFun hM₀_eq i) j
  · rintro ⟨T, β, hT, hmk⟩
    have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
    have hM : (autSubOneBlockGL hn T β : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *
        normalFormMatrix k n (n - 1) *
        frobMatrix (p ^ e) (autSubOneBlockGL hn T β : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
        (β ^ (p ^ e) : kˣ).1 • normalFormMatrix k n (n - 1) := by
      simpa [coe_autSubOneBlockGL, Units.val_pow_eq_pow_val] using
        autSubOne_hermitian_eq hq hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) β.1 hT
    have hmem : Matrix.ProjGenLinGroup.mk (autSubOneBlockGL hn T β) ∈
        projHypersurfaceAut (hermitianPoly (p ^ e) (normalFormMatrix k n (n - 1))) :=
      (mk_mem_projHypersurfaceAut_hermitianPoly_iff p he _ _).mpr ⟨β ^ (p ^ e), hM⟩
    rw [← hmk] at hmem
    exact (mk_mem_projHypersurfaceAut_hermitianPoly_iff p he _ _).mp hmem

/-- Exact characterization of `Aut(X_{n-1})` as point-set stabilizer `projLocusStab` for `2 ≤ n`
over an algebraically closed field (Theorem 1.5, `Thesis.tex:105`). -/
theorem mem_projLocusStab_normalFormMatrix_sub_one_iff {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n : ℕ} (hn : 2 ≤ n)
    (g : Matrix.ProjGenLinGroup (Fin (n + 1)) k) :
    g ∈ projLocusStab (hermitianPoly (p ^ e) (normalFormMatrix k n (n - 1))) ↔
      ∃ (T : GL (Fin (n - 1)) k) (β : kˣ),
        (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k)ᵀ *
            frobMatrix (p ^ e) (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) =
          (β.1 ^ (p ^ e)) • 1 ∧
        g = Matrix.ProjGenLinGroup.mk (autSubOneBlockGL (by omega) T β) := by
  have heq := projHypersurfaceAut_eq_projLocusStab_of_squarefree (Nat.le_add_left 1 (p ^ e))
    (isHomogeneous_hermitianPoly (p ^ e) (normalFormMatrix k n (n - 1)))
    (squarefree_hermitianPoly_normalFormMatrix p he hn (Nat.sub_le n 1))
  rw [← heq]; exact mem_projHypersurfaceAut_normalFormMatrix_sub_one_iff p he (by omega) g

private lemma swapGL_zero_one_mul_self {k : Type*} [Field k] :
    (swapGL (k := k) (0 : Fin 2) 1) * swapGL (0 : Fin 2) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, coe_swapGL]

private lemma autSubOne_one_extract_of_diag {k : Type*} [Field k] {p e : ℕ}
    (M : GL (Fin 2) k) (h10 : (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 0)
    (h01 : (M : Matrix (Fin 2) (Fin 2) k) 0 1 = 0) :
    ∃ (T : GL (Fin (1 - 1)) k) (β : kˣ),
      (T : Matrix (Fin (1 - 1)) (Fin (1 - 1)) k)ᵀ *
          frobMatrix (p ^ e) (T : Matrix (Fin (1 - 1)) (Fin (1 - 1)) k) =
        (β.1 ^ (p ^ e)) • 1 ∧
      Matrix.ProjGenLinGroup.mk M =
        Matrix.ProjGenLinGroup.mk (autSubOneBlockGL (le_refl 1) T β) := by
  have h11 : (M : Matrix (Fin 2) (Fin 2) k) 1 1 ≠ 0 := fun h0 ↦
    Matrix.GeneralLinearGroup.det_ne_zero M
      (by rw [Matrix.det_fin_two, h0, h10, mul_zero, mul_zero, sub_self])
  let c : kˣ := Units.mk0 ((M : Matrix (Fin 2) (Fin 2) k) 1 1) h11
  let M₀ : GL (Fin 2) k := M * Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹
  have hM₀_coe : (M₀ : Matrix (Fin 2) (Fin 2) k) =
      (M : Matrix (Fin 2) (Fin 2) k) * Matrix.diagonal (fun _ ↦ c⁻¹.1) := by
    simp only [M₀, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Units.val_inv_eq_inv_val]
  have hM₀_01 : (M₀ : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by simp [hM₀_coe, h01]
  have hM₀_10 : (M₀ : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by simp [hM₀_coe, h10]
  have hM₀_11 : (M₀ : Matrix (Fin 2) (Fin 2) k) 1 1 = 1 := by
    simp [hM₀_coe, c, mul_inv_cancel₀ h11]
  have hM₀_00 : (M₀ : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := fun h0 ↦
    Matrix.GeneralLinearGroup.det_ne_zero M₀
      (by rw [Matrix.det_fin_two, h0, hM₀_01, zero_mul, zero_mul, sub_self])
  let β : kˣ := Units.mk0 ((M₀ : Matrix (Fin 2) (Fin 2) k) 0 0) hM₀_00
  refine ⟨1, β, by ext i; exact Fin.elim0 i, ?_⟩
  have hmk : Matrix.ProjGenLinGroup.mk M = Matrix.ProjGenLinGroup.mk M₀ :=
    Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨c⁻¹, rfl⟩
  rw [hmk]; apply congrArg Matrix.ProjGenLinGroup.mk; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_autSubOneBlockGL, autSubOneBlockMat_apply, hM₀_01, hM₀_10, hM₀_11, β]

/-- Exact characterization of `projLocusStab` for `n = 1, s = 0` (`X_0^1 : x_1 x_0^q = 0`):
over any field `k` with `q = p ^ e`, a class `g ∈ PGL_2(k)` stabilizes `X_0^1` as a point set
iff it is either diagonal `[autSubOneBlockGL (le_refl 1) T β]` (lying in `projHypersurfaceAut`)
or anti-diagonal `[swapGL 0 1 * autSubOneBlockGL (le_refl 1) T β]` (swapping `[1 : 0]` and
`[0 : 1]`, outside `projHypersurfaceAut` when `0 < e`). -/
theorem mem_projLocusStab_normalFormMatrix_one_zero_iff {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] {e : ℕ}
    (g : Matrix.ProjGenLinGroup (Fin 2) k) :
    g ∈ projLocusStab (hermitianPoly (p ^ e) (normalFormMatrix k 1 0)) ↔
      ∃ (T : GL (Fin (1 - 1)) k) (β : kˣ),
        (T : Matrix (Fin (1 - 1)) (Fin (1 - 1)) k)ᵀ *
            frobMatrix (p ^ e) (T : Matrix (Fin (1 - 1)) (Fin (1 - 1)) k) =
          (β.1 ^ (p ^ e)) • 1 ∧
        (g = Matrix.ProjGenLinGroup.mk (autSubOneBlockGL (le_refl 1) T β) ∨
          g = Matrix.ProjGenLinGroup.mk (swapGL 0 1 * autSubOneBlockGL (le_refl 1) T β)) := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  let v10 : Fin 2 → k := ![1, 0]
  have hv10 : v10 ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let p₀ : ℙ k (Fin 2 → k) := Projectivization.mk k v10 hv10
  have hp₀_ne : p₀ ≠ basePoint k 1 := fun h ↦ by
    rw [mk_eq_basePoint_iff] at h; exact one_ne_zero (h 0 (by decide))
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  rw [mem_projLocusStab_iff, ← hermitianLocus_def, hermitianLocus_normalFormMatrix_one_zero hq]
  change (fun x ↦ Matrix.ProjGenLinGroup.mk M • x) '' {p₀, basePoint k 1} =
      {p₀, basePoint k 1} ↔ _
  rw [Set.image_pair]
  have hne : Matrix.ProjGenLinGroup.mk M • p₀ ≠ Matrix.ProjGenLinGroup.mk M • basePoint k 1 :=
    fun h ↦ hp₀_ne (MulAction.injective (Matrix.ProjGenLinGroup.mk M) h)
  have hpair : ({Matrix.ProjGenLinGroup.mk M • p₀,
      Matrix.ProjGenLinGroup.mk M • basePoint k 1} : Set (ℙ k (Fin 2 → k))) =
        {p₀, basePoint k 1} ↔
      (Matrix.ProjGenLinGroup.mk M • p₀ = p₀ ∧
          Matrix.ProjGenLinGroup.mk M • basePoint k 1 = basePoint k 1) ∨
        (Matrix.ProjGenLinGroup.mk M • p₀ = basePoint k 1 ∧
          Matrix.ProjGenLinGroup.mk M • basePoint k 1 = p₀) := by
    constructor
    · intro h
      have h1 : Matrix.ProjGenLinGroup.mk M • p₀ ∈ ({p₀, basePoint k 1} : Set _) := by
        rw [← h]; exact Set.mem_insert _ _
      have h2 : Matrix.ProjGenLinGroup.mk M • basePoint k 1 ∈ ({p₀, basePoint k 1} : Set _) := by
        rw [← h]; exact Set.mem_insert_of_mem _ rfl
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact (hne (h1.trans h2.symm)).elim
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h1, h2]
      · rw [h1, h2, Set.pair_comm]
  have hsmul (v : Fin 2 → k) :
      M • v = (M : Matrix (Fin 2) (Fin 2) k) *ᵥ v := rfl
  have hm_eq_p₀ (w : Fin 2 → k) (hw : w ≠ 0) :
      Projectivization.mk k w hw = p₀ ↔ w 1 = 0 := by
    rw [Projectivization.mk_eq_mk_iff']
    constructor
    · rintro ⟨a, ha⟩; simpa [v10] using (congrFun ha 1).symm
    · intro hw1
      have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by fin_cases i <;> assumption)
      refine ⟨w 0, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [v10, hw1]
  have hp₀_p₀ : Matrix.ProjGenLinGroup.mk M • p₀ = p₀ ↔
      (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
    dsimp only [p₀]; rw [Projectivization.PGL.mk_smul_mk, hm_eq_p₀, hsmul]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v10]
  have hP₀_P₀ : Matrix.ProjGenLinGroup.mk M • basePoint k 1 = basePoint k 1 ↔
      (M : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by
    nth_rw 1 [basePoint_def]
    rw [Projectivization.PGL.mk_smul_mk, mk_eq_basePoint_iff (n := 1), hsmul]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hp₀_P₀ : Matrix.ProjGenLinGroup.mk M • p₀ = basePoint k 1 ↔
      (M : Matrix (Fin 2) (Fin 2) k) 0 0 = 0 := by
    dsimp only [p₀]
    rw [Projectivization.PGL.mk_smul_mk, mk_eq_basePoint_iff (n := 1), hsmul]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v10]
  have hP₀_p₀ : Matrix.ProjGenLinGroup.mk M • basePoint k 1 = p₀ ↔
      (M : Matrix (Fin 2) (Fin 2) k) 1 1 = 0 := by
    nth_rw 1 [basePoint_def]; rw [Projectivization.PGL.mk_smul_mk, hm_eq_p₀, hsmul]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hpair, hp₀_p₀, hP₀_P₀, hp₀_P₀, hP₀_p₀]
  constructor
  · rintro (⟨h10, h01⟩ | ⟨h00, h11⟩)
    · obtain ⟨T, β, hT, hmk⟩ := autSubOne_one_extract_of_diag (p := p) (e := e) M h10 h01
      exact ⟨T, β, hT, Or.inl hmk⟩
    · let N : GL (Fin 2) k := swapGL 0 1 * M
      have hN10 : (N : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
        simpa [N, Matrix.mul_apply, coe_swapGL] using h00
      have hN01 : (N : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by
        simpa [N, Matrix.mul_apply, coe_swapGL] using h11
      obtain ⟨T, β, hT, hmk⟩ := autSubOne_one_extract_of_diag (p := p) (e := e) N hN10 hN01
      have hM_eq : M = swapGL 0 1 * N := by
        dsimp only [N]; rw [← mul_assoc, swapGL_zero_one_mul_self, one_mul]
      refine ⟨T, β, hT, Or.inr ?_⟩
      calc Matrix.ProjGenLinGroup.mk M
        _ = Matrix.ProjGenLinGroup.mk (swapGL 0 1 * N) := congrArg _ hM_eq
        _ = Matrix.ProjGenLinGroup.mk (swapGL 0 1) * Matrix.ProjGenLinGroup.mk N := map_mul _ _ _
        _ = Matrix.ProjGenLinGroup.mk (swapGL 0 1) *
              Matrix.ProjGenLinGroup.mk (autSubOneBlockGL (le_refl 1) T β) := by rw [hmk]
        _ = Matrix.ProjGenLinGroup.mk (swapGL 0 1 * autSubOneBlockGL (le_refl 1) T β) :=
              (map_mul _ _ _).symm
  · rintro ⟨T, β, _, hmk | hmk⟩
    · obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk.symm
      have hM_eq : (M : Matrix (Fin 2) (Fin 2) k) =
          (autSubOneBlockGL (le_refl 1) T β : Matrix (Fin 2) (Fin 2) k) *
            Matrix.diagonal (fun _ ↦ u.1) := by
        simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using
          congrArg (fun X : GL (Fin 2) k ↦ (X : Matrix (Fin 2) (Fin 2) k)) hu.symm
      left
      exact ⟨by simp [hM_eq, autSubOneBlockMat_apply], by simp [hM_eq, autSubOneBlockMat_apply]⟩
    · obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk.symm
      have hM_eq : (M : Matrix (Fin 2) (Fin 2) k) =
          ((swapGL (k := k) (0 : Fin 2) 1 : Matrix (Fin 2) (Fin 2) k) *
              (autSubOneBlockGL (le_refl 1) T β : Matrix (Fin 2) (Fin 2) k)) *
            Matrix.diagonal (fun _ ↦ u.1) := by
        simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using
          congrArg (fun X : GL (Fin 2) k ↦ (X : Matrix (Fin 2) (Fin 2) k)) hu.symm
      right
      exact ⟨by simp [hM_eq, Matrix.mul_apply, coe_swapGL, autSubOneBlockMat_apply],
        by simp [hM_eq, Matrix.mul_apply, coe_swapGL, autSubOneBlockMat_apply]⟩

/-- **Counterexample for `Aut(X_{n-1})` at `n = 1` (`Thesis.tex:34, 83, 105`)**:
because `X_0^1 : x_1 x_0^q = 0` is non-squarefree with point set `{[1 : 0], [0 : 1]} ⊂ ℙ¹`,
`[swapGL 0 1] ∈ projLocusStab` stabilizes `X_0^1` as a point set while lying outside
`projHypersurfaceAut` and failing the diagonal `autSubOneBlockGL` form stated in
Theorem 1.5. -/
theorem exists_projLocusStab_not_hypersurfaceAut_one_zero {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    let g : Matrix.ProjGenLinGroup (Fin 2) k := Matrix.ProjGenLinGroup.mk (swapGL 0 1)
    g ∈ projLocusStab (hermitianPoly (p ^ e) (normalFormMatrix k 1 0)) ∧
      g ∉ projHypersurfaceAut (hermitianPoly (p ^ e) (normalFormMatrix k 1 0)) ∧
      ¬ ∃ (T : GL (Fin (1 - 1)) k) (β : kˣ),
        (T : Matrix (Fin (1 - 1)) (Fin (1 - 1)) k)ᵀ *
            frobMatrix (p ^ e) (T : Matrix (Fin (1 - 1)) (Fin (1 - 1)) k) =
          (β.1 ^ (p ^ e)) • 1 ∧
        g = Matrix.ProjGenLinGroup.mk (autSubOneBlockGL (le_refl 1) T β) := by
  intro g
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hstab : g ∈ projLocusStab (hermitianPoly (p ^ e) (normalFormMatrix k 1 0)) := by
    rw [mem_projLocusStab_normalFormMatrix_one_zero_iff p]
    refine ⟨1, 1, by ext i; exact Fin.elim0 i, Or.inr ?_⟩
    apply congrArg Matrix.ProjGenLinGroup.mk; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, coe_swapGL, autSubOneBlockMat_apply]
  have hnaut : g ∉ projHypersurfaceAut (hermitianPoly (p ^ e) (normalFormMatrix k 1 0)) := by
    intro haut
    obtain ⟨δ, hM⟩ := (mk_mem_projHypersurfaceAut_hermitianPoly_iff p he _ _).mp haut
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k ↦ A 0 1) hM
    rw [swapGL_hermitianConj (p ^ e) hq] at h01
    simp [normalFormMatrix_apply] at h01
  refine ⟨hstab, hnaut, ?_⟩
  intro hdiag
  exact hnaut ((mem_projHypersurfaceAut_normalFormMatrix_sub_one_iff p he (le_refl 1) g).mpr hdiag)

/-- Joint non-vacuity witness over `AlgebraicClosure (ZMod 2)` (`p = 2, e = 1, n = 1`) for
`exists_projLocusStab_not_hypersurfaceAut_one_zero` under all standing paper hypotheses. -/
theorem autSubOne_n_eq_one_counterexample_witness_zmod2 :
    let g : Matrix.ProjGenLinGroup (Fin 2) (AlgebraicClosure (ZMod 2)) :=
      Matrix.ProjGenLinGroup.mk (swapGL 0 1)
    g ∈ projLocusStab
        (hermitianPoly (2 ^ 1) (normalFormMatrix (AlgebraicClosure (ZMod 2)) 1 0)) ∧
      g ∉ projHypersurfaceAut
        (hermitianPoly (2 ^ 1) (normalFormMatrix (AlgebraicClosure (ZMod 2)) 1 0)) ∧
      ¬ ∃ (T : GL (Fin (1 - 1)) (AlgebraicClosure (ZMod 2)))
          (β : (AlgebraicClosure (ZMod 2))ˣ),
        (T : Matrix (Fin (1 - 1)) (Fin (1 - 1)) (AlgebraicClosure (ZMod 2)))ᵀ *
            frobMatrix (2 ^ 1)
              (T : Matrix (Fin (1 - 1)) (Fin (1 - 1)) (AlgebraicClosure (ZMod 2))) =
          (β.1 ^ (2 ^ 1)) • 1 ∧
        g = Matrix.ProjGenLinGroup.mk (autSubOneBlockGL (le_refl 1) T β) :=
  exists_projLocusStab_not_hypersurfaceAut_one_zero 2 (by decide : 0 < 1)

end TopAndSubOneAutomorphisms

end Papers.arxiv_1604_01936
