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
public import Papers.arxiv_1604_01936.AutomorphismTopSubOne

import Mathlib.Data.ZMod.Basic

/-!
# General-`s` Automorphism Groups of Normal-Form Hypersurfaces (`arXiv:1604.01936`)

This module formalizes the general-`s` case (`2 ≤ n`, `s ≤ n - 2`) of §3
(Theorem 1.5, `Thesis.tex:82-106`, `622-644`) of Thanh Hoai Hoang,
*"Degeneration of Fermat hypersurfaces in positive characteristic"* (`arXiv:1604.01936`) under
standard Lean axioms. (The block constructors and `Aut(X_n)` / `Aut(X_{n-1})` cases are in
`AutomorphismBlocks.lean` and `AutomorphismTopSubOne.lean`.)

We refute the literal `(i)-(ii)` condition `δ = δ^q` and `d = δ` of Theorem 1.5
for all `2 ≤ n` and `s ≤ n - 2` (with an explicit joint non-vacuity witness over
`AlgebraicClosure (ZMod 2)`), and prove the sharp repaired characterization with `δ = d^q` for
`d ∈ kˣ`.

## Main declarations

- `Papers.arxiv_1604_01936.LiteralAutTheoremCondition`,
  `Papers.arxiv_1604_01936.exists_aut_not_literalAutTheoremCondition`,
  `Papers.arxiv_1604_01936.autTheorem_counterexample_witness_zmod2`:
  counterexample to the literal `δ = δ^q` / `d = δ` condition for all `2 ≤ n` and `s ≤ n - 2`.
- `Papers.arxiv_1604_01936.RepairedAutTheoremCondition`,
  `Papers.arxiv_1604_01936.mem_projHypersurfaceAut_normalFormMatrix_iff_repaired`,
  `Papers.arxiv_1604_01936.mem_projLocusStab_normalFormMatrix_iff_repaired`,
  `Papers.arxiv_1604_01936.literalAutTheoremCondition_iff_repaired_and_pow_eq`:
  sharp repaired characterization for `2 ≤ n`, `s ≤ n - 2`.
-/

public section

namespace Papers.arxiv_1604_01936

open scoped Matrix

section GeneralAutomorphisms

/-- Literal conditions `(i)-(v)` of Theorem 1.5 (`Thesis.tex:86-102`) for
`2 ≤ n` and `s ≤ n - 2`, including the literal requirement `δ = δ ^ (p ^ e)` and `d = δ`. -/
def LiteralAutTheoremCondition (k : Type*) [Field k] (p e n s : ℕ)
    (g : Matrix.ProjGenLinGroup (Fin (n + 1)) k) : Prop :=
  ∃ (hn : 2 ≤ n) (T : GL (Fin (n - 1)) k) (a c : Fin (n - 1) → k) (d e₀ δ : k),
    let eSub : Fin (n - 1) ≃ Fin ((n - 2) + 1) := finCongr (by omega)
    let T' : GL (Fin ((n - 2) + 1)) k := Matrix.GeneralLinearGroup.reindex k eSub T
    let W' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k := normalFormMatrix k (n - 2) s
    let a' : Fin ((n - 2) + 1) → k := a ∘ eSub.symm
    let c' : Fin ((n - 2) + 1) → k := c ∘ eSub.symm
    let eLast : Fin ((n - 2) + 1) → k := Pi.single (Fin.last (n - 2)) 1
    (∃ hdet : (autGeneralBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k)
        a c d e₀).det ≠ 0,
      g = Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet)) ∧
    Matrix.ProjGenLinGroup.mk T' ∈ projHypersurfaceAut (hermitianPoly (p ^ e) W') ∧
    (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k)ᵀ * W' *
      frobMatrix (p ^ e) (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k) = δ • W' ∧
    δ = δ ^ (p ^ e) ∧ δ ≠ 0 ∧ d = δ ∧
    (a' ᵥ* W' + d • eLast) ᵥ*
      frobMatrix (p ^ e) (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k) = δ • eLast ∧
    (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k)ᵀ *ᵥ
      (W' *ᵥ (fun i ↦ a' i ^ (p ^ e))) + d ^ (p ^ e) • c' = 0 ∧
    (a' ᵥ* W' + d • eLast) ⬝ᵥ (fun i ↦ a' i ^ (p ^ e)) + e₀ * d ^ (p ^ e) = 0

/-- Definitional unfolding of `LiteralAutTheoremCondition`. -/
theorem literalAutTheoremCondition_def (k : Type*) [Field k] (p e n s : ℕ)
    (g : Matrix.ProjGenLinGroup (Fin (n + 1)) k) :
    LiteralAutTheoremCondition k p e n s g =
      ∃ (hn : 2 ≤ n) (T : GL (Fin (n - 1)) k) (a c : Fin (n - 1) → k) (d e₀ δ : k),
        let eSub : Fin (n - 1) ≃ Fin ((n - 2) + 1) := finCongr (by omega)
        let T' : GL (Fin ((n - 2) + 1)) k := Matrix.GeneralLinearGroup.reindex k eSub T
        let W' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k := normalFormMatrix k (n - 2) s
        let a' : Fin ((n - 2) + 1) → k := a ∘ eSub.symm
        let c' : Fin ((n - 2) + 1) → k := c ∘ eSub.symm
        let eLast : Fin ((n - 2) + 1) → k := Pi.single (Fin.last (n - 2)) 1
        (∃ hdet : (autGeneralBlockMat hn
            (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a c d e₀).det ≠ 0,
          g = Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet)) ∧
        Matrix.ProjGenLinGroup.mk T' ∈ projHypersurfaceAut (hermitianPoly (p ^ e) W') ∧
        (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k)ᵀ * W' *
          frobMatrix (p ^ e) (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k) = δ • W' ∧
        δ = δ ^ (p ^ e) ∧ δ ≠ 0 ∧ d = δ ∧
        (a' ᵥ* W' + d • eLast) ᵥ*
          frobMatrix (p ^ e) (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k) =
          δ • eLast ∧
        (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k)ᵀ *ᵥ
          (W' *ᵥ (fun i ↦ a' i ^ (p ^ e))) + d ^ (p ^ e) • c' = 0 ∧
        (a' ᵥ* W' + d • eLast) ⬝ᵥ (fun i ↦ a' i ^ (p ^ e)) + e₀ * d ^ (p ^ e) = 0 := by rfl

/-- Sharp repaired condition for `Aut(X_s)` (`2 ≤ n`, `s ≤ n - 2`), replacing literal `δ = δ^q`
and `d = δ` with `δ = d ^ (p ^ e)` for `d ∈ kˣ`. -/
def RepairedAutTheoremCondition (k : Type*) [Field k] (p e n s : ℕ)
    (g : Matrix.ProjGenLinGroup (Fin (n + 1)) k) : Prop :=
  ∃ (hn : 2 ≤ n) (T : GL (Fin (n - 1)) k) (a c : Fin (n - 1) → k) (d : kˣ) (e₀ : k),
    let eSub : Fin (n - 1) ≃ Fin ((n - 2) + 1) := finCongr (by omega)
    let T' : GL (Fin ((n - 2) + 1)) k := Matrix.GeneralLinearGroup.reindex k eSub T
    let W' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k := normalFormMatrix k (n - 2) s
    let a' : Fin ((n - 2) + 1) → k := a ∘ eSub.symm
    let c' : Fin ((n - 2) + 1) → k := c ∘ eSub.symm
    let eLast : Fin ((n - 2) + 1) → k := Pi.single (Fin.last (n - 2)) 1
    g = Matrix.ProjGenLinGroup.mk (autGeneralBlockGL hn T a c d e₀) ∧
    Matrix.ProjGenLinGroup.mk T' ∈ projHypersurfaceAut (hermitianPoly (p ^ e) W') ∧
    (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k)ᵀ * W' *
      frobMatrix (p ^ e) (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k) =
        (d.1 ^ (p ^ e)) • W' ∧
    (a' ᵥ* W' + d.1 • eLast) ᵥ*
      frobMatrix (p ^ e) (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k) =
        (d.1 ^ (p ^ e)) • eLast ∧
    (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k)ᵀ *ᵥ
      (W' *ᵥ (fun i ↦ a' i ^ (p ^ e))) + (d.1 ^ (p ^ e)) • c' = 0 ∧
    (a' ᵥ* W' + d.1 • eLast) ⬝ᵥ (fun i ↦ a' i ^ (p ^ e)) + e₀ * d.1 ^ (p ^ e) = 0

/-- Definitional unfolding of `RepairedAutTheoremCondition`. -/
theorem repairedAutTheoremCondition_def (k : Type*) [Field k] (p e n s : ℕ)
    (g : Matrix.ProjGenLinGroup (Fin (n + 1)) k) :
    RepairedAutTheoremCondition k p e n s g =
      ∃ (hn : 2 ≤ n) (T : GL (Fin (n - 1)) k) (a c : Fin (n - 1) → k) (d : kˣ) (e₀ : k),
        let eSub : Fin (n - 1) ≃ Fin ((n - 2) + 1) := finCongr (by omega)
        let T' : GL (Fin ((n - 2) + 1)) k := Matrix.GeneralLinearGroup.reindex k eSub T
        let W' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k := normalFormMatrix k (n - 2) s
        let a' : Fin ((n - 2) + 1) → k := a ∘ eSub.symm
        let c' : Fin ((n - 2) + 1) → k := c ∘ eSub.symm
        let eLast : Fin ((n - 2) + 1) → k := Pi.single (Fin.last (n - 2)) 1
        g = Matrix.ProjGenLinGroup.mk (autGeneralBlockGL hn T a c d e₀) ∧
        Matrix.ProjGenLinGroup.mk T' ∈ projHypersurfaceAut (hermitianPoly (p ^ e) W') ∧
        (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k)ᵀ * W' *
          frobMatrix (p ^ e) (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k) =
            (d.1 ^ (p ^ e)) • W' ∧
        (a' ᵥ* W' + d.1 • eLast) ᵥ*
          frobMatrix (p ^ e) (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k) =
            (d.1 ^ (p ^ e)) • eLast ∧
        (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k)ᵀ *ᵥ
          (W' *ᵥ (fun i ↦ a' i ^ (p ^ e))) + (d.1 ^ (p ^ e)) • c' = 0 ∧
        (a' ᵥ* W' + d.1 • eLast) ⬝ᵥ (fun i ↦ a' i ^ (p ^ e)) + e₀ * d.1 ^ (p ^ e) = 0 := by rfl

private lemma autGeneral_hermitian_eq_iff {k : Type*} [Field k] {q n s : ℕ} (hq : 0 < q)
    (hn : 2 ≤ n) (hs : s ≤ n - 2) (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k)
    (a c : Fin (n - 1) → k) (d e₀ δ : k) :
    let eSub : Fin (n - 1) ≃ Fin ((n - 2) + 1) := finCongr (by omega)
    let T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k := Matrix.reindex eSub eSub T
    let W' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k := normalFormMatrix k (n - 2) s
    let a' : Fin ((n - 2) + 1) → k := a ∘ eSub.symm
    let c' : Fin ((n - 2) + 1) → k := c ∘ eSub.symm
    let eLast : Fin ((n - 2) + 1) → k := Pi.single (Fin.last (n - 2)) 1
    (autGeneralBlockMat hn T a c d e₀)ᵀ * normalFormMatrix k n s *
        frobMatrix q (autGeneralBlockMat hn T a c d e₀) = δ • normalFormMatrix k n s ↔
      (T'ᵀ * W' * frobMatrix q T' = δ • W') ∧
      ((a' ᵥ* W' + d • eLast) ᵥ* frobMatrix q T' = δ • eLast) ∧
      (T'ᵀ *ᵥ (W' *ᵥ (fun i ↦ a' i ^ q)) + d ^ q • c' = 0) ∧
      ((a' ᵥ* W' + d • eLast) ⬝ᵥ (fun i ↦ a' i ^ q) + e₀ * d ^ q = 0) ∧
      (d ^ q = δ) := by
  intro eSub T' W' a' c' eLast
  let M := autGeneralBlockMat hn T a c d e₀
  let W := normalFormMatrix k n s
  have hn1 : 1 ≤ n := by omega
  have hs1 : s ≤ n - 1 := by omega
  have hM00 : ∀ i j : Fin (n - 1), M ⟨i, by omega⟩ ⟨j, by omega⟩ = T i j :=
    autGen_inl_inl hn T a c d e₀
  have hM01 : ∀ i : Fin (n - 1), M ⟨i, by omega⟩ ⟨n - 1, by omega⟩ = a i :=
    autGen_inl_mid hn T a c d e₀
  have hM02 : ∀ i : Fin (n - 1), M ⟨i, by omega⟩ (Fin.last n) = 0 :=
    autGen_inl_last hn T a c d e₀
  have hM10 : ∀ j : Fin (n - 1), M ⟨n - 1, by omega⟩ ⟨j, by omega⟩ = 0 :=
    autGen_mid_inl hn T a c d e₀
  have hM11 : M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = d :=
    autGeneralBlockMat_sub_last_sub_last hn T a c d e₀
  have hM12 : M ⟨n - 1, by omega⟩ (Fin.last n) = 0 := autGen_mid_last hn T a c d e₀
  have hM20 : ∀ j : Fin (n - 1), M (Fin.last n) ⟨j, by omega⟩ = c j :=
    autGen_last_inl hn T a c d e₀
  have hM21 : M (Fin.last n) ⟨n - 1, by omega⟩ = e₀ := autGen_last_mid hn T a c d e₀
  have hM22 : M (Fin.last n) (Fin.last n) = 1 := autGeneralBlockMat_last_last hn T a c d e₀
  have hW00 : ∀ i j : Fin (n - 1), W ⟨i, by omega⟩ ⟨j, by omega⟩ = W' (eSub i) (eSub j) :=
    fun i j ↦ nf_inl_inl k (s := s) hn i j
  have hW01 : ∀ i : Fin (n - 1), W ⟨i, by omega⟩ ⟨n - 1, by omega⟩ = 0 :=
    fun i ↦ nf_inl_mid k (s := s) i
  have hW10 : ∀ j : Fin (n - 1), W ⟨n - 1, by omega⟩ ⟨j, by omega⟩ = eLast (eSub j) :=
    fun j ↦ by
      rw [show W ⟨n - 1, by omega⟩ ⟨j, by omega⟩ = if (j : ℕ) = n - 2 then 1 else 0 from
          nf_mid_inl k hs j,
        show eLast (eSub j) = if (j : ℕ) = n - 2 then 1 else 0 by
          simp [eLast, Pi.single_apply, Fin.ext_iff, eSub]]
  have hW11 : W ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0 := nf_mid_mid k (s := s) hn1 hs1
  have hW20 : ∀ j : Fin (n - 1), W (Fin.last n) ⟨j, by omega⟩ = 0 := fun j ↦ nf_last_inl k hs1 j
  have hW21 : W (Fin.last n) ⟨n - 1, by omega⟩ = 1 := nf_last_mid k hn1 hs1
  have hW_last : ∀ r : Fin (n + 1), W r (Fin.last n) = 0 := normalFormMatrix_last_col k (by omega)
  have hMW00 : ∀ i j : Fin (n - 1),
      (Mᵀ * W) ⟨i, by omega⟩ ⟨j, by omega⟩ = (T'ᵀ * W') (eSub i) (eSub j) := fun i j ↦ by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
    simp only [Matrix.transpose_apply, hM10, hW20, zero_mul, mul_zero, add_zero]
    conv_rhs => rw [Matrix.mul_apply, ← Equiv.sum_comp eSub]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.transpose_apply, T', Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, hM00, hW00]
  have hMW01 : ∀ i : Fin (n - 1), (Mᵀ * W) ⟨i, by omega⟩ ⟨n - 1, by omega⟩ = c' (eSub i) :=
    fun i ↦ by
      rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
      simp only [Matrix.transpose_apply, hW01, hW11, hM20, hW21, mul_zero,
        Finset.sum_const_zero, zero_add, mul_one, c', Function.comp_apply, Equiv.symm_apply_apply]
  have hMW10 : ∀ j : Fin (n - 1),
      (Mᵀ * W) ⟨n - 1, by omega⟩ ⟨j, by omega⟩ = (a' ᵥ* W' + d • eLast) (eSub j) :=
    fun j ↦ by
      rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
      simp only [Matrix.transpose_apply, hM11, hW10, hW20, mul_zero, add_zero, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      congr 1; rw [Matrix.vecMul, dotProduct, ← Equiv.sum_comp eSub]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [hM01, hW00, a', Function.comp_apply, Equiv.symm_apply_apply]
  have hMW11 : (Mᵀ * W) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = e₀ := by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
    simp only [Matrix.transpose_apply, hW01, hW11, hM21, hW21, mul_zero,
      Finset.sum_const_zero, zero_add, mul_one]
  have hMW20 : ∀ j : Fin (n - 1), (Mᵀ * W) (Fin.last n) ⟨j, by omega⟩ = 0 := fun j ↦ by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
    simp only [Matrix.transpose_apply, hM02, hM12, hW20, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
  have hMW21 : (Mᵀ * W) (Fin.last n) ⟨n - 1, by omega⟩ = 1 := by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
    simp only [Matrix.transpose_apply, hW01, hW11, hM22, hW21, mul_zero,
      Finset.sum_const_zero, zero_add, mul_one]
  have hMW_last : ∀ r : Fin (n + 1), (Mᵀ * W) r (Fin.last n) = 0 := fun r ↦ by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ by rw [hW_last x, mul_zero]
  have h00 : ∀ i j : Fin (n - 1),
      (Mᵀ * W * frobMatrix q M) ⟨i, by omega⟩ ⟨j, by omega⟩ =
        (T'ᵀ * W' * frobMatrix q T') (eSub i) (eSub j) := fun i j ↦ by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
    simp only [frobMatrix_apply, hM10, zero_pow hq.ne', mul_zero, hMW_last, zero_mul, add_zero]
    conv_rhs => rw [Matrix.mul_apply, ← Equiv.sum_comp eSub]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hMW00, frobMatrix_apply, T', Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, hM00]
  have h01 : ∀ i : Fin (n - 1),
      (Mᵀ * W * frobMatrix q M) ⟨i, by omega⟩ ⟨n - 1, by omega⟩ =
        (T'ᵀ *ᵥ (W' *ᵥ (fun x ↦ a' x ^ q)) + d ^ q • c') (eSub i) := fun i ↦ by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
    simp only [hMW_last, zero_mul, add_zero, hMW01, frobMatrix_apply, hM11, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm (d ^ q)]
    congr 1; rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, ← Equiv.sum_comp eSub]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hMW00, hM01, a', Function.comp_apply, Equiv.symm_apply_apply]
  have h10 : ∀ j : Fin (n - 1),
      (Mᵀ * W * frobMatrix q M) ⟨n - 1, by omega⟩ ⟨j, by omega⟩ =
        ((a' ᵥ* W' + d • eLast) ᵥ* frobMatrix q T') (eSub j) := fun j ↦ by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
    simp only [frobMatrix_apply, hM10, zero_pow hq.ne', mul_zero, hMW_last, zero_mul, add_zero,
      Matrix.vecMul, dotProduct]
    rw [← Equiv.sum_comp eSub]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hMW10, T', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      hM00]
  have h11 : (Mᵀ * W * frobMatrix q M) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
      (a' ᵥ* W' + d • eLast) ⬝ᵥ (fun x ↦ a' x ^ q) + e₀ * d ^ q := by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
    simp only [hMW_last, zero_mul, add_zero, hMW11, frobMatrix_apply, hM11]
    congr 1; rw [dotProduct, ← Equiv.sum_comp eSub]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hMW10, hM01, a', Function.comp_apply, Equiv.symm_apply_apply]
  have h20 : ∀ j : Fin (n - 1),
      (Mᵀ * W * frobMatrix q M) (Fin.last n) ⟨j, by omega⟩ = 0 := fun j ↦ by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
    simp only [hMW20, hMW_last, frobMatrix_apply, hM10, zero_pow hq.ne', mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  have h21 : (Mᵀ * W * frobMatrix q M) (Fin.last n) ⟨n - 1, by omega⟩ = d ^ q := by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
    simp only [hMW20, hMW21, hMW_last, frobMatrix_apply, hM11, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, one_mul]
  have h_col_last : ∀ r : Fin (n + 1), (Mᵀ * W * frobMatrix q M) r (Fin.last n) = 0 :=
    fun r ↦ by
      rw [Matrix.mul_apply, sum_fin_succ_split3 hn1]
      simp only [frobMatrix_apply, hM02, hM12, hMW_last, zero_pow hq.ne', mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
  change Mᵀ * W * frobMatrix q M = δ • W ↔ _
  constructor
  · intro hM
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext x y; obtain ⟨i, rfl⟩ := eSub.surjective x; obtain ⟨j, rfl⟩ := eSub.surjective y
      have hent := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
        A ⟨i, by omega⟩ ⟨j, by omega⟩) hM
      simpa only [h00 i j, hW00 i j, Matrix.smul_apply, smul_eq_mul] using hent
    · ext y; obtain ⟨j, rfl⟩ := eSub.surjective y
      have hent := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
        A ⟨n - 1, by omega⟩ ⟨j, by omega⟩) hM
      simpa only [h10 j, hW10 j, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply] using hent
    · ext x; obtain ⟨i, rfl⟩ := eSub.surjective x
      have hent := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
        A ⟨i, by omega⟩ ⟨n - 1, by omega⟩) hM
      simpa only [h01 i, hW01 i, Matrix.smul_apply, smul_zero, Pi.zero_apply] using hent
    · have hent := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
        A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) hM
      simpa only [h11, hW11, Matrix.smul_apply, smul_zero] using hent
    · have hent := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
        A (Fin.last n) ⟨n - 1, by omega⟩) hM
      simpa only [h21, hW21, Matrix.smul_apply, smul_eq_mul, mul_one] using hent
  · rintro ⟨h1, h3, h4, h5, h6⟩
    ext r col; rw [Matrix.smul_apply, smul_eq_mul]
    rcases fin_split3_cases hn1 r with ⟨r₀, rfl⟩ | rfl | rfl <;>
      rcases fin_split3_cases hn1 col with ⟨c₀, rfl⟩ | rfl | rfl
    · simp only [h00 r₀ c₀, hW00 r₀ c₀, h1, Matrix.smul_apply, smul_eq_mul]
    · simp only [h01 r₀, hW01 r₀, h4, Pi.zero_apply, mul_zero]
    · rw [h_col_last, hW_last, mul_zero]
    · simp only [h10 c₀, hW10 c₀, h3, Pi.smul_apply, smul_eq_mul]
    · rw [h11, hW11, h5, mul_zero]
    · rw [h_col_last, hW_last, mul_zero]
    · rw [h20 c₀, hW20 c₀, mul_zero]
    · rw [h21, hW21, h6, mul_one]
    · rw [h_col_last, hW_last, mul_zero]

private lemma autGeneral_extract_of_hermitian {k : Type*} [Field k] {q n s : ℕ} (hq : 0 < q)
    (hn : 2 ≤ n) (_hs : s ≤ n - 2) (Mmat : Matrix (Fin (n + 1)) (Fin (n + 1)) k)
    (hdetM : Mmat.det ≠ 0) (δ' : kˣ)
    (hM0 : ∀ i : Fin (n + 1), (i : ℕ) < n → Mmat i (Fin.last n) = 0)
    (hM_last : Mmat (Fin.last n) (Fin.last n) = 1)
    (hM' : Mmatᵀ * normalFormMatrix k n s * frobMatrix q Mmat = δ'.1 • normalFormMatrix k n s) :
    ∃ (T : GL (Fin (n - 1)) k) (a c : Fin (n - 1) → k) (d : kˣ) (e₀ : k),
      Mmat = autGeneralBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a c d.1 e₀ := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hmid_inl, hdpow⟩ :=
    extract_mid_row_of_hermitian hq hn1 (by omega : s ≤ n - 1) Mmat δ' hM0 hM_last hM'
  let dval : k := Mmat ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
  have hd0 : dval ≠ 0 := fun h0 ↦
    δ'.ne_zero (by simpa [dval, h0, zero_pow hq.ne'] using hdpow.symm)
  let d : kˣ := Units.mk0 dval hd0
  let Tmat : Matrix (Fin (n - 1)) (Fin (n - 1)) k :=
    Matrix.of fun i j ↦ Mmat ⟨i, by omega⟩ ⟨j, by omega⟩
  let a : Fin (n - 1) → k := fun i ↦ Mmat ⟨i, by omega⟩ ⟨n - 1, by omega⟩
  let cvec : Fin (n - 1) → k := fun j ↦ Mmat (Fin.last n) ⟨j, by omega⟩
  let e₀ : k := Mmat (Fin.last n) ⟨n - 1, by omega⟩
  have hT_det : Tmat.det ≠ 0 := by
    have hdet_eq := det_block_last_one_sub hn1 Mmat Tmat a dval
      (fun i ↦ hM0 _ i.isLt) hM_last (fun _ _ ↦ rfl) (fun _ ↦ rfl) hmid_inl rfl
    intro h0; rw [h0, zero_mul] at hdet_eq; exact hdetM hdet_eq
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Tmat hT_det, a, cvec, d, e₀, ?_⟩
  ext r col
  rcases fin_split3_cases hn1 r with ⟨r₀, rfl⟩ | rfl | rfl <;>
    rcases fin_split3_cases hn1 col with ⟨c₀, rfl⟩ | rfl | rfl
  · rw [autGen_inl_inl]; rfl
  · rw [autGen_inl_mid]
  · rw [autGen_inl_last]; exact hM0 _ (by simp; omega)
  · rw [autGen_mid_inl]; exact hmid_inl c₀
  · rw [autGeneralBlockMat_sub_last_sub_last]; rfl
  · rw [autGen_mid_last]; exact hM0 _ (by simp; omega)
  · rw [autGen_last_inl]
  · rw [autGen_last_mid]
  · rw [autGeneralBlockMat_last_last]; exact hM_last

/-- Sharp repaired characterization of `Aut(X_s)` inside `projHypersurfaceAut` for `2 ≤ n` and
`s ≤ n - 2` (Theorem 1.5, `Thesis.tex:86-102`). -/
theorem mem_projHypersurfaceAut_normalFormMatrix_iff_repaired {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n s : ℕ} (hn : 2 ≤ n) (hs : s ≤ n - 2)
    (g : Matrix.ProjGenLinGroup (Fin (n + 1)) k) :
    g ∈ projHypersurfaceAut (hermitianPoly (p ^ e) (normalFormMatrix k n s)) ↔
      RepairedAutTheoremCondition k p e n s g := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  rw [mk_mem_projHypersurfaceAut_hermitianPoly_iff p he, repairedAutTheoremCondition_def]
  constructor
  · rintro ⟨δ, hM⟩
    obtain ⟨c, δ', hmk, hM0, hM_last, hM'⟩ :=
      gl_last_col_zero_of_hermitian_normalFormMatrix p he (by omega : s ≤ n) M δ hM
    let M₀ := M * Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) c⁻¹
    obtain ⟨T, a, cvec, d, e₀, hM₀_eq⟩ := autGeneral_extract_of_hermitian hq hn hs
      (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) M₀.det.ne_zero δ' hM0 hM_last hM'
    rw [hM₀_eq] at hM'
    obtain ⟨h1, h3, h4, h5, hdq⟩ := (autGeneral_hermitian_eq_iff hq hn hs
      (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a cvec d.1 e₀ δ'.1).mp hM'
    rw [← hdq] at h1 h3
    refine ⟨hn, T, a, cvec, d, e₀, ?_, ?_, h1, h3, h4, h5⟩
    · rw [← hmk]; congr 1; ext i j
      rw [coe_autGeneralBlockGL]; exact congrFun (congrFun hM₀_eq i) j
    · exact (mk_mem_projHypersurfaceAut_hermitianPoly_iff p he _ _).mpr ⟨d ^ (p ^ e), by
        simpa [Units.val_pow_eq_pow_val] using h1⟩
  · rintro ⟨hn', T, a, cvec, d, e₀, hmk, _, h1, h3, h4, h5⟩
    have hM : (autGeneralBlockGL hn' T a cvec d e₀ :
          Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * normalFormMatrix k n s *
        frobMatrix (p ^ e) (autGeneralBlockGL hn' T a cvec d e₀ :
          Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
        (d ^ (p ^ e) : kˣ).1 • normalFormMatrix k n s := by
      rw [coe_autGeneralBlockGL, Units.val_pow_eq_pow_val]
      exact (autGeneral_hermitian_eq_iff hq hn' hs
        (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a cvec d.1 e₀ (d.1 ^ (p ^ e))).mpr
        ⟨h1, h3, h4, h5, rfl⟩
    have hmem : Matrix.ProjGenLinGroup.mk (autGeneralBlockGL hn' T a cvec d e₀) ∈
        projHypersurfaceAut (hermitianPoly (p ^ e) (normalFormMatrix k n s)) :=
      (mk_mem_projHypersurfaceAut_hermitianPoly_iff p he _ _).mpr ⟨d ^ (p ^ e), hM⟩
    rw [← hmk] at hmem; exact (mk_mem_projHypersurfaceAut_hermitianPoly_iff p he _ _).mp hmem

/-- Sharp repaired characterization of `Aut(X_s)` inside `projLocusStab` for `2 ≤ n` and
`s ≤ n - 2` over an algebraically closed field (Theorem 1.5,
`Thesis.tex:86-102`). -/
theorem mem_projLocusStab_normalFormMatrix_iff_repaired {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n s : ℕ} (hn : 2 ≤ n)
    (hs : s ≤ n - 2) (g : Matrix.ProjGenLinGroup (Fin (n + 1)) k) :
    g ∈ projLocusStab (hermitianPoly (p ^ e) (normalFormMatrix k n s)) ↔
      RepairedAutTheoremCondition k p e n s g := by
  have heq := projHypersurfaceAut_eq_projLocusStab_of_squarefree (Nat.le_add_left 1 (p ^ e))
    (isHomogeneous_hermitianPoly (p ^ e) (normalFormMatrix k n s))
    (squarefree_hermitianPoly_normalFormMatrix p he hn (by omega : s ≤ n))
  rw [← heq]; exact mem_projHypersurfaceAut_normalFormMatrix_iff_repaired p he hn hs g

private lemma autGeneralBlockGL_mat_eq_of_mk_eq {k : Type*} [Field k] {n : ℕ}
    (hn₁ hn₂ : 2 ≤ n) {T₁ T₂ : GL (Fin (n - 1)) k} {a₁ c₁ a₂ c₂ : Fin (n - 1) → k}
    {d₁ d₂ : kˣ} {e₁ e₂ : k}
    (hmk : Matrix.ProjGenLinGroup.mk (autGeneralBlockGL hn₁ T₁ a₁ c₁ d₁ e₁) =
      Matrix.ProjGenLinGroup.mk (autGeneralBlockGL hn₂ T₂ a₂ c₂ d₂ e₂)) :
    autGeneralBlockMat hn₁ (T₁ : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a₁ c₁ d₁.1 e₁ =
      autGeneralBlockMat hn₁ (T₂ : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a₂ c₂ d₂.1 e₂ := by
  rw [autGeneralBlockGL_def, autGeneralBlockGL_def] at hmk
  exact autGeneralBlockMat_eq_of_mk_eq hn₁ hmk

/-- Exact relationship between `LiteralAutTheoremCondition` and `RepairedAutTheoremCondition`:
literal `(i)-(v)` cuts out the subgroup condition `d ^ (p ^ e) = d`. -/
theorem literalAutTheoremCondition_iff_repaired_and_pow_eq {k : Type*} [Field k]
    {p e n s : ℕ} {g : Matrix.ProjGenLinGroup (Fin (n + 1)) k} :
    LiteralAutTheoremCondition k p e n s g ↔
      RepairedAutTheoremCondition k p e n s g ∧
        ∃ (hn : 2 ≤ n) (T : GL (Fin (n - 1)) k) (a c : Fin (n - 1) → k) (d : kˣ) (e₀ : k),
          g = Matrix.ProjGenLinGroup.mk (autGeneralBlockGL hn T a c d e₀) ∧
          d.1 ^ (p ^ e) = d.1 := by
  rw [literalAutTheoremCondition_def, repairedAutTheoremCondition_def]
  constructor
  · rintro ⟨hn, T, a, cvec, d, e₀, δ, ⟨hdet, hmk⟩, hAut, h1, hδ_pow, hδ0, hd_eq, h3, h4, h5⟩
    let dUnit : kˣ := Units.mk0 d (hd_eq ▸ hδ0)
    have hGL : Matrix.GeneralLinearGroup.mkOfDetNeZero
        (autGeneralBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a cvec d e₀) hdet =
        autGeneralBlockGL hn T a cvec dUnit e₀ := by
      apply Units.ext; rw [coe_autGeneralBlockGL]; rfl
    have hmkUnit : g = Matrix.ProjGenLinGroup.mk (autGeneralBlockGL hn T a cvec dUnit e₀) :=
      hmk.trans (congrArg Matrix.ProjGenLinGroup.mk hGL)
    have hdpow : dUnit.1 ^ (p ^ e) = dUnit.1 := by
      change d ^ (p ^ e) = d; rw [hd_eq]; exact hδ_pow.symm
    have hδ_unit : δ = dUnit.1 ^ (p ^ e) := by rw [← hd_eq]; exact hdpow.symm
    rw [hδ_unit] at h1 h3
    exact ⟨⟨hn, T, a, cvec, dUnit, e₀, hmkUnit, hAut, h1, h3, h4, h5⟩,
      ⟨hn, T, a, cvec, dUnit, e₀, hmkUnit, hdpow⟩⟩
  · rintro ⟨⟨hn, T, a, cvec, d, e₀, hmk, hAut, h1, h3, h4, h5⟩,
        ⟨hn₂, T₂, a₂, c₂, d₂, e₂, hmk₂, hd₂pow⟩⟩
    have hmat := autGeneralBlockGL_mat_eq_of_mk_eq hn hn₂ (hmk.symm.trans hmk₂)
    have hd_eq_val : d.1 = d₂.1 := by
      have hent := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
        M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) hmat
      simpa [autGeneralBlockMat_sub_last_sub_last] using hent
    have hdpow : d.1 ^ (p ^ e) = d.1 := by rw [hd_eq_val]; exact hd₂pow
    have hdet : (autGeneralBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k)
        a cvec d.1 e₀).det ≠ 0 := by
      rw [det_autGeneralBlockMat]; exact mul_ne_zero T.det.ne_zero d.ne_zero
    have hGL : autGeneralBlockGL hn T a cvec d e₀ =
        Matrix.GeneralLinearGroup.mkOfDetNeZero
          (autGeneralBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a cvec d.1 e₀)
          hdet := by
      apply Units.ext; rw [coe_autGeneralBlockGL]; rfl
    have hmkMat : g = Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.mkOfDetNeZero
          (autGeneralBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a cvec d.1 e₀)
          hdet) :=
      hmk.trans (congrArg Matrix.ProjGenLinGroup.mk hGL)
    refine ⟨hn, T, a, cvec, d.1, e₀, d.1, ⟨hdet, hmkMat⟩, hAut, ?_, hdpow.symm, d.ne_zero, rfl,
      ?_, ?_, ?_⟩
    · simpa [hdpow] using h1
    · simpa [hdpow] using h3
    · simpa [hdpow] using h4
    · simpa [hdpow] using h5

private noncomputable def autCounterexampleTail {k : Type*} [Field k] [IsAlgClosed k]
    {q : ℕ} (hq : 0 < q) (d : kˣ) : ℕ → kˣ
  | 0 =>
    let h : ∃ x : k, x ^ q = d.1 ^ q * d.1⁻¹ := exists_pow_eq_of_isAlgClosed hq _
    Units.mk0 h.choose fun h0 ↦
      mul_ne_zero (pow_ne_zero q d.ne_zero) (inv_ne_zero d.ne_zero)
        (by simpa [h0, zero_pow hq.ne'] using h.choose_spec.symm)
  | r + 1 =>
    let prev := autCounterexampleTail hq d r
    let h : ∃ x : k, x ^ q = d.1 ^ q * prev.1⁻¹ := exists_pow_eq_of_isAlgClosed hq _
    Units.mk0 h.choose fun h0 ↦
      mul_ne_zero (pow_ne_zero q d.ne_zero) (inv_ne_zero prev.ne_zero)
        (by simpa [h0, zero_pow hq.ne'] using h.choose_spec.symm)

private lemma autCounterexampleTail_zero_pow {k : Type*} [Field k] [IsAlgClosed k]
    {q : ℕ} (hq : 0 < q) (d : kˣ) :
    (autCounterexampleTail hq d 0).1 ^ q = d.1 ^ q * d.1⁻¹ :=
  (exists_pow_eq_of_isAlgClosed hq (d.1 ^ q * d.1⁻¹)).choose_spec

private lemma autCounterexampleTail_succ_pow {k : Type*} [Field k] [IsAlgClosed k]
    {q : ℕ} (hq : 0 < q) (d : kˣ) (r : ℕ) :
    (autCounterexampleTail hq d (r + 1)).1 ^ q =
      d.1 ^ q * (autCounterexampleTail hq d r).1⁻¹ :=
  (exists_pow_eq_of_isAlgClosed hq (d.1 ^ q * (autCounterexampleTail hq d r).1⁻¹)).choose_spec

/-- Refutation of the literal `δ = δ^q` / `d = δ` condition of Theorem 1.5
(`Thesis.tex:95-98, 643`) for ALL `2 ≤ n` and `s ≤ n - 2` over any algebraically closed field of
characteristic `p > 0` (`e > 0`). -/
theorem exists_aut_not_literalAutTheoremCondition {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) {n s : ℕ} (hn : 2 ≤ n)
    (hs : s ≤ n - 2) :
    ∃ g : Matrix.ProjGenLinGroup (Fin (n + 1)) k,
      g ∈ projHypersurfaceAut (hermitianPoly (p ^ e) (normalFormMatrix k n s)) ∧
      g ∈ projLocusStab (hermitianPoly (p ^ e) (normalFormMatrix k n s)) ∧
      ¬ LiteralAutTheoremCondition k p e n s g := by
  have hq1 : 1 < p ^ e := one_lt_pow₀ (Nat.Prime.one_lt Fact.out) he.ne'
  have hq : 0 < p ^ e := lt_trans zero_lt_one hq1
  obtain ⟨dval, hd0, hdq⟩ := exists_not_pow_eq_self_of_isAlgClosed (k := k) hq1
  let d : kˣ := Units.mk0 dval hd0
  obtain ⟨uval, hu⟩ :=
    exists_pow_eq_of_isAlgClosed (k := k) (q := p ^ e + 1) (Nat.succ_pos _) (d.1 ^ (p ^ e))
  have hu0 : uval ≠ 0 := fun h0 ↦
    pow_ne_zero (p ^ e) d.ne_zero (by simpa [h0, zero_pow (Nat.succ_ne_zero _)] using hu.symm)
  let u : kˣ := Units.mk0 uval hu0
  let diagVec : Fin (n - 1) → kˣ := fun i ↦
    if (i : ℕ) < s then u else autCounterexampleTail hq d ((n - 2) - i)
  let Tmat : Matrix (Fin (n - 1)) (Fin (n - 1)) k := Matrix.diagonal (fun i ↦ (diagVec i).1)
  have hTdet : Tmat.det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (diagVec i).ne_zero
  let T : GL (Fin (n - 1)) k := Matrix.GeneralLinearGroup.mkOfDetNeZero Tmat hTdet
  let g : Matrix.ProjGenLinGroup (Fin (n + 1)) k :=
    Matrix.ProjGenLinGroup.mk (autGeneralBlockGL hn T 0 0 d 0)
  let eSub : Fin (n - 1) ≃ Fin ((n - 2) + 1) := finCongr (by omega)
  let T' : GL (Fin ((n - 2) + 1)) k := Matrix.GeneralLinearGroup.reindex k eSub T
  let W' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k := normalFormMatrix k (n - 2) s
  let eLast : Fin ((n - 2) + 1) → k := Pi.single (Fin.last (n - 2)) 1
  have hT'diag : (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k) =
      Matrix.diagonal (fun x ↦ (diagVec (eSub.symm x)).1) := by
    ext x y
    change (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) (eSub.symm x) (eSub.symm y) = _
    simp [T, Tmat, Matrix.diagonal_apply, eSub.symm.injective.eq_iff]
  have h1 : (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k)ᵀ * W' *
      frobMatrix (p ^ e) (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k) =
      (d.1 ^ (p ^ e)) • W' := by
    rw [hT'diag, Matrix.diagonal_transpose, frobMatrix_diagonal hq]
    ext x y
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    dsimp only [W']; rw [normalFormMatrix_apply]
    split_ifs with hx hxy hstep
    · subst hxy
      have hdx : (diagVec (eSub.symm x)).1 = u.1 := by simp [diagVec, eSub, hx]
      rw [hdx, one_mul, mul_one, ← pow_succ']; exact hu
    · simp
    · rcases hstep with ⟨hsy, hxy⟩
      have hx_le : (x : ℕ) ≤ n - 2 := Nat.lt_succ_iff.mp x.isLt
      have hnx : ¬ (eSub.symm x : ℕ) < s := by simpa [eSub] using hx
      have hny : ¬ (eSub.symm y : ℕ) < s := by
        simpa [eSub] using show ¬ (y : ℕ) < s from Nat.not_lt.mpr hsy
      let r := (n - 2) - (x : ℕ)
      have hdx : (diagVec (eSub.symm x)).1 = (autCounterexampleTail hq d r).1 := by
        dsimp only [diagVec]
        rw [ite_eq_right hnx]
        simp [r, eSub]
      have hdy : (diagVec (eSub.symm y)).1 = (autCounterexampleTail hq d (r + 1)).1 := by
        dsimp only [diagVec]
        rw [ite_eq_right hny]
        have hidx : (n - 2) - (eSub.symm y : ℕ) = r + 1 := by simp [eSub, r]; omega
        rw [hidx]
      rw [hdx, hdy, one_mul, mul_one, autCounterexampleTail_succ_pow hq d r, mul_left_comm,
        mul_inv_cancel₀ (autCounterexampleTail hq d r).ne_zero, mul_one]
    · simp
  have hAut : Matrix.ProjGenLinGroup.mk T' ∈ projHypersurfaceAut (hermitianPoly (p ^ e) W') :=
    (mk_mem_projHypersurfaceAut_hermitianPoly_iff p he _ _).mpr ⟨d ^ (p ^ e), by
      simpa [Units.val_pow_eq_pow_val] using h1⟩
  have h3 : ((0 : Fin (n - 1) → k) ∘ eSub.symm ᵥ* W' + d.1 • eLast) ᵥ*
      frobMatrix (p ^ e) (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k) =
      (d.1 ^ (p ^ e)) • eLast := by
    rw [hT'diag, frobMatrix_diagonal hq]; ext y
    have h0vec : ((0 : Fin (n - 1) → k) ∘ eSub.symm) ᵥ* W' = 0 := by
      ext i; simp [Matrix.vecMul, dotProduct]
    rw [h0vec, zero_add, Matrix.vecMul_diagonal, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    by_cases hy : y = Fin.last (n - 2)
    · subst hy
      have hns : ¬ n - 2 < s := by omega
      have hdy : (diagVec (eSub.symm (Fin.last (n - 2)))).1 =
          (autCounterexampleTail hq d 0).1 := by
        dsimp only [diagVec]
        have hns' : ¬ (eSub.symm (Fin.last (n - 2)) : ℕ) < s := by simpa [eSub] using hns
        rw [ite_eq_right hns']
        simp [eSub]
      rw [hdy, autCounterexampleTail_zero_pow hq d]
      dsimp only [eLast]
      rw [Pi.single_eq_same, mul_one, mul_one, mul_left_comm, mul_inv_cancel₀ d.ne_zero, mul_one]
    · simp [eLast, hy]
  have h4 : (T' : Matrix (Fin ((n - 2) + 1)) (Fin ((n - 2) + 1)) k)ᵀ *ᵥ
      (W' *ᵥ (fun i ↦ ((0 : Fin (n - 1) → k) ∘ eSub.symm) i ^ (p ^ e))) +
      (d.1 ^ (p ^ e)) • ((0 : Fin (n - 1) → k) ∘ eSub.symm) = 0 := by
    have hz : (fun i ↦ ((0 : Fin (n - 1) → k) ∘ eSub.symm) i ^ (p ^ e)) = 0 :=
      funext fun _ ↦ zero_pow hq.ne'
    rw [hz]; simp
  have h5 : ((0 : Fin (n - 1) → k) ∘ eSub.symm ᵥ* W' + d.1 • eLast) ⬝ᵥ
      (fun i ↦ ((0 : Fin (n - 1) → k) ∘ eSub.symm) i ^ (p ^ e)) +
      (0 : k) * d.1 ^ (p ^ e) = 0 := by simp [zero_pow hq.ne']
  have hRep : RepairedAutTheoremCondition k p e n s g :=
    (repairedAutTheoremCondition_def k p e n s g) ▸
      ⟨hn, T, 0, 0, d, 0, rfl, hAut, h1, h3, h4, h5⟩
  refine ⟨g, (mem_projHypersurfaceAut_normalFormMatrix_iff_repaired p he hn hs g).mpr hRep,
    (mem_projLocusStab_normalFormMatrix_iff_repaired p he hn hs g).mpr hRep, ?_⟩
  intro hLit
  obtain ⟨_, hn₂, T₂, a₂, c₂, d₂, e₂, hmk₂, hd₂pow⟩ :=
    literalAutTheoremCondition_iff_repaired_and_pow_eq.mp hLit
  have hmat := autGeneralBlockGL_mat_eq_of_mk_eq hn hn₂ hmk₂
  have hd_eq : d.1 = d₂.1 := by
    have hent := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦
      M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) hmat
    simpa [autGeneralBlockMat_sub_last_sub_last] using hent
  exact hdq (by rw [← hd_eq] at hd₂pow; exact hd₂pow)

/-- Joint non-vacuity and concrete counterexample to the literal `δ = δ^q` / `d = δ` condition
of Theorem 1.5 over `AlgebraicClosure (ZMod 2)` (`p = 2`, `e = 1`) for both
`(n, s) = (2, 0)` and `(n, s) = (3, 1)`. -/
theorem autTheorem_counterexample_witness_zmod2 :
    (∃ g : Matrix.ProjGenLinGroup (Fin 3) (AlgebraicClosure (ZMod 2)),
      g ∈ projHypersurfaceAut
        (hermitianPoly (2 ^ 1) (normalFormMatrix (AlgebraicClosure (ZMod 2)) 2 0)) ∧
      g ∈ projLocusStab
        (hermitianPoly (2 ^ 1) (normalFormMatrix (AlgebraicClosure (ZMod 2)) 2 0)) ∧
      RepairedAutTheoremCondition (AlgebraicClosure (ZMod 2)) 2 1 2 0 g ∧
      ¬ LiteralAutTheoremCondition (AlgebraicClosure (ZMod 2)) 2 1 2 0 g) ∧
    (∃ g : Matrix.ProjGenLinGroup (Fin 4) (AlgebraicClosure (ZMod 2)),
      g ∈ projHypersurfaceAut
        (hermitianPoly (2 ^ 1) (normalFormMatrix (AlgebraicClosure (ZMod 2)) 3 1)) ∧
      g ∈ projLocusStab
        (hermitianPoly (2 ^ 1) (normalFormMatrix (AlgebraicClosure (ZMod 2)) 3 1)) ∧
      RepairedAutTheoremCondition (AlgebraicClosure (ZMod 2)) 2 1 3 1 g ∧
      ¬ LiteralAutTheoremCondition (AlgebraicClosure (ZMod 2)) 2 1 3 1 g) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨g, h1, h2, h3⟩ := exists_aut_not_literalAutTheoremCondition
      (k := AlgebraicClosure (ZMod 2)) 2 one_pos (n := 2) (s := 0) (le_refl 2) (by omega)
    exact ⟨g, h1, h2,
      (mem_projHypersurfaceAut_normalFormMatrix_iff_repaired 2 one_pos (le_refl 2)
        (by omega) g).mp h1, h3⟩
  · obtain ⟨g, h1, h2, h3⟩ := exists_aut_not_literalAutTheoremCondition
      (k := AlgebraicClosure (ZMod 2)) 2 one_pos (n := 3) (s := 1) (by omega) (by omega)
    exact ⟨g, h1, h2,
      (mem_projHypersurfaceAut_normalFormMatrix_iff_repaired 2 one_pos (by omega)
        (by omega) g).mp h1, h3⟩

end GeneralAutomorphisms

end Papers.arxiv_1604_01936
