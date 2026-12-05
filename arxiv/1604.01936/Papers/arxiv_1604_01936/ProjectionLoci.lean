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

public import Papers.arxiv_1604_01936.ProjectionFibers

/-!
# Identification of the Projection Invariant Loci `V_s` (`arXiv:1604.01936`)

This module identifies the projection invariant locus `V_s = {F_q = 0, F_{q+1} = 0} ⊆ ℙ^{n-1}`
for `s = n`, `s = n - 1`, and `s ≤ n - 2` (`Thesis.tex:598-605`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_01936.projHyperplaneMap`,
  `Papers.arxiv_1604_01936.projSubHyperplaneMap`: coordinate hyperplane embeddings
  `ℙ^{n-2} ↪ ℙ^{n-1}`.
- `Papers.arxiv_1604_01936.normalFormProjHypersurfaceSet_self`,
  `Papers.arxiv_1604_01936.normalFormProjHypersurfaceSet_sub_one`,
  `Papers.arxiv_1604_01936.normalFormProjHypersurfaceSet_le_sub_two`:
  identifications of `V_n`, `V_{n-1}`, and `V_s` (`s ≤ n - 2`).
-/

public section

namespace Papers.arxiv_1604_01936

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Matrix LinearAlgebra.Projectivization

section ProjectionLociIdentification

/-- Linear hyperplane embedding `Fin (n - 1) → k ↪ Fin n → k` inserting `0` at the last
coordinate (`1 ≤ n`). -/
def projHyperplaneLinearMap (k : Type*) [Field k] {n : ℕ} (_hn : 1 ≤ n) :
    (Fin (n - 1) → k) →ₗ[k] (Fin n → k) where
  toFun y i := if h : (i : ℕ) < n - 1 then y ⟨i, h⟩ else 0
  map_add' y₁ y₂ := by ext i; dsimp; split_ifs <;> simp
  map_smul' c y := by ext i; dsimp; split_ifs <;> simp

/-- `projHyperplaneLinearMap` is injective. -/
theorem projHyperplaneLinearMap_injective (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (projHyperplaneLinearMap k hn) := by
  intro y₁ y₂ hy
  ext j
  have hij := congrFun hy ⟨j, by omega⟩
  change (if h : ((⟨j, by omega⟩ : Fin n) : ℕ) < n - 1 then y₁ _ else 0) =
    if h : ((⟨j, by omega⟩ : Fin n) : ℕ) < n - 1 then y₂ _ else 0 at hij
  simpa [j.isLt] using hij

/-- `projHyperplaneLinearMap` preserves nonzero vectors. -/
theorem projHyperplaneLinearMap_ne_zero {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    {y : Fin (n - 1) → k} (hy : y ≠ 0) : projHyperplaneLinearMap k hn y ≠ 0 :=
  fun h0 ↦ hy (projHyperplaneLinearMap_injective k hn (by rw [h0, map_zero]))

/-- Projective hyperplane embedding `ℙ^{n-2} ↪ ℙ^{n-1}` as `{x_{n-1} = 0}` (`1 ≤ n`). -/
noncomputable def projHyperplaneMap (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    ℙ k (Fin (n - 1) → k) → ℙ k (Fin n → k) :=
  Projectivization.map (projHyperplaneLinearMap k hn) (projHyperplaneLinearMap_injective k hn)

/-- Action of `projHyperplaneMap` on homogeneous coordinates. -/
@[simp]
theorem projHyperplaneMap_mk {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    {y : Fin (n - 1) → k} (hy : y ≠ 0) :
    projHyperplaneMap k hn (Projectivization.mk k y hy) =
      Projectivization.mk k (projHyperplaneLinearMap k hn y)
        (projHyperplaneLinearMap_ne_zero hn hy) :=
  Projectivization.map_mk _ _ y hy

/-- Injectivity of `projHyperplaneMap`. -/
theorem projHyperplaneMap_injective {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (projHyperplaneMap k hn) :=
  Projectivization.map_injective _ (projHyperplaneLinearMap_injective k hn)

/-- Identification of `V_n` with the Fermat hypersurface in `ℙ^{n-1}` (`Thesis.tex:600`). -/
theorem normalFormProjHypersurfaceSet_self (k : Type*) [Field k] (q n : ℕ) :
    normalFormProjHypersurfaceSet k q n n =
      hermitianLocus q (1 : Matrix (Fin n) (Fin n) k) := by
  rw [normalFormProjHypersurfaceSet_def, normalFormTailRestricted_self,
    normalFormBaseRestricted_self, ← hermitianPoly_one q n, ← hermitianLocus_def]
  ext Q
  simp

/-- Identification of `V_{n-1}` with the nonsingular Fermat hypersurface in `ℙ^{n-2} ⊂ ℙ^{n-1}`
(`Thesis.tex:601`). -/
theorem normalFormProjHypersurfaceSet_sub_one {k : Type*} [Field k] {q : ℕ} (hq : 0 < q)
    {n : ℕ} (hn : 1 ≤ n) :
    normalFormProjHypersurfaceSet k q n (n - 1) =
      projHyperplaneMap k hn '' hermitianLocus q (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) k) := by
  ext Q
  induction Q using Projectivization.ind with | h y hy =>
  rw [mk_mem_normalFormProjHypersurfaceSet_iff]
  have htail : eval y (normalFormTailRestricted k q n (n - 1)) = 0 ↔
      y ⟨n - 1, by omega⟩ = 0 := by
    rw [eval_normalFormTailRestricted]
    split_ifs
    · exact pow_eq_zero_iff hq.ne'
    · omega
  constructor
  · rintro ⟨h1, h2⟩
    have hy_last : y ⟨n - 1, by omega⟩ = 0 := htail.mp h1
    let y₀ : Fin (n - 1) → k := fun j ↦ y ⟨j, by omega⟩
    have hy₀ : y₀ ≠ 0 := by
      intro h0
      apply hy
      ext i
      by_cases hi : (i : ℕ) < n - 1
      · exact congrFun h0 ⟨i, hi⟩
      · have := i.isLt
        have hi' : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi']; exact hy_last
    have hlin : projHyperplaneLinearMap k hn y₀ = y := by
      ext i
      change (if h : (i : ℕ) < n - 1 then y₀ ⟨i, h⟩ else 0) = y i
      split_ifs with hi
      · rfl
      · have := i.isLt
        have hi' : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi', hy_last]
    refine ⟨Projectivization.mk k y₀ hy₀, ?_, ?_⟩
    · rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly q _),
        hermitianPoly_one q (n - 1), eval_fermatPoly]
      rw [eval_normalFormBaseRestricted, ite_eq_right_iff.mpr (fun h ↦ by omega)] at h2
      have hsum : (∑ j : Fin (n - 1), y₀ j ^ (q + 1)) =
          ∑ i : Fin n,
            if (i : ℕ) < n - 1 then y i ^ (q + 1)
            else if h : (i : ℕ) + 1 < n then y ⟨(i : ℕ) + 1, h⟩ * y i ^ q
            else 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < n - 1)]
        have hrem : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < n - 1),
            if (i : ℕ) < n - 1 then y i ^ (q + 1)
            else if h : (i : ℕ) + 1 < n then y ⟨(i : ℕ) + 1, h⟩ * y i ^ q
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hnot : ¬ (i : ℕ) < n - 1 := (Finset.mem_filter.mp hi).2
          have := i.isLt
          have hnot2 : ¬ (i : ℕ) + 1 < n := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
            dite_eq_right_iff.mpr (fun h ↦ (hnot2 h).elim)]
        rw [hrem, add_zero]
        refine Finset.sum_bij (fun j _ ↦ ⟨j, by omega⟩) ?_ ?_ ?_ ?_
        · intro j _; simp
        · intro a _ b _ hab; ext; simpa using congrArg Fin.val hab
        · intro i hi
          have hi' : (i : ℕ) < n - 1 := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i, hi'⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro j _
          have hj : (⟨(j : ℕ), by omega⟩ : Fin n).1 < n - 1 := j.isLt
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
      rw [hsum, h2]
    · rw [projHyperplaneMap_mk]
      simp_rw [hlin]
  · rintro ⟨Q₀, hQ₀, hmap⟩
    induction Q₀ using Projectivization.ind with | h y₀ hy₀ =>
    rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly q _),
      hermitianPoly_one q (n - 1), eval_fermatPoly] at hQ₀
    rw [projHyperplaneMap_mk] at hmap
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff k (projHyperplaneLinearMap k hn y₀) y _ hy).mp
      hmap
    have hylast : y ⟨n - 1, by omega⟩ = 0 := by
      have h0 := congrFun hc ⟨n - 1, by omega⟩
      have hlin0 : projHyperplaneLinearMap k hn y₀ ⟨n - 1, by omega⟩ = 0 := by
        change (if h : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) < n - 1 then y₀ _ else 0) = 0
        simp
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hlin0] at h0
      exact (mul_eq_zero.mp h0).resolve_left c.ne_zero
    refine ⟨htail.mpr hylast, ?_⟩
    rw [eval_normalFormBaseRestricted, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hyj : ∀ j : Fin (n - 1), y ⟨j, by omega⟩ = c⁻¹.1 * y₀ j := by
      intro j
      have h0 := congrFun hc ⟨j, by omega⟩
      have hlinj : projHyperplaneLinearMap k hn y₀ ⟨j, by omega⟩ = y₀ j := by
        change (if h : ((⟨j, by omega⟩ : Fin n) : ℕ) < n - 1 then y₀ _ else 0) = y₀ j
        simp [j.isLt]
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hlinj] at h0
      calc y ⟨j, by omega⟩ = c⁻¹.1 * (c.1 * y ⟨j, by omega⟩) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = c⁻¹.1 * y₀ j := by rw [h0]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < n - 1)]
    have hrem : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < n - 1),
        if (i : ℕ) < n - 1 then y i ^ (q + 1)
        else if h : (i : ℕ) + 1 < n then y ⟨(i : ℕ) + 1, h⟩ * y i ^ q
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : ¬ (i : ℕ) < n - 1 := (Finset.mem_filter.mp hi).2
      have := i.isLt
      have hnot2 : ¬ (i : ℕ) + 1 < n := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
        dite_eq_right_iff.mpr (fun h ↦ (hnot2 h).elim)]
    rw [hrem, add_zero]
    have hmain : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < n - 1),
        if (i : ℕ) < n - 1 then y i ^ (q + 1)
        else if h : (i : ℕ) + 1 < n then y ⟨(i : ℕ) + 1, h⟩ * y i ^ q
        else 0) = c⁻¹.1 ^ (q + 1) * ∑ j : Fin (n - 1), y₀ j ^ (q + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; ext; simpa using congrArg Fin.val hab
      · intro j _; exact ⟨⟨j, by omega⟩, by simp, by ext; rfl⟩
      · intro i hi
        have hi' : (i : ℕ) < n - 1 := (Finset.mem_filter.mp hi).2
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hi').elim)]
        have := hyj ⟨i, hi'⟩
        have heq : (⟨(i : ℕ), by omega⟩ : Fin n) = i := by ext; rfl
        rw [heq] at this
        rw [this, mul_pow]
    rw [hmain, hQ₀, mul_zero]

/-- Linear subspace embedding `Fin (n - 2 + 1) → k ↪ Fin n → k` for `2 ≤ n`. -/
def projSubHyperplaneLinearMap (k : Type*) [Field k] {n : ℕ} (_hn : 2 ≤ n) :
    (Fin (n - 2 + 1) → k) →ₗ[k] (Fin n → k) where
  toFun y i := if h : (i : ℕ) < n - 2 + 1 then y ⟨i, h⟩ else 0
  map_add' y₁ y₂ := by ext i; dsimp; split_ifs <;> simp
  map_smul' c y := by ext i; dsimp; split_ifs <;> simp

/-- `projSubHyperplaneLinearMap` is injective. -/
theorem projSubHyperplaneLinearMap_injective (k : Type*) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (projSubHyperplaneLinearMap k hn) := by
  intro y₁ y₂ hy
  ext j
  have hij := congrFun hy ⟨j, by omega⟩
  change (if h : ((⟨j, by omega⟩ : Fin n) : ℕ) < n - 2 + 1 then y₁ _ else 0) =
    if h : ((⟨j, by omega⟩ : Fin n) : ℕ) < n - 2 + 1 then y₂ _ else 0 at hij
  simpa [j.isLt] using hij

/-- `projSubHyperplaneLinearMap` preserves nonzero vectors. -/
theorem projSubHyperplaneLinearMap_ne_zero {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {y : Fin (n - 2 + 1) → k} (hy : y ≠ 0) : projSubHyperplaneLinearMap k hn y ≠ 0 :=
  fun h0 ↦ hy (projSubHyperplaneLinearMap_injective k hn (by rw [h0, map_zero]))

/-- Projective hyperplane embedding `ℙ^{n-2} ↪ ℙ^{n-1}` with domain `Fin (n - 2 + 1) → k`. -/
noncomputable def projSubHyperplaneMap (k : Type*) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    ℙ k (Fin (n - 2 + 1) → k) → ℙ k (Fin n → k) :=
  Projectivization.map (projSubHyperplaneLinearMap k hn)
    (projSubHyperplaneLinearMap_injective k hn)

/-- Action of `projSubHyperplaneMap` on homogeneous coordinates. -/
@[simp]
theorem projSubHyperplaneMap_mk {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {y : Fin (n - 2 + 1) → k} (hy : y ≠ 0) :
    projSubHyperplaneMap k hn (Projectivization.mk k y hy) =
      Projectivization.mk k (projSubHyperplaneLinearMap k hn y)
        (projSubHyperplaneLinearMap_ne_zero hn hy) :=
  Projectivization.map_mk _ _ y hy

private lemma eval_projSubHyperplane_normalFormBaseRestricted {k : Type*} [Field k] (q : ℕ)
    {m s : ℕ} (hs : s ≤ m) (y₀ : Fin (m + 1) → k) :
    eval (projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀)
        (normalFormBaseRestricted k q (m + 2) s) =
      eval y₀ (hermitianPoly q (normalFormMatrix k m s)) := by
  have hlin (i : Fin (m + 2)) :
      projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ i =
        if h : (i : ℕ) < m + 1 then y₀ ⟨i, h⟩ else 0 := rfl
  rw [eval_normalFormBaseRestricted, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  rw [Fin.sum_univ_castSucc]
  have hlast0 :
      (if ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) < s then
        (projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ (Fin.last (m + 1))) ^ (q + 1)
      else if h : ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1 < m + 2 then
        projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ ⟨_, h⟩ *
          projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ (Fin.last (m + 1)) ^ q
      else 0) = 0 := by
    have h1 : ¬ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) < s := by simp; omega
    have h2 : ¬ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1 < m + 2 := by simp
    rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
      dite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
  rw [hlast0, add_zero]
  rw [Fin.sum_univ_castSucc]
  have hm0 :
      (if ((Fin.last m).castSucc : ℕ) < s then
        projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ (Fin.last m).castSucc ^ (q + 1)
      else if h : ((Fin.last m).castSucc : ℕ) + 1 < m + 2 then
        projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ ⟨_, h⟩ *
          projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ (Fin.last m).castSucc ^ q
      else 0) = 0 := by
    have h1 : ¬ ((Fin.last m : Fin (m + 1)).castSucc : ℕ) < s := by simp; omega
    have h2 : ((Fin.last m : Fin (m + 1)).castSucc : ℕ) + 1 < m + 2 := by simp
    rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
    split_ifs
    have hlast_zero : projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀
        ⟨((Fin.last m : Fin (m + 1)).castSucc : ℕ) + 1, h2⟩ = 0 := by
      rw [hlin, dite_eq_right_iff.mpr (fun h ↦ by simp at h)]
    rw [hlast_zero, zero_mul]
  rw [hm0, add_zero]
  rw [eval_hermitianPoly, Fin.sum_univ_castSucc]
  have hmat_last :
      (∑ j : Fin (m + 1), normalFormMatrix k m s (Fin.last m) j * y₀ (Fin.last m) * y₀ j ^ q) =
        if h : s < m then y₀ ⟨m - 1, by omega⟩ ^ q * y₀ (Fin.last m) else 0 := by
    split_ifs with hsm
    · let j₀ : Fin (m + 1) := ⟨m - 1, by omega⟩
      have hnot : ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < s := by simp; omega
      rw [Finset.sum_eq_single j₀]
      · have hw : normalFormMatrix k m s (Fin.last m) j₀ = 1 := by
          rw [normalFormMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
          split_ifs with h
          · rfl
          · simp only [Fin.val_last, j₀] at h; omega
        rw [hw, one_mul, mul_comm]
      · intro j _ hjj₀
        have hw : normalFormMatrix k m s (Fin.last m) j = 0 := by
          rw [normalFormMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
          split_ifs with h
          · exfalso; apply hjj₀; ext
            simp only [Fin.val_last] at h
            simp only [j₀]; omega
          · rfl
        rw [hw, zero_mul, zero_mul]
      · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
    · have hsm' : s = m := by omega
      subst hsm'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hrow := normalFormMatrix_row_s k (le_refl s) j
      change normalFormMatrix k s s (Fin.last s) j = 0 at hrow
      rw [hrow, zero_mul, zero_mul]
  have hmat_body :
      (∑ i : Fin m, ∑ j : Fin (m + 1),
          normalFormMatrix k m s i.castSucc j * y₀ i.castSucc * y₀ j ^ q) =
        ∑ i : Fin m,
          if (i : ℕ) < s then y₀ i.castSucc ^ (q + 1)
          else if s < (i : ℕ) then y₀ i.castSucc * y₀ (⟨(i : ℕ) - 1, by omega⟩ : Fin m).castSucc ^ q
          else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc, normalFormMatrix_last_col k hs, zero_mul, zero_mul, add_zero]
    by_cases his : (i : ℕ) < s
    · have his' : (i.castSucc : ℕ) < s := his
      rw [ite_eq_left_iff.mpr (fun h ↦ (h his).elim)]
      rw [Finset.sum_eq_single i]
      · have hw : normalFormMatrix k m s i.castSucc i.castSucc = 1 := by
          rw [normalFormMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h his').elim)]
          simp
        rw [hw, one_mul, ← pow_succ']
      · intro j _ hji
        have hne : i.castSucc ≠ j.castSucc := fun h ↦ hji (Fin.castSucc_injective m h.symm)
        have hw : normalFormMatrix k m s i.castSucc j.castSucc = 0 := by
          rw [normalFormMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h his').elim),
            ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
        rw [hw, zero_mul, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · have his' : ¬ (i.castSucc : ℕ) < s := his
      rw [ite_eq_right_iff.mpr (fun h ↦ (his h).elim)]
      by_cases hsi : s < (i : ℕ)
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hsi).elim)]
        let j₀ : Fin m := ⟨(i : ℕ) - 1, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · have hw : normalFormMatrix k m s i.castSucc j₀.castSucc = 1 := by
            rw [normalFormMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (his' h).elim)]
            have hcond : s ≤ (j₀.castSucc : ℕ) ∧ (i.castSucc : ℕ) = (j₀.castSucc : ℕ) + 1 := by
              simp only [Fin.val_castSucc, j₀]; omega
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]
          rw [hw, one_mul]
        · intro j _ hjj₀
          have hw : normalFormMatrix k m s i.castSucc j.castSucc = 0 := by
            rw [normalFormMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (his' h).elim)]
            split_ifs with h
            · exfalso; apply hjj₀; ext; simp only [Fin.val_castSucc] at h; simp [j₀]; omega
            · rfl
          rw [hw, zero_mul, zero_mul]
        · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hsi h).elim)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hw : normalFormMatrix k m s i.castSucc j.castSucc = 0 := by
          rw [normalFormMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (his' h).elim)]
          split_ifs with h
          · simp only [Fin.val_castSucc] at h; omega
          · rfl
        rw [hw, zero_mul, zero_mul]
  rw [hmat_last, hmat_body]
  have hlhs :
      (∑ i : Fin m,
        if (i.castSucc.castSucc : ℕ) < s then
          projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ i.castSucc.castSucc ^ (q + 1)
        else if h : (i.castSucc.castSucc : ℕ) + 1 < m + 2 then
          projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ ⟨_, h⟩ *
            projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ i.castSucc.castSucc ^ q
        else 0) =
      ∑ i : Fin m,
        if (i : ℕ) < s then y₀ i.castSucc ^ (q + 1)
        else y₀ ⟨(i : ℕ) + 1, by omega⟩ * y₀ i.castSucc ^ q := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_lt : (i.castSucc.castSucc : ℕ) < m + 1 := by simp only [Fin.val_castSucc]; omega
    have hi1_lt : (i.castSucc.castSucc : ℕ) + 1 < m + 2 := by simp only [Fin.val_castSucc]; omega
    have h1 : projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ i.castSucc.castSucc =
        y₀ i.castSucc := by
      change (if h : (i.castSucc.castSucc : ℕ) < m + 1 then y₀ ⟨_, h⟩ else 0) = y₀ i.castSucc
      rw [dite_eq_left_of_eq_true (eq_true hi_lt)]
      exact congrArg y₀ (Fin.ext rfl)
    have h2 : ∀ h : (i.castSucc.castSucc : ℕ) + 1 < m + 2,
        projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ ⟨_, h⟩ =
          y₀ ⟨(i : ℕ) + 1, by omega⟩ := by
      intro h
      have h' : ((⟨(i.castSucc.castSucc : ℕ) + 1, h⟩ : Fin (m + 2)) : ℕ) < m + 1 := by
        simp only [Fin.val_castSucc] at h ⊢; omega
      change (if h'' : ((⟨(i.castSucc.castSucc : ℕ) + 1, h⟩ : Fin (m + 2)) : ℕ) < m + 1 then
        y₀ ⟨_, h''⟩ else 0) = y₀ ⟨(i : ℕ) + 1, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true h')]
      exact congrArg y₀ (Fin.ext rfl)
    by_cases his : (i : ℕ) < s
    · have his' : (i.castSucc.castSucc : ℕ) < s := by simp only [Fin.val_castSucc]; exact his
      rw [ite_eq_left_iff.mpr (fun h ↦ (h his').elim),
        ite_eq_left_iff.mpr (fun h ↦ (h his).elim), h1]
    · have his' : ¬ (i.castSucc.castSucc : ℕ) < s := by simp only [Fin.val_castSucc]; exact his
      rw [ite_eq_right_iff.mpr (fun h ↦ (his' h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (his h).elim),
        dite_eq_left_of_eq_true (eq_true hi1_lt), h2 hi1_lt, h1]
  rw [hlhs]
  split_ifs with hsm
  · have hm_pos : 0 < m := by omega
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ (i : ℕ) < s),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ (i : ℕ) < s)]
    have hlt_eq :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < s),
          if (i : ℕ) < s then y₀ i.castSucc ^ (q + 1)
          else y₀ ⟨(i : ℕ) + 1, by omega⟩ * y₀ i.castSucc ^ q) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < s),
          if (i : ℕ) < s then y₀ i.castSucc ^ (q + 1)
          else if s < (i : ℕ) then y₀ i.castSucc * y₀ (⟨(i : ℕ) - 1, by omega⟩ : Fin m).castSucc ^ q
          else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have his : (i : ℕ) < s := (Finset.mem_filter.mp hi).2
      simp [his]
    rw [hlt_eq, add_assoc]
    congr 1
    rw [Finset.sum_congr rfl fun i hi ↦
      ite_eq_right_iff.mpr (fun h ↦ ((Finset.mem_filter.mp hi).2 h).elim)]
    have hrhs_s :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ (i : ℕ) < s),
          if (i : ℕ) < s then y₀ i.castSucc ^ (q + 1)
          else if s < (i : ℕ) then
            y₀ i.castSucc * y₀ (⟨(i : ℕ) - 1, by omega⟩ : Fin m).castSucc ^ q
          else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ s < (i : ℕ)),
          y₀ i.castSucc * y₀ (⟨(i : ℕ) - 1, by omega⟩ : Fin m).castSucc ^ q := by
      have hsub : (Finset.univ.filter (fun i : Fin m ↦ ¬ (i : ℕ) < s)).filter
          (fun i : Fin m ↦ s < (i : ℕ)) = Finset.univ.filter (fun i : Fin m ↦ s < (i : ℕ)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [← hsub, ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun i : Fin m ↦ ¬ (i : ℕ) < s))
        (fun i : Fin m ↦ s < (i : ℕ))]
      have hz : (∑ i ∈ (Finset.univ.filter (fun i : Fin m ↦ ¬ (i : ℕ) < s)).filter
          (fun i : Fin m ↦ ¬ s < (i : ℕ)),
          if (i : ℕ) < s then y₀ i.castSucc ^ (q + 1)
          else if s < (i : ℕ) then
            y₀ i.castSucc * y₀ (⟨(i : ℕ) - 1, by omega⟩ : Fin m).castSucc ^ q
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [ite_eq_right_iff.mpr (fun h ↦ (hi.1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hi.2 h).elim)]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [ite_eq_right_iff.mpr (fun h ↦ (hi.1 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hi.2).elim)]
    rw [hrhs_s]
    let m₁ : Fin m := ⟨m - 1, by omega⟩
    have hm₁_mem : m₁ ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ (i : ℕ) < s) := by
      simp [m₁]; omega
    rw [← Finset.add_sum_erase _ _ hm₁_mem,
      add_comm (y₀ ⟨(m₁ : ℕ) + 1, by omega⟩ * y₀ m₁.castSucc ^ q)]
    congr 1
    · refine Finset.sum_bij (fun i hi ↦ ⟨(i : ℕ) + 1, by
        have hi' := Finset.mem_erase.mp hi
        have := i.isLt
        have hne : (i : ℕ) ≠ m - 1 := fun h ↦ hi'.1 (Fin.ext (by simp [m₁, h]))
        omega⟩) ?_ ?_ ?_ ?_
      · intro i hi
        have hi' := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro a _ b _ hab
        ext; simpa using congrArg Fin.val hab
      · intro j hj
        have hj' : s < (j : ℕ) := (Finset.mem_filter.mp hj).2
        refine ⟨⟨(j : ℕ) - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
        · intro heq
          have := congrArg Fin.val heq
          simp only [m₁] at this
          have := j.isLt; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; simp; omega
      · intro i _
        exact congrArg₂ (· * · ^ q)
          (congrArg y₀ (Fin.ext (by simp)))
          (congrArg y₀ (Fin.ext (by simp)))
    · rw [mul_comm]
      exact congrArg₂ (· ^ q * ·)
        (congrArg y₀ (Fin.ext (by simp [m₁])))
        (congrArg y₀ (Fin.ext (by simp [m₁]; omega)))
  · rw [add_zero]
    have hsm' : s = m := by omega
    subst hsm'
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.isLt]

/-- Identification of `V_s` for `s ≤ n - 2` (`2 ≤ n`) with `X_s^{n-2} ⊂ ℙ^{n-2} ⊂ ℙ^{n-1}`
(`Thesis.tex:599`). -/
theorem normalFormProjHypersurfaceSet_le_sub_two {k : Type*} [Field k] {q : ℕ} (hq : 0 < q)
    {n s : ℕ} (hn : 2 ≤ n) (hs : s ≤ n - 2) :
    normalFormProjHypersurfaceSet k q n s =
      projSubHyperplaneMap k hn '' hermitianLocus q (normalFormMatrix k (n - 2) s) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hs ⊢
  ext Q
  induction Q using Projectivization.ind with | h y hy =>
  rw [mk_mem_normalFormProjHypersurfaceSet_iff]
  have htail : eval y (normalFormTailRestricted k q (m + 2) s) = 0 ↔
      y ⟨m + 1, by omega⟩ = 0 := by
    rw [eval_normalFormTailRestricted]
    split_ifs
    · exact pow_eq_zero_iff hq.ne'
    · omega
  constructor
  · rintro ⟨h1, h2⟩
    have hy_last : y ⟨m + 1, by omega⟩ = 0 := htail.mp h1
    let y₀ : Fin (m + 1) → k := fun j ↦ y ⟨j, by omega⟩
    have hy₀ : y₀ ≠ 0 := by
      intro h0
      apply hy
      ext i
      by_cases hi : (i : ℕ) < m + 1
      · exact congrFun h0 ⟨i, hi⟩
      · have := i.isLt
        have hi' : i = ⟨m + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi']; exact hy_last
    have hlin : projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ = y := by
      ext i
      change (if h : (i : ℕ) < m + 1 then y₀ ⟨i, h⟩ else 0) = y i
      split_ifs with hi
      · rfl
      · have := i.isLt
        have hi' : i = ⟨m + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi', hy_last]
    refine ⟨Projectivization.mk k y₀ hy₀, ?_, ?_⟩
    · rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly q _)]
      change eval y₀ (hermitianPoly q (normalFormMatrix k m s)) = 0
      rw [← eval_projSubHyperplane_normalFormBaseRestricted q hs y₀, hlin, h2]
    · rw [projSubHyperplaneMap_mk]
      simp_rw [hlin]
  · rintro ⟨Q₀, hQ₀, hmap⟩
    induction Q₀ using Projectivization.ind with | h y₀ hy₀ =>
    rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff (isHomogeneous_hermitianPoly q _)] at hQ₀
    rw [projSubHyperplaneMap_mk] at hmap
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff k
      (projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀) y _ hy).mp hmap
    have hylast : y ⟨m + 1, by omega⟩ = 0 := by
      have h0 := congrFun hc ⟨m + 1, by omega⟩
      have hlin0 : projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀
          ⟨m + 1, by omega⟩ = 0 := by
        change (if h : ((⟨m + 1, by omega⟩ : Fin (m + 2)) : ℕ) < m + 1 then y₀ _ else 0) = 0
        simp
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hlin0] at h0
      exact (mul_eq_zero.mp h0).resolve_left c.ne_zero
    refine ⟨htail.mpr hylast, ?_⟩
    have hy_eq : y = c⁻¹.1 • projSubHyperplaneLinearMap k (by omega : 2 ≤ m + 2) y₀ := by
      have hc' := congrArg (fun v ↦ c⁻¹.1 • v) hc
      simpa [Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero] using hc'
    rw [hy_eq, (isHomogeneous_normalFormBaseRestricted k q (m + 2) s).eval_smul,
      eval_projSubHyperplane_normalFormBaseRestricted q hs y₀]
    change c⁻¹.1 ^ (q + 1) *
      (eval y₀) (hermitianPoly q (normalFormMatrix k (m + 2 - 2) s)) = 0
    rw [hQ₀, mul_zero]


end ProjectionLociIdentification

end Papers.arxiv_1604_01936
