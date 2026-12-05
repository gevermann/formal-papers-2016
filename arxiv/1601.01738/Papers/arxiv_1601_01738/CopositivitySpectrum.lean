module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Gaohang Yu, Yisheng Song, Yi Xu, and Zefeng Yu, "Spectral projected gradient
methods for generalized tensor eigenvalue complementarity problem",
arXiv:1601.01738v1 (2016-01-07), https://arxiv.org/abs/1601.01738v1.
Original paper copyright (c) 2016 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, examples, and proofs
translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors is implied. See README.md. -/

public import Papers.arxiv_1601_01738.RayleighOptimization

/-!
# Copositivity and Pareto Eigenvalue Sign Characterization (`line 216`)

Formalization of the Section 2 copositivity and Pareto eigenvalue sign characterization of
Yu–Song–Xu–Yu (`arXiv:1601.01738v1`, `line 216`):

1. **Repaired equivalences (`isCopositive_iff_forall_neg_paretoZ_nonpos`, etc.)**:
   Under the TEiCP convention `(λ B - A) x^{m-1} ≥ 0`, a symmetric tensor `A` of even order
   `m ≥ 2` and dimension `n ≥ 1` is copositive (strictly copositive) if and only if all Pareto
   Z-eigenvalues (equivalently all Pareto H-eigenvalues) of `-A` are nonpositive (`≤ 0`)
   (respectively strictly negative, `< 0`).
2. **Compiled-source counterexample (`exists_line216_copositive_pareto_counterexample`)**:
   Constructive `CubicTensor 2 2 ℝ` witness `A = ofMatrix !![-1, 3; 3, 0]` proving that the
   unnegated claim in `line 216` fails for both Pareto Z- and H-eigenvalues: `A` is symmetric and
   non-copositive (`A x^2 = -1` at `![1, 0]`), yet every Pareto Z- and H-eigenvalue of `A` is
   strictly positive (`(-1 + √37) / 2 > 0`).

## Main declarations

- `isCopositive_iff_forall_neg_paretoZ_nonpos`
- `isStrictlyCopositive_iff_forall_neg_paretoZ_neg`
- `isCopositive_iff_forall_neg_paretoH_nonpos`
- `isStrictlyCopositive_iff_forall_neg_paretoH_neg`
- `exists_line216_copositive_pareto_counterexample`

## Source correspondence

* `ProjectedGradientmethods.tex` (Section 2, `line 216`):
  - Line 216 -> `isCopositive_iff_forall_neg_paretoZ_nonpos`,
    `isStrictlyCopositive_iff_forall_neg_paretoZ_neg`,
    `isCopositive_iff_forall_neg_paretoH_nonpos`,
    `isStrictlyCopositive_iff_forall_neg_paretoH_neg`,
    `exists_line216_copositive_pareto_counterexample`.

## Formalization Notes

* **Line 216 (copositivity vs Pareto eigenvalue sign)**: The compiled text claims a symmetric tensor
  `A` is copositive (strictly copositive) iff all Pareto H- or Z-eigenvalues of `A` are
  nonnegative (positive). Under TEiCP's sign convention `(λ B - A) x^{m-1} ≥ 0`,
  `A = ofMatrix !![-1, 3; 3, 0]` is symmetric and non-copositive (`A x^2 = -1` at `e₀`), yet its
  only Pareto Z- and H-eigenvalue is `(-1 + √37) / 2 > 0`
  (`exists_line216_copositive_pareto_counterexample`). The sharp characterization requires all
  Pareto Z- and H-eigenvalues of `-A` to be nonpositive (strictly negative, respectively).
-/

@[expose] public section

open Set
open scoped Matrix InnerProductSpace

open CubicTensor

namespace Papers.arxiv_1601_01738

private lemma neg_rayleigh_le_sSup {m n : ℕ} {A B : CubicTensor m n ℝ}
    (hB_sc : B.IsStrictlyCopositive) {x : Fin n → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0) :
    rayleigh (-A) B x ≤
      sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh (-A) B y.ofLp) ''
        nonnegUnitSphere n) := by
  have hnorm_pos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr fun h0 ↦
    hx_ne (funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) h0)
  let u : EuclideanSpace ℝ (Fin n) := (‖WithLp.toLp 2 x‖)⁻¹ • WithLp.toLp 2 x
  have hu_mem : u ∈ nonnegUnitSphere n := by
    rw [mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hx_nn i), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  rw [← rayleigh_smul (-A) B (inv_ne_zero hnorm_pos.ne') x]
  refine le_csSup ?_ ⟨u, hu_mem, rfl⟩
  have hcomp := isCompact_nonnegUnitSphere n
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh (-A) B y.ofLp)
      (nonnegUnitSphere n) :=
    (continuousOn_rayleigh_euclidean (-A) B).mono fun y hy ↦
      (hB_sc y.ofLp (mem_nonnegUnitSphere_iff.mp hy).1 fun h0 ↦
        (ne_zero_of_mem_nonnegUnitSphere hy)
          (PiLp.ext fun i ↦ congrFun h0 i)).ne'
  exact (hcomp.image_of_continuousOn hcont).bddAbove

private lemma isCopositive_iff_forall_neg_eigen_nonpos {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB_sym : B.IsSymmetric)
    (hB_sc : B.IsStrictlyCopositive) :
    A.IsCopositive ↔ ∀ lam ∈ teicpEigenvalueSet (-A) B, lam ≤ 0 := by
  have hsup := isGreatest_teicpEigenvalueSet_sSup_rayleigh hm hn (isSymmetric_neg hA) hB_sym hB_sc
  constructor
  · rintro hcop lam ⟨x, hx⟩
    have hBx : 0 < B.homogForm x := hB_sc x hx.nonneg hx.ne_zero
    rw [hx.eq_div_of_homogForm_ne_zero hm hBx.ne', homogForm_neg, neg_div]
    exact neg_nonpos.mpr (div_nonneg (hcop x hx.nonneg) hBx.le)
  · intro hle x hx_nn
    by_cases hx_ne : x = 0
    · subst hx_ne; rw [homogForm_zero hm A]
    · have hle_sup := neg_rayleigh_le_sSup (A := A) hB_sc hx_nn hx_ne
      have hsup_le0 : sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh (-A) B y.ofLp) ''
          nonnegUnitSphere n) ≤ 0 := hle _ hsup.1
      have hneg_ray : rayleigh (-A) B x ≤ 0 := hle_sup.trans hsup_le0
      have hBx : 0 < B.homogForm x := hB_sc x hx_nn hx_ne
      rw [rayleigh_def, homogForm_neg, neg_div] at hneg_ray
      have hdiv_nn : 0 ≤ A.homogForm x / B.homogForm x := neg_nonpos.mp hneg_ray
      exact (div_nonneg_iff.mp hdiv_nn).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])

private lemma isStrictlyCopositive_iff_forall_neg_eigen_neg {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB_sym : B.IsSymmetric)
    (hB_sc : B.IsStrictlyCopositive) :
    A.IsStrictlyCopositive ↔ ∀ lam ∈ teicpEigenvalueSet (-A) B, lam < 0 := by
  have hsup := isGreatest_teicpEigenvalueSet_sSup_rayleigh hm hn (isSymmetric_neg hA) hB_sym hB_sc
  constructor
  · rintro hsc lam ⟨x, hx⟩
    have hBx : 0 < B.homogForm x := hB_sc x hx.nonneg hx.ne_zero
    rw [hx.eq_div_of_homogForm_ne_zero hm hBx.ne', homogForm_neg, neg_div]
    exact neg_lt_zero.mpr (div_pos (hsc x hx.nonneg hx.ne_zero) hBx)
  · intro hlt x hx_nn hx_ne
    have hle_sup := neg_rayleigh_le_sSup (A := A) hB_sc hx_nn hx_ne
    have hsup_lt0 : sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh (-A) B y.ofLp) ''
        nonnegUnitSphere n) < 0 := hlt _ hsup.1
    have hneg_ray : rayleigh (-A) B x < 0 := lt_of_le_of_lt hle_sup hsup_lt0
    have hBx : 0 < B.homogForm x := hB_sc x hx_nn hx_ne
    rw [rayleigh_def, homogForm_neg, neg_div] at hneg_ray
    have hdiv_pos : 0 < A.homogForm x / B.homogForm x := neg_lt_zero.mp hneg_ray
    exact (div_pos_iff.mp hdiv_pos).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])

/-- Copositivity via Pareto Z-eigenvalues of `-A`: for even `m ≥ 2`, `0 < n`, and symmetric `A`,
`A` is copositive iff all Pareto Z-eigenvalues of `-A` are nonpositive (`≤ 0`). -/
theorem isCopositive_iff_forall_neg_paretoZ_nonpos {m n : ℕ} (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.IsCopositive ↔ ∀ lam : ℝ, (∃ x : Fin n → ℝ, IsParetoZEigenpair (-A) lam x) → lam ≤ 0 :=
  isCopositive_iff_forall_neg_eigen_nonpos (by omega) hn hA (isSymmetric_cpzIdentityTensor m n)
    (isStrictlyCopositive_cpzIdentityTensor hm_even hm)

/-- Strict copositivity via Pareto Z-eigenvalues of `-A`: for even `m ≥ 2`, `0 < n`, and
symmetric `A`, `A` is strictly copositive iff all Pareto Z-eigenvalues of `-A` are strictly
negative. -/
theorem isStrictlyCopositive_iff_forall_neg_paretoZ_neg {m n : ℕ} (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.IsStrictlyCopositive ↔
      ∀ lam : ℝ, (∃ x : Fin n → ℝ, IsParetoZEigenpair (-A) lam x) → lam < 0 :=
  isStrictlyCopositive_iff_forall_neg_eigen_neg (by omega) hn hA (isSymmetric_cpzIdentityTensor m n)
    (isStrictlyCopositive_cpzIdentityTensor hm_even hm)

/-- Copositivity via Pareto H-eigenvalues of `-A`: for `1 ≤ m`, `0 < n`, and symmetric `A`, `A`
is copositive iff all Pareto H-eigenvalues of `-A` are nonpositive (`≤ 0`). -/
theorem isCopositive_iff_forall_neg_paretoH_nonpos {m n : ℕ} (hm : 1 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.IsCopositive ↔ ∀ lam : ℝ, (∃ x : Fin n → ℝ, IsParetoHEigenpair (-A) lam x) → lam ≤ 0 :=
  isCopositive_iff_forall_neg_eigen_nonpos hm hn hA
    (isDiagonal_identity m n).isSymmetric (isStrictlyCopositive_identity (by omega))

/-- Strict copositivity via Pareto H-eigenvalues of `-A`: for `1 ≤ m`, `0 < n`, and symmetric
`A`, `A` is strictly copositive iff all Pareto H-eigenvalues of `-A` are strictly negative. -/
theorem isStrictlyCopositive_iff_forall_neg_paretoH_neg {m n : ℕ} (hm : 1 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.IsStrictlyCopositive ↔
      ∀ lam : ℝ, (∃ x : Fin n → ℝ, IsParetoHEigenpair (-A) lam x) → lam < 0 :=
  isStrictlyCopositive_iff_forall_neg_eigen_neg hm hn hA
    (isDiagonal_identity m n).isSymmetric (isStrictlyCopositive_identity (by omega))

/-- Symmetric non-copositive counterexample with strictly positive Pareto eigenvalues:
`A = ofMatrix !![-1, 3; 3, 0] : CubicTensor 2 2 ℝ` fails copositivity (`A x^2 = -1` at `![1, 0]`),
yet every Pareto Z-eigenvalue and every Pareto H-eigenvalue of `A` is strictly positive. -/
theorem exists_line216_copositive_pareto_counterexample :
    ∃ A : CubicTensor 2 2 ℝ,
      A.IsSymmetric ∧ ¬ A.IsCopositive ∧ ¬ A.IsStrictlyCopositive ∧
      (∀ lam : ℝ, (∃ x : Fin 2 → ℝ, IsParetoZEigenpair A lam x) → 0 < lam) ∧
      (∀ lam : ℝ, (∃ x : Fin 2 → ℝ, IsParetoHEigenpair A lam x) → 0 < lam) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 3; 3, 0]
  let A : CubicTensor 2 2 ℝ := ofMatrix M
  have hM_symm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hA : A.IsSymmetric := (isSymmetric_ofMatrix_iff M).mpr hM_symm
  have hAvec : ∀ x : Fin 2 → ℝ, A.vecContract x = ![-x 0 + 3 * x 1, 3 * x 0] := by
    intro x
    rw [vecContract_two_eq_mulVec, toMatrix_ofMatrix]
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAx : ∀ x : Fin 2 → ℝ, A.homogForm x = -(x 0 ^ 2) + 6 * x 0 * x 1 := by
    intro x; rw [← dotProduct_vecContract (by decide), hAvec]
    simp [dotProduct, Fin.sum_univ_two]; ring
  have hnot_cop : ¬ A.IsCopositive := by
    intro hcop
    have h0 := hcop ![1, 0] (fun i ↦ by fin_cases i <;> norm_num)
    rw [hAx] at h0
    norm_num at h0
  have hnot_sc : ¬ A.IsStrictlyCopositive := fun hsc ↦ hnot_cop (hsc.isCopositive (by decide))
  have hpos_H : ∀ lam : ℝ, (∃ x : Fin 2 → ℝ, IsParetoHEigenpair A lam x) → 0 < lam := by
    rintro lam ⟨x, hx⟩
    rw [isParetoHEigenpair_iff_powVec (by decide)] at hx
    obtain ⟨hx_ne, hx_nn, hdual, hdot⟩ := hx
    have hpow : powVec (2 - 1) x = x := powVec_one_exp x
    rw [hpow, hAvec] at hdual hdot
    have hx0_pos : 0 < x 0 := by
      by_contra hle
      have hx0 : x 0 = 0 := le_antisymm (not_lt.mp hle) (hx_nn 0)
      have hx1 : x 1 ≠ 0 := fun h1 ↦ hx_ne (funext fun i ↦ by fin_cases i <;> simp [hx0, h1])
      have hx1_pos : 0 < x 1 := lt_of_le_of_ne (hx_nn 1) hx1.symm
      have hd0 := hdual 0
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx0, mul_zero, neg_zero, zero_add,
        Matrix.cons_val_zero, Fin.isValue] at hd0
      linarith
    have hx1_pos : 0 < x 1 := by
      by_contra hle
      have hx1 : x 1 = 0 := le_antisymm (not_lt.mp hle) (hx_nn 1)
      have hd1 := hdual 1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx1, mul_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue, zero_sub] at hd1
      linarith
    have hm1 : x 1 * (lam * x 1 - 3 * x 0) = 0 := by
      have hd0 := hdual 0
      have hd1 := hdual 1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue] at hd0 hd1
      have h0_nn : 0 ≤ x 0 * (lam * x 0 - (-x 0 + 3 * x 1)) := mul_nonneg hx0_pos.le hd0
      have h1_nn : 0 ≤ x 1 * (lam * x 1 - 3 * x 0) := mul_nonneg hx1_pos.le hd1
      have hsum0 : x 0 * (lam * x 0 - (-x 0 + 3 * x 1)) + x 1 * (lam * x 1 - 3 * x 0) = 0 := by
        simpa [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] using hdot
      linarith
    have heq1 : lam * x 1 = 3 * x 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hm1).resolve_left hx1_pos.ne')
    nlinarith
  have hpos_Z : ∀ lam : ℝ, (∃ x : Fin 2 → ℝ, IsParetoZEigenpair A lam x) → 0 < lam := by
    rintro lam ⟨x, hx⟩
    refine hpos_H lam ⟨x, ?_⟩
    rw [isParetoZEigenpair_iff, isTEiCPSolution_iff,
      vecContract_cpzIdentityTensor (by decide) (by decide)] at hx
    rw [isParetoHEigenpair_iff, isTEiCPSolution_iff, vecContract_identity (by decide)]
    simpa [Nat.div_self (by decide : 0 < 2)] using hx
  exact ⟨A, hA, hnot_cop, hnot_sc, hpos_Z, hpos_H⟩

end Papers.arxiv_1601_01738
