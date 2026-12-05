module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1603_03068.FourierUniformity

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Complexity-One Multilinear Forms and Density Telescoping

This module formalizes Proposition 4.1 and the
multilinear density-splitting telescoping estimate from Section 4 of Terence Tao
and Van Vu, *Sum-avoiding sets in groups* (`arXiv:1603.03068`,
`taovu2016.tex`, lines 700–744).

## Main declarations

* `Papers.arxiv_1603_03068.UpperTriPairs`, `Papers.arxiv_1603_03068.card_upperTriPairs`,
  `Papers.arxiv_1603_03068.complexityOneForm`: the $k + \binom{k}{2}$-linear complexity-one
  form $\Lambda$.
* `Papers.arxiv_1603_03068.abs_complexityOneForm_le_sup_first`,
  `Papers.arxiv_1603_03068.abs_complexityOneForm_le_sup_pair`: Proposition 4.1 bounding
  $|\Lambda|$ by the supremum of the normalized Fourier coefficients of any linear or pairwise
  factor.
* `Papers.arxiv_1603_03068.abs_complexityOneForm_sub_le`,
  `Papers.arxiv_1603_03068.abs_complexityOneForm_indicator_sub_density_le`: multilinear
  telescoping decomposition and specialization to $\mathbf{1}_S$ and $\mathbf{1}_{H \setminus S}$.

## Source correspondence

* `taovu2016.tex` (Section 4, lines 700–744):
  - Proposition 4.1 (`\label{one}`, lines 702–735):
    `UpperTriPairs`, `card_upperTriPairs`, `complexityOneForm`,
    `abs_complexityOneForm_le_sup_first`, `abs_complexityOneForm_le_sup_pair`.
  - Density splitting & telescoping (`\label{sos}`, lines 737–744):
    `abs_complexityOneForm_sub_le`, `abs_complexityOneForm_indicator_sub_density_le`.

-/

@[expose] public section

namespace Papers.arxiv_1603_03068

open scoped BigOperators

/-! ### Complexity-One Multilinear Form and Proposition 4.1 -/

section ComplexityOne

/-- Upper-triangular index pairs `(i, j)` with `i < j` in `Fin k`. -/
abbrev UpperTriPairs (k : ℕ) : Type :=
  {p : Fin k × Fin k // p.1 < p.2}

private def upperTriPairsSuccEquiv (k : ℕ) :
    UpperTriPairs (k + 1) ≃ UpperTriPairs k ⊕ Fin k where
  toFun p :=
    if h : p.1.2.1 < k then
      Sum.inl ⟨(⟨p.1.1.1, lt_trans p.2 h⟩, ⟨p.1.2.1, h⟩), p.2⟩
    else
      Sum.inr ⟨p.1.1.1, by have h1 := p.2; have h2 := p.1.2.2; omega⟩
  invFun s := match s with
    | Sum.inl q => ⟨(q.1.1.castSucc, q.1.2.castSucc), q.2⟩
    | Sum.inr i => ⟨(i.castSucc, Fin.last k), by simp [Fin.lt_def, Fin.val_castSucc]⟩
  left_inv p := by
    by_cases h : p.1.2.1 < k
    · simp [h]
    · have hk : p.1.2.1 = k := by have := p.1.2.2; omega
      simp [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, hk]
  right_inv s := by
    rcases s with q | i
    · have h : q.1.2.1 < k := q.1.2.2
      simp [h, Fin.val_castSucc]
    · simp [Fin.val_castSucc]

/-- Cardinality of `UpperTriPairs k` is $\binom{k}{2}$. -/
theorem card_upperTriPairs (k : ℕ) : Fintype.card (UpperTriPairs k) = k.choose 2 := by
  induction k with
  | zero =>
    have : IsEmpty (UpperTriPairs 0) := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp
  | succ k ih =>
    rw [Fintype.card_congr (upperTriPairsSuccEquiv k), Fintype.card_sum, ih, Fintype.card_fin,
      add_comm, Nat.choose_succ_succ', Nat.choose_one_right]

section Form

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- The $k + \binom{k}{2}$-linear complexity-one form
$\Lambda(f_1, \dots, f_k, (g_{ij})_{1 \le i < j \le k}) =
|H|^{-k} \sum_{x_1, \dots, x_k \in H} \left(\prod_i f_i(x_i)\right)
\left(\prod_{i < j} g_{ij}(x_i + x_j)\right)$. -/
noncomputable def complexityOneForm {k : ℕ}
    (f : Fin k → H → ℝ) (g : UpperTriPairs k → H → ℝ) : ℝ :=
  ((Fintype.card H : ℝ) ^ k)⁻¹ *
    ∑ x : Fin k → H,
      (∏ i : Fin k, f i (x i)) * (∏ p : UpperTriPairs k, g p (x p.1.1 + x p.1.2))

/-- Definitional formula for `complexityOneForm`. -/
theorem complexityOneForm_def {k : ℕ} (f : Fin k → H → ℝ) (g : UpperTriPairs k → H → ℝ) :
    complexityOneForm f g =
      ((Fintype.card H : ℝ) ^ k)⁻¹ *
        ∑ x : Fin k → H,
          (∏ i : Fin k, f i (x i)) * (∏ p : UpperTriPairs k, g p (x p.1.1 + x p.1.2)) :=
  rfl

/-- Evaluation of `complexityOneForm` on constant functions. -/
@[simp]
theorem complexityOneForm_const (k : ℕ) (a b : ℝ) :
    complexityOneForm (H := H) (k := k) (fun _ _ ↦ a) (fun _ _ ↦ b) = a ^ k * b ^ k.choose 2 := by
  have hcard : (Fintype.card H : ℝ) ^ k ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [complexityOneForm_def]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_upperTriPairs,
    Finset.sum_const, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Linearity of `complexityOneForm` in a single linear factor `f i`. -/
theorem complexityOneForm_update_add_first {k : ℕ} (f : Fin k → H → ℝ)
    (g : UpperTriPairs k → H → ℝ) (i : Fin k) (f₁ f₂ : H → ℝ) :
    complexityOneForm (Function.update f i (f₁ + f₂)) g =
      complexityOneForm (Function.update f i f₁) g +
        complexityOneForm (Function.update f i f₂) g := by
  classical
  rw [complexityOneForm_def, complexityOneForm_def, complexityOneForm_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprod (h : H → ℝ) :
      ∏ j : Fin k, Function.update f i h j (x j) =
        h (x i) * ∏ j ∈ Finset.univ.erase i, f j (x j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod (f₁ + f₂), hprod f₁, hprod f₂, Pi.add_apply]
  ring

/-- Subtractivity of `complexityOneForm` in a single linear factor `f i`. -/
theorem complexityOneForm_update_sub_first {k : ℕ} (f : Fin k → H → ℝ)
    (g : UpperTriPairs k → H → ℝ) (i : Fin k) (f₁ f₂ : H → ℝ) :
    complexityOneForm (Function.update f i (f₁ - f₂)) g =
      complexityOneForm (Function.update f i f₁) g -
        complexityOneForm (Function.update f i f₂) g := by
  have hneg : f₁ - f₂ = f₁ + (-f₂) := sub_eq_add_neg f₁ f₂
  have hadd := complexityOneForm_update_add_first f g i f₁ (-f₂)
  have hneg_form :
      complexityOneForm (Function.update f i (-f₂)) g =
        -complexityOneForm (Function.update f i f₂) g := by
    classical
    rw [complexityOneForm_def, complexityOneForm_def, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update f i (-f₂) j (x j))
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update f i f₂ j (x j))
        (Finset.mem_univ i)]
    have heq :
        ∏ j ∈ Finset.univ.erase i, Function.update f i (-f₂) j (x j) =
          ∏ j ∈ Finset.univ.erase i, Function.update f i f₂ j (x j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
        Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [heq, Function.update_self, Function.update_self, Pi.neg_apply]
    ring
  rw [hneg, hadd, hneg_form, sub_eq_add_neg]

/-- Linearity of `complexityOneForm` in a single pairwise factor `g p`. -/
theorem complexityOneForm_update_add_pair {k : ℕ} (f : Fin k → H → ℝ)
    (g : UpperTriPairs k → H → ℝ) (p : UpperTriPairs k) (g₁ g₂ : H → ℝ) :
    complexityOneForm f (Function.update g p (g₁ + g₂)) =
      complexityOneForm f (Function.update g p g₁) +
        complexityOneForm f (Function.update g p g₂) := by
  classical
  rw [complexityOneForm_def, complexityOneForm_def, complexityOneForm_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprod (h : H → ℝ) :
      ∏ q : UpperTriPairs k, Function.update g p h q (x q.1.1 + x q.1.2) =
        h (x p.1.1 + x p.1.2) *
          ∏ q ∈ Finset.univ.erase p, g q (x q.1.1 + x q.1.2) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [hprod (g₁ + g₂), hprod g₁, hprod g₂, Pi.add_apply]
  ring

/-- Subtractivity of `complexityOneForm` in a single pairwise factor `g p`. -/
theorem complexityOneForm_update_sub_pair {k : ℕ} (f : Fin k → H → ℝ)
    (g : UpperTriPairs k → H → ℝ) (p : UpperTriPairs k) (g₁ g₂ : H → ℝ) :
    complexityOneForm f (Function.update g p (g₁ - g₂)) =
      complexityOneForm f (Function.update g p g₁) -
        complexityOneForm f (Function.update g p g₂) := by
  have hneg : g₁ - g₂ = g₁ + (-g₂) := sub_eq_add_neg g₁ g₂
  have hadd := complexityOneForm_update_add_pair f g p g₁ (-g₂)
  have hneg_form :
      complexityOneForm f (Function.update g p (-g₂)) =
        -complexityOneForm f (Function.update g p g₂) := by
    classical
    rw [complexityOneForm_def, complexityOneForm_def, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ
        (fun q ↦ Function.update g p (-g₂) q (x q.1.1 + x q.1.2)) (Finset.mem_univ p),
      ← Finset.mul_prod_erase Finset.univ
        (fun q ↦ Function.update g p g₂ q (x q.1.1 + x q.1.2)) (Finset.mem_univ p)]
    have heq :
        ∏ q ∈ Finset.univ.erase p, Function.update g p (-g₂) q (x q.1.1 + x q.1.2) =
          ∏ q ∈ Finset.univ.erase p, Function.update g p g₂ q (x q.1.1 + x q.1.2) := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq),
        Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [heq, Function.update_self, Function.update_self, Pi.neg_apply]
    ring
  rw [hneg, hadd, hneg_form, sub_eq_add_neg]

private lemma mul_mem_Icc_of_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    a * b ∈ Set.Icc (-1 : ℝ) 1 := by
  have ha' := abs_le.mpr ha
  have hb' := abs_le.mpr hb
  exact abs_le.mp (by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b])

private lemma prod_mem_Icc_of_forall_mem_Icc {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, a i ∈ Set.Icc (-1 : ℝ) 1) :
    (∏ i ∈ s, a i) ∈ Set.Icc (-1 : ℝ) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul_mem_Icc_of_mem_Icc (ha i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

private noncomputable def twoCoordEquiv {k : ℕ} (i₁ i₂ : Fin k) (hne : i₁ ≠ i₂) :
    (Fin k → H) ≃ H × H × ({r : Fin k // r ≠ i₁ ∧ r ≠ i₂} → H) where
  toFun x := (x i₁, x i₂, fun r ↦ x r.1 - x i₂)
  invFun y r :=
    if hr1 : r = i₁ then y.1
    else if hr2 : r = i₂ then y.2.1
    else y.2.1 + y.2.2 ⟨r, hr1, hr2⟩
  left_inv x := by
    ext r
    by_cases hr1 : r = i₁
    · simp [hr1]
    · by_cases hr2 : r = i₂
      · simp [hr2, hne.symm]
      · simp [hr1, hr2]
  right_inv y := by
    rcases y with ⟨x₁, x₂, h⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [hne.symm]
    · ext r
      simp [r.2.1, r.2.2, hne.symm]

private noncomputable def twoCoordPlainEquiv {k : ℕ} (i₁ i₂ : Fin k) (hne : i₁ ≠ i₂) :
    (Fin k → H) ≃ H × H × ({r : Fin k // r ≠ i₁ ∧ r ≠ i₂} → H) where
  toFun x := (x i₁, x i₂, fun r ↦ x r.1)
  invFun y r :=
    if hr1 : r = i₁ then y.1
    else if hr2 : r = i₂ then y.2.1
    else y.2.2 ⟨r, hr1, hr2⟩
  left_inv x := by
    ext r
    by_cases hr1 : r = i₁
    · simp [hr1]
    · by_cases hr2 : r = i₂
      · simp [hr2, hne.symm]
      · simp [hr1, hr2]
  right_inv y := by
    rcases y with ⟨x₁, x₂, h⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [hne.symm]
    · ext r
      simp [r.2.1, r.2.2]

omit [AddCommGroup H] in
private lemma card_fin_fun_eq_mul_sq {k : ℕ} (i₁ i₂ : Fin k) (hne : i₁ ≠ i₂) :
    (Fintype.card H : ℝ) ^ k =
      (Fintype.card ({r : Fin k // r ≠ i₁ ∧ r ≠ i₂} → H) : ℝ) * (Fintype.card H : ℝ) ^ 2 := by
  have hcard :
      Fintype.card (Fin k → H) =
        Fintype.card H * (Fintype.card H * Fintype.card ({r : Fin k // r ≠ i₁ ∧ r ≠ i₂} → H)) := by
    rw [Fintype.card_congr (twoCoordPlainEquiv (H := H) i₁ i₂ hne), Fintype.card_prod,
      Fintype.card_prod]
  rw [Fintype.card_fun, Fintype.card_fin] at hcard
  have hR : ((Fintype.card H ^ k : ℕ) : ℝ) =
      ((Fintype.card H * (Fintype.card H *
        Fintype.card ({r : Fin k // r ≠ i₁ ∧ r ≠ i₂} → H)) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  push_cast at hR
  linarith

private lemma abs_complexityOneForm_le_of_slice {k : ℕ} {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂)
    (e : (Fin k → H) ≃ H × H × ({r : Fin k // r ≠ i₁ ∧ r ≠ i₂} → H))
    (f : Fin k → H → ℝ) (g : UpperTriPairs k → H → ℝ) {M : ℝ}
    (hslice : ∀ h : {r : Fin k // r ≠ i₁ ∧ r ≠ i₂} → H,
      |((Fintype.card H : ℝ) ^ 2)⁻¹ * ∑ x₁ : H, ∑ x₂ : H,
        (∏ j : Fin k, f j (e.symm (x₁, x₂, h) j)) *
          (∏ p : UpperTriPairs k,
            g p (e.symm (x₁, x₂, h) p.1.1 + e.symm (x₁, x₂, h) p.1.2))| ≤ M) :
    |complexityOneForm f g| ≤ M := by
  let R := {r : Fin k // r ≠ i₁ ∧ r ≠ i₂}
  have hdecomp :
      complexityOneForm f g =
        (Fintype.card (R → H) : ℝ)⁻¹ * ∑ h : R → H,
          ((Fintype.card H : ℝ) ^ 2)⁻¹ * ∑ x₁ : H, ∑ x₂ : H,
            (∏ j : Fin k, f j (e.symm (x₁, x₂, h) j)) *
              (∏ p : UpperTriPairs k,
                g p (e.symm (x₁, x₂, h) p.1.1 + e.symm (x₁, x₂, h) p.1.2)) := by
    rw [complexityOneForm_def, card_fin_fun_eq_mul_sq (H := H) i₁ i₂ hne, mul_inv, mul_assoc]
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    have hsum_e :
        ∑ x : Fin k → H,
            (∏ j : Fin k, f j (x j)) * (∏ p : UpperTriPairs k, g p (x p.1.1 + x p.1.2)) =
          ∑ y : H × H × (R → H),
            (∏ j : Fin k, f j (e.symm y j)) *
              (∏ p : UpperTriPairs k, g p (e.symm y p.1.1 + e.symm y p.1.2)) :=
      (Fintype.sum_equiv e.symm
        (fun y ↦ (∏ j : Fin k, f j (e.symm y j)) *
          (∏ p : UpperTriPairs k, g p (e.symm y p.1.1 + e.symm y p.1.2)))
        (fun x ↦ (∏ j : Fin k, f j (x j)) *
          (∏ p : UpperTriPairs k, g p (x p.1.1 + x p.1.2)))
        fun _ ↦ rfl).symm
    rw [hsum_e, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hswap1 : ∀ x₁ : H,
        (∑ x₂ : H, ∑ h : R → H, (∏ j : Fin k, f j (e.symm (x₁, x₂, h) j)) *
          (∏ p : UpperTriPairs k, g p (e.symm (x₁, x₂, h) p.1.1 + e.symm (x₁, x₂, h) p.1.2))) =
          ∑ h : R → H, ∑ x₂ : H, (∏ j : Fin k, f j (e.symm (x₁, x₂, h) j)) *
            (∏ p : UpperTriPairs k,
              g p (e.symm (x₁, x₂, h) p.1.1 + e.symm (x₁, x₂, h) p.1.2)) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap1]
    exact Finset.sum_comm
  rw [hdecomp]
  have hR_pos : (0 : ℝ) < Fintype.card (R → H) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hR_pos.le)]
  have hsum_le := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum (s := Finset.univ) fun h _ ↦ hslice h)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
  calc (Fintype.card (R → H) : ℝ)⁻¹ *
        |∑ h : R → H, ((Fintype.card H : ℝ) ^ 2)⁻¹ * ∑ x₁ : H, ∑ x₂ : H,
          (∏ j : Fin k, f j (e.symm (x₁, x₂, h) j)) *
            (∏ p : UpperTriPairs k,
              g p (e.symm (x₁, x₂, h) p.1.1 + e.symm (x₁, x₂, h) p.1.2))|
      ≤ (Fintype.card (R → H) : ℝ)⁻¹ * ((Fintype.card (R → H) : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hR_pos.le)
    _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hR_pos.ne', one_mul]

/-- Proposition 4.1: for functions taking values in `[-1, 1]`,
`|\Lambda(f, g)|` is bounded by `sup_{\xi} |\widehat{f_i}(\xi)|` for every `i : Fin k`. -/
theorem abs_complexityOneForm_le_sup_first {k : ℕ}
    {f : Fin k → H → ℝ} {g : UpperTriPairs k → H → ℝ}
    (hf : ∀ j x, f j x ∈ Set.Icc (-1 : ℝ) 1)
    (hg : ∀ p x, g p x ∈ Set.Icc (-1 : ℝ) 1)
    (i : Fin k) :
    |complexityOneForm f g| ≤ sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖realNormDft (f i) ξ‖) := by
  classical
  have hk_pos : 0 < k := Fin.pos i
  by_cases hk1 : k = 1
  · subst hk1
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have hcard_pair : Fintype.card (UpperTriPairs 1) = 0 := by rw [card_upperTriPairs]; norm_num
    have : IsEmpty (UpperTriPairs 1) := Fintype.card_eq_zero_iff.mp hcard_pair
    have heq : complexityOneForm f g = (Fintype.card H : ℝ)⁻¹ * ∑ x : H, f 0 x := by
      rw [complexityOneForm_def]
      simp only [pow_one]
      congr 1
      let e : (Fin 1 → H) ≃ H :=
        { toFun := fun x ↦ x 0, invFun := fun x _ ↦ x
          left_inv := fun x ↦ funext fun j ↦ by rw [Fin.eq_zero j]
          right_inv := fun _ ↦ rfl }
      refine Fintype.sum_equiv e _ _ fun x ↦ by simp [e]
    have h0 : |(Fintype.card H : ℝ)⁻¹ * ∑ x : H, f 0 x| = ‖realNormDft (f 0) 0‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, realNormDft_apply_zero]
      congr 1; simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_sum]
    rw [heq, h0]
    exact le_csSup (Set.finite_range _).bddAbove ⟨0, rfl⟩
  · have hk2 : 2 ≤ k := by omega
    let i₂ : Fin k := if hi : i.1 = 0 then ⟨1, hk2⟩ else ⟨0, hk_pos⟩
    have hne : i ≠ i₂ := by
      intro heq
      dsimp [i₂] at heq
      split_ifs at heq with hi
      · have hval := congrArg Fin.val heq
        simp [hi] at hval
      · exact hi (congrArg Fin.val heq)
    let e := twoCoordEquiv (H := H) i i₂ hne
    refine abs_complexityOneForm_le_of_slice hne e f g fun h ↦ ?_
    let offset : Fin k → H := fun r ↦
      if hr1 : r = i then 0 else if hr2 : r = i₂ then 0 else h ⟨r, hr1, hr2⟩
    have he_val (x₁ x₂ : H) (r : Fin k) :
        e.symm (x₁, x₂, h) r = if r = i then x₁ else x₂ + offset r := by
      dsimp [e, twoCoordEquiv, offset]
      by_cases hr1 : r = i
      · simp [hr1]
      · by_cases hr2 : r = i₂
        · simp [hr2]
        · simp [hr1, hr2]
    let G_h : H → ℝ := fun x₂ ↦
      (∏ j ∈ Finset.univ.erase i, f j (x₂ + offset j)) *
        (∏ p ∈ Finset.univ.filter (fun p : UpperTriPairs k ↦ p.1.1 ≠ i ∧ p.1.2 ≠ i),
          g p ((x₂ + offset p.1.1) + (x₂ + offset p.1.2)))
    let H_h : H → ℝ := fun s ↦
      ∏ p ∈ Finset.univ.filter (fun p : UpperTriPairs k ↦ p.1.1 = i ∨ p.1.2 = i),
        g p (s + if p.1.1 = i then offset p.1.2 else offset p.1.1)
    have hG_mem : ∀ x₂, G_h x₂ ∈ Set.Icc (-1 : ℝ) 1 := fun x₂ ↦
      mul_mem_Icc_of_mem_Icc
        (prod_mem_Icc_of_forall_mem_Icc _ _ (fun j _ ↦ hf j _))
        (prod_mem_Icc_of_forall_mem_Icc _ _ (fun p _ ↦ hg p _))
    have hH_mem : ∀ s, H_h s ∈ Set.Icc (-1 : ℝ) 1 := fun s ↦
      prod_mem_Icc_of_forall_mem_Icc _ _ (fun p _ ↦ hg p _)
    have hsum_eq :
        ∑ x₁ : H, ∑ x₂ : H,
          (∏ j : Fin k, f j (e.symm (x₁, x₂, h) j)) *
            (∏ p : UpperTriPairs k,
              g p (e.symm (x₁, x₂, h) p.1.1 + e.symm (x₁, x₂, h) p.1.2)) =
          ∑ x₁ : H, ∑ x₂ : H, f i x₁ * G_h x₂ * H_h (x₁ + x₂) := by
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
      have hprod_f :
          ∏ j : Fin k, f j (e.symm (x₁, x₂, h) j) =
            f i x₁ * ∏ j ∈ Finset.univ.erase i, f j (x₂ + offset j) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), he_val x₁ x₂ i]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [he_val x₁ x₂ j]
        simp [Finset.ne_of_mem_erase hj]
      have hprod_g :
          ∏ p : UpperTriPairs k,
            g p (e.symm (x₁, x₂, h) p.1.1 + e.symm (x₁, x₂, h) p.1.2) =
            (∏ p ∈ Finset.univ.filter (fun p : UpperTriPairs k ↦ p.1.1 = i ∨ p.1.2 = i),
              g p ((x₁ + x₂) + if p.1.1 = i then offset p.1.2 else offset p.1.1)) *
            (∏ p ∈ Finset.univ.filter (fun p : UpperTriPairs k ↦ p.1.1 ≠ i ∧ p.1.2 ≠ i),
              g p ((x₂ + offset p.1.1) + (x₂ + offset p.1.2))) := by
        have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun p : UpperTriPairs k ↦ p.1.1 = i ∨ p.1.2 = i)
          (fun p : UpperTriPairs k ↦
            g p (e.symm (x₁, x₂, h) p.1.1 + e.symm (x₁, x₂, h) p.1.2))
        rw [← hsplit]
        congr 1
        · refine Finset.prod_congr rfl fun p hp ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with hp1 | hp2
          · have hp2' : p.1.2 ≠ i := fun h2 ↦ p.2.ne (hp1.trans h2.symm)
            rw [he_val, he_val]
            simp [hp1, hp2', add_assoc]
          · have hp1' : p.1.1 ≠ i := fun h1 ↦ p.2.ne (h1.trans hp2.symm)
            rw [he_val, he_val]
            simp only [hp1', ↓reduceIte, hp2]
            congr 1; abel
        · have hnot :
              Finset.univ.filter (fun p : UpperTriPairs k ↦ ¬(p.1.1 = i ∨ p.1.2 = i)) =
                Finset.univ.filter (fun p : UpperTriPairs k ↦ p.1.1 ≠ i ∧ p.1.2 ≠ i) := by
            ext p; simp [not_or]
          rw [hnot]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [he_val, he_val]
          simp [hp.1, hp.2]
      rw [hprod_f, hprod_g]
      dsimp [G_h, H_h]
      ring
    rw [hsum_eq]
    exact abs_real_tripleConv_le_sup_first (f i) hG_mem hH_mem

/-- Proposition 4.1: for functions taking values in `[-1, 1]`,
`|\Lambda(f, g)|` is bounded by `sup_{\xi} |\widehat{g_p}(\xi)|` for every
`p : UpperTriPairs k`. -/
theorem abs_complexityOneForm_le_sup_pair {k : ℕ}
    {f : Fin k → H → ℝ} {g : UpperTriPairs k → H → ℝ}
    (hf : ∀ j x, f j x ∈ Set.Icc (-1 : ℝ) 1)
    (hg : ∀ p x, g p x ∈ Set.Icc (-1 : ℝ) 1)
    (p₀ : UpperTriPairs k) :
    |complexityOneForm f g| ≤ sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖realNormDft (g p₀) ξ‖) := by
  classical
  let i₁ : Fin k := p₀.1.1
  let i₂ : Fin k := p₀.1.2
  have hne : i₁ ≠ i₂ := p₀.2.ne
  let e := twoCoordPlainEquiv (H := H) i₁ i₂ hne
  refine abs_complexityOneForm_le_of_slice hne e f g fun h ↦ ?_
  let other : Fin k → H := fun r ↦
    if hr1 : r = i₁ then 0 else if hr2 : r = i₂ then 0 else h ⟨r, hr1, hr2⟩
  let coord₂ : H → Fin k → H := fun x₂ r ↦
    if hr2 : r = i₂ then x₂ else if hr1 : r = i₁ then 0 else h ⟨r, hr1, hr2⟩
  have he_val (x₁ x₂ : H) (r : Fin k) :
      e.symm (x₁, x₂, h) r = if r = i₁ then x₁ else coord₂ x₂ r := by
    dsimp [e, twoCoordPlainEquiv, coord₂]
    by_cases hr1 : r = i₁
    · simp [hr1]
    · by_cases hr2 : r = i₂
      · simp [hr2]
      · simp [hr1, hr2]
  let F_h : H → ℝ := fun x₁ ↦
    f i₁ x₁ *
      ∏ p ∈ Finset.univ.filter (fun p : UpperTriPairs k ↦ p ≠ p₀ ∧ (p.1.1 = i₁ ∨ p.1.2 = i₁)),
        g p (x₁ + if p.1.1 = i₁ then other p.1.2 else other p.1.1)
  let G_h : H → ℝ := fun x₂ ↦
    (∏ j ∈ Finset.univ.erase i₁, f j (coord₂ x₂ j)) *
      ∏ p ∈ Finset.univ.filter (fun p : UpperTriPairs k ↦ p ≠ p₀ ∧ p.1.1 ≠ i₁ ∧ p.1.2 ≠ i₁),
        g p (coord₂ x₂ p.1.1 + coord₂ x₂ p.1.2)
  have hF_mem : ∀ x₁, F_h x₁ ∈ Set.Icc (-1 : ℝ) 1 := fun x₁ ↦
    mul_mem_Icc_of_mem_Icc (hf i₁ x₁) (prod_mem_Icc_of_forall_mem_Icc _ _ (fun p _ ↦ hg p _))
  have hG_mem : ∀ x₂, G_h x₂ ∈ Set.Icc (-1 : ℝ) 1 := fun x₂ ↦
    mul_mem_Icc_of_mem_Icc
      (prod_mem_Icc_of_forall_mem_Icc _ _ (fun j _ ↦ hf j _))
      (prod_mem_Icc_of_forall_mem_Icc _ _ (fun p _ ↦ hg p _))
  have hsum_eq :
      ∑ x₁ : H, ∑ x₂ : H,
        (∏ j : Fin k, f j (e.symm (x₁, x₂, h) j)) *
          (∏ p : UpperTriPairs k,
            g p (e.symm (x₁, x₂, h) p.1.1 + e.symm (x₁, x₂, h) p.1.2)) =
        ∑ x₁ : H, ∑ x₂ : H, F_h x₁ * G_h x₂ * g p₀ (x₁ + x₂) := by
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
    have hprod_f :
        ∏ j : Fin k, f j (e.symm (x₁, x₂, h) j) =
          f i₁ x₁ * ∏ j ∈ Finset.univ.erase i₁, f j (coord₂ x₂ j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁), he_val x₁ x₂ i₁]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [he_val x₁ x₂ j]
      simp [Finset.ne_of_mem_erase hj]
    have hprod_g :
        ∏ p : UpperTriPairs k,
          g p (e.symm (x₁, x₂, h) p.1.1 + e.symm (x₁, x₂, h) p.1.2) =
          g p₀ (x₁ + x₂) *
            ((∏ p ∈ Finset.univ.filter
                (fun p : UpperTriPairs k ↦ p ≠ p₀ ∧ (p.1.1 = i₁ ∨ p.1.2 = i₁)),
                g p (x₁ + if p.1.1 = i₁ then other p.1.2 else other p.1.1)) *
              ∏ p ∈ Finset.univ.filter
                (fun p : UpperTriPairs k ↦ p ≠ p₀ ∧ p.1.1 ≠ i₁ ∧ p.1.2 ≠ i₁),
                g p (coord₂ x₂ p.1.1 + coord₂ x₂ p.1.2)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
      congr 1
      · rw [he_val x₁ x₂ i₁, he_val x₁ x₂ i₂]
        simp [hne.symm, coord₂]
      · have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase p₀)
          (fun p : UpperTriPairs k ↦ p.1.1 = i₁ ∨ p.1.2 = i₁)
          (fun p : UpperTriPairs k ↦
            g p (e.symm (x₁, x₂, h) p.1.1 + e.symm (x₁, x₂, h) p.1.2))
        rw [← hsplit]
        have hf1 :
            (Finset.univ.erase p₀).filter
                (fun p : UpperTriPairs k ↦ p.1.1 = i₁ ∨ p.1.2 = i₁) =
              Finset.univ.filter
                (fun p : UpperTriPairs k ↦ p ≠ p₀ ∧ (p.1.1 = i₁ ∨ p.1.2 = i₁)) := by
          ext p; simp [and_comm]
        have hf2 :
            (Finset.univ.erase p₀).filter
                (fun p : UpperTriPairs k ↦ ¬(p.1.1 = i₁ ∨ p.1.2 = i₁)) =
              Finset.univ.filter
                (fun p : UpperTriPairs k ↦ p ≠ p₀ ∧ p.1.1 ≠ i₁ ∧ p.1.2 ≠ i₁) := by
          ext p; simp [not_or, and_comm]
        rw [hf1, hf2]
        congr 1
        · refine Finset.prod_congr rfl fun p hp ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨hpne, hp1 | hp2⟩
          · have hp12 : p.1.2 ≠ i₁ := fun h2 ↦ p.2.ne (hp1.trans h2.symm)
            have hp22 : p.1.2 ≠ i₂ := fun h2 ↦ hpne (Subtype.ext (Prod.ext hp1 h2))
            rw [he_val, he_val]
            simp only [hp1, ↓reduceIte, hp12]
            congr 1; congr 1
            dsimp [coord₂, other]
            simp [hp12, hp22]
          · have hp11 : p.1.1 ≠ i₁ := fun h1 ↦ p.2.ne (h1.trans hp2.symm)
            have hp12 : p.1.1 ≠ i₂ := by
              intro h2
              have hlt : i₂ < i₁ := h2 ▸ hp2 ▸ p.2
              exact lt_asymm p₀.2 hlt
            rw [he_val, he_val]
            simp only [hp11, ↓reduceIte, hp2]
            congr 1
            rw [add_comm]
            congr 1
            dsimp [coord₂, other]
            simp [hp11, hp12]
        · refine Finset.prod_congr rfl fun p hp ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [he_val, he_val]
          simp [hp.2.1, hp.2.2]
    rw [hprod_f, hprod_g]
    dsimp [F_h, G_h]
    ring
  rw [hsum_eq]
  exact abs_real_tripleConv_le_sup_third (g p₀) hF_mem hG_mem

/-- Multilinear telescoping decomposition lemma: if `f₀, f₁, f₁ - f₀` and
`g₀, g₁, g₁ - g₀` all take values in `[-1, 1]`, then `|\Lambda(f₁, g₁) - \Lambda(f₀, g₀)|` is
bounded by the sum of supremum Fourier norms of the differences `f₁ i - f₀ i` and
`g₁ p - g₀ p`. -/
theorem abs_complexityOneForm_sub_le {k : ℕ}
    {f₀ f₁ : Fin k → H → ℝ} {g₀ g₁ : UpperTriPairs k → H → ℝ}
    (hf₀ : ∀ i x, f₀ i x ∈ Set.Icc (-1 : ℝ) 1)
    (hf₁ : ∀ i x, f₁ i x ∈ Set.Icc (-1 : ℝ) 1)
    (hf_diff : ∀ i x, f₁ i x - f₀ i x ∈ Set.Icc (-1 : ℝ) 1)
    (hg₀ : ∀ p x, g₀ p x ∈ Set.Icc (-1 : ℝ) 1)
    (hg₁ : ∀ p x, g₁ p x ∈ Set.Icc (-1 : ℝ) 1)
    (hg_diff : ∀ p x, g₁ p x - g₀ p x ∈ Set.Icc (-1 : ℝ) 1) :
    |complexityOneForm f₁ g₁ - complexityOneForm f₀ g₀| ≤
      (∑ i : Fin k,
          sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖realNormDft (fun x ↦ f₁ i x - f₀ i x) ξ‖)) +
        ∑ p : UpperTriPairs k,
          sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖realNormDft (fun x ↦ g₁ p x - g₀ p x) ξ‖) := by
  classical
  let blendF : ℕ → Fin k → H → ℝ := fun m i x ↦ if i.1 < m then f₁ i x else f₀ i x
  have hstage1 :
      ∀ m : ℕ, m ≤ k →
        |complexityOneForm (blendF m) g₁ - complexityOneForm f₀ g₁| ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m),
            sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖realNormDft (fun x ↦ f₁ j x - f₀ j x) ξ‖) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : blendF 0 = f₀ := by ext i x; simp [blendF]
      simp [h0]
    | succ m ih =>
      let i₀ : Fin k := ⟨m, hm⟩
      have hupd1 : blendF (m + 1) = Function.update (blendF m) i₀ (f₁ i₀) := by
        ext j x
        by_cases hj : j = i₀
        · subst hj; simp [blendF, i₀]
        · have hjv : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
          rw [Function.update_of_ne hj]
          dsimp [blendF]
          simp [show j.1 < m + 1 ↔ j.1 < m by omega]
      have hupd0 : blendF m = Function.update (blendF m) i₀ (f₀ i₀) := by
        ext j x
        by_cases hj : j = i₀
        · subst hj; simp [blendF, i₀]
        · rw [Function.update_of_ne hj]
      have hstep_mem :
          ∀ j x, Function.update (blendF m) i₀ (f₁ i₀ - f₀ i₀) j x ∈ Set.Icc (-1 : ℝ) 1 := by
        intro j x
        by_cases hj : j = i₀
        · subst hj; simpa using hf_diff i₀ x
        · rw [Function.update_of_ne hj]
          dsimp [blendF]; split_ifs <;> [exact hf₁ j x; exact hf₀ j x]
      have hstep_le :
          |complexityOneForm (blendF (m + 1)) g₁ - complexityOneForm (blendF m) g₁| ≤
            sSup (Set.range fun ξ : AddChar H ℂ ↦
              ‖realNormDft (fun x ↦ f₁ i₀ x - f₀ i₀ x) ξ‖) := by
        have hsub :
            complexityOneForm (blendF (m + 1)) g₁ - complexityOneForm (blendF m) g₁ =
              complexityOneForm (Function.update (blendF m) i₀ (f₁ i₀ - f₀ i₀)) g₁ := by
          rw [complexityOneForm_update_sub_first, ← hupd1, ← hupd0]
        rw [hsub]
        simpa using abs_complexityOneForm_le_sup_first hstep_mem hg₁ i₀
      have hfilt :
          Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
            insert i₀ (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i₀]; omega
      have hnot : i₀ ∉ Finset.univ.filter (fun j : Fin k ↦ j.1 < m) := by simp [i₀]
      rw [hfilt, Finset.sum_insert hnot]
      linarith [abs_sub_le (complexityOneForm (blendF (m + 1)) g₁)
        (complexityOneForm (blendF m) g₁) (complexityOneForm f₀ g₁), ih (Nat.le_of_lt hm)]
  have hf_stage :
      |complexityOneForm f₁ g₁ - complexityOneForm f₀ g₁| ≤
        ∑ i : Fin k, sSup (Set.range fun ξ : AddChar H ℂ ↦
          ‖realNormDft (fun x ↦ f₁ i x - f₀ i x) ξ‖) := by
    have hk := hstage1 k le_rfl
    have hk_eq : blendF k = f₁ := by ext i x; simp [blendF, i.2]
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 < k) = Finset.univ := by
      ext j; simp
    rwa [hk_eq, hfilt] at hk
  let N : ℕ := Fintype.card (UpperTriPairs k)
  let eP : UpperTriPairs k ≃ Fin N := Fintype.equivFin (UpperTriPairs k)
  let blendG : ℕ → UpperTriPairs k → H → ℝ := fun m p x ↦
    if (eP p).1 < m then g₁ p x else g₀ p x
  have hstage2 :
      ∀ m : ℕ, m ≤ N →
        |complexityOneForm f₀ (blendG m) - complexityOneForm f₀ g₀| ≤
          ∑ q ∈ Finset.univ.filter (fun q : UpperTriPairs k ↦ (eP q).1 < m),
            sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖realNormDft (fun x ↦ g₁ q x - g₀ q x) ξ‖) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : blendG 0 = g₀ := by ext p x; simp [blendG]
      simp [h0]
    | succ m ih =>
      let p₀ : UpperTriPairs k := eP.symm ⟨m, hm⟩
      have hep₀ : eP p₀ = ⟨m, hm⟩ := eP.apply_symm_apply _
      have hupd1 : blendG (m + 1) = Function.update (blendG m) p₀ (g₁ p₀) := by
        ext q x
        by_cases hq : q = p₀
        · subst hq; simp [blendG, hep₀]
        · have hqv : (eP q).1 ≠ m := fun h ↦ hq (eP.injective (Fin.ext (by simpa [hep₀] using h)))
          rw [Function.update_of_ne hq]
          dsimp [blendG]
          simp [show (eP q).1 < m + 1 ↔ (eP q).1 < m by omega]
      have hupd0 : blendG m = Function.update (blendG m) p₀ (g₀ p₀) := by
        ext q x
        by_cases hq : q = p₀
        · subst hq; simp [blendG, hep₀]
        · rw [Function.update_of_ne hq]
      have hstep_mem :
          ∀ q x, Function.update (blendG m) p₀ (g₁ p₀ - g₀ p₀) q x ∈ Set.Icc (-1 : ℝ) 1 := by
        intro q x
        by_cases hq : q = p₀
        · subst hq; simpa using hg_diff p₀ x
        · rw [Function.update_of_ne hq]
          dsimp [blendG]; split_ifs <;> [exact hg₁ q x; exact hg₀ q x]
      have hstep_le :
          |complexityOneForm f₀ (blendG (m + 1)) - complexityOneForm f₀ (blendG m)| ≤
            sSup (Set.range fun ξ : AddChar H ℂ ↦
              ‖realNormDft (fun x ↦ g₁ p₀ x - g₀ p₀ x) ξ‖) := by
        have hsub :
            complexityOneForm f₀ (blendG (m + 1)) - complexityOneForm f₀ (blendG m) =
              complexityOneForm f₀ (Function.update (blendG m) p₀ (g₁ p₀ - g₀ p₀)) := by
          rw [complexityOneForm_update_sub_pair, ← hupd1, ← hupd0]
        rw [hsub]
        simpa using abs_complexityOneForm_le_sup_pair hf₀ hstep_mem p₀
      have hfilt :
          Finset.univ.filter (fun q : UpperTriPairs k ↦ (eP q).1 < m + 1) =
            insert p₀ (Finset.univ.filter (fun q : UpperTriPairs k ↦ (eP q).1 < m)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hq
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (eP.injective (Fin.ext (by simpa [hep₀] using heq)))
        · rintro (rfl | hlt) <;> [simp [hep₀]; omega]
      have hnot : p₀ ∉ Finset.univ.filter (fun q : UpperTriPairs k ↦ (eP q).1 < m) := by
        simp [hep₀]
      rw [hfilt, Finset.sum_insert hnot]
      linarith [abs_sub_le (complexityOneForm f₀ (blendG (m + 1)))
        (complexityOneForm f₀ (blendG m)) (complexityOneForm f₀ g₀), ih (Nat.le_of_lt hm)]
  have hg_stage :
      |complexityOneForm f₀ g₁ - complexityOneForm f₀ g₀| ≤
        ∑ p : UpperTriPairs k, sSup (Set.range fun ξ : AddChar H ℂ ↦
          ‖realNormDft (fun x ↦ g₁ p x - g₀ p x) ξ‖) := by
    have hN := hstage2 N le_rfl
    have hN_eq : blendG N = g₁ := by ext p x; simp [blendG, (eP p).2]
    have hfilt : Finset.univ.filter (fun p : UpperTriPairs k ↦ (eP p).1 < N) = Finset.univ := by
      ext p; simp
    rwa [hN_eq, hfilt] at hN
  linarith [abs_sub_le (complexityOneForm f₁ g₁) (complexityOneForm f₀ g₁)
    (complexityOneForm f₀ g₀)]

/-- Telescoping specialization to the indicator $\mathbf{1}_S$ and its
complement $\mathbf{1}_{H \setminus S}$ with density $\sigma = |S| / |H|$:
if $\sup_{\xi \neq 0} \|\widehat{\mathbf{1}_S}(\xi)\| \le \eta$, then
$|\Lambda(\mathbf{1}_S, \dots, \mathbf{1}_S, (\mathbf{1}_{H \setminus S})_{i < j}) -
\sigma^k (1 - \sigma)^{\binom{k}{2}}| \le (k + \binom{k}{2})\,\eta$. -/
theorem abs_complexityOneForm_indicator_sub_density_le (k : ℕ) (S : Finset H) {η : ℝ}
    (hη_nonneg : 0 ≤ η)
    (hη : ∀ ξ : AddChar H ℂ, ξ ≠ 0 →
      ‖realNormDft ((S : Set H).indicator (1 : H → ℝ)) ξ‖ ≤ η) :
    |complexityOneForm (k := k)
        (fun _ ↦ (S : Set H).indicator (1 : H → ℝ))
        (fun _ ↦ ((S : Set H)ᶜ).indicator (1 : H → ℝ)) -
      ((S.card : ℝ) / Fintype.card H) ^ k *
        (1 - (S.card : ℝ) / Fintype.card H) ^ k.choose 2| ≤
      ((k : ℝ) + (k.choose 2 : ℝ)) * η := by
  classical
  let indS : H → ℝ := (S : Set H).indicator (1 : H → ℝ)
  let indC : H → ℝ := ((S : Set H)ᶜ).indicator (1 : H → ℝ)
  let σ : ℝ := (S.card : ℝ) / Fintype.card H
  have hcard_pos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hσ_mem : σ ∈ Set.Icc (0 : ℝ) 1 := by
    have hle : S.card ≤ Fintype.card H := S.card_le_univ
    have hleR : (S.card : ℝ) ≤ Fintype.card H := Nat.cast_le.mpr hle
    exact ⟨div_nonneg (Nat.cast_nonneg _) hcard_pos.le,
      (div_le_one hcard_pos).mpr hleR⟩
  have hindS_mem (x : H) : indS x ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [indS]
    by_cases hx : x ∈ S <;> simp [hx]
  have hindC_eq (x : H) : indC x = 1 - indS x := by
    dsimp [indC, indS]
    by_cases hx : x ∈ S <;> simp [hx]
  have hf₀ : ∀ (_ : Fin k) (_ : H), σ ∈ Set.Icc (-1 : ℝ) 1 := fun _ _ ↦
    ⟨by linarith [hσ_mem.1], hσ_mem.2⟩
  have hf₁ : ∀ (_ : Fin k) (x : H), indS x ∈ Set.Icc (-1 : ℝ) 1 := fun _ x ↦
    ⟨by linarith [(hindS_mem x).1], (hindS_mem x).2⟩
  have hf_diff : ∀ (_ : Fin k) (x : H), indS x - σ ∈ Set.Icc (-1 : ℝ) 1 := fun _ x ↦
    ⟨by linarith [(hindS_mem x).1, hσ_mem.2], by linarith [(hindS_mem x).2, hσ_mem.1]⟩
  have hg₀ : ∀ (_ : UpperTriPairs k) (_ : H), 1 - σ ∈ Set.Icc (-1 : ℝ) 1 := fun _ _ ↦
    ⟨by linarith [hσ_mem.2], by linarith [hσ_mem.1]⟩
  have hg₁ : ∀ (_ : UpperTriPairs k) (x : H), indC x ∈ Set.Icc (-1 : ℝ) 1 := fun _ x ↦ by
    rw [hindC_eq]; exact ⟨by linarith [(hindS_mem x).2], by linarith [(hindS_mem x).1]⟩
  have hg_diff : ∀ (_ : UpperTriPairs k) (x : H), indC x - (1 - σ) ∈ Set.Icc (-1 : ℝ) 1 :=
    fun _ x ↦ by
      rw [hindC_eq]
      exact ⟨by linarith [(hindS_mem x).2, hσ_mem.1], by linarith [(hindS_mem x).1, hσ_mem.2]⟩
  have hzeroS : realNormDft (fun x ↦ indS x - σ) 0 = 0 := by
    rw [realNormDft_apply_zero]
    have hind_sum : ∑ x : H, (indS x : ℂ) = (S.card : ℂ) := by
      have h1 : ∀ x : H, (indS x : ℂ) = if x ∈ S then (1 : ℂ) else 0 := fun x ↦ by
        dsimp [indS]; by_cases hx : x ∈ S <;> simp [hx]
      simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hsum : ∑ x : H, ((indS x - σ : ℝ) : ℂ) = 0 := by
      simp only [Complex.ofReal_sub, Finset.sum_sub_distrib, hind_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hcardC : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      dsimp [σ]; push_cast; field_simp; ring
    rw [hsum, mul_zero]
  have hsupS :
      sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖realNormDft (fun x ↦ indS x - σ) ξ‖) ≤ η := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ξ, rfl⟩
    dsimp only
    by_cases hξ : ξ = 0
    · subst hξ; rw [hzeroS, norm_zero]; exact hη_nonneg
    · rw [realNormDft_sub_const indS σ hξ]; exact hη ξ hξ
  have hsupC :
      sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖realNormDft (fun x ↦ indC x - (1 - σ)) ξ‖) ≤ η := by
    have heq : (fun x : H ↦ indC x - (1 - σ)) = fun x : H ↦ -(indS x - σ) := by
      ext x; rw [hindC_eq]; ring
    simp_rw [heq]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ξ, rfl⟩
    dsimp only
    have hfun :
        (fun x : H ↦ ((-(indS x - σ) : ℝ) : ℂ)) = -(fun x : H ↦ ((indS x - σ : ℝ) : ℂ)) := by
      ext x; simp
    have hneg : realNormDft (fun x ↦ -(indS x - σ)) ξ = -realNormDft (fun x ↦ indS x - σ) ξ := by
      rw [realNormDft_apply, hfun, normDft_neg, Pi.neg_apply, realNormDft_apply]
    rw [hneg, norm_neg]
    by_cases hξ : ξ = 0
    · subst hξ; rw [hzeroS, norm_zero]; exact hη_nonneg
    · rw [realNormDft_sub_const indS σ hξ]; exact hη ξ hξ
  have htele := abs_complexityOneForm_sub_le hf₀ hf₁ hf_diff hg₀ hg₁ hg_diff
  rw [complexityOneForm_const] at htele
  have h1 :
      ∑ _i : Fin k,
          sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖realNormDft (fun x ↦ indS x - σ) ξ‖) ≤
        (k : ℝ) * η :=
    (Finset.sum_le_sum fun _ _ ↦ hsupS).trans_eq (by simp)
  have h2 :
      ∑ _p : UpperTriPairs k,
          sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖realNormDft (fun x ↦ indC x - (1 - σ)) ξ‖) ≤
        (k.choose 2 : ℝ) * η :=
    (Finset.sum_le_sum fun _ _ ↦ hsupC).trans_eq (by simp [card_upperTriPairs])
  linarith

end Form

end ComplexityOne

end Papers.arxiv_1603_03068
