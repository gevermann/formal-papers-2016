module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Normalized Finite-Abelian Fourier Transform and Doubling Uniformity

This module develops the normalized discrete Fourier transform, triple-convolution Cauchy–Schwarz
bounds, and Plancherel pigeonhole Fourier-uniformity estimates under doubling invariance used in
Section 4 of Terence Tao and Van Vu, *Sum-avoiding sets in groups* (`arXiv:1603.03068`,
`taovu2016.tex`, lines 676–698).

## Main declarations

* `Papers.arxiv_1603_03068.normDft`, `Papers.arxiv_1603_03068.realNormDft`: normalized
  discrete Fourier transform $\hat{f}(\xi) = |H|^{-1} \sum_{x \in H} f(x)\,\xi(-x)$ for
  complex- and real-valued functions on a finite additive abelian group $H$, with linearity,
  Plancherel, Fourier inversion, and triple-convolution Cauchy–Schwarz bounds.
* `Papers.arxiv_1603_03068.norm_realNormDft_two_nsmul_sub_le`,
  `Papers.arxiv_1603_03068.norm_realNormDft_two_pow_nsmul_sub_le`,
  `Papers.arxiv_1603_03068.injOn_two_pow_nsmul_of_prime_gt_pow`,
  `Papers.arxiv_1603_03068.norm_realNormDft_lt_of_prime_gt_two_pow`,
  `Papers.arxiv_1603_03068.norm_realNormDft_lt_of_doubling`,
  `Papers.arxiv_1603_03068.norm_realNormDft_one_sub_lt_of_doubling`: doubling-invariance and
  Plancherel pigeonhole Fourier-uniformity estimates when $|H|$ has no small prime divisors.

## Source correspondence

* `taovu2016.tex` (Section 4, lines 676–698):
  - Normalized Fourier transform (lines 676–678): `normDft`, `realNormDft`,
    `sum_norm_normDft_sq_eq`, `sum_normDft_mul_apply`.
  - Doubling-invariance & Plancherel pigeonhole (`\label{soj}`,
    lines 679–698): `norm_realNormDft_two_nsmul_sub_le`,
    `norm_realNormDft_two_pow_nsmul_sub_le`, `injOn_two_pow_nsmul_of_prime_gt_pow`,
    `norm_realNormDft_lt_of_prime_gt_two_pow`, `norm_realNormDft_lt_of_doubling`,
    `norm_realNormDft_one_sub_lt_of_doubling`.

-/

@[expose] public section

namespace Papers.arxiv_1603_03068

open scoped BigOperators

private lemma norm_sum_mul_three_le {H : Type*} [AddCommGroup H] [Finite H]
    {A B C : AddChar H ℂ → ℂ}
    (hA : ∑ ξ : AddChar H ℂ, ‖A ξ‖ ^ 2 ≤ 1)
    (hB : ∑ ξ : AddChar H ℂ, ‖B ξ‖ ^ 2 ≤ 1) :
    ‖∑ ξ : AddChar H ℂ, A ξ * B ξ * C ξ‖ ≤ sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖C ξ‖) := by
  let M : ℝ := sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖C ξ‖)
  have hbdd : BddAbove (Set.range fun ξ : AddChar H ℂ ↦ ‖C ξ‖) := (Set.finite_range _).bddAbove
  have hC (ξ : AddChar H ℂ) : ‖C ξ‖ ≤ M := le_csSup hbdd ⟨ξ, rfl⟩
  have hM_nonneg : 0 ≤ M := (norm_nonneg (C 0)).trans (hC 0)
  have hAB : ∑ ξ : AddChar H ℂ, ‖A ξ‖ * ‖B ξ‖ ≤ 1 := by
    have h2 : ∀ ξ : AddChar H ℂ, 2 * (‖A ξ‖ * ‖B ξ‖) ≤ ‖A ξ‖ ^ 2 + ‖B ξ‖ ^ 2 := fun ξ ↦ by
      linarith [two_mul_le_add_sq ‖A ξ‖ ‖B ξ‖]
    have hsum2 :
        2 * ∑ ξ : AddChar H ℂ, ‖A ξ‖ * ‖B ξ‖ ≤
          ∑ ξ : AddChar H ℂ, ‖A ξ‖ ^ 2 + ∑ ξ : AddChar H ℂ, ‖B ξ‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ξ _ ↦ h2 ξ
    linarith
  calc ‖∑ ξ : AddChar H ℂ, A ξ * B ξ * C ξ‖
      ≤ ∑ ξ : AddChar H ℂ, ‖A ξ * B ξ * C ξ‖ := norm_sum_le _ _
    _ = ∑ ξ : AddChar H ℂ, (‖A ξ‖ * ‖B ξ‖) * ‖C ξ‖ := by
          refine Finset.sum_congr rfl fun ξ _ ↦ by simp
    _ ≤ ∑ ξ : AddChar H ℂ, (‖A ξ‖ * ‖B ξ‖) * M := by
          refine Finset.sum_le_sum fun ξ _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hC ξ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ ξ : AddChar H ℂ, ‖A ξ‖ * ‖B ξ‖) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hAB hM_nonneg
    _ = M := one_mul M

section NormalizedFourier

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- Normalized discrete Fourier transform of `f : H → ℂ` at character `ξ : AddChar H ℂ`,
defined by $\hat{f}(\xi) = |H|^{-1} \sum_{x \in H} f(x)\,\xi(-x)$. -/
noncomputable def normDft (f : H → ℂ) (ξ : AddChar H ℂ) : ℂ :=
  (Fintype.card H : ℂ)⁻¹ * AddChar.dft f ξ

/-- Function-level definitional formula for `normDft`. -/
theorem normDft_def (f : H → ℂ) :
    normDft f = fun ξ : AddChar H ℂ ↦ (Fintype.card H : ℂ)⁻¹ * AddChar.dft f ξ :=
  rfl

/-- Pointwise evaluation formula for `normDft`. -/
@[simp, grind =]
theorem normDft_apply (f : H → ℂ) (ξ : AddChar H ℂ) :
    normDft f ξ = (Fintype.card H : ℂ)⁻¹ * AddChar.dft f ξ :=
  rfl

/-- Normalized discrete Fourier transform of a real-valued function `f : H → ℝ`, obtained by
coercing `f` to `H → ℂ`. -/
noncomputable def realNormDft (f : H → ℝ) (ξ : AddChar H ℂ) : ℂ :=
  normDft (fun x ↦ (f x : ℂ)) ξ

/-- Function-level definitional formula for `realNormDft`. -/
theorem realNormDft_def (f : H → ℝ) :
    realNormDft f = fun ξ : AddChar H ℂ ↦ normDft (fun x ↦ (f x : ℂ)) ξ :=
  rfl

/-- Pointwise evaluation formula for `realNormDft`. -/
@[simp, grind =]
theorem realNormDft_apply (f : H → ℝ) (ξ : AddChar H ℂ) :
    realNormDft f ξ = normDft (fun x ↦ (f x : ℂ)) ξ :=
  rfl

/-- The normalized discrete Fourier transform of the zero function is zero. -/
@[simp]
theorem normDft_zero : normDft (0 : H → ℂ) = 0 := by
  ext ξ; simp

/-- Additivity of `normDft`. -/
theorem normDft_add (f g : H → ℂ) : normDft (f + g) = normDft f + normDft g := by
  ext ξ
  simp only [normDft_apply, AddChar.dft_add, Pi.add_apply]
  ring

/-- Negation equivariance of `normDft`. -/
@[simp]
theorem normDft_neg (f : H → ℂ) : normDft (-f) = -normDft f := by
  ext ξ
  simp only [normDft_apply, AddChar.dft_neg, Pi.neg_apply]
  ring

/-- Subtractivity of `normDft`. -/
theorem normDft_sub (f g : H → ℂ) : normDft (f - g) = normDft f - normDft g := by
  ext ξ
  simp only [normDft_apply, AddChar.dft_sub, Pi.sub_apply]
  ring

/-- Scalar homogeneity of `normDft`. -/
theorem normDft_smul (c : ℂ) (f : H → ℂ) : normDft (c • f) = c • normDft f := by
  ext ξ
  simp only [normDft_apply, AddChar.dft_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Evaluation of `normDft` at the trivial character `0`. -/
theorem normDft_apply_zero (f : H → ℂ) :
    normDft f 0 = (Fintype.card H : ℂ)⁻¹ * ∑ x : H, f x := by
  simp [normDft_apply]

/-- Evaluation of `realNormDft` at the trivial character `0`. -/
theorem realNormDft_apply_zero (f : H → ℝ) :
    realNormDft f 0 = (Fintype.card H : ℂ)⁻¹ * ∑ x : H, (f x : ℂ) := by
  simp [realNormDft_apply]

/-- Normalized Fourier transform of a constant function at the trivial character `0`. -/
theorem normDft_const_zero (c : ℂ) : normDft (fun _ : H ↦ c) 0 = c := by
  have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [normDft_apply_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

/-- Normalized Fourier transform of a constant function vanishes at every nontrivial character. -/
theorem normDft_const_of_ne_zero (c : ℂ) {ξ : AddChar H ℂ} (hξ : ξ ≠ 0) :
    normDft (fun _ : H ↦ c) ξ = 0 := by
  classical
  rw [normDft_apply, AddChar.dft_apply]
  have hsum : (∑ x : H, ξ (-x) • c) = (∑ x : H, ξ x) * c := by
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.neg H) _ _ fun x ↦ ?_
    simp [smul_eq_mul]
  rw [hsum, AddChar.sum_eq_ite]
  simp [hξ]

/-- Normalized Fourier transform of a constant function. -/
theorem normDft_const (c : ℂ) (ξ : AddChar H ℂ) [Decidable (ξ = 0)] :
    normDft (fun _ : H ↦ c) ξ = if ξ = 0 then c else 0 := by
  split_ifs with hξ
  · subst hξ; exact normDft_const_zero c
  · exact normDft_const_of_ne_zero c hξ

/-- At any nontrivial character `ξ ≠ 0`, `realNormDft (1 - f) ξ = -realNormDft f ξ`. -/
theorem realNormDft_one_sub (f : H → ℝ) {ξ : AddChar H ℂ} (hξ : ξ ≠ 0) :
    realNormDft (fun x ↦ 1 - f x) ξ = -realNormDft f ξ := by
  have hfun : (fun x : H ↦ ((1 - f x : ℝ) : ℂ)) = (fun _ ↦ (1 : ℂ)) - (fun x ↦ (f x : ℂ)) := by
    ext x; simp
  rw [realNormDft_apply, hfun, normDft_sub, Pi.sub_apply, normDft_const_of_ne_zero 1 hξ, zero_sub,
    realNormDft_apply]

/-- At any nontrivial character `ξ ≠ 0`, subtracting a constant leaves `realNormDft` unchanged. -/
theorem realNormDft_sub_const (f : H → ℝ) (c : ℝ) {ξ : AddChar H ℂ} (hξ : ξ ≠ 0) :
    realNormDft (fun x ↦ f x - c) ξ = realNormDft f ξ := by
  have hfun : (fun x : H ↦ ((f x - c : ℝ) : ℂ)) = (fun x ↦ (f x : ℂ)) - (fun _ ↦ (c : ℂ)) := by
    ext x; simp
  rw [realNormDft_apply, hfun, normDft_sub, Pi.sub_apply, normDft_const_of_ne_zero (c : ℂ) hξ,
    sub_zero, realNormDft_apply]

/-- Plancherel identity for `normDft`:
$\sum_{\xi \in \widehat{H}} \|\hat{f}(\xi)\|^2 = |H|^{-1} \sum_{x \in H} \|f(x)\|^2$. -/
theorem sum_norm_normDft_sq_eq (f : H → ℂ) :
    ∑ ξ : AddChar H ℂ, ‖normDft f ξ‖ ^ 2 = (Fintype.card H : ℝ)⁻¹ * ∑ x : H, ‖f x‖ ^ 2 := by
  have hcard : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm (ξ : AddChar H ℂ) :
      ‖normDft f ξ‖ ^ 2 = (Fintype.card H : ℝ)⁻¹ ^ 2 * ‖AddChar.dft f ξ‖ ^ 2 := by
    rw [normDft_apply, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  simp_rw [hterm, ← Finset.mul_sum, AddChar.sum_norm_dft_sq_eq f]
  field_simp

/-- Plancherel $L^2$ upper bound for `normDft` when `‖f x‖ ≤ 1` everywhere. -/
theorem sum_norm_normDft_sq_le_one {f : H → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ ξ : AddChar H ℂ, ‖normDft f ξ‖ ^ 2 ≤ 1 := by
  rw [sum_norm_normDft_sq_eq]
  have hcard_pos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ x : H, ‖f x‖ ^ 2 ≤ (Fintype.card H : ℝ) := by
    calc ∑ x : H, ‖f x‖ ^ 2 ≤ ∑ _x : H, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have h1 : ‖f x‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
          simpa using h1
      _ = (Fintype.card H : ℝ) := by simp
  calc (Fintype.card H : ℝ)⁻¹ * ∑ x : H, ‖f x‖ ^ 2
      ≤ (Fintype.card H : ℝ)⁻¹ * (Fintype.card H : ℝ) := by gcongr
    _ = 1 := inv_mul_cancel₀ hcard_pos.ne'

/-- Plancherel $L^2$ upper bound for `realNormDft` when `|f x| ≤ 1` everywhere. -/
theorem sum_norm_realNormDft_sq_le_one {f : H → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ∑ ξ : AddChar H ℂ, ‖realNormDft f ξ‖ ^ 2 ≤ 1 :=
  sum_norm_normDft_sq_le_one fun x ↦ by simpa [Complex.norm_real] using hf x

/-- Fourier inversion for `normDft`:
$\sum_{\xi \in \widehat{H}} \hat{f}(\xi)\,\xi(x) = f(x)$. -/
theorem sum_normDft_mul_apply (f : H → ℂ) (x : H) :
    ∑ ξ : AddChar H ℂ, normDft f ξ * ξ x = f x := by
  have h := AddChar.dftInv_dft_apply f x
  rw [AddChar.dftInv_apply, Finset.smul_sum] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [normDft_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Triple-convolution Fourier identity on a finite additive abelian group:
$|H|^{-2} \sum_{x_1, x_2 \in H} f(x_1)\,g(x_2)\,h(x_1 + x_2) =
\sum_{\xi \in \widehat{H}} \hat{f}(\xi)\,\hat{g}(\xi)\,\hat{h}(-\xi)$. -/
theorem tripleConv_eq_sum_normDft (f g h : H → ℂ) :
    (Fintype.card H : ℂ)⁻¹ ^ 2 * ∑ x₁ : H, ∑ x₂ : H, f x₁ * g x₂ * h (x₁ + x₂) =
      ∑ ξ : AddChar H ℂ, normDft f ξ * normDft g ξ * normDft h (-ξ) := by
  have hinv (x₁ x₂ : H) :
      h (x₁ + x₂) = ∑ ξ : AddChar H ℂ, normDft h (-ξ) * (ξ (-x₁) * ξ (-x₂)) := by
    rw [← sum_normDft_mul_apply h (x₁ + x₂)]
    refine Fintype.sum_equiv (Equiv.neg (AddChar H ℂ)) _ _ fun ξ ↦ ?_
    simp only [Equiv.neg_apply, neg_neg, AddChar.neg_apply, AddChar.map_add_eq_mul]
  have hmul (x₁ x₂ : H) :
      f x₁ * g x₂ * h (x₁ + x₂) =
        ∑ ξ : AddChar H ℂ, f x₁ * g x₂ * (normDft h (-ξ) * (ξ (-x₁) * ξ (-x₂))) := by
    rw [hinv x₁ x₂, Finset.mul_sum]
  simp_rw [hmul]
  calc (Fintype.card H : ℂ)⁻¹ ^ 2 *
        ∑ x₁ : H, ∑ x₂ : H, ∑ ξ : AddChar H ℂ,
          f x₁ * g x₂ * (normDft h (-ξ) * (ξ (-x₁) * ξ (-x₂)))
      = (Fintype.card H : ℂ)⁻¹ ^ 2 *
          ∑ x₁ : H, ∑ ξ : AddChar H ℂ, ∑ x₂ : H,
            f x₁ * g x₂ * (normDft h (-ξ) * (ξ (-x₁) * ξ (-x₂))) := by
          congr 1
          refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_comm
    _ = (Fintype.card H : ℂ)⁻¹ ^ 2 *
          ∑ ξ : AddChar H ℂ, ∑ x₁ : H, ∑ x₂ : H,
            f x₁ * g x₂ * (normDft h (-ξ) * (ξ (-x₁) * ξ (-x₂))) := by
          congr 1; exact Finset.sum_comm
    _ = ∑ ξ : AddChar H ℂ,
          ((Fintype.card H : ℂ)⁻¹ * ∑ x₁ : H, ξ (-x₁) * f x₁) *
          ((Fintype.card H : ℂ)⁻¹ * ∑ x₂ : H, ξ (-x₂) * g x₂) * normDft h (-ξ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          have hpull :
              ∑ x₁ : H, ∑ x₂ : H, f x₁ * g x₂ * (normDft h (-ξ) * (ξ (-x₁) * ξ (-x₂))) =
                (∑ x₁ : H, ξ (-x₁) * f x₁) * (∑ x₂ : H, ξ (-x₂) * g x₂) * normDft h (-ξ) := by
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
            ring
          rw [hpull]
          ring
    _ = ∑ ξ : AddChar H ℂ, normDft f ξ * normDft g ξ * normDft h (-ξ) := by
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          simp [normDft_apply, AddChar.dft_apply, smul_eq_mul]

/-- Cauchy–Schwarz bound for the triple convolution against the supremum Fourier norm of the
third factor. -/
theorem norm_tripleConv_le_sup_third {f g : H → ℂ} (h : H → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖(Fintype.card H : ℂ)⁻¹ ^ 2 * ∑ x₁ : H, ∑ x₂ : H, f x₁ * g x₂ * h (x₁ + x₂)‖ ≤
      sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖normDft h ξ‖) := by
  rw [tripleConv_eq_sum_normDft]
  have h1 := norm_sum_mul_three_le (A := normDft f) (B := normDft g)
    (C := fun ξ ↦ normDft h (-ξ)) (sum_norm_normDft_sq_le_one hf) (sum_norm_normDft_sq_le_one hg)
  refine h1.trans_eq ?_
  congr 1
  ext r
  constructor
  · rintro ⟨ξ, rfl⟩; exact ⟨-ξ, rfl⟩
  · rintro ⟨ξ, rfl⟩; exact ⟨-ξ, by simp⟩

/-- Cauchy–Schwarz bound for the triple convolution against the supremum Fourier norm of the
first factor. -/
theorem norm_tripleConv_le_sup_first (f : H → ℂ) {g h : H → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    ‖(Fintype.card H : ℂ)⁻¹ ^ 2 * ∑ x₁ : H, ∑ x₂ : H, f x₁ * g x₂ * h (x₁ + x₂)‖ ≤
      sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖normDft f ξ‖) := by
  rw [tripleConv_eq_sum_normDft]
  have hswap :
      (∑ ξ : AddChar H ℂ, normDft f ξ * normDft g ξ * normDft h (-ξ)) =
        ∑ ξ : AddChar H ℂ, normDft g ξ * normDft h (-ξ) * normDft f ξ := by
    refine Finset.sum_congr rfl fun ξ _ ↦ by ring
  rw [hswap]
  have hneg : ∑ ξ : AddChar H ℂ, ‖normDft h (-ξ)‖ ^ 2 ≤ 1 := by
    have heq : ∑ ξ : AddChar H ℂ, ‖normDft h (-ξ)‖ ^ 2 = ∑ ξ : AddChar H ℂ, ‖normDft h ξ‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.neg (AddChar H ℂ)) _ _ fun _ ↦ rfl
    rw [heq]
    exact sum_norm_normDft_sq_le_one hh
  exact norm_sum_mul_three_le (A := normDft g) (B := fun ξ ↦ normDft h (-ξ)) (C := normDft f)
    (sum_norm_normDft_sq_le_one hg) hneg

theorem abs_real_tripleConv_le_sup_first (f : H → ℝ) {g h : H → ℝ}
    (hg : ∀ x, g x ∈ Set.Icc (-1 : ℝ) 1) (hh : ∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) :
    |((Fintype.card H : ℝ) ^ 2)⁻¹ * ∑ x₁ : H, ∑ x₂ : H, f x₁ * g x₂ * h (x₁ + x₂)| ≤
      sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖realNormDft f ξ‖) := by
  have hg' : ∀ x, ‖(g x : ℂ)‖ ≤ 1 := fun x ↦ by
    simpa [Complex.norm_real] using abs_le.mpr (hg x)
  have hh' : ∀ x, ‖(h x : ℂ)‖ ≤ 1 := fun x ↦ by
    simpa [Complex.norm_real] using abs_le.mpr (hh x)
  have h1 := norm_tripleConv_le_sup_first (fun x ↦ (f x : ℂ)) hg' hh'
  have hnorm :
      |((Fintype.card H : ℝ) ^ 2)⁻¹ * ∑ x₁ : H, ∑ x₂ : H, f x₁ * g x₂ * h (x₁ + x₂)| =
        ‖(Fintype.card H : ℂ)⁻¹ ^ 2 *
          ∑ x₁ : H, ∑ x₂ : H, (f x₁ : ℂ) * (g x₂ : ℂ) * (h (x₁ + x₂) : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    refine congrArg norm ?_
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, inv_pow,
      Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ by simp only [Complex.ofReal_mul]
  exact hnorm.le.trans (h1.trans_eq rfl)

theorem abs_real_tripleConv_le_sup_third {f g : H → ℝ} (h : H → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) (hg : ∀ x, g x ∈ Set.Icc (-1 : ℝ) 1) :
    |((Fintype.card H : ℝ) ^ 2)⁻¹ * ∑ x₁ : H, ∑ x₂ : H, f x₁ * g x₂ * h (x₁ + x₂)| ≤
      sSup (Set.range fun ξ : AddChar H ℂ ↦ ‖realNormDft h ξ‖) := by
  have hf' : ∀ x, ‖(f x : ℂ)‖ ≤ 1 := fun x ↦ by
    simpa [Complex.norm_real] using abs_le.mpr (hf x)
  have hg' : ∀ x, ‖(g x : ℂ)‖ ≤ 1 := fun x ↦ by
    simpa [Complex.norm_real] using abs_le.mpr (hg x)
  have h1 := norm_tripleConv_le_sup_third (fun x ↦ (h x : ℂ)) hf' hg'
  have hnorm :
      |((Fintype.card H : ℝ) ^ 2)⁻¹ * ∑ x₁ : H, ∑ x₂ : H, f x₁ * g x₂ * h (x₁ + x₂)| =
        ‖(Fintype.card H : ℂ)⁻¹ ^ 2 *
          ∑ x₁ : H, ∑ x₂ : H, (f x₁ : ℂ) * (g x₂ : ℂ) * (h (x₁ + x₂) : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    refine congrArg norm ?_
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, inv_pow,
      Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ by simp only [Complex.ofReal_mul]
  exact hnorm.le.trans (h1.trans_eq rfl)

end NormalizedFourier

/-! ### Doubling-Invariance Fourier Uniformity Helpers -/

section DoublingUniformity

variable {H : Type*} [AddCommGroup H] [Fintype H]

private lemma two_nsmul_bijective_of_odd (hodd : Odd (Fintype.card H)) :
    Function.Bijective (fun x : H ↦ 2 • x) := by
  refine (Fintype.bijective_iff_injective_and_card (fun x : H ↦ 2 • x)).mpr ⟨?_, rfl⟩
  intro x y hxy
  have hdiff : 2 • (x - y) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact hxy
  have hdvd2 : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hdiff
  have hdvdCard : addOrderOf (x - y) ∣ Fintype.card H := addOrderOf_dvd_card
  have hcop : Nat.Coprime 2 (Fintype.card H) := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h2 ↦ hodd.not_two_dvd_nat h2)
  have hdvd1 : addOrderOf (x - y) ∣ 1 := by
    simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hdvd2 hdvdCard
  have hord1 : addOrderOf (x - y) = 1 := Nat.dvd_one.mp hdvd1
  exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.1 hord1)

/-- Doubling-shift bound for `realNormDft` on an odd-order finite abelian group:
$\|\hat{f}(2\xi) - \hat{f}(\xi)\| \le |H|^{-1} \sum_{x \in H} |f(x) - f(2x)|$. -/
theorem norm_realNormDft_two_nsmul_sub_le (f : H → ℝ) (ξ : AddChar H ℂ)
    (hodd : Odd (Fintype.card H)) :
    ‖realNormDft f (2 • ξ) - realNormDft f ξ‖ ≤
      (Fintype.card H : ℝ)⁻¹ * ∑ x : H, |f x - f (2 • x)| := by
  let e : H ≃ H := Equiv.ofBijective (fun x : H ↦ 2 • x) (two_nsmul_bijective_of_odd hodd)
  have hshift :
      realNormDft f ξ =
        (Fintype.card H : ℂ)⁻¹ * ∑ x : H, ξ (-(2 • x)) * (f (2 • x) : ℂ) := by
    rw [realNormDft_apply, normDft_apply, AddChar.dft_apply]
    congr 1
    refine (Fintype.sum_equiv e (fun x : H ↦ ξ (-(2 • x)) * (f (2 • x) : ℂ))
      (fun y : H ↦ ξ (-y) * (f y : ℂ)) fun x ↦ ?_).symm
    simp [e]
  have h2 :
      realNormDft f (2 • ξ) =
        (Fintype.card H : ℂ)⁻¹ * ∑ x : H, ξ (-(2 • x)) * (f x : ℂ) := by
    rw [realNormDft_apply, normDft_apply, AddChar.dft_apply]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hchar : (2 • ξ) (-x) = ξ (-(2 • x)) := by
      rw [AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow]
      congr 1
      abel
    rw [hchar, smul_eq_mul]
  rw [h2, hshift, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum :
      ‖∑ x : H, (ξ (-(2 • x)) * (f x : ℂ) - ξ (-(2 • x)) * (f (2 • x) : ℂ))‖ ≤
        ∑ x : H, |f x - f (2 • x)| := by
    calc ‖∑ x : H, (ξ (-(2 • x)) * (f x : ℂ) - ξ (-(2 • x)) * (f (2 • x) : ℂ))‖
        ≤ ∑ x : H, ‖ξ (-(2 • x)) * (f x : ℂ) - ξ (-(2 • x)) * (f (2 • x) : ℂ)‖ :=
            norm_sum_le _ _
      _ = ∑ x : H, |f x - f (2 • x)| := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← mul_sub, norm_mul, AddChar.norm_apply, one_mul, ← Complex.ofReal_sub,
              Complex.norm_real]
            rfl
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Iterated doubling-shift bound:
$\|\hat{f}(2^j \xi) - \hat{f}(\xi)\| \le j \delta$ whenever
$|H|^{-1} \sum_{x \in H} |f(x) - f(2x)| \le \delta$ and $|H|$ is odd. -/
theorem norm_realNormDft_two_pow_nsmul_sub_le (f : H → ℝ) (ξ : AddChar H ℂ)
    (hodd : Odd (Fintype.card H)) {δ : ℝ}
    (hdoub : (Fintype.card H : ℝ)⁻¹ * ∑ x : H, |f x - f (2 • x)| ≤ δ) (j : ℕ) :
    ‖realNormDft f ((2 ^ j) • ξ) - realNormDft f ξ‖ ≤ (j : ℝ) * δ := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hpow : (2 ^ (j + 1)) • ξ = 2 • ((2 ^ j) • ξ) := by
      rw [pow_succ', mul_smul]
    have hstep := (norm_realNormDft_two_nsmul_sub_le f ((2 ^ j) • ξ) hodd).trans hdoub
    have htri :
        ‖realNormDft f (2 • ((2 ^ j) • ξ)) - realNormDft f ξ‖ ≤
          ‖realNormDft f (2 • ((2 ^ j) • ξ)) - realNormDft f ((2 ^ j) • ξ)‖ +
            ‖realNormDft f ((2 ^ j) • ξ) - realNormDft f ξ‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [hpow]
    calc ‖realNormDft f (2 • ((2 ^ j) • ξ)) - realNormDft f ξ‖
        ≤ δ + (j : ℝ) * δ := htri.trans (add_le_add hstep ih)
      _ = ((j + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- Distinctness of `(2 ^ j) • ξ` for `0 ≤ j ≤ M` when `ξ ≠ 0` and every prime factor `p` of
`|H|` satisfies `2 ^ M < p`. -/
theorem injOn_two_pow_nsmul_of_prime_gt_pow {ξ : AddChar H ℂ} (hξ : ξ ≠ 0) {M : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → 2 ^ M < p) :
    Set.InjOn (fun j : ℕ ↦ (2 ^ j) • ξ) (Set.Iic M) := by
  suffices hlt : ∀ i j : ℕ, i < j → j ≤ M → (2 ^ i) • ξ ≠ (2 ^ j) • ξ by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hlt i j h hj)
    · rfl
    · exact absurd hij.symm (hlt j i h hi)
  intro i j hij hjM heq
  let m := addOrderOf ξ
  have hm_pos : 0 < m := addOrderOf_pos_iff.mpr (isOfFinOrder_of_finite ξ)
  have hm_ne_one : m ≠ 1 := fun hm1 ↦ hξ (AddMonoid.addOrderOf_eq_one_iff.1 hm1)
  have hm_gt_one : 1 < m := by omega
  have hm_dvd_card : m ∣ Fintype.card H := by
    rw [← AddChar.card_eq]
    exact addOrderOf_dvd_card
  let p := m.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hm_ne_one
  have hp_dvd_m : p ∣ m := Nat.minFac_dvd m
  have hp_gt : 2 ^ M < p := hprime p hp_prime (hp_dvd_m.trans hm_dvd_card)
  have hsub_nsmul : (2 ^ j - 2 ^ i) • ξ = 0 := by
    have hle : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij.le
    have hadd : (2 ^ j - 2 ^ i) • ξ + (2 ^ i) • ξ = (2 ^ j) • ξ := by
      rw [← add_smul, Nat.sub_add_cancel hle]
    rw [← heq] at hadd
    exact add_eq_right.mp hadd
  have hm_dvd_diff : m ∣ 2 ^ j - 2 ^ i := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsub_nsmul
  have hfactor : 2 ^ j - 2 ^ i = 2 ^ i * (2 ^ (j - i) - 1) := by
    have hji : j = i + (j - i) := (Nat.add_sub_cancel' hij.le).symm
    conv_lhs => rw [hji, pow_add]
    rw [Nat.mul_sub_left_distrib, mul_one]
  have hp_dvd_prod : p ∣ 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [← hfactor]
    exact hp_dvd_m.trans hm_dvd_diff
  rcases hp_prime.dvd_mul.mp hp_dvd_prod with hp2i | hp2ji
  · have hp_dvd_2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow hp2i
    have hp_le_2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp_dvd_2
    have hM_pos : 1 ≤ M := by omega
    have h2_le_pow : 2 ≤ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM_pos
    omega
  · have hji_pos : 1 ≤ j - i := by omega
    have hdiff_pos : 0 < 2 ^ (j - i) - 1 := by
      have : 2 ≤ 2 ^ (j - i) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j - i) := Nat.pow_le_pow_right (by norm_num) hji_pos
      omega
    have hp_le_diff : p ≤ 2 ^ (j - i) - 1 := Nat.le_of_dvd hdiff_pos hp2ji
    have hpow_le : 2 ^ (j - i) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- Plancherel pigeonhole Fourier-uniformity estimate parameterized by an
explicit doubling scale `M`. -/
theorem norm_realNormDft_lt_of_prime_gt_two_pow {f : H → ℝ} {ε₁ : ℝ} {M : ℕ}
    (hε_pos : 0 < ε₁) (hε_le : ε₁ ≤ 1)
    (hM_upper : 4 * (M : ℝ) * ε₁ ≤ ε₁ ^ (1 / 4 : ℝ) / 2)
    (hM_lower : 1 < (M + 1 : ℝ) * (ε₁ ^ (1 / 4 : ℝ) / 2) ^ 2)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → 2 ^ M < p)
    (hf : ∀ x, |f x| ≤ 1)
    (hdoub : (Fintype.card H : ℝ)⁻¹ * ∑ x : H, |f x - f (2 • x)| ≤ 4 * ε₁)
    {ξ : AddChar H ℂ} (hξ : ξ ≠ 0) :
    ‖realNormDft f ξ‖ < ε₁ ^ (1 / 4 : ℝ) := by
  classical
  have ht_pos : 0 < ε₁ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hε_pos _
  have ht_le : ε₁ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hε_pos.le hε_le (by norm_num)
  have hM_ge : 1 ≤ M := by
    by_contra hlt
    have hM0 : M = 0 := by omega
    rw [hM0] at hM_lower
    have hsq : (ε₁ ^ (1 / 4 : ℝ) / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have hdiv : ε₁ ^ (1 / 4 : ℝ) / 2 ≤ 1 / 2 := by linarith
      exact pow_le_pow_left₀ (by positivity) hdiv 2
    simp only [Nat.cast_zero, zero_add, one_mul] at hM_lower
    norm_num at hsq
    linarith
  have hodd : Odd (Fintype.card H) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    have hp2 := hprime 2 Nat.prime_two h2
    have h2le : 2 ≤ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM_ge
    omega
  by_contra hge
  push Not at hge
  have hstep (j : ℕ) (hj : j ≤ M) : ε₁ ^ (1 / 4 : ℝ) / 2 ≤ ‖realNormDft f ((2 ^ j) • ξ)‖ := by
    have hdiff := norm_realNormDft_two_pow_nsmul_sub_le f ξ hodd hdoub j
    have hj_le : 4 * (j : ℝ) * ε₁ ≤ 4 * (M : ℝ) * ε₁ := by
      have hjR : (j : ℝ) ≤ M := Nat.cast_le.mpr hj
      have h4j : 4 * (j : ℝ) ≤ 4 * (M : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right h4j hε_pos.le
    have hdiff' : ‖realNormDft f ((2 ^ j) • ξ) - realNormDft f ξ‖ ≤ ε₁ ^ (1 / 4 : ℝ) / 2 :=
      hdiff.trans (by linarith)
    have htri :
        ‖realNormDft f ξ‖ - ‖realNormDft f ((2 ^ j) • ξ) - realNormDft f ξ‖ ≤
          ‖realNormDft f ((2 ^ j) • ξ)‖ := by
      have hsub := norm_sub_norm_le (realNormDft f ξ) (realNormDft f ((2 ^ j) • ξ))
      rw [norm_sub_rev] at hsub
      linarith
    linarith
  have hinj : Set.InjOn (fun j : ℕ ↦ (2 ^ j) • ξ) (Finset.range (M + 1) : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    exact injOn_two_pow_nsmul_of_prime_gt_pow hξ hprime (Nat.lt_succ_iff.mp ha)
      (Nat.lt_succ_iff.mp hb) hab
  have hsum_img :
      ∑ j ∈ Finset.range (M + 1), ‖realNormDft f ((2 ^ j) • ξ)‖ ^ 2 =
        ∑ χ ∈ (Finset.range (M + 1)).image (fun j : ℕ ↦ (2 ^ j) • ξ),
          ‖realNormDft f χ‖ ^ 2 := by
    symm
    exact Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)
  have hplanch :
      ∑ χ ∈ (Finset.range (M + 1)).image (fun j : ℕ ↦ (2 ^ j) • ξ),
          ‖realNormDft f χ‖ ^ 2 ≤ 1 := by
    calc ∑ χ ∈ (Finset.range (M + 1)).image (fun j : ℕ ↦ (2 ^ j) • ξ), ‖realNormDft f χ‖ ^ 2
        ≤ ∑ χ : AddChar H ℂ, ‖realNormDft f χ‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
      _ ≤ 1 := sum_norm_realNormDft_sq_le_one hf
  have hlower :
      (M + 1 : ℝ) * (ε₁ ^ (1 / 4 : ℝ) / 2) ^ 2 ≤
        ∑ j ∈ Finset.range (M + 1), ‖realNormDft f ((2 ^ j) • ξ)‖ ^ 2 := by
    calc (M + 1 : ℝ) * (ε₁ ^ (1 / 4 : ℝ) / 2) ^ 2
        = ∑ _j ∈ Finset.range (M + 1), (ε₁ ^ (1 / 4 : ℝ) / 2) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            rfl
      _ ≤ ∑ j ∈ Finset.range (M + 1), ‖realNormDft f ((2 ^ j) • ξ)‖ ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact pow_le_pow_left₀ (by positivity) (hstep j (Nat.lt_succ_iff.mp hj)) 2
  linarith

/-- Plancherel pigeonhole Fourier-uniformity estimate for `0 < ε₁ ≤ (1 / 64)^4`
when all prime divisors of `|H|` exceed $2^{\lfloor 4 / \varepsilon_1^{1/2} \rfloor}$. -/
theorem norm_realNormDft_lt_of_doubling {f : H → ℝ} {ε₁ : ℝ}
    (hε_pos : 0 < ε₁) (hε_le : ε₁ ≤ (1 / 64 : ℝ) ^ 4)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H →
      2 ^ Nat.floor (4 / (ε₁ ^ (1 / 4 : ℝ)) ^ 2) < p)
    (hf : ∀ x, |f x| ≤ 1)
    (hdoub : (Fintype.card H : ℝ)⁻¹ * ∑ x : H, |f x - f (2 • x)| ≤ 4 * ε₁)
    {ξ : AddChar H ℂ} (hξ : ξ ≠ 0) :
    ‖realNormDft f ξ‖ < ε₁ ^ (1 / 4 : ℝ) := by
  let t : ℝ := ε₁ ^ (1 / 4 : ℝ)
  let M : ℕ := Nat.floor (4 / t ^ 2)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hε_pos _
  have ht4 : t ^ 4 = ε₁ := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le]
    norm_num
  have ht_le : t ≤ 1 / 64 := by
    have h4 : t ^ 4 ≤ (1 / 64 : ℝ) ^ 4 := by linarith
    nlinarith [sq_nonneg t, sq_nonneg (t - 1 / 64), sq_nonneg (t + 1 / 64)]
  have hε_le1 : ε₁ ≤ 1 := hε_le.trans (by norm_num)
  have hM_le : (M : ℝ) ≤ 4 / t ^ 2 := Nat.floor_le (by positivity)
  have hM_upper : 4 * (M : ℝ) * ε₁ ≤ t / 2 := by
    calc 4 * (M : ℝ) * ε₁ ≤ 4 * (4 / t ^ 2) * t ^ 4 := by
          rw [ht4]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num))
            (by positivity)
      _ = 16 * t ^ 2 := by field_simp; norm_num
      _ ≤ 16 * ((1 / 64 : ℝ) * t) := by
          have ht2 : t ^ 2 ≤ (1 / 64 : ℝ) * t := by nlinarith
          linarith
      _ ≤ t / 2 := by linarith
  have hM_lower : 1 < (M + 1 : ℝ) * (t / 2) ^ 2 := by
    have hlt : 4 / t ^ 2 < (M + 1 : ℝ) := Nat.lt_floor_add_one (4 / t ^ 2)
    have ht2_pos : 0 < (t / 2) ^ 2 := by positivity
    calc 1 = (4 / t ^ 2) * (t / 2) ^ 2 := by field_simp; norm_num
      _ < (M + 1 : ℝ) * (t / 2) ^ 2 := mul_lt_mul_of_pos_right hlt ht2_pos
  exact norm_realNormDft_lt_of_prime_gt_two_pow hε_pos hε_le1 hM_upper hM_lower hprime hf hdoub hξ

/-- Complementary Fourier-uniformity estimate for `1 - f` at nontrivial
characters `ξ ≠ 0`. -/
theorem norm_realNormDft_one_sub_lt_of_doubling {f : H → ℝ} {ε₁ : ℝ}
    (hε_pos : 0 < ε₁) (hε_le : ε₁ ≤ (1 / 64 : ℝ) ^ 4)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H →
      2 ^ Nat.floor (4 / (ε₁ ^ (1 / 4 : ℝ)) ^ 2) < p)
    (hf : ∀ x, |f x| ≤ 1)
    (hdoub : (Fintype.card H : ℝ)⁻¹ * ∑ x : H, |f x - f (2 • x)| ≤ 4 * ε₁)
    {ξ : AddChar H ℂ} (hξ : ξ ≠ 0) :
    ‖realNormDft (fun x ↦ 1 - f x) ξ‖ < ε₁ ^ (1 / 4 : ℝ) := by
  rw [realNormDft_one_sub f hξ, norm_neg]
  exact norm_realNormDft_lt_of_doubling hε_pos hε_le hprime hf hdoub hξ

end DoublingUniformity

end Papers.arxiv_1603_03068
