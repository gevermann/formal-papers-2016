module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Approximating
   permanents and hafnians", arXiv:1601.07518 (Discrete Analysis, 2017:2, DOI 10.19086/da.1244),
   https://arxiv.org/abs/1601.07518. Original paper copyright (c) 2017 Alexander Barvinok,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ConeAngle
public import PaperLib.LinearAlgebra.Permanent.Hafnian
public import PaperLib.LinearAlgebra.Permanent.Multidimensional

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.NormNum
import Papers.arxiv_1601_07518.ZeroFreeDisk

/-!
# Complex Zero-Free Strips for Permanents, Hafnians, and Tensor Permanents

This module formalizes Barvinok's right-angle perturbation estimates and the resulting complex
zero-free strips around the positive real axis for matrix permanents, symmetric matrix hafnians,
and multidimensional tensor permanents, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1601_07518.norm_sum_rightAngle_le`,
  `Papers.arxiv_1601_07518.ne_zero_and_angle_rightAngle_real_le`,
  `Papers.arxiv_1601_07518.ne_zero_and_angle_rightAngle_complex_le`: norm monotonicity and
  nonvanishing/angle bounds for weighted sums of complex vectors with pairwise angles at most
  $\pi / 2$.
* `Papers.arxiv_1601_07518.stripTau`, `Papers.arxiv_1601_07518.stripTau_def`,
  `Papers.arxiv_1601_07518.stripTau_two`, `Papers.arxiv_1601_07518.etaStrip`,
  `Papers.arxiv_1601_07518.etaStrip_def`, `Papers.arxiv_1601_07518.stripTau_pos_and_lt`,
  `Papers.arxiv_1601_07518.etaStrip_two_three_four`: strip width parameters $\eta_d$ and
  $\tau(d, \eta)$, angle-budget identity, and exact values at $d = 2, 3, 4$.
* `Papers.arxiv_1601_07518.permanent_ne_zero_of_strip`: nonvanishing of `Matrix.permanent` for
  complex square matrices in the strip $|1 - \mathrm{Re}\, z_{ij}| \le \eta$,
  $|\mathrm{Im}\, z_{ij}| \le \tau$ ($0 \le \eta < 1$).
* `Papers.arxiv_1601_07518.hafnian_ne_zero_of_strip`: nonvanishing of `Matrix.hafnian` for
  $2n \times 2n$ symmetric complex matrices in the strip across all indices $1 \le i, j \le 2n$.
* `Papers.arxiv_1601_07518.hafnian_strip_literal_index_counterexample`: counterexample showing
  that restricting the strip condition to $1 \le i, j \le n$ fails at $n = 1$ for $I_2$.
* `Papers.arxiv_1601_07518.multiperm_ne_zero_of_strip`: nonvanishing of `Hypermatrix.permanent`
  for `d`-dimensional complex hypermatrices (`d ≥ 2`) in the strip with `0 ≤ η < η_d`.

## Source correspondence

Corresponds to `barvinok.tex` (`arXiv:1601.07518`, Discrete Analysis, 2017:2, DOI 10.19086/da.1244):

* Lemma 5.1: `norm_sum_rightAngle_le`, `ne_zero_and_angle_rightAngle_real_le`,
  `ne_zero_and_angle_rightAngle_complex_le`.
* Theorem 1.2 and Section 5.1: `stripTau`, `stripTau_two`, `stripTau_pos_and_lt`,
  `permanent_ne_zero_of_strip`.
* Theorem 2.2 and Section 5.2: `hafnian_ne_zero_of_strip`,
  `hafnian_strip_literal_index_counterexample`.
* Theorems 3.3 and 3.4, and Section 5.3: `etaStrip`,
  `etaStrip_two_three_four`, `stripTau_pos_and_lt`, `multiperm_ne_zero_of_strip`.

## Formalization notes

* In Theorem 2.2 (`barvinok.tex`, line 282), the hypotheses on the $2n \times 2n$ symmetric
  complex matrix $Z = (z_{ij})$ state $|1 - \mathrm{Re}\, z_{ij}| \le \eta$ and
  $|\mathrm{Im}\, z_{ij}| \le \tau$ for all $1 \le i, j \le n$ rather than $1 \le i, j \le 2n$.
  Under that literal index range, at $n = 1$ the $2 \times 2$ identity matrix $I_2$ satisfies the
  strip condition for $1 \le i, j \le 1$ for every $0 \le \eta < 1$, while $\mathrm{haf}\, I_2 = 0$
  (`hafnian_strip_literal_index_counterexample`). The proof in Section 5.2 requires the
  bounds for all $1 \le i, j \le 2n$, which is formalized in `hafnian_ne_zero_of_strip`.
-/

public section

namespace Papers.arxiv_1601_07518

open InnerProductGeometry
open scoped Real

/-! ### 1. Right-Angle Perturbation Estimates -/

/-- Real-weight norm monotonicity for finite families of complex numbers with pairwise angles at
most `π / 2`: if `0 ≤ α i` and `|β i| ≤ α i`, then `‖∑ i, β i * u i‖ ≤ ‖∑ i, α i * u i‖`. -/
theorem norm_sum_rightAngle_le {n : ℕ} (u : Fin n → ℂ) (α β : Fin n → ℝ)
    (hangle : ∀ i j : Fin n, angle (u i) (u j) ≤ π / 2)
    (hα : ∀ i : Fin n, 0 ≤ α i) (hβ : ∀ i : Fin n, |β i| ≤ α i) :
    ‖∑ i : Fin n, (β i : ℂ) * u i‖ ≤ ‖∑ i : Fin n, (α i : ℂ) * u i‖ :=
  Complex.norm_sum_fin_le_norm_sum_of_rightAngle u α β hangle hα hβ

/-- Nonvanishing and angle bound `2 * Real.arctan η` for real-weighted sums of nonzero complex
numbers with pairwise angles at most `π / 2` and weights within `η < 1` of `1`. -/
theorem ne_zero_and_angle_rightAngle_real_le {n : ℕ} [NeZero n] (u : Fin n → ℂ)
    (α β : Fin n → ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hu : ∀ i : Fin n, u i ≠ 0) (hangle : ∀ i j : Fin n, angle (u i) (u j) ≤ π / 2)
    (hα : ∀ i : Fin n, |1 - α i| ≤ η) (hβ : ∀ i : Fin n, |1 - β i| ≤ η) :
    (∑ i : Fin n, (α i : ℂ) * u i) ≠ 0 ∧ (∑ i : Fin n, (β i : ℂ) * u i) ≠ 0 ∧
      angle (∑ i : Fin n, (α i : ℂ) * u i) (∑ i : Fin n, (β i : ℂ) * u i) ≤
        2 * Real.arctan η :=
  Complex.ne_zero_and_angle_fin_le_two_arctan_of_rightAngle u α β hη0 hη1 hu hangle hα hβ

/-- Nonvanishing and angle bound `2 * Real.arctan η + 2 * Real.arcsin (τ / (1 - η))` for
complex-weighted sums of nonzero complex numbers with pairwise angles at most `π / 2` whose
weights satisfy `|1 - Re| ≤ η < 1` and `|Im| ≤ τ < 1 - η`. -/
theorem ne_zero_and_angle_rightAngle_complex_le {n : ℕ} [NeZero n] (u α β : Fin n → ℂ)
    {η τ : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hτ0 : 0 ≤ τ) (hτ : τ < 1 - η)
    (hu : ∀ i : Fin n, u i ≠ 0) (hangle : ∀ i j : Fin n, angle (u i) (u j) ≤ π / 2)
    (hα_re : ∀ i : Fin n, |1 - (α i).re| ≤ η) (hβ_re : ∀ i : Fin n, |1 - (β i).re| ≤ η)
    (hα_im : ∀ i : Fin n, |(α i).im| ≤ τ) (hβ_im : ∀ i : Fin n, |(β i).im| ≤ τ) :
    (∑ i : Fin n, α i * u i) ≠ 0 ∧ (∑ i : Fin n, β i * u i) ≠ 0 ∧
      angle (∑ i : Fin n, α i * u i) (∑ i : Fin n, β i * u i) ≤
        2 * Real.arctan η + 2 * Real.arcsin (τ / (1 - η)) :=
  Complex.ne_zero_and_angle_fin_le_two_arctan_add_two_arcsin_of_rightAngle
    u α β hη0 hη1 hτ0 hτ hu hangle hα_re hβ_re hα_im hβ_im

/-! ### 2. Strip Threshold Parameters -/

/-- Imaginary-part strip radius `(1 - η) * Real.sin (π / (4 * (d - 1)) - Real.arctan η)` for
dimension `d` and real-part half-width `η`. -/
@[expose] noncomputable def stripTau (d : ℕ) (η : ℝ) : ℝ :=
  (1 - η) * Real.sin (π / (4 * ((d : ℝ) - 1)) - Real.arctan η)

/-- Definitional expansion of `stripTau`. -/
theorem stripTau_def (d : ℕ) (η : ℝ) :
    stripTau d η = (1 - η) * Real.sin (π / (4 * ((d : ℝ) - 1)) - Real.arctan η) :=
  rfl

/-- Specialization of `stripTau` to dimension `d = 2`. -/
theorem stripTau_two (η : ℝ) :
    stripTau 2 η = (1 - η) * Real.sin (π / 4 - Real.arctan η) := by
  rw [stripTau_def]
  norm_num

/-- Real-part strip threshold `Real.tan (π / (4 * (d - 1)))` for dimension `d`. -/
@[expose] noncomputable def etaStrip (d : ℕ) : ℝ :=
  Real.tan (π / (4 * ((d : ℝ) - 1)))

/-- Definitional expansion of `etaStrip`. -/
theorem etaStrip_def (d : ℕ) :
    etaStrip d = Real.tan (π / (4 * ((d : ℝ) - 1))) :=
  rfl

/-- For `2 ≤ d` and `0 ≤ η < etaStrip d`, we have `η < 1`, `0 < stripTau d η < 1 - η`, and
the perturbation angle budget equals `π / (2 * (d - 1))`. -/
theorem stripTau_pos_and_lt {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η < etaStrip d) :
    η < 1 ∧ 0 < stripTau d η ∧ stripTau d η < 1 - η ∧
      2 * Real.arctan η + 2 * Real.arcsin (stripTau d η / (1 - η)) =
        π / (2 * ((d : ℝ) - 1)) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hd_sub_ge : 1 ≤ (d : ℝ) - 1 := by linarith
  let θ : ℝ := π / (4 * ((d : ℝ) - 1))
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_le : θ ≤ π / 4 := by
    dsimp [θ]
    exact div_le_div_of_nonneg_left Real.pi_nonneg (by positivity) (by linarith)
  have hθ_lt : θ < π / 2 := by linarith [Real.pi_pos]
  have htan_le : etaStrip d ≤ 1 := by
    rw [etaStrip_def]
    nth_rw 2 [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], hθ_lt⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_le
  have hη1 : η < 1 := hη.trans_le htan_le
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
  have harctan_lt : Real.arctan η < θ := by
    rw [etaStrip_def] at hη
    have hmono := Real.arctan_strictMono hη
    rwa [Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt] at hmono
  have harctan_nonneg : 0 ≤ Real.arctan η := Real.arctan_nonneg.mpr hη0
  let φ : ℝ := θ - Real.arctan η
  have hφ_pos : 0 < φ := sub_pos.mpr harctan_lt
  have hφ_lt : φ < π / 2 := by dsimp [φ]; linarith
  have hsin_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin φ < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], hφ_lt.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hφ_lt
  have hτ_pos : 0 < stripTau d η := by
    rw [stripTau_def]
    exact mul_pos h1η_pos hsin_pos
  have hτ_lt : stripTau d η < 1 - η := by
    rw [stripTau_def]
    exact mul_lt_of_lt_one_right h1η_pos hsin_lt
  refine ⟨hη1, hτ_pos, hτ_lt, ?_⟩
  rw [stripTau_def]
  change 2 * Real.arctan η + 2 * Real.arcsin ((1 - η) * Real.sin φ / (1 - η)) =
    π / (2 * ((d : ℝ) - 1))
  rw [mul_div_cancel_left₀ _ h1η_pos.ne',
    Real.arcsin_sin (by linarith [Real.pi_pos]) hφ_lt.le]
  dsimp [φ, θ]
  field_simp
  ring

/-- Exact values of `etaStrip d` for `d = 2, 3, 4`: `etaStrip 2 = 1`, `etaStrip 3 = √2 - 1`,
and `etaStrip 4 = 2 - √3`. -/
theorem etaStrip_two_three_four :
    etaStrip 2 = 1 ∧ etaStrip 3 = Real.sqrt 2 - 1 ∧ etaStrip 4 = 2 - Real.sqrt 3 := by
  have h2 : etaStrip 2 = 1 := by
    rw [etaStrip_def, show π / (4 * (((2 : ℕ) : ℝ) - 1)) = π / 4 by norm_num,
      Real.tan_pi_div_four]
  have h3 : etaStrip 3 = Real.sqrt 2 - 1 := by
    rw [etaStrip_def, show π / (4 * (((3 : ℕ) : ℝ) - 1)) = π / 8 by norm_num]
    set t : ℝ := Real.tan (π / 8)
    have ht_pos : 0 < t := by
      rw [← Real.tan_zero]
      exact Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by positivity)
    have ht_lt : t < 1 := by
      rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    have htan_double : 1 = 2 * t / (1 - t ^ 2) := by
      have hmul := Real.tan_two_mul (x := π / 8)
      rw [show (2 : ℝ) * (π / 8) = π / 4 by ring, Real.tan_pi_div_four] at hmul
      exact hmul
    have hden_pos : 0 < 1 - t ^ 2 := by nlinarith
    have hsq : (t + 1) ^ 2 = 2 := by
      have hmul := (eq_div_iff hden_pos.ne').mp htan_double
      linarith
    have hsqrt : t + 1 = Real.sqrt 2 := by
      rw [← hsq, Real.sqrt_sq (by linarith)]
    linarith
  have h4 : etaStrip 4 = 2 - Real.sqrt 3 := by
    rw [etaStrip_def, show π / (4 * (((4 : ℕ) : ℝ) - 1)) = π / 12 by norm_num,
      show π / 12 = π / 4 - π / 6 by ring,
      Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_four,
      Real.cos_pi_div_four, Real.sin_pi_div_six, Real.cos_pi_div_six]
    have hden : Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) + Real.sqrt 2 / 2 * (1 / 2) ≠ 0 := by
      positivity
    rw [div_eq_iff hden]
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h3sq]
    ring
  exact ⟨h2, h3, h4⟩

/-! ### 3. Inductive Zero-Free Strip Estimate for Multidimensional Permanents and Permanents -/

private theorem multiperm_strip_ind {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η < etaStrip d) (m : ℕ) :
    ∀ (A B : Hypermatrix d (Fin (m + 1)) ℂ),
      (∀ idx, |1 - (A idx).re| ≤ η ∧ |(A idx).im| ≤ stripTau d η) →
      (∀ idx, |1 - (B idx).re| ≤ η ∧ |(B idx).im| ≤ stripTau d η) →
      (∃ k c, Hypermatrix.AgreeOffSlice A B k c) →
        A.permanent ≠ 0 ∧ B.permanent ≠ 0 ∧
          angle A.permanent B.permanent ≤ π / (2 * ((d : ℝ) - 1)) := by
  obtain ⟨hη1, hτ_pos, hτ_lt, hang_eq⟩ := stripTau_pos_and_lt hd hη0 hη
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by
    have : 1 ≤ d' := by omega
    exact_mod_cast this
  have hsub_eq : ((d' + 1 : ℕ) : ℝ) - 1 = (d' : ℝ) := by push_cast; ring
  rw [hsub_eq] at hang_eq ⊢
  induction m with
  | zero =>
    intro A B hA hB _
    rw [Hypermatrix.permanent_fin_one, Hypermatrix.permanent_fin_one]
    have hres := ne_zero_and_angle_rightAngle_complex_le
      (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ ↦ A fun _ ↦ 0) (fun _ ↦ B fun _ ↦ 0)
      hη0 hη1 hτ_pos.le hτ_lt (fun _ ↦ one_ne_zero)
      (fun _ _ ↦ by rw [angle_self one_ne_zero]; positivity)
      (fun _ ↦ (hA _).1) (fun _ ↦ (hB _).1) (fun _ ↦ (hA _).2) (fun _ ↦ (hB _).2)
    simpa [hang_eq] using hres
  | succ m ih =>
    intro A B hA hB ⟨k, c, hagree⟩
    let pAxis : Equiv.Perm (Fin (d' + 1)) := Equiv.swap 0 k
    let e : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 c
    let A₁ : Hypermatrix (d' + 1) (Fin (m + 2)) ℂ := fun idx ↦ A (idx ∘ pAxis)
    let B₁ : Hypermatrix (d' + 1) (Fin (m + 2)) ℂ := fun idx ↦ B (idx ∘ pAxis)
    have hagree₁ : Hypermatrix.AgreeOffSlice A₁ B₁ 0 c := by
      have hperm := hagree.comp_perm pAxis
      simpa [A₁, B₁, pAxis, Equiv.swap_apply_right] using hperm
    let A' : Hypermatrix (d' + 1) (Fin (m + 2)) ℂ :=
      fun idx ↦ A₁ (Function.update idx 0 (e (idx 0)))
    let B' : Hypermatrix (d' + 1) (Fin (m + 2)) ℂ :=
      fun idx ↦ B₁ (Function.update idx 0 (e (idx 0)))
    have hA' : ∀ idx, |1 - (A' idx).re| ≤ η ∧ |(A' idx).im| ≤ stripTau (d' + 1) η :=
      fun idx ↦ hA _
    have hB' : ∀ idx, |1 - (B' idx).re| ≤ η ∧ |(B' idx).im| ≤ stripTau (d' + 1) η :=
      fun idx ↦ hB _
    have hagree' : Hypermatrix.AgreeOffSlice A' B' 0 0 := by
      rw [Hypermatrix.agreeOffSlice_iff]
      intro idx hidx
      apply hagree₁
      simp only [Function.update_self, e]
      intro heq
      exact hidx ((Equiv.swap 0 c).injective (heq.trans (Equiv.swap_apply_left 0 c).symm))
    have hpermA : A'.permanent = A.permanent :=
      (Hypermatrix.permanent_comp_update_perm A₁ 0 e).trans
        (Hypermatrix.permanent_eq_of_perm_coords A pAxis)
    have hpermB : B'.permanent = B.permanent :=
      (Hypermatrix.permanent_comp_update_perm B₁ 0 e).trans
        (Hypermatrix.permanent_eq_of_perm_coords B pAxis)
    rw [← hpermA, ← hpermB]
    have hB'_minor : ∀ tail : Fin d' → Fin (m + 2),
        Hypermatrix.tensorMinor B' (Fin.cons 0 tail) =
          Hypermatrix.tensorMinor A' (Fin.cons 0 tail) := by
      intro tail
      funext v
      rw [Hypermatrix.tensorMinor_apply, Hypermatrix.tensorMinor_apply]
      refine (hagree' _ ?_).symm
      simp
    rw [Hypermatrix.permanent_succ_eq_sum_cons_zero_tensorMinor A',
      Hypermatrix.permanent_succ_eq_sum_cons_zero_tensorMinor B']
    have hB'_sum :
        (∑ tail : Fin d' → Fin (m + 2),
            B' (Fin.cons 0 tail) *
              (Hypermatrix.tensorMinor B' (Fin.cons 0 tail)).permanent) =
          ∑ tail : Fin d' → Fin (m + 2),
            B' (Fin.cons 0 tail) *
              (Hypermatrix.tensorMinor A' (Fin.cons 0 tail)).permanent := by
      refine Finset.sum_congr rfl fun tail _ ↦ ?_
      rw [hB'_minor tail]
    rw [hB'_sum]
    have hminor_strip : ∀ p : Fin (d' + 1) → Fin (m + 2),
        ∀ v, |1 - (Hypermatrix.tensorMinor A' p v).re| ≤ η ∧
          |(Hypermatrix.tensorMinor A' p v).im| ≤ stripTau (d' + 1) η := by
      intro p v
      rw [Hypermatrix.tensorMinor_apply]
      exact hA' _
    have hminor_ne : ∀ p : Fin (d' + 1) → Fin (m + 2),
        (Hypermatrix.tensorMinor A' p).permanent ≠ 0 := by
      intro p
      exact (ih (Hypermatrix.tensorMinor A' p) (Hypermatrix.tensorMinor A' p) (hminor_strip p)
        (hminor_strip p) ⟨0, 0, Hypermatrix.AgreeOffSlice.refl _ 0 0⟩).1
    have hminor_angle : ∀ tail₁ tail₂ : Fin d' → Fin (m + 2),
        angle (Hypermatrix.tensorMinor A' (Fin.cons 0 tail₁)).permanent
          (Hypermatrix.tensorMinor A' (Fin.cons 0 tail₂)).permanent ≤ π / 2 := by
      intro tail₁ tail₂
      obtain ⟨r, hr, ps, h0, hlast, _, hstep⟩ :=
        Hypermatrix.exists_chain_tensorMinor_of_eq A' (p := Fin.cons 0 tail₁)
          (q := Fin.cons 0 tail₂) (k₀ := 0) rfl
      have hchain : ∀ i : Fin (r + 1),
          angle (Hypermatrix.tensorMinor A' (ps 0)).permanent
            (Hypermatrix.tensorMinor A' (ps i)).permanent ≤
              (i : ℝ) * (π / (2 * (d' : ℝ))) := by
        intro i
        induction i using Fin.induction with
        | zero =>
          simp only [Fin.val_zero, Nat.cast_zero, zero_mul]
          rw [angle_self (hminor_ne (ps 0))]
        | succ j hj =>
          obtain ⟨k_j, _, _, _, e_j, c_j, hagree_j⟩ := hstep j
          let S : Hypermatrix (d' + 1) (Fin (m + 1)) ℂ :=
            fun idx ↦ Hypermatrix.tensorMinor A' (ps j.succ)
              (Function.update idx k_j (e_j (idx k_j)))
          have hS_strip : ∀ v, |1 - (S v).re| ≤ η ∧ |(S v).im| ≤ stripTau (d' + 1) η :=
            fun v ↦ hminor_strip (ps j.succ) _
          have hstep_ang := (ih (Hypermatrix.tensorMinor A' (ps j.castSucc)) S
            (hminor_strip (ps j.castSucc)) hS_strip ⟨k_j, c_j, hagree_j⟩).2.2
          have hS_perm :
              S.permanent = (Hypermatrix.tensorMinor A' (ps j.succ)).permanent :=
            Hypermatrix.permanent_comp_update_perm (Hypermatrix.tensorMinor A' (ps j.succ)) k_j e_j
          rw [hS_perm] at hstep_ang
          have htri := angle_le_angle_add_angle
            (Hypermatrix.tensorMinor A' (ps 0)).permanent
            (Hypermatrix.tensorMinor A' (ps j.castSucc)).permanent
            (Hypermatrix.tensorMinor A' (ps j.succ)).permanent
          calc
            angle (Hypermatrix.tensorMinor A' (ps 0)).permanent
                (Hypermatrix.tensorMinor A' (ps j.succ)).permanent
                ≤ angle (Hypermatrix.tensorMinor A' (ps 0)).permanent
                      (Hypermatrix.tensorMinor A' (ps j.castSucc)).permanent +
                    angle (Hypermatrix.tensorMinor A' (ps j.castSucc)).permanent
                      (Hypermatrix.tensorMinor A' (ps j.succ)).permanent := htri
            _ ≤ (j : ℝ) * (π / (2 * (d' : ℝ))) + π / (2 * (d' : ℝ)) := add_le_add hj hstep_ang
            _ = ((j.succ : ℕ) : ℝ) * (π / (2 * (d' : ℝ))) := by
              simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
              ring
      have hlast_bd := hchain (Fin.last r)
      rw [h0, hlast, Fin.val_last] at hlast_bd
      have hr_le : (r : ℝ) ≤ (d' : ℝ) := by exact_mod_cast (show r ≤ d' by omega)
      calc
        angle (Hypermatrix.tensorMinor A' (Fin.cons 0 tail₁)).permanent
            (Hypermatrix.tensorMinor A' (Fin.cons 0 tail₂)).permanent
            ≤ (r : ℝ) * (π / (2 * (d' : ℝ))) := hlast_bd
        _ ≤ (d' : ℝ) * (π / (2 * (d' : ℝ))) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
        _ = π / 2 := by field_simp
    let N : ℕ := Fintype.card (Fin d' → Fin (m + 2))
    have hN_pos : 0 < N := Fintype.card_pos
    have hNe : NeZero N := ⟨hN_pos.ne'⟩
    let eN : Fin N ≃ (Fin d' → Fin (m + 2)) := (Fintype.equivFin (Fin d' → Fin (m + 2))).symm
    have hres := ne_zero_and_angle_rightAngle_complex_le
      (fun i : Fin N ↦ (Hypermatrix.tensorMinor A' (Fin.cons 0 (eN i))).permanent)
      (fun i : Fin N ↦ A' (Fin.cons 0 (eN i)))
      (fun i : Fin N ↦ B' (Fin.cons 0 (eN i)))
      hη0 hη1 hτ_pos.le hτ_lt
      (fun i ↦ hminor_ne _)
      (fun i j ↦ hminor_angle _ _)
      (fun i ↦ (hA' _).1) (fun i ↦ (hB' _).1)
      (fun i ↦ (hA' _).2) (fun i ↦ (hB' _).2)
    have hsumA :
        (∑ i : Fin N, A' (Fin.cons 0 (eN i)) *
            (Hypermatrix.tensorMinor A' (Fin.cons 0 (eN i))).permanent) =
          ∑ tail : Fin d' → Fin (m + 2),
            A' (Fin.cons 0 tail) * (Hypermatrix.tensorMinor A' (Fin.cons 0 tail)).permanent :=
      Fintype.sum_equiv eN _ _ (fun _ ↦ rfl)
    have hsumB :
        (∑ i : Fin N, B' (Fin.cons 0 (eN i)) *
            (Hypermatrix.tensorMinor A' (Fin.cons 0 (eN i))).permanent) =
          ∑ tail : Fin d' → Fin (m + 2),
            B' (Fin.cons 0 tail) * (Hypermatrix.tensorMinor A' (Fin.cons 0 tail)).permanent :=
      Fintype.sum_equiv eN _ _ (fun _ ↦ rfl)
    rw [hsumA, hsumB, hang_eq] at hres
    exact hres

/-! ### 4. Theorem 1.2: Zero-Free Strip for Matrix Permanents -/

/-- Complex zero-free strip for matrix permanents: if `0 ≤ η < 1`, `τ = stripTau 2 η`, and
every entry of `Z : Matrix (Fin n) (Fin n) ℂ` satisfies `|1 - Re (Z i j)| ≤ η` and
`|Im (Z i j)| ≤ τ`, then `Z.permanent ≠ 0`. -/
theorem permanent_ne_zero_of_strip {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : ∀ i j : Fin n, |1 - (Z i j).re| ≤ η ∧ |(Z i j).im| ≤ stripTau 2 η) :
    Z.permanent ≠ 0 := by
  cases n with
  | zero =>
    rw [Matrix.permanent_isEmpty]
    exact one_ne_zero
  | succ m =>
    have hη_strip : η < etaStrip 2 := by
      rw [etaStrip_two_three_four.1]
      exact hη1
    let T : Hypermatrix 2 (Fin (m + 1)) ℂ := fun idx ↦ Z (idx 0) (idx 1)
    have hT : ∀ idx, |1 - (T idx).re| ≤ η ∧ |(T idx).im| ≤ stripTau 2 η :=
      fun idx ↦ hZ (idx 0) (idx 1)
    have hne := (multiperm_strip_ind (by decide : 2 ≤ 2) hη0 hη_strip m T T hT hT
      ⟨0, 0, Hypermatrix.AgreeOffSlice.refl T 0 0⟩).1
    rwa [Hypermatrix.permanent_fin_two] at hne

/-! ### 5. Theorem 2.2: Zero-Free Strip for Symmetric Hafnians and Literal-Index Counterexample -/

private theorem hafnian_strip_ind {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (m : ℕ) :
    ∀ (A B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ),
      A.IsSymm → B.IsSymm →
      (∀ i j, |1 - (A i j).re| ≤ η ∧ |(A i j).im| ≤ stripTau 2 η) →
      (∀ i j, |1 - (B i j).re| ≤ η ∧ |(B i j).im| ≤ stripTau 2 η) →
      (∃ k : Fin (2 * (m + 1)), ∀ i j, i ≠ k → j ≠ k → A i j = B i j) →
        A.hafnian ≠ 0 ∧ B.hafnian ≠ 0 ∧ angle A.hafnian B.hafnian ≤ π / 2 := by
  have hη_strip : η < etaStrip 2 := by
    rw [etaStrip_two_three_four.1]
    exact hη1
  obtain ⟨_, hτ_pos, hτ_lt, hang_eq⟩ := stripTau_pos_and_lt (by decide : 2 ≤ 2) hη0 hη_strip
  have hang_pi_half : 2 * Real.arctan η + 2 * Real.arcsin (stripTau 2 η / (1 - η)) = π / 2 := by
    rw [hang_eq]
    norm_num
  induction m with
  | zero =>
    intro A B hAsym hBsym hA hB _
    rw [Matrix.hafnian_fin_two A hAsym, Matrix.hafnian_fin_two B hBsym]
    have hres := ne_zero_and_angle_rightAngle_complex_le
      (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ ↦ A 0 1) (fun _ ↦ B 0 1)
      hη0 hη1 hτ_pos.le hτ_lt (fun _ ↦ one_ne_zero)
      (fun _ _ ↦ by rw [angle_self one_ne_zero]; positivity)
      (fun _ ↦ (hA 0 1).1) (fun _ ↦ (hB 0 1).1)
      (fun _ ↦ (hA 0 1).2) (fun _ ↦ (hB 0 1).2)
    simpa [hang_pi_half] using hres
  | succ m ih =>
    intro A B hAsymm hBsymm hA hB ⟨k, hagree⟩
    let σ : Equiv.Perm (Fin (2 * (m + 2))) := Equiv.swap 0 k
    let A' : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) ℂ := A.submatrix σ σ
    let B' : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) ℂ := B.submatrix σ σ
    have hA'symm : A'.IsSymm := hAsymm.submatrix σ
    have hB'symm : B'.IsSymm := hBsymm.submatrix σ
    have hA'strip : ∀ i j, |1 - (A' i j).re| ≤ η ∧ |(A' i j).im| ≤ stripTau 2 η :=
      fun i j ↦ hA (σ i) (σ j)
    have hB'strip : ∀ i j, |1 - (B' i j).re| ≤ η ∧ |(B' i j).im| ≤ stripTau 2 η :=
      fun i j ↦ hB (σ i) (σ j)
    have hhafA : A'.hafnian = A.hafnian := Matrix.hafnian_submatrix_equiv σ hAsymm
    have hhafB : B'.hafnian = B.hafnian := Matrix.hafnian_submatrix_equiv σ hBsymm
    have hagree' : ∀ i j : Fin (2 * (m + 2)), i ≠ 0 → j ≠ 0 → A' i j = B' i j := by
      intro i j hi hj
      refine hagree (σ i) (σ j) ?_ ?_
      · intro heq
        exact hi (σ.injective (heq.trans (Equiv.swap_apply_left 0 k).symm))
      · intro heq
        exact hj (σ.injective (heq.trans (Equiv.swap_apply_left 0 k).symm))
    let subA : Fin (2 * (m + 1) + 1) → Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ :=
      fun j ↦ A'.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)
    have hsubA_symm : ∀ j, (subA j).IsSymm := fun j ↦ hA'symm.submatrix _
    have hsubA_strip : ∀ j r s,
        |1 - (subA j r s).re| ≤ η ∧ |(subA j r s).im| ≤ stripTau 2 η :=
      fun j r s ↦ hA'strip _ _
    have hsubB_eq : ∀ j : Fin (2 * (m + 1) + 1),
        B'.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove) = subA j := by
      intro j
      ext r s
      exact (hagree' _ _ (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)).symm
    have hsub_ne : ∀ j : Fin (2 * (m + 1) + 1), (subA j).hafnian ≠ 0 := by
      intro j
      exact (ih (subA j) (subA j) (hsubA_symm j) (hsubA_symm j)
        (hsubA_strip j) (hsubA_strip j) ⟨0, fun _ _ _ _ ↦ rfl⟩).1
    have hsub_angle : ∀ j₁ j₂ : Fin (2 * (m + 1) + 1),
        angle (subA j₁).hafnian (subA j₂).hafnian ≤ π / 2 := by
      classical
      intro j₁ j₂
      by_cases hj : j₁ = j₂
      · subst hj
        rw [angle_self (hsub_ne j₁)]
        positivity
      · obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
        have hex : ∀ x : Fin (2 * (m + 1)),
            ∃ y : Fin (2 * (m + 1)),
              j₂.succAbove y = Equiv.swap j₁ j₂ (j₁.succAbove x) :=
          fun x ↦ Fin.exists_succAbove_eq fun heq ↦
            Fin.succAbove_ne j₁ x
              ((Equiv.swap j₁ j₂).injective
                (heq.trans (Equiv.swap_apply_left j₁ j₂).symm))
        let g : Fin (2 * (m + 1)) → Fin (2 * (m + 1)) := fun x ↦ Classical.choose (hex x)
        have hg : ∀ x, j₂.succAbove (g x) = Equiv.swap j₁ j₂ (j₁.succAbove x) :=
          fun x ↦ Classical.choose_spec (hex x)
        have hginj : Function.Injective g := fun x y hxy ↦
          Fin.succAbove_right_injective <| (Equiv.swap j₁ j₂).injective <| by
            rw [← hg x, ← hg y, hxy]
        let permSub : Equiv.Perm (Fin (2 * (m + 1))) :=
          Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
        let M₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ :=
          (subA j₂).submatrix permSub permSub
        have hM₂_symm : M₂.IsSymm := (hsubA_symm j₂).submatrix permSub
        have hM₂_strip : ∀ r s, |1 - (M₂ r s).re| ≤ η ∧ |(M₂ r s).im| ≤ stripTau 2 η :=
          fun r s ↦ hsubA_strip j₂ _ _
        have hM₂_haf : M₂.hafnian = (subA j₂).hafnian :=
          Matrix.hafnian_submatrix_equiv permSub (hsubA_symm j₂)
        have hcoord : ∀ x : Fin (2 * (m + 1)), x ≠ c →
            j₂.succAbove (permSub x) = j₁.succAbove x := by
          intro x hx
          have hne_j₂ : j₁.succAbove x ≠ j₂ := hc ▸ Fin.succAbove_right_injective.ne hx
          change j₂.succAbove (g x) = j₁.succAbove x
          rw [hg x, Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne j₁ x) hne_j₂]
        have hagree_sub : ∀ r s : Fin (2 * (m + 1)), r ≠ c → s ≠ c →
            subA j₁ r s = M₂ r s := by
          intro r s hr hs
          change A' (Fin.succ (j₁.succAbove r)) (Fin.succ (j₁.succAbove s)) =
            A' (Fin.succ (j₂.succAbove (permSub r))) (Fin.succ (j₂.succAbove (permSub s)))
          rw [hcoord r hr, hcoord s hs]
        have hang_sub := (ih (subA j₁) M₂ (hsubA_symm j₁) hM₂_symm
          (hsubA_strip j₁) hM₂_strip ⟨c, hagree_sub⟩).2.2
        rwa [hM₂_haf] at hang_sub
    rw [← hhafA, ← hhafB, hafnian_succ_eq_sum A' hA'symm, hafnian_succ_eq_sum B' hB'symm]
    have hB'_sum :
        (∑ j : Fin (2 * (m + 1) + 1),
            B' 0 j.succ *
              (B'.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).hafnian) =
          ∑ j : Fin (2 * (m + 1) + 1), B' 0 j.succ * (subA j).hafnian := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsubB_eq j]
    rw [hB'_sum]
    have hres := ne_zero_and_angle_rightAngle_complex_le
      (fun j : Fin (2 * (m + 1) + 1) ↦ (subA j).hafnian)
      (fun j ↦ A' 0 j.succ) (fun j ↦ B' 0 j.succ)
      hη0 hη1 hτ_pos.le hτ_lt hsub_ne hsub_angle
      (fun j ↦ (hA'strip 0 j.succ).1) (fun j ↦ (hB'strip 0 j.succ).1)
      (fun j ↦ (hA'strip 0 j.succ).2) (fun j ↦ (hB'strip 0 j.succ).2)
    simpa [subA, hang_pi_half] using hres

/-- Complex zero-free strip for hafnians of symmetric `2n × 2n` matrices: if `0 ≤ η < 1`,
`τ = stripTau 2 η`, `Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ` is symmetric, and every entry
`Z i j` (`0 ≤ i, j < 2 * n`) satisfies `|1 - Re (Z i j)| ≤ η` and `|Im (Z i j)| ≤ τ`, then
`Z.hafnian ≠ 0`. -/
theorem hafnian_ne_zero_of_strip {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {n : ℕ}
    (Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (hsymm : Z.IsSymm)
    (hZ : ∀ i j : Fin (2 * n), |1 - (Z i j).re| ≤ η ∧ |(Z i j).im| ≤ stripTau 2 η) :
    Z.hafnian ≠ 0 := by
  cases n with
  | zero =>
    rw [Matrix.hafnian_eq_one_of_card_eq_zero Z (by simp)]
    exact one_ne_zero
  | succ m =>
    exact (hafnian_strip_ind hη0 hη1 m Z Z hsymm hsymm hZ hZ
      ⟨0, fun _ _ _ _ ↦ rfl⟩).1

/-- Counterexample showing that restricting the strip bounds on a `2n × 2n` symmetric complex
matrix to indices `i, j < n` fails at `n = 1`: for every `0 ≤ η < 1`, the `2 × 2` identity matrix
satisfies symmetry and the strip bounds on `i, j < 1`, yet has vanishing hafnian. -/
theorem hafnian_strip_literal_index_counterexample {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    let Z : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ := 1
    Z.IsSymm ∧
      (∀ i j : Fin (2 * 1), (i : ℕ) < 1 → (j : ℕ) < 1 →
        |1 - (Z i j).re| ≤ η ∧ |(Z i j).im| ≤ stripTau 2 η) ∧
      Z.hafnian = 0 := by
  have hη_strip : η < etaStrip 2 := by
    rw [etaStrip_two_three_four.1]
    exact hη1
  have hτ_pos := (stripTau_pos_and_lt (by decide : 2 ≤ 2) hη0 hη_strip).2.1
  intro Z
  refine ⟨Matrix.isSymm_one, fun i j hi hj ↦ ?_, Matrix.hafnian_one⟩
  have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
  have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
  subst hi0 hj0
  simp only [Z, Matrix.one_apply_eq, Complex.one_re, Complex.one_im, sub_self, abs_zero]
  exact ⟨hη0, hτ_pos.le⟩

/-! ### 6. Theorem 3.4: Zero-Free Strip for Multidimensional Permanents -/

/-- Complex zero-free strip for multidimensional hypermatrix permanents: for `2 ≤ d` and
`0 ≤ η < etaStrip d`, if `τ = stripTau d η` and every entry of `Z : Hypermatrix d (Fin n) ℂ`
satisfies `|1 - Re (Z idx)| ≤ η` and `|Im (Z idx)| ≤ τ`, then `Z.permanent ≠ 0`. -/
theorem multiperm_ne_zero_of_strip {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η < etaStrip d) {n : ℕ} (Z : Hypermatrix d (Fin n) ℂ)
    (hZ : ∀ idx : Fin d → Fin n, |1 - (Z idx).re| ≤ η ∧ |(Z idx).im| ≤ stripTau d η) :
    Z.permanent ≠ 0 := by
  cases n with
  | zero =>
    rw [Hypermatrix.permanent_fin_zero]
    exact one_ne_zero
  | succ m =>
    have hk : 0 < d := by omega
    exact (multiperm_strip_ind hd hη0 hη m Z Z hZ hZ
      ⟨⟨0, hk⟩, 0, Hypermatrix.AgreeOffSlice.refl Z ⟨0, hk⟩ 0⟩).1

end Papers.arxiv_1601_07518
