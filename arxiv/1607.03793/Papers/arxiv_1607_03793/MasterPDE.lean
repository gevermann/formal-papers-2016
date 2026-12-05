module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, "Emergence of the giant
   weak-component in directed random graphs with arbitrary degree distributions",
   arXiv:1607.03793, https://arxiv.org/abs/1607.03793v1, DOI:
   https://doi.org/10.1103/PhysRevE.94.012315. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_1607_03793.MasterEquation

/-!
# Generating-Function PDEs, Separation of Variables, and Erratum #4

Complete formalization under standard Lean axioms of the bivariate class generating-function
PDE, global bivariate PGF composition, separation of variables, conservation constraint
`α(t) = 0`, and counterexamples to the printed PDE typos in Section III.A of Ivan Kryven,
*Emergence of the giant weak-component in directed random graphs with arbitrary degree
distributions* (`arXiv:1607.03793v1`, Physical Review E 94, 012315, 2016).

## Main results

- `Papers.arxiv_1607_03793.evolvingClassPGF`, `evolvingClassPGF_eq_sum`,
  `bivariatePGF_evolvingDegreePMF`: closed-form class generating function `U(z, w, t)`,
  equivalence with the polynomial sum of `evolvingJointMass`, and global composition
  `G(z, w, t) = G_0(1 + (z - 1) c_n(t), 1 + (w - 1) c_k(t))`.
- `Papers.arxiv_1607_03793.hasDerivAt_evolvingClassPGF_z`, `hasDerivAt_evolvingClassPGF_w`,
  `hasDerivAt_evolvingClassPGF_time`, `evolvingClassPGF_printed_pde_counterexample`: exact
  partial derivatives and repaired generating-function PDE together with a counterexample to
  the printed `k_max * z` typo.
- `Papers.arxiv_1607_03793.evolvingInFactor`, `evolvingOutFactor`,
  `evolvingClassPGF_eq_mul_factors`, `evolvingFactors_initial_and_one`,
  `hasDerivAt_evolvingInFactor_time`, `hasDerivAt_evolvingOutFactor_time`,
  `evolvingFactors_printed_pde_counterexample`, `tsum_evolvingInFactor_one`,
  `tsum_evolvingOutFactor_one`, `separation_alpha_eq_zero_of_conserved`,
  `evolvingFactors_satisfy_conserved_separation`,
  `separation_product_conservation_allows_nonzero_alpha`:
  separated factor PDEs, boundary conditions, conservation constraint `α(t) = 0`, product-gauge
  freedom, and counterexamples to the printed sign and `ν_{0,1} - μ` typos.

## Source correspondence

- `GWC.tex` lines 317-329, 345-393, 418-424 (`eq:non-linearPDE`, `eq:fg`, `eq:Usol`, `eq:u`):
  generating-function PDE, separation of variables, boundary values, and polynomial expansion.
-/

public section

namespace Papers.arxiv_1607_03793

open scoped ENNReal NNReal
open Filter Topology

/-! ### Class Generating Function and Bivariate PGF Composition -/

/-- Class generating function `U(z, w, nMax, kMax, t)` (`eq:Usol`). -/
noncomputable def evolvingClassPGF (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (z w t : ℝ) : ℝ :=
  (1 + (z - 1) * inSpotFraction P t) ^ nMax *
    (1 + (w - 1) * outSpotFraction P t) ^ kMax *
    probMass P nMax kMax

theorem evolvingClassPGF_def (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) :
    evolvingClassPGF P nMax kMax = fun z w t ↦
      (1 + (z - 1) * inSpotFraction P t) ^ nMax *
        (1 + (w - 1) * outSpotFraction P t) ^ kMax *
        probMass P nMax kMax := by rfl

@[simp]
theorem evolvingClassPGF_apply (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (z w t : ℝ) :
    evolvingClassPGF P nMax kMax z w t =
      (1 + (z - 1) * inSpotFraction P t) ^ nMax *
        (1 + (w - 1) * outSpotFraction P t) ^ kMax *
        probMass P nMax kMax := by rfl

/-- Initial value `U(z, w, nMax, kMax, 0) = P(nMax, kMax)`. -/
theorem evolvingClassPGF_zero (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (z w : ℝ) :
    evolvingClassPGF P nMax kMax z w 0 = probMass P nMax kMax := by
  rw [evolvingClassPGF_apply, inSpotFraction_def, outSpotFraction_def, meanEdges_zero]
  simp

/-- Equivalence between the closed-form product `evolvingClassPGF` (`eq:Usol`) and the
bivariate generating polynomial of `evolvingJointMass` (`eq:u`). -/
theorem evolvingClassPGF_eq_sum (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (z w t : ℝ) :
    evolvingClassPGF P nMax kMax z w t =
      ∑ n ∈ Finset.range (nMax + 1), ∑ k ∈ Finset.range (kMax + 1),
        evolvingJointMass P n k nMax kMax t * z ^ n * w ^ k := by
  have hz : (1 + (z - 1) * inSpotFraction P t) ^ nMax =
      ∑ n ∈ Finset.range (nMax + 1),
        (nMax.choose n : ℝ) * inSpotFraction P t ^ n *
          (1 - inSpotFraction P t) ^ (nMax - n) * z ^ n := by
    have h1 : 1 + (z - 1) * inSpotFraction P t =
        inSpotFraction P t * z + (1 - inSpotFraction P t) := by ring
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_pow]
    ring
  have hw : (1 + (w - 1) * outSpotFraction P t) ^ kMax =
      ∑ k ∈ Finset.range (kMax + 1),
        (kMax.choose k : ℝ) * outSpotFraction P t ^ k *
          (1 - outSpotFraction P t) ^ (kMax - k) * w ^ k := by
    have h1 : 1 + (w - 1) * outSpotFraction P t =
        outSpotFraction P t * w + (1 - outSpotFraction P t) := by ring
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  rw [evolvingClassPGF_apply, hz, hw, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evolvingJointMass_def]
  ring

private lemma tsum_swap_prod_of_nonneg {f : (ℕ × ℕ) → (ℕ × ℕ) → ℝ}
    (hnn : ∀ a b, 0 ≤ f a b)
    (hb : ∀ a, Summable (f a))
    (ha : Summable (fun a ↦ ∑' b, f a b)) :
    (∑' b, ∑' a, f a b) = ∑' a, ∑' b, f a b :=
  ((summable_prod_of_nonneg fun p ↦ hnn p.1 p.2).mpr ⟨hb, ha⟩).tsum_comm

/-- Global bivariate PGF composition: for `z, w ∈ [0, 1]` and `t ≥ 0`, the degree PGF of
`evolvingDegreePMF` equals `bivariatePGF P` evaluated at the affine spot-conversion arguments. -/
theorem bivariatePGF_evolvingDegreePMF (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t)
    {z w : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    bivariatePGF (evolvingDegreePMF P h₁₀ h₀₁ ht) z w =
      bivariatePGF P (1 + (z - 1) * inSpotFraction P t) (1 + (w - 1) * outSpotFraction P t) := by
  have ⟨hcn₀, hcn₁⟩ := inSpotFraction_bounds h₁₀ h₀₁ ht
  have ⟨hck₀, hck₁⟩ := outSpotFraction_bounds h₁₀ h₀₁ ht
  have haz₀ : 0 ≤ 1 + (z - 1) * inSpotFraction P t := by nlinarith [hz.1, hz.2]
  have haz₁ : 1 + (z - 1) * inSpotFraction P t ≤ 1 := by nlinarith [hz.1, hz.2]
  have haw₀ : 0 ≤ 1 + (w - 1) * outSpotFraction P t := by nlinarith [hw.1, hw.2]
  have haw₁ : 1 + (w - 1) * outSpotFraction P t ≤ 1 := by nlinarith [hw.1, hw.2]
  rw [bivariatePGF_apply, bivariatePGF_apply]
  let f : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun m nk ↦
    evolvingJointMass P nk.1 nk.2 m.1 m.2 t * z ^ nk.1 * w ^ nk.2
  have hcol : ∀ nk : ℕ × ℕ,
      (evolvingDegreePMF P h₁₀ h₀₁ ht nk).toReal * z ^ nk.1 * w ^ nk.2 =
        ∑' m : ℕ × ℕ, f m nk := fun nk ↦ by
    dsimp [f]
    rw [← probMass_apply, probMass_evolvingDegreePMF, ← tsum_mul_right, ← tsum_mul_right]
  simp_rw [hcol]
  have hrow : ∀ m : ℕ × ℕ,
      (∑' nk : ℕ × ℕ, f m nk) =
        (P m).toReal * (1 + (z - 1) * inSpotFraction P t) ^ m.1 *
          (1 + (w - 1) * outSpotFraction P t) ^ m.2 := fun m ↦ by
    dsimp [f]
    rw [tsum_eq_sum (s := Finset.range (m.1 + 1) ×ˢ Finset.range (m.2 + 1))]
    · rw [Finset.sum_product, ← evolvingClassPGF_eq_sum, evolvingClassPGF_apply, probMass_apply]
      ring
    · intro nk hnk
      simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff,
        not_and_or, not_le] at hnk
      rw [evolvingJointMass_eq_zero_of_lt P hnk t, zero_mul, zero_mul]
  have hrow_sum : Summable (fun m : ℕ × ℕ ↦ ∑' nk : ℕ × ℕ, f m nk) := by
    simp_rw [hrow]
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) (summable_probMass P)
    rw [probMass_apply]
    have hpz : (1 + (z - 1) * inSpotFraction P t) ^ m.1 ≤ 1 := pow_le_one₀ haz₀ haz₁
    have hpw : (1 + (w - 1) * outSpotFraction P t) ^ m.2 ≤ 1 := pow_le_one₀ haw₀ haw₁
    calc
      (P m).toReal * (1 + (z - 1) * inSpotFraction P t) ^ m.1 *
          (1 + (w - 1) * outSpotFraction P t) ^ m.2
          ≤ (P m).toReal * 1 * 1 := by gcongr
      _ = (P m).toReal := by ring
  have hcomm := tsum_swap_prod_of_nonneg (f := f)
    (fun m nk ↦ mul_nonneg (mul_nonneg
      (evolvingJointMass_nonneg P h₁₀ h₀₁ ht nk.1 nk.2 m.1 m.2)
      (pow_nonneg hz.1 _)) (pow_nonneg hw.1 _))
    (fun m ↦ summable_of_ne_finset_zero
      (s := Finset.range (m.1 + 1) ×ˢ Finset.range (m.2 + 1)) fun nk hnk ↦ by
        simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff,
          not_and_or, not_le] at hnk
        dsimp [f]
        rw [evolvingJointMass_eq_zero_of_lt P hnk t, zero_mul, zero_mul])
    hrow_sum
  change (∑' nk : ℕ × ℕ, ∑' m : ℕ × ℕ, f m nk) = _
  rw [hcomm]
  simp_rw [hrow]

/-! ### Generating-Function PDE and Erratum #4 -/

private lemma hasDerivAt_affine_pow_var (m : ℕ) (c p x : ℝ) :
    HasDerivAt (fun u ↦ (1 + (u - 1) * c) ^ m * p)
      ((m : ℝ) * c * (1 + (x - 1) * c) ^ (m - 1) * p) x := by
  rcases m with _ | m'
  · simpa using hasDerivAt_const x p
  · have haff : HasDerivAt (fun u ↦ 1 + (u - 1) * c) (1 * c) x :=
      (((hasDerivAt_id x).sub_const 1).mul_const c).const_add 1
    refine ((haff.pow (m' + 1)).mul_const p).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

private lemma hasDerivAt_affine_pow_time {c : ℝ → ℝ} {α t : ℝ} (m : ℕ) (p x : ℝ)
    (hc : HasDerivAt c (α * (1 - c t)) t) :
    HasDerivAt (fun s ↦ (1 + (x - 1) * c s) ^ m * p)
      (α * (m : ℝ) * (x - 1) * ((1 + (x - 1) * c t) ^ m * p) -
        α * x * (x - 1) * ((m : ℝ) * c t * (1 + (x - 1) * c t) ^ (m - 1) * p)) t := by
  rcases m with _ | m'
  · simpa using hasDerivAt_const t p
  · have haff : HasDerivAt (fun s ↦ 1 + (x - 1) * c s)
        ((x - 1) * (α * (1 - c t))) t :=
      (hc.const_mul (x - 1)).const_add 1
    refine ((haff.pow (m' + 1)).mul_const p).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    push_cast
    ring

/-- Partial `z`-derivative of `evolvingClassPGF`. -/
theorem hasDerivAt_evolvingClassPGF_z (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (z w t : ℝ) :
    HasDerivAt (fun z' ↦ evolvingClassPGF P nMax kMax z' w t)
      ((nMax : ℝ) * inSpotFraction P t * (1 + (z - 1) * inSpotFraction P t) ^ (nMax - 1) *
        (1 + (w - 1) * outSpotFraction P t) ^ kMax * probMass P nMax kMax) z := by
  have h := hasDerivAt_affine_pow_var nMax (inSpotFraction P t)
    ((1 + (w - 1) * outSpotFraction P t) ^ kMax * probMass P nMax kMax) z
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z' ↦ ?_)).congr_deriv (by ring)
  rw [evolvingClassPGF_apply]
  ring

/-- Partial `w`-derivative of `evolvingClassPGF`. -/
theorem hasDerivAt_evolvingClassPGF_w (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (z w t : ℝ) :
    HasDerivAt (fun w' ↦ evolvingClassPGF P nMax kMax z w' t)
      ((kMax : ℝ) * outSpotFraction P t * (1 + (z - 1) * inSpotFraction P t) ^ nMax *
        (1 + (w - 1) * outSpotFraction P t) ^ (kMax - 1) * probMass P nMax kMax) w := by
  have h := hasDerivAt_affine_pow_var kMax (outSpotFraction P t)
    ((1 + (z - 1) * inSpotFraction P t) ^ nMax * probMass P nMax kMax) w
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w' ↦ ?_)).congr_deriv (by ring)
  rw [evolvingClassPGF_apply]
  ring

/-- Repaired generating-function PDE (`eq:non-linearPDE`, with coefficient
`((nMax + kMax - nMax * z - kMax * w) * μ(t))` on `U(z, w, t)`). -/
theorem hasDerivAt_evolvingClassPGF_time (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t)
    (nMax kMax : ℕ) (z w : ℝ) :
    let ν₀₁ := moment P 0 1
    let ν₁₀ := moment P 1 0
    let μ := meanEdges ν₀₁ ν₁₀ t
    let U := evolvingClassPGF P nMax kMax z w t
    let Uz := (nMax : ℝ) * inSpotFraction P t * (1 + (z - 1) * inSpotFraction P t) ^ (nMax - 1) *
      (1 + (w - 1) * outSpotFraction P t) ^ kMax * probMass P nMax kMax
    let Uw := (kMax : ℝ) * outSpotFraction P t * (1 + (z - 1) * inSpotFraction P t) ^ nMax *
      (1 + (w - 1) * outSpotFraction P t) ^ (kMax - 1) * probMass P nMax kMax
    HasDerivAt (evolvingClassPGF P nMax kMax z w)
      (((nMax : ℝ) * (z - 1) * ν₀₁ + (kMax : ℝ) * (w - 1) * ν₁₀ +
          ((nMax : ℝ) + (kMax : ℝ) - (nMax : ℝ) * z - (kMax : ℝ) * w) * μ) * U -
        z * (z - 1) * (ν₀₁ - μ) * Uz -
        (w - 1) * w * (ν₁₀ - μ) * Uw) t := by
  intro ν₀₁ ν₁₀ μ U Uz Uw
  have hfn : evolvingClassPGF P nMax kMax z w = fun s ↦
      ((1 + (z - 1) * inSpotFraction P s) ^ nMax * (1 : ℝ)) *
        ((1 + (w - 1) * outSpotFraction P s) ^ kMax * probMass P nMax kMax) := by
    ext s
    rw [evolvingClassPGF_apply]
    ring
  have hdz := hasDerivAt_affine_pow_time nMax 1 z (hasDerivAt_inSpotFraction P h₁₀ h₀₁ ht)
  have hdw := hasDerivAt_affine_pow_time kMax (probMass P nMax kMax) w
    (hasDerivAt_outSpotFraction P h₁₀ h₀₁ ht)
  rw [hfn]
  refine (hdz.mul hdw).congr_deriv ?_
  dsimp [U, Uz, Uw, ν₀₁, ν₁₀, μ]
  rw [evolvingClassPGF_apply]
  ring

/-- Counterexample to the printed coefficient `((nMax + kMax - kMax * z - kMax * w) * μ(t))`
in `eq:non-linearPDE`: on `P = PMF.pure (2, 1)` at `(nMax, kMax) = (2, 1)`, `z = 2, w = 1, t = 1`,
the printed PDE right-hand side is strictly not a derivative of `evolvingClassPGF`. -/
theorem evolvingClassPGF_printed_pde_counterexample :
    let P : PMF (ℕ × ℕ) := PMF.pure (2, 1)
    let ν₀₁ := moment P 0 1
    let ν₁₀ := moment P 1 0
    let μ := meanEdges ν₀₁ ν₁₀ 1
    let U := evolvingClassPGF P 2 1 2 1 1
    let Uz := (2 : ℝ) * inSpotFraction P 1 * (1 + (2 - 1) * inSpotFraction P 1) ^ 1 *
      (1 + (1 - 1) * outSpotFraction P 1) ^ 1 * probMass P 2 1
    let Uw := (1 : ℝ) * outSpotFraction P 1 * (1 + (2 - 1) * inSpotFraction P 1) ^ 2 *
      (1 + (1 - 1) * outSpotFraction P 1) ^ 0 * probMass P 2 1
    ¬ HasDerivAt (evolvingClassPGF P 2 1 2 1)
      (((2 : ℝ) * (2 - 1) * ν₀₁ + (1 : ℝ) * (1 - 1) * ν₁₀ +
          ((2 : ℝ) + (1 : ℝ) - (1 : ℝ) * 2 - (1 : ℝ) * 1) * μ) * U -
        2 * (2 - 1) * (ν₀₁ - μ) * Uz -
        (1 - 1) * 1 * (ν₁₀ - μ) * Uw) 1 := by
  intro P ν₀₁ ν₁₀ μ U Uz Uw hwrong
  have h10_val : ν₁₀ = 2 := by
    dsimp [ν₁₀, P]
    rw [moment_apply, tsum_eq_single (2, 1)]
    · simp
    · intro p hp
      simp [hp]
  have h01_val : ν₀₁ = 1 := by
    dsimp [ν₀₁, P]
    rw [moment_apply, tsum_eq_single (2, 1)]
    · simp
    · intro p hp
      simp [hp]
  have hp_val : probMass P 2 1 = 1 := by
    dsimp [P]
    rw [probMass_apply]
    simp
  have h10 : 0 < ν₁₀ := by linarith
  have h01 : 0 < ν₀₁ := by linarith
  have htrue := hasDerivAt_evolvingClassPGF_time P h10 h01 (by norm_num : (0 : ℝ) ≤ 1) 2 1 2 1
  have heq := hwrong.unique htrue
  have hμ_pos : 0 < μ := by
    dsimp [μ]
    rw [h01_val, h10_val]
    exact meanEdges_pos (by norm_num) (by norm_num) (by norm_num)
  have hcn_nn : 0 ≤ inSpotFraction P 1 := (inSpotFraction_bounds h10 h01 (by norm_num)).1
  have hU_pos : 0 < U := by
    dsimp [U]
    rw [evolvingClassPGF_apply, hp_val]
    norm_num
    positivity
  dsimp [ν₀₁, ν₁₀, μ, U, Uz, Uw] at heq
  nlinarith

/-! ### Separation of Variables and Factor PDEs (`eq:fg`, `eq:Usol`) -/

/-- Separated in-degree factor `f(z, t) = (1 + (z - 1) c_n(t)) ^ nMax * p₁` (`eq:Usol`). -/
noncomputable def evolvingInFactor (P : PMF (ℕ × ℕ)) (nMax : ℕ) (p₁ z t : ℝ) : ℝ :=
  (1 + (z - 1) * inSpotFraction P t) ^ nMax * p₁

theorem evolvingInFactor_def (P : PMF (ℕ × ℕ)) (nMax : ℕ) :
    evolvingInFactor P nMax = fun p₁ z t ↦ (1 + (z - 1) * inSpotFraction P t) ^ nMax * p₁ := by
  rfl

@[simp]
theorem evolvingInFactor_apply (P : PMF (ℕ × ℕ)) (nMax : ℕ) (p₁ z t : ℝ) :
    evolvingInFactor P nMax p₁ z t = (1 + (z - 1) * inSpotFraction P t) ^ nMax * p₁ := by rfl

/-- Separated out-degree factor `g(w, t) = (1 + (w - 1) c_k(t)) ^ kMax * p₂` (`eq:Usol`). -/
noncomputable def evolvingOutFactor (P : PMF (ℕ × ℕ)) (kMax : ℕ) (p₂ w t : ℝ) : ℝ :=
  (1 + (w - 1) * outSpotFraction P t) ^ kMax * p₂

theorem evolvingOutFactor_def (P : PMF (ℕ × ℕ)) (kMax : ℕ) :
    evolvingOutFactor P kMax = fun p₂ w t ↦ (1 + (w - 1) * outSpotFraction P t) ^ kMax * p₂ := by
  rfl

@[simp]
theorem evolvingOutFactor_apply (P : PMF (ℕ × ℕ)) (kMax : ℕ) (p₂ w t : ℝ) :
    evolvingOutFactor P kMax p₂ w t = (1 + (w - 1) * outSpotFraction P t) ^ kMax * p₂ := by rfl

/-- Factorization `U(z, w, t) = f(z, t) g(w, t)` whenever `probMass P nMax kMax = p₁ * p₂`. -/
theorem evolvingClassPGF_eq_mul_factors (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ)
    {p₁ p₂ : ℝ} (hp : probMass P nMax kMax = p₁ * p₂) (z w t : ℝ) :
    evolvingClassPGF P nMax kMax z w t =
      evolvingInFactor P nMax p₁ z t * evolvingOutFactor P kMax p₂ w t := by
  rw [evolvingClassPGF_apply, evolvingInFactor_apply, evolvingOutFactor_apply, hp]
  ring

/-- Initial and boundary values `f(z, 0) = p₁`, `g(w, 0) = p₂`, `f(1, t) = p₁`,
`g(1, t) = p₂`. -/
theorem evolvingFactors_initial_and_one (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (p₁ p₂ z w t : ℝ) :
    evolvingInFactor P nMax p₁ z 0 = p₁ ∧
      evolvingOutFactor P kMax p₂ w 0 = p₂ ∧
      evolvingInFactor P nMax p₁ 1 t = p₁ ∧
      evolvingOutFactor P kMax p₂ 1 t = p₂ := by
  simp [inSpotFraction_def, outSpotFraction_def, meanEdges_zero]

/-- Repaired separated PDE for `evolvingInFactor` (`eq:fg`, with `-` sign on `B₁(z) ∂_z f`):
`∂_t f = (ν₀₁ - μ) nMax (z - 1) f - (ν₀₁ - μ) z (z - 1) ∂_z f` and explicit `∂_z f`. -/
theorem hasDerivAt_evolvingInFactor_time (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t)
    (nMax : ℕ) (p₁ z : ℝ) :
    let μ := meanEdges (moment P 0 1) (moment P 1 0) t
    let f := evolvingInFactor P nMax p₁ z t
    let fz := (nMax : ℝ) * inSpotFraction P t *
      (1 + (z - 1) * inSpotFraction P t) ^ (nMax - 1) * p₁
    HasDerivAt (fun z' ↦ evolvingInFactor P nMax p₁ z' t) fz z ∧
      HasDerivAt (evolvingInFactor P nMax p₁ z)
        ((moment P 0 1 - μ) * (nMax : ℝ) * (z - 1) * f -
          (moment P 0 1 - μ) * z * (z - 1) * fz) t := by
  refine ⟨hasDerivAt_affine_pow_var nMax (inSpotFraction P t) p₁ z, ?_⟩
  exact hasDerivAt_affine_pow_time nMax p₁ z (hasDerivAt_inSpotFraction P h₁₀ h₀₁ ht)

/-- Repaired separated PDE for `evolvingOutFactor` (`eq:fg`, with `ν₁₀ - μ` in `A₂, B₂` and
`-` sign on `B₂(w) ∂_w g`):
`∂_t g = (ν₁₀ - μ) kMax (w - 1) g - (ν₁₀ - μ) w (w - 1) ∂_w g`. -/
theorem hasDerivAt_evolvingOutFactor_time (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t)
    (kMax : ℕ) (p₂ w : ℝ) :
    let μ := meanEdges (moment P 0 1) (moment P 1 0) t
    let g := evolvingOutFactor P kMax p₂ w t
    let gw := (kMax : ℝ) * outSpotFraction P t *
      (1 + (w - 1) * outSpotFraction P t) ^ (kMax - 1) * p₂
    HasDerivAt (fun w' ↦ evolvingOutFactor P kMax p₂ w' t) gw w ∧
      HasDerivAt (evolvingOutFactor P kMax p₂ w)
        ((moment P 1 0 - μ) * (kMax : ℝ) * (w - 1) * g -
          (moment P 1 0 - μ) * w * (w - 1) * gw) t := by
  refine ⟨hasDerivAt_affine_pow_var kMax (outSpotFraction P t) p₂ w, ?_⟩
  exact hasDerivAt_affine_pow_time kMax p₂ w (hasDerivAt_outSpotFraction P h₁₀ h₀₁ ht)

/-- Counterexamples to the two printed typos in the separated PDEs (`eq:fg`):
(1) on `PMF.pure (1, 1)` at `nMax = 1, p₁ = 1, z = 2, t = 1`, the printed `+ B₁(z) ∂_z f` sign
fails; (2) on `PMF.pure (2, 1)` (`ν₁₀ ≠ ν₀₁`) at `kMax = 1, p₂ = 1, w = 0, t = 1` (where
`B₂(0) = 0`), the printed `(ν₀₁ - μ)` factor in `A₂(w)` fails. -/
theorem evolvingFactors_printed_pde_counterexample :
    (let P1 : PMF (ℕ × ℕ) := PMF.pure (1, 1)
      let μ1 := meanEdges (moment P1 0 1) (moment P1 1 0) 1
      let f := evolvingInFactor P1 1 1 2 1
      let fz := (1 : ℝ) * inSpotFraction P1 1 * (1 + (2 - 1) * inSpotFraction P1 1) ^ 0 * 1
      ¬ HasDerivAt (evolvingInFactor P1 1 1 2)
        ((moment P1 0 1 - μ1) * 1 * (2 - 1) * f +
          (moment P1 0 1 - μ1) * 2 * (2 - 1) * fz) 1) ∧
    (let P2 : PMF (ℕ × ℕ) := PMF.pure (2, 1)
      let μ2 := meanEdges (moment P2 0 1) (moment P2 1 0) 1
      let g := evolvingOutFactor P2 1 1 0 1
      ¬ HasDerivAt (evolvingOutFactor P2 1 1 0)
        ((moment P2 0 1 - μ2) * 1 * (0 - 1) * g) 1) := by
  constructor
  · intro P1 μ1 f fz hwrong
    have h10 : moment P1 1 0 = 1 := by
      dsimp [P1]
      rw [moment_apply, tsum_eq_single (1, 1)]
      · simp
      · intro p hp
        simp [hp]
    have h01 : moment P1 0 1 = 1 := by
      dsimp [P1]
      rw [moment_apply, tsum_eq_single (1, 1)]
      · simp
      · intro p hp
        simp [hp]
    have htrue := (hasDerivAt_evolvingInFactor_time P1 (by linarith) (by linarith)
      (by norm_num : (0 : ℝ) ≤ 1) 1 1 2).2
    have heq := hwrong.unique htrue
    have hμ1 : meanEdges 1 1 1 = 1 / 2 := by
      rw [meanEdges_def]
      norm_num
    have hcn1 : inSpotFraction P1 1 = 1 / 2 := by
      rw [inSpotFraction_def, h01, h10, hμ1]
      norm_num
    dsimp [μ1, f, fz] at heq
    rw [evolvingInFactor_apply, h01, h10, hμ1, hcn1] at heq
    norm_num at heq
  · intro P2 μ2 g hwrong
    have h10 : moment P2 1 0 = 2 := by
      dsimp [P2]
      rw [moment_apply, tsum_eq_single (2, 1)]
      · simp
      · intro p hp
        simp [hp]
    have h01 : moment P2 0 1 = 1 := by
      dsimp [P2]
      rw [moment_apply, tsum_eq_single (2, 1)]
      · simp
      · intro p hp
        simp [hp]
    have htrue := (hasDerivAt_evolvingOutFactor_time P2 (by linarith) (by linarith)
      (by norm_num : (0 : ℝ) ≤ 1) 1 1 0).2
    have heq := hwrong.unique htrue
    have hμ2_lt : meanEdges 1 2 1 < 1 :=
      (meanEdges_lt_min (by norm_num) (by norm_num) (by norm_num)).trans_le (by norm_num)
    have hg_pos : 0 < evolvingOutFactor P2 1 1 0 1 := by
      rw [evolvingOutFactor_apply, outSpotFraction_def, h01, h10]
      linarith
    dsimp [μ2, g] at heq
    rw [h01, h10] at heq
    simp only [Nat.cast_one] at heq
    nlinarith

/-- Total probability conservation of `evolvingInFactor` evaluated at `z = 1`
(`GWC.tex:363-370`). -/
theorem tsum_evolvingInFactor_one (P : PMF (ℕ × ℕ)) (t : ℝ) :
    (∑' m : ℕ × ℕ, evolvingInFactor P m.1 (probMass P m.1 m.2) 1 t) = 1 := by
  have h : (fun m : ℕ × ℕ ↦ evolvingInFactor P m.1 (probMass P m.1 m.2) 1 t) =
      fun m ↦ probMass P m.1 m.2 := by
    ext m
    exact (evolvingFactors_initial_and_one P m.1 m.2 (probMass P m.1 m.2) 1 1 1 t).2.2.1
  rw [h]
  exact tsum_probMass P

/-- Total probability conservation of `evolvingOutFactor` evaluated at `w = 1`
(`GWC.tex:363-370`). -/
theorem tsum_evolvingOutFactor_one (P : PMF (ℕ × ℕ)) (t : ℝ) :
    (∑' m : ℕ × ℕ, evolvingOutFactor P m.2 (probMass P m.1 m.2) 1 t) = 1 := by
  have h : (fun m : ℕ × ℕ ↦ evolvingOutFactor P m.2 (probMass P m.1 m.2) 1 t) =
      fun m ↦ probMass P m.1 m.2 := by
    ext m
    exact (evolvingFactors_initial_and_one P m.1 m.2 1 (probMass P m.1 m.2) 1 1 t).2.2.2
  rw [h]
  exact tsum_probMass P

/-- Separating variables in `eq:non-linearPDE` (`GWC.tex:345-370`) via `U = f g`: for any
differentiable factor families `f, g : ℕ → ℕ → ℝ → ℝ → ℝ` solving the repaired separated PDEs
(`eq:fg` with `-(α t) * f` and `+(α t) * g`) on a neighborhood of `t > 0`, conservation of a
nonzero individual factor total (`∑' m, f m.1 m.2 1 s = C ≠ 0` or `∑' m, g m.1 m.2 1 s = C ≠ 0`)
forces `α t = 0`. -/
theorem separation_alpha_eq_zero_of_conserved (P : PMF (ℕ × ℕ))
    (f g : ℕ → ℕ → ℝ → ℝ → ℝ) (α : ℝ → ℝ) {C : ℝ} (hC : C ≠ 0)
    {u : ℕ × ℕ → ℝ} (hu : Summable u) {t : ℝ} (ht : 0 < t)
    (hfg :
      ((∀ (m : ℕ × ℕ) (z s : ℝ), s ∈ Set.Ioo (t / 2) (t + 1) →
          ∃ fz ft,
            HasDerivAt (fun z' ↦ f m.1 m.2 z' s) fz z ∧
            HasDerivAt (fun s' ↦ f m.1 m.2 z s') ft s ∧
            (moment P 0 1 - meanEdges (moment P 0 1) (moment P 1 0) s) *
                (m.1 : ℝ) * (z - 1) * f m.1 m.2 z s -
              (moment P 0 1 - meanEdges (moment P 0 1) (moment P 1 0) s) *
                z * (z - 1) * fz -
              ft = α s * f m.1 m.2 z s) ∧
        Summable (fun m : ℕ × ℕ ↦ f m.1 m.2 1 t) ∧
        (∀ (m : ℕ × ℕ) (s : ℝ), s ∈ Set.Ioo (t / 2) (t + 1) →
          ‖-(α s * f m.1 m.2 1 s)‖ ≤ u m) ∧
        (∀ s ∈ Set.Ioo (t / 2) (t + 1), (∑' m : ℕ × ℕ, f m.1 m.2 1 s) = C)) ∨
      ((∀ (m : ℕ × ℕ) (w s : ℝ), s ∈ Set.Ioo (t / 2) (t + 1) →
          ∃ gw gt,
            HasDerivAt (fun w' ↦ g m.1 m.2 w' s) gw w ∧
            HasDerivAt (fun s' ↦ g m.1 m.2 w s') gt s ∧
            (moment P 1 0 - meanEdges (moment P 0 1) (moment P 1 0) s) *
                (m.2 : ℝ) * (w - 1) * g m.1 m.2 w s -
              (moment P 1 0 - meanEdges (moment P 0 1) (moment P 1 0) s) *
                w * (w - 1) * gw -
              gt = -(α s * g m.1 m.2 w s)) ∧
        Summable (fun m : ℕ × ℕ ↦ g m.1 m.2 1 t) ∧
        (∀ (m : ℕ × ℕ) (s : ℝ), s ∈ Set.Ioo (t / 2) (t + 1) →
          ‖α s * g m.1 m.2 1 s‖ ≤ u m) ∧
        (∀ s ∈ Set.Ioo (t / 2) (t + 1), (∑' m : ℕ × ℕ, g m.1 m.2 1 s) = C))) :
    α t = 0 := by
  have ht_mem : t ∈ Set.Ioo (t / 2) (t + 1) := ⟨by linarith, by linarith⟩
  rcases hfg with ⟨hpde, hsum0, hbound, hcons⟩ | ⟨hpde, hsum0, hbound, hcons⟩
  · have hderiv : ∀ (m : ℕ × ℕ), ∀ s ∈ Set.Ioo (t / 2) (t + 1),
        HasDerivAt (fun s' ↦ f m.1 m.2 1 s') (-(α s * f m.1 m.2 1 s)) s := by
      intro m s hs
      obtain ⟨fz, ft, _, hft, hpde_eq⟩ := hpde m 1 s hs
      simp only [sub_self, mul_zero] at hpde_eq
      have hft_eq : ft = -(α s * f m.1 m.2 1 s) := by linarith
      exact hft_eq ▸ hft
    have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hderiv hbound ht_mem hsum0 ht_mem
    have hconst : HasDerivAt (fun s ↦ ∑' m : ℕ × ℕ, f m.1 m.2 1 s) 0 t :=
      (hasDerivAt_const t C).congr_of_eventuallyEq
        ((isOpen_Ioo.eventually_mem ht_mem).mono fun s hs ↦ hcons s hs)
    have heq : (∑' m : ℕ × ℕ, -(α t * f m.1 m.2 1 t)) = 0 := htsum.unique hconst
    rw [tsum_neg, tsum_mul_left, hcons t ht_mem, neg_eq_zero, mul_eq_zero] at heq
    exact heq.resolve_right hC
  · have hderiv : ∀ (m : ℕ × ℕ), ∀ s ∈ Set.Ioo (t / 2) (t + 1),
        HasDerivAt (fun s' ↦ g m.1 m.2 1 s') (α s * g m.1 m.2 1 s) s := by
      intro m s hs
      obtain ⟨gw, gt, _, hgt, hpde_eq⟩ := hpde m 1 s hs
      simp only [sub_self, mul_zero] at hpde_eq
      have hgt_eq : gt = α s * g m.1 m.2 1 s := by linarith
      exact hgt_eq ▸ hgt
    have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hderiv hbound ht_mem hsum0 ht_mem
    have hconst : HasDerivAt (fun s ↦ ∑' m : ℕ × ℕ, g m.1 m.2 1 s) 0 t :=
      (hasDerivAt_const t C).congr_of_eventuallyEq
        ((isOpen_Ioo.eventually_mem ht_mem).mono fun s hs ↦ hcons s hs)
    have heq : (∑' m : ℕ × ℕ, α t * g m.1 m.2 1 t) = 0 := htsum.unique hconst
    rw [tsum_mul_left, hcons t ht_mem, mul_eq_zero] at heq
    exact heq.resolve_right hC

/-- Joint non-vacuity of `separation_alpha_eq_zero_of_conserved`: the closed-form separated
factors `evolvingInFactor` and `evolvingOutFactor` satisfy both PDE conservation branches with
`α = 0` and `C = 1` for every `P : PMF (ℕ × ℕ)` with `0 < ν₁₀, ν₀₁` and every `t > 0`. -/
theorem evolvingFactors_satisfy_conserved_separation (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 < t) :
    let f : ℕ → ℕ → ℝ → ℝ → ℝ := fun nMax kMax z s ↦
      evolvingInFactor P nMax (probMass P nMax kMax) z s
    let g : ℕ → ℕ → ℝ → ℝ → ℝ := fun nMax kMax w s ↦
      evolvingOutFactor P kMax (probMass P nMax kMax) w s
    let α : ℝ → ℝ := fun _ ↦ 0
    (∀ (m : ℕ × ℕ) (z s : ℝ), s ∈ Set.Ioo (t / 2) (t + 1) →
      ∃ fz ft,
        HasDerivAt (fun z' ↦ f m.1 m.2 z' s) fz z ∧
        HasDerivAt (fun s' ↦ f m.1 m.2 z s') ft s ∧
        (moment P 0 1 - meanEdges (moment P 0 1) (moment P 1 0) s) *
            (m.1 : ℝ) * (z - 1) * f m.1 m.2 z s -
          (moment P 0 1 - meanEdges (moment P 0 1) (moment P 1 0) s) *
            z * (z - 1) * fz -
          ft = α s * f m.1 m.2 z s) ∧
    Summable (fun m : ℕ × ℕ ↦ f m.1 m.2 1 t) ∧
    (∀ (m : ℕ × ℕ) (s : ℝ), s ∈ Set.Ioo (t / 2) (t + 1) →
      ‖-(α s * f m.1 m.2 1 s)‖ ≤ (0 : ℝ)) ∧
    (∀ s ∈ Set.Ioo (t / 2) (t + 1), (∑' m : ℕ × ℕ, f m.1 m.2 1 s) = 1) ∧
    (∀ (m : ℕ × ℕ) (w s : ℝ), s ∈ Set.Ioo (t / 2) (t + 1) →
      ∃ gw gt,
        HasDerivAt (fun w' ↦ g m.1 m.2 w' s) gw w ∧
        HasDerivAt (fun s' ↦ g m.1 m.2 w s') gt s ∧
        (moment P 1 0 - meanEdges (moment P 0 1) (moment P 1 0) s) *
            (m.2 : ℝ) * (w - 1) * g m.1 m.2 w s -
          (moment P 1 0 - meanEdges (moment P 0 1) (moment P 1 0) s) *
            w * (w - 1) * gw -
          gt = -(α s * g m.1 m.2 w s)) ∧
    Summable (fun m : ℕ × ℕ ↦ g m.1 m.2 1 t) ∧
    (∀ (m : ℕ × ℕ) (s : ℝ), s ∈ Set.Ioo (t / 2) (t + 1) →
      ‖α s * g m.1 m.2 1 s‖ ≤ (0 : ℝ)) ∧
    (∀ s ∈ Set.Ioo (t / 2) (t + 1), (∑' m : ℕ × ℕ, g m.1 m.2 1 s) = 1) := by
  intro f g α
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m z s hs
    have hs0 : 0 ≤ s := le_trans (by linarith) hs.1.le
    have hd := hasDerivAt_evolvingInFactor_time P h₁₀ h₀₁ hs0 m.1 (probMass P m.1 m.2) z
    refine ⟨_, _, hd.1, hd.2, ?_⟩
    dsimp [α]
    ring
  · simpa [f, evolvingInFactor_apply] using summable_probMass P
  · intro m s _
    simp [α]
  · intro s _
    exact tsum_evolvingInFactor_one P s
  · intro m w s hs
    have hs0 : 0 ≤ s := le_trans (by linarith) hs.1.le
    have hd := hasDerivAt_evolvingOutFactor_time P h₁₀ h₀₁ hs0 m.2 (probMass P m.1 m.2) w
    refine ⟨_, _, hd.1, hd.2, ?_⟩
    dsimp [α]
    ring
  · simpa [g, evolvingOutFactor_apply] using summable_probMass P
  · intro m s _
    simp [α]
  · intro s _
    exact tsum_evolvingOutFactor_one P s

/-- Total probability conservation of the product `∑_{nMax, kMax} f(1, t) g(1, t) = 1`
(`eq:0moment`, `GWC.tex:363-370`) alone does not force `α(t) = 0`: the gauge-transformed factors
`f_α = exp(-t) f` and `g_α = exp(t) g` solve both separated PDEs `eq:fg` with constant nonzero
separation function `α(t) = 1` while keeping `f_α g_α = evolvingClassPGF` and total probability
equal to `1` for all `t ≥ 0`. -/
theorem separation_product_conservation_allows_nonzero_alpha (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) :
    let f : ℕ → ℕ → ℝ → ℝ → ℝ := fun nMax kMax z s ↦
      Real.exp (-s) * evolvingInFactor P nMax (probMass P nMax kMax) z s
    let g : ℕ → ℕ → ℝ → ℝ → ℝ := fun _ kMax w s ↦
      Real.exp s * evolvingOutFactor P kMax 1 w s
    let α : ℝ → ℝ := fun _ ↦ 1
    (∀ (m : ℕ × ℕ) (z s : ℝ), 0 ≤ s →
      ∃ fz ft,
        HasDerivAt (fun z' ↦ f m.1 m.2 z' s) fz z ∧
        HasDerivAt (fun s' ↦ f m.1 m.2 z s') ft s ∧
        (moment P 0 1 - meanEdges (moment P 0 1) (moment P 1 0) s) *
            (m.1 : ℝ) * (z - 1) * f m.1 m.2 z s -
          (moment P 0 1 - meanEdges (moment P 0 1) (moment P 1 0) s) *
            z * (z - 1) * fz -
          ft = α s * f m.1 m.2 z s) ∧
    (∀ (m : ℕ × ℕ) (w s : ℝ), 0 ≤ s →
      ∃ gw gt,
        HasDerivAt (fun w' ↦ g m.1 m.2 w' s) gw w ∧
        HasDerivAt (fun s' ↦ g m.1 m.2 w s') gt s ∧
        (moment P 1 0 - meanEdges (moment P 0 1) (moment P 1 0) s) *
            (m.2 : ℝ) * (w - 1) * g m.1 m.2 w s -
          (moment P 1 0 - meanEdges (moment P 0 1) (moment P 1 0) s) *
            w * (w - 1) * gw -
          gt = -(α s * g m.1 m.2 w s)) ∧
    (∀ (m : ℕ × ℕ) (z w s : ℝ),
      f m.1 m.2 z s * g m.1 m.2 w s = evolvingClassPGF P m.1 m.2 z w s) ∧
    (∀ s : ℝ, (∑' m : ℕ × ℕ, f m.1 m.2 1 s * g m.1 m.2 1 s) = 1) ∧
    (∀ s : ℝ, α s ≠ 0) := by
  intro f g α
  have hprod : ∀ (m : ℕ × ℕ) (z w s : ℝ),
      f m.1 m.2 z s * g m.1 m.2 w s = evolvingClassPGF P m.1 m.2 z w s := by
    intro m z w s
    dsimp [f, g]
    rw [evolvingClassPGF_eq_mul_factors P m.1 m.2 (mul_one (probMass P m.1 m.2)).symm z w s]
    calc
      Real.exp (-s) * evolvingInFactor P m.1 (probMass P m.1 m.2) z s *
          (Real.exp s * evolvingOutFactor P m.2 1 w s)
          = (Real.exp (-s) * Real.exp s) *
              (evolvingInFactor P m.1 (probMass P m.1 m.2) z s *
                evolvingOutFactor P m.2 1 w s) := by ring
      _ = evolvingInFactor P m.1 (probMass P m.1 m.2) z s *
            evolvingOutFactor P m.2 1 w s := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  refine ⟨?_, ?_, hprod, ?_, fun _ ↦ one_ne_zero⟩
  · intro m z s hs
    have hd := hasDerivAt_evolvingInFactor_time P h₁₀ h₀₁ hs m.1 (probMass P m.1 m.2) z
    have hz : HasDerivAt (fun z' ↦ f m.1 m.2 z' s) (Real.exp (-s) * _) z :=
      hd.1.const_mul (Real.exp (-s))
    have hexp : HasDerivAt (fun s' : ℝ ↦ Real.exp (-s')) (-Real.exp (-s)) s :=
      ((hasDerivAt_id s).neg.exp).congr_deriv (by simp)
    have ht : HasDerivAt (fun s' ↦ f m.1 m.2 z s') _ s := hexp.mul hd.2
    refine ⟨_, _, hz, ht, ?_⟩
    dsimp [f, α]
    ring
  · intro m w s hs
    have hd := hasDerivAt_evolvingOutFactor_time P h₁₀ h₀₁ hs m.2 1 w
    have hw : HasDerivAt (fun w' ↦ g m.1 m.2 w' s) (Real.exp s * _) w :=
      hd.1.const_mul (Real.exp s)
    have ht : HasDerivAt (fun s' ↦ g m.1 m.2 w s') _ s := (Real.hasDerivAt_exp s).mul hd.2
    refine ⟨_, _, hw, ht, ?_⟩
    dsimp [g, α]
    ring
  · intro s
    simp_rw [hprod]
    have h1 : (fun m : ℕ × ℕ ↦ evolvingClassPGF P m.1 m.2 1 1 s) =
        fun m ↦ probMass P m.1 m.2 := by
      ext m
      simp [evolvingClassPGF_apply]
    rw [h1]
    exact tsum_probMass P

end Papers.arxiv_1607_03793
