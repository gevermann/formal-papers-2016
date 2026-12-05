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

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_1607_03793.RiccatiProcess

/-!
# Bounded-Degree Master Equation, Conservation Laws, and Edge Balance

Complete formalization under standard Lean axioms of the conservation laws, bound-moment
invariance, evolving first moments, edge balance, and differential-difference master equation
in Section III.A of Ivan Kryven, *Emergence of the giant weak-component in directed random
graphs with arbitrary degree distributions* (`arXiv:1607.03793v1`, Physical Review E 94,
012315, 2016).

## Main results

- `Papers.arxiv_1607_03793.evolvingJointMass_nonneg`, `evolvingJointMass_eq_zero_of_lt`,
  `evolvingJointMass_zero`, `probMass_evolvingDegreePMF_zero`,
  `sum_evolvingJointMass_range`, `tsum_evolvingJointMass_deg`,
  `evolvingJointMass_le_probMass`, `tsum_evolvingJointMass_eq_one`,
  `tsum_bound_moment_evolvingJointMass`: support bounds, initial delta law, total
  probability conservation, and time-invariance of `(n_max, k_max)` moments.
- `Papers.arxiv_1607_03793.hasMoment_evolvingDegreePMF_one_zero`,
  `hasMoment_evolvingDegreePMF_zero_one`, `moment_evolvingDegreePMF_one_zero`,
  `moment_evolvingDegreePMF_zero_one`, `isEdgeBalanced_evolvingDegreePMF`: summability and
  exact identity `μ_{1,0}(t) = μ_{0,1}(t) = μ(t)`.
- `Papers.arxiv_1607_03793.hasDerivAt_evolvingJointMass`: exact differential-difference
  master equation `∂_t u = masterEqRHS ...` at every `t ≥ 0`.

## Source correspondence

- `GWC.tex` lines 272-292 (`eq:mu0011`, `eq:mu1100`, `eq:0moment`): support bounds,
  bound-moment time invariance, probability conservation, and edge balance.
- `GWC.tex` lines 298-308 (`eq:balance`): differential-difference master equation and
  initial delta condition.
-/

public section

namespace Papers.arxiv_1607_03793

open scoped ENNReal NNReal
open Filter Topology

/-! ### Binomial Sums and Nonnegative Double-Sum Interchange -/

private lemma sum_binom_poly (m : ℕ) (c : ℝ) :
    (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * c ^ j * (1 - c) ^ (m - j)) = 1 := by
  calc
    (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * c ^ j * (1 - c) ^ (m - j))
        = ∑ j ∈ Finset.range (m + 1), c ^ j * (1 - c) ^ (m - j) * (m.choose j : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (c + (1 - c)) ^ m := (add_pow c (1 - c) m).symm
    _ = 1 := by simp

private lemma sum_binom_first_moment (m : ℕ) (c : ℝ) :
    (∑ j ∈ Finset.range (m + 1),
      (j : ℝ) * ((m.choose j : ℝ) * c ^ j * (1 - c) ^ (m - j))) = (m : ℝ) * c := by
  rcases m with _ | m
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_add_right]
    calc
      (∑ j ∈ Finset.range (m + 1),
          ((j + 1 : ℕ) : ℝ) * (((m + 1).choose (j + 1) : ℝ) * c ^ (j + 1) * (1 - c) ^ (m - j)))
          = ∑ j ∈ Finset.range (m + 1),
              ((m + 1 : ℕ) : ℝ) * c * ((m.choose j : ℝ) * c ^ j * (1 - c) ^ (m - j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hch : ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
                ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
              norm_cast
              exact (mul_comm _ _).trans (Nat.add_one_mul_choose_eq m j).symm
            calc
              ((j + 1 : ℕ) : ℝ) * (((m + 1).choose (j + 1) : ℝ) * c ^ (j + 1) *
                  (1 - c) ^ (m - j))
                  = (((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ)) *
                      c ^ (j + 1) * (1 - c) ^ (m - j) := by ring
              _ = (((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ)) * c ^ (j + 1) *
                    (1 - c) ^ (m - j) := by rw [hch]
              _ = ((m + 1 : ℕ) : ℝ) * c * ((m.choose j : ℝ) * c ^ j * (1 - c) ^ (m - j)) := by
                    ring
      _ = ((m + 1 : ℕ) : ℝ) * c *
            (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * c ^ j * (1 - c) ^ (m - j)) := by
            rw [← Finset.mul_sum]
      _ = ((m + 1 : ℕ) : ℝ) * c := by rw [sum_binom_poly, mul_one]

private theorem tsum_swap_of_nonneg {α β : Type*} {f : α → β → ℝ}
    (hnn : ∀ a b, 0 ≤ f a b)
    (hb : ∀ a, Summable (f a))
    (ha : Summable (fun a ↦ ∑' b, f a b)) :
    Summable (fun p : α × β ↦ f p.1 p.2) ∧
      (∑' p : α × β, f p.1 p.2) = (∑' a, ∑' b, f a b) ∧
      Summable (fun b ↦ ∑' a, f a b) ∧
      (∑' b, ∑' a, f a b) = ∑' a, ∑' b, f a b := by
  have hprod : Summable (fun p : α × β ↦ f p.1 p.2) :=
    (summable_prod_of_nonneg fun p ↦ hnn p.1 p.2).mpr ⟨hb, ha⟩
  exact ⟨hprod, hprod.tsum_prod, hprod.prod_symm.prod, hprod.tsum_comm⟩

/-! ### Support Bounds, Conservation Laws, and Bound-Moment Invariance -/

/-- Nonnegativity of `evolvingJointMass P n k nMax kMax t` for `t ≥ 0` under positive
initial spot moments. -/
theorem evolvingJointMass_nonneg (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t)
    (n k nMax kMax : ℕ) :
    0 ≤ evolvingJointMass P n k nMax kMax t := by
  have ⟨hcn₀, hcn₁⟩ := inSpotFraction_bounds h₁₀ h₀₁ ht
  have ⟨hck₀, hck₁⟩ := outSpotFraction_bounds h₁₀ h₀₁ ht
  have h1 : 0 ≤ 1 - inSpotFraction P t := sub_nonneg.mpr hcn₁
  have h2 : 0 ≤ 1 - outSpotFraction P t := sub_nonneg.mpr hck₁
  have hp : 0 ≤ probMass P nMax kMax := probMass_nonneg P nMax kMax
  rw [evolvingJointMass_def]
  positivity

/-- Support guard: `evolvingJointMass` vanishes whenever `nMax < n` or `kMax < k`. -/
theorem evolvingJointMass_eq_zero_of_lt (P : PMF (ℕ × ℕ)) {n k nMax kMax : ℕ}
    (h : nMax < n ∨ kMax < k) (t : ℝ) :
    evolvingJointMass P n k nMax kMax t = 0 := by
  rw [evolvingJointMass_def]
  rcases h with hn | hk
  · simp [Nat.choose_eq_zero_of_lt hn]
  · simp [Nat.choose_eq_zero_of_lt hk]

/-- Initial condition at `t = 0`: `u(n, k, nMax, kMax, 0)` equals `probMass P nMax kMax`
at `(0, 0)` and `0` everywhere else. -/
@[simp]
theorem evolvingJointMass_zero (P : PMF (ℕ × ℕ)) (n k nMax kMax : ℕ) :
    evolvingJointMass P n k nMax kMax 0 =
      if n = 0 ∧ k = 0 then probMass P nMax kMax else 0 := by
  rw [evolvingJointMass_def, inSpotFraction_def, outSpotFraction_def, meanEdges_zero,
    zero_div, zero_div]
  rcases n with _ | n <;> rcases k with _ | k <;> simp

/-- Initial condition for the marginal evolving degree law at `t = 0`: all probability mass
is concentrated at `(0, 0)`. -/
theorem probMass_evolvingDegreePMF_zero (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) (n k : ℕ) :
    probMass (evolvingDegreePMF P h₁₀ h₀₁ (le_refl (0 : ℝ))) n k =
      if n = 0 ∧ k = 0 then 1 else 0 := by
  rw [probMass_evolvingDegreePMF]
  simp_rw [evolvingJointMass_zero]
  by_cases h : n = 0 ∧ k = 0
  · simp [h, tsum_probMass P]
  · simp [h]

private lemma sum_evolvingJointMass_sep (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (t : ℝ)
    (a b : ℕ → ℝ) :
    (∑ n ∈ Finset.range (nMax + 1), ∑ k ∈ Finset.range (kMax + 1),
      a n * b k * evolvingJointMass P n k nMax kMax t) =
      (∑ n ∈ Finset.range (nMax + 1), a n *
        ((nMax.choose n : ℝ) * inSpotFraction P t ^ n *
          (1 - inSpotFraction P t) ^ (nMax - n))) *
      (∑ k ∈ Finset.range (kMax + 1), b k *
        ((kMax.choose k : ℝ) * outSpotFraction P t ^ k *
          (1 - outSpotFraction P t) ^ (kMax - k))) *
      probMass P nMax kMax := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evolvingJointMass_def]
  ring

private lemma tsum_evolvingJointMass_sep (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (t : ℝ)
    (a b : ℕ → ℝ) :
    (∑' nk : ℕ × ℕ, a nk.1 * b nk.2 * evolvingJointMass P nk.1 nk.2 nMax kMax t) =
      (∑ n ∈ Finset.range (nMax + 1), a n *
        ((nMax.choose n : ℝ) * inSpotFraction P t ^ n *
          (1 - inSpotFraction P t) ^ (nMax - n))) *
      (∑ k ∈ Finset.range (kMax + 1), b k *
        ((kMax.choose k : ℝ) * outSpotFraction P t ^ k *
          (1 - outSpotFraction P t) ^ (kMax - k))) *
      probMass P nMax kMax := by
  rw [tsum_eq_sum (s := Finset.range (nMax + 1) ×ˢ Finset.range (kMax + 1))]
  · rw [Finset.sum_product, sum_evolvingJointMass_sep]
  · intro nk hnk
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, not_and_or, not_le] at hnk
    rw [evolvingJointMass_eq_zero_of_lt P hnk t, mul_zero]

/-- Finite marginal sum of `evolvingJointMass` over `(n, k)` equals `probMass P nMax kMax`. -/
theorem sum_evolvingJointMass_range (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.range (nMax + 1), ∑ k ∈ Finset.range (kMax + 1),
      evolvingJointMass P n k nMax kMax t) = probMass P nMax kMax := by
  have h := sum_evolvingJointMass_sep P nMax kMax t (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [h, sum_binom_poly, sum_binom_poly, one_mul, one_mul]

/-- Infinite marginal sum of `evolvingJointMass` over `(n, k) : ℕ × ℕ` equals
`probMass P nMax kMax`. -/
theorem tsum_evolvingJointMass_deg (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (t : ℝ) :
    (∑' nk : ℕ × ℕ, evolvingJointMass P nk.1 nk.2 nMax kMax t) = probMass P nMax kMax := by
  rw [tsum_eq_sum (s := Finset.range (nMax + 1) ×ˢ Finset.range (kMax + 1))]
  · rw [Finset.sum_product, sum_evolvingJointMass_range]
  · intro nk hnk
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, not_and_or, not_le] at hnk
    exact evolvingJointMass_eq_zero_of_lt P hnk t

private lemma summable_evolvingJointMass_deg (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (t : ℝ) :
    Summable (fun nk : ℕ × ℕ ↦ evolvingJointMass P nk.1 nk.2 nMax kMax t) := by
  refine summable_of_ne_finset_zero
    (s := Finset.range (nMax + 1) ×ˢ Finset.range (kMax + 1)) fun nk hnk ↦ ?_
  simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, not_and_or, not_le] at hnk
  exact evolvingJointMass_eq_zero_of_lt P hnk t

/-- Upper bound `evolvingJointMass P n k nMax kMax t ≤ probMass P nMax kMax` for `t ≥ 0`. -/
theorem evolvingJointMass_le_probMass (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t)
    (n k nMax kMax : ℕ) :
    evolvingJointMass P n k nMax kMax t ≤ probMass P nMax kMax := by
  rw [← tsum_evolvingJointMass_deg P nMax kMax t]
  exact (summable_evolvingJointMass_deg P nMax kMax t).le_tsum (n, k) fun q _ ↦
    evolvingJointMass_nonneg P h₁₀ h₀₁ ht q.1 q.2 nMax kMax

/-- Total probability conservation (`eq:0moment`): the four-dimensional joint measure
`u(n, k, nMax, kMax, t)` sums to `1` for every `t ≥ 0`. -/
theorem tsum_evolvingJointMass_eq_one (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t) :
    (∑' q : (ℕ × ℕ) × (ℕ × ℕ), evolvingJointMass P q.1.1 q.1.2 q.2.1 q.2.2 t) = 1 := by
  rw [← (Equiv.prodComm (ℕ × ℕ) (ℕ × ℕ)).tsum_eq]
  let f : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun m nk ↦ evolvingJointMass P nk.1 nk.2 m.1 m.2 t
  have hswap := tsum_swap_of_nonneg (α := ℕ × ℕ) (β := ℕ × ℕ) (f := f)
    (fun m nk ↦ evolvingJointMass_nonneg P h₁₀ h₀₁ ht nk.1 nk.2 m.1 m.2)
    (fun m ↦ summable_evolvingJointMass_deg P m.1 m.2 t)
    (by simpa only [f, tsum_evolvingJointMass_deg] using summable_probMass P)
  dsimp [Equiv.prodComm]
  change (∑' p : (ℕ × ℕ) × (ℕ × ℕ), f p.1 p.2) = 1
  rw [hswap.2.1]
  simp_rw [f, tsum_evolvingJointMass_deg]
  exact tsum_probMass P

/-- Time invariance of degree-bound moments (`eq:mu0011`): under `HasMoment P i j`, the
`(i, j)`-moment over `(nMax, kMax)` equals `moment P i j` at all `t ≥ 0`. -/
theorem tsum_bound_moment_evolvingJointMass (P : PMF (ℕ × ℕ)) {i j : ℕ}
    (hij : HasMoment P i j) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑' q : (ℕ × ℕ) × (ℕ × ℕ),
      (q.2.1 : ℝ) ^ i * (q.2.2 : ℝ) ^ j * evolvingJointMass P q.1.1 q.1.2 q.2.1 q.2.2 t) =
      moment P i j := by
  rw [← (Equiv.prodComm (ℕ × ℕ) (ℕ × ℕ)).tsum_eq]
  let f : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun m nk ↦
    (m.1 : ℝ) ^ i * (m.2 : ℝ) ^ j * evolvingJointMass P nk.1 nk.2 m.1 m.2 t
  have hrow : ∀ m : ℕ × ℕ, (∑' nk : ℕ × ℕ, f m nk) = (m.1 : ℝ) ^ i * (m.2 : ℝ) ^ j * (P m).toReal :=
    fun m ↦ by dsimp [f]; rw [tsum_mul_left, tsum_evolvingJointMass_deg, probMass_apply]
  have hswap := tsum_swap_of_nonneg (α := ℕ × ℕ) (β := ℕ × ℕ) (f := f)
    (fun m nk ↦ mul_nonneg (by positivity)
      (evolvingJointMass_nonneg P h₁₀ h₀₁ ht nk.1 nk.2 m.1 m.2))
    (fun m ↦ (summable_evolvingJointMass_deg P m.1 m.2 t).mul_left _)
    (by simp_rw [hrow]; exact hasMoment_iff.mp hij)
  dsimp [Equiv.prodComm]
  change (∑' p : (ℕ × ℕ) × (ℕ × ℕ), f p.1 p.2) = moment P i j
  rw [hswap.2.1]
  simp_rw [hrow]
  exact (moment_apply P i j).symm

/-! ### Evolving First Moments and Edge Balance -/

private lemma tsum_deg_first_in_evolvingJointMass (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (t : ℝ) :
    (∑' nk : ℕ × ℕ, (nk.1 : ℝ) ^ 1 * (nk.2 : ℝ) ^ 0 *
      evolvingJointMass P nk.1 nk.2 nMax kMax t) =
      inSpotFraction P t * ((nMax : ℝ) * probMass P nMax kMax) := by
  have h := tsum_evolvingJointMass_sep P nMax kMax t (fun n ↦ (n : ℝ)) (fun _ ↦ 1)
  simp only [pow_one, pow_zero, mul_one, one_mul] at h ⊢
  rw [h, sum_binom_first_moment, sum_binom_poly]
  ring

private lemma tsum_deg_first_out_evolvingJointMass (P : PMF (ℕ × ℕ)) (nMax kMax : ℕ) (t : ℝ) :
    (∑' nk : ℕ × ℕ, (nk.1 : ℝ) ^ 0 * (nk.2 : ℝ) ^ 1 *
      evolvingJointMass P nk.1 nk.2 nMax kMax t) =
      outSpotFraction P t * ((kMax : ℝ) * probMass P nMax kMax) := by
  have h := tsum_evolvingJointMass_sep P nMax kMax t (fun _ ↦ 1) (fun k ↦ (k : ℝ))
  simp only [pow_zero, pow_one, one_mul] at h ⊢
  rw [h, sum_binom_poly, sum_binom_first_moment]
  ring

private lemma hasMoment_and_tsum_deg (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t)
    (i j : ℕ) (g : ℕ × ℕ → ℝ)
    (hrow : ∀ m : ℕ × ℕ,
      (∑' nk : ℕ × ℕ, (nk.1 : ℝ) ^ i * (nk.2 : ℝ) ^ j *
        evolvingJointMass P nk.1 nk.2 m.1 m.2 t) = g m)
    (hg_sum : Summable g) :
    HasMoment (evolvingDegreePMF P h₁₀ h₀₁ ht) i j ∧
      moment (evolvingDegreePMF P h₁₀ h₀₁ ht) i j = ∑' m : ℕ × ℕ, g m := by
  let f : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun m nk ↦
    (nk.1 : ℝ) ^ i * (nk.2 : ℝ) ^ j * evolvingJointMass P nk.1 nk.2 m.1 m.2 t
  have hcol : ∀ nk : ℕ × ℕ,
      (nk.1 : ℝ) ^ i * (nk.2 : ℝ) ^ j * (evolvingDegreePMF P h₁₀ h₀₁ ht nk).toReal =
        ∑' m : ℕ × ℕ, f m nk := fun nk ↦ by
    dsimp [f]
    rw [← probMass_apply, probMass_evolvingDegreePMF, tsum_mul_left]
  have hswap := tsum_swap_of_nonneg (α := ℕ × ℕ) (β := ℕ × ℕ) (f := f)
    (fun m nk ↦ mul_nonneg (by positivity)
      (evolvingJointMass_nonneg P h₁₀ h₀₁ ht nk.1 nk.2 m.1 m.2))
    (fun m ↦ summable_of_ne_finset_zero
      (s := Finset.range (m.1 + 1) ×ˢ Finset.range (m.2 + 1)) fun nk hnk ↦ by
      simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, not_and_or, not_le] at hnk
      dsimp [f]
      rw [evolvingJointMass_eq_zero_of_lt P hnk t, mul_zero])
    (by simp_rw [f, hrow]; exact hg_sum)
  refine ⟨?_, ?_⟩
  · rw [hasMoment_iff]
    simp_rw [hcol]
    exact hswap.2.2.1
  · rw [moment_apply]
    simp_rw [hcol]
    rw [hswap.2.2.2]
    simp_rw [f, hrow]

private lemma first_moment_in_aux (P : PMF (ℕ × ℕ))
    (h₁₀_has : HasMoment P 1 0) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasMoment (evolvingDegreePMF P h₁₀ h₀₁ ht) 1 0 ∧
      moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 1 0 =
        meanEdges (moment P 0 1) (moment P 1 0) t := by
  have hsum : Summable (fun m : ℕ × ℕ ↦
      inSpotFraction P t * ((m.1 : ℝ) * probMass P m.1 m.2)) := by
    refine ((hasMoment_iff.mp h₁₀_has).mul_left (inSpotFraction P t)).congr fun m ↦ ?_
    rw [probMass_apply]
    ring
  have h := hasMoment_and_tsum_deg P h₁₀ h₀₁ ht 1 0
    (fun m ↦ inSpotFraction P t * ((m.1 : ℝ) * probMass P m.1 m.2))
    (fun m ↦ tsum_deg_first_in_evolvingJointMass P m.1 m.2 t) hsum
  refine ⟨h.1, h.2.trans ?_⟩
  rw [tsum_mul_left]
  have hm : (∑' m : ℕ × ℕ, (m.1 : ℝ) * probMass P m.1 m.2) = moment P 1 0 := by
    rw [moment_apply]
    refine tsum_congr fun m ↦ ?_
    rw [probMass_apply]
    ring
  rw [hm, inSpotFraction_def, div_mul_cancel₀ _ h₁₀.ne']

private lemma first_moment_out_aux (P : PMF (ℕ × ℕ))
    (h₀₁_has : HasMoment P 0 1) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasMoment (evolvingDegreePMF P h₁₀ h₀₁ ht) 0 1 ∧
      moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 0 1 =
        meanEdges (moment P 0 1) (moment P 1 0) t := by
  have hsum : Summable (fun m : ℕ × ℕ ↦
      outSpotFraction P t * ((m.2 : ℝ) * probMass P m.1 m.2)) := by
    refine ((hasMoment_iff.mp h₀₁_has).mul_left (outSpotFraction P t)).congr fun m ↦ ?_
    rw [probMass_apply]
    ring
  have h := hasMoment_and_tsum_deg P h₁₀ h₀₁ ht 0 1
    (fun m ↦ outSpotFraction P t * ((m.2 : ℝ) * probMass P m.1 m.2))
    (fun m ↦ tsum_deg_first_out_evolvingJointMass P m.1 m.2 t) hsum
  refine ⟨h.1, h.2.trans ?_⟩
  rw [tsum_mul_left]
  have hm : (∑' m : ℕ × ℕ, (m.2 : ℝ) * probMass P m.1 m.2) = moment P 0 1 := by
    rw [moment_apply]
    refine tsum_congr fun m ↦ ?_
    rw [probMass_apply]
    ring
  rw [hm, outSpotFraction_def, div_mul_cancel₀ _ h₀₁.ne']

/-- Summability of the first evolving in-degree moment `μ_{1,0}(t)` for `t ≥ 0`. -/
theorem hasMoment_evolvingDegreePMF_one_zero (P : PMF (ℕ × ℕ))
    (h₁₀_has : HasMoment P 1 0) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasMoment (evolvingDegreePMF P h₁₀ h₀₁ ht) 1 0 :=
  (first_moment_in_aux P h₁₀_has h₁₀ h₀₁ ht).1

/-- Summability of the first evolving out-degree moment `μ_{0,1}(t)` for `t ≥ 0`. -/
theorem hasMoment_evolvingDegreePMF_zero_one (P : PMF (ℕ × ℕ))
    (h₀₁_has : HasMoment P 0 1) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasMoment (evolvingDegreePMF P h₁₀ h₀₁ ht) 0 1 :=
  (first_moment_out_aux P h₀₁_has h₁₀ h₀₁ ht).1

/-- First evolving in-degree moment `μ_{1,0}(t) = meanEdges (moment P 0 1) (moment P 1 0) t`
(`eq:mu1100`). -/
theorem moment_evolvingDegreePMF_one_zero (P : PMF (ℕ × ℕ))
    (h₁₀_has : HasMoment P 1 0) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 1 0 =
      meanEdges (moment P 0 1) (moment P 1 0) t :=
  (first_moment_in_aux P h₁₀_has h₁₀ h₀₁ ht).2

/-- First evolving out-degree moment `μ_{0,1}(t) = meanEdges (moment P 0 1) (moment P 1 0) t`
(`eq:mu1100`). -/
theorem moment_evolvingDegreePMF_zero_one (P : PMF (ℕ × ℕ))
    (h₀₁_has : HasMoment P 0 1) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 0 1 =
      meanEdges (moment P 0 1) (moment P 1 0) t :=
  (first_moment_out_aux P h₀₁_has h₁₀ h₀₁ ht).2

/-- Edge balance `IsEdgeBalanced (evolvingDegreePMF P h₁₀ h₀₁ ht)` for every `t ≥ 0`,
even when the initial bound distribution satisfies `ν_{1,0} ≠ ν_{0,1}`. -/
theorem isEdgeBalanced_evolvingDegreePMF (P : PMF (ℕ × ℕ))
    (h₁₀_has : HasMoment P 1 0) (h₀₁_has : HasMoment P 0 1)
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t) :
    IsEdgeBalanced (evolvingDegreePMF P h₁₀ h₀₁ ht) := by
  rw [isEdgeBalanced_iff]
  refine ⟨hasMoment_evolvingDegreePMF_one_zero P h₁₀_has h₁₀ h₀₁ ht,
    hasMoment_evolvingDegreePMF_zero_one P h₀₁_has h₁₀ h₀₁ ht, ?_⟩
  rw [moment_evolvingDegreePMF_one_zero P h₁₀_has h₁₀ h₀₁ ht,
    moment_evolvingDegreePMF_zero_one P h₀₁_has h₁₀ h₀₁ ht]

/-! ### Differential-Difference Master Equation (`eq:balance`) -/

private def binomTerm (m j : ℕ) (c : ℝ) : ℝ :=
  (m.choose j : ℝ) * c ^ j * (1 - c) ^ (m - j)

private lemma hasDerivAt_one_sub_pow {c : ℝ → ℝ} {α t : ℝ} (r : ℕ)
    (hc : HasDerivAt c (α * (1 - c t)) t) :
    HasDerivAt (fun s ↦ (1 - c s) ^ r) (-(r : ℝ) * α * (1 - c t) ^ r) t := by
  rcases r with _ | r'
  · simpa using hasDerivAt_const t (1 : ℝ)
  · have h1mc : HasDerivAt (fun s ↦ 1 - c s) (-(α * (1 - c t))) t := hc.const_sub 1
    refine (h1mc.pow (r' + 1)).congr_deriv ?_
    push_cast
    ring

private lemma hasDerivAt_binomTerm {c : ℝ → ℝ} {α t : ℝ} (m j : ℕ)
    (hc : HasDerivAt c (α * (1 - c t)) t) :
    HasDerivAt (fun s ↦ binomTerm m j (c s))
      ((if j = 0 then 0 else ((m : ℝ) - (j : ℝ) + 1) * α * binomTerm m (j - 1) (c t)) -
        ((m : ℝ) - (j : ℝ)) * α * binomTerm m j (c t)) t := by
  rcases j with _ | i
  · simp only [↓reduceIte, Nat.cast_zero, sub_zero, zero_sub]
    have hfn : (fun s ↦ binomTerm m 0 (c s)) = fun s ↦ (1 - c s) ^ m := by
      ext s; simp [binomTerm]
    rw [hfn]
    refine (hasDerivAt_one_sub_pow m hc).congr_deriv ?_
    simp [binomTerm]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hle : i + 1 ≤ m
    · have h1 : HasDerivAt (fun s ↦ (m.choose (i + 1) : ℝ) * c s ^ (i + 1))
          ((m.choose (i + 1) : ℝ) * (((i + 1 : ℕ) : ℝ) * c t ^ i * (α * (1 - c t)))) t :=
        (hc.pow (i + 1)).const_mul (m.choose (i + 1) : ℝ)
      have h2 := hasDerivAt_one_sub_pow (m - (i + 1)) hc
      have hprod := h1.mul h2
      refine hprod.congr_deriv ?_
      have hchoose : (m.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
          (m.choose i : ℝ) * ((m - i : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq m i
      have hsub_nat : m - i = m - (i + 1) + 1 := by omega
      have hcast1 : ((m - i : ℕ) : ℝ) = (m : ℝ) - ((i + 1 : ℕ) : ℝ) + 1 := by
        have hi : i ≤ m := by omega
        rw [Nat.cast_sub hi]; push_cast; ring
      have hcast2 : ((m - (i + 1) : ℕ) : ℝ) = (m : ℝ) - ((i + 1 : ℕ) : ℝ) :=
        Nat.cast_sub hle
      dsimp [binomTerm]
      rw [hsub_nat, pow_succ, hcast2]
      calc
        (m.choose (i + 1) : ℝ) * (((i + 1 : ℕ) : ℝ) * c t ^ i * (α * (1 - c t))) *
              (1 - c t) ^ (m - (i + 1)) +
            (m.choose (i + 1) : ℝ) * c t ^ (i + 1) *
              (-((m : ℝ) - ((i + 1 : ℕ) : ℝ)) * α * (1 - c t) ^ (m - (i + 1)))
            = ((m.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) * α * c t ^ i *
                ((1 - c t) ^ (m - (i + 1)) * (1 - c t)) -
              ((m : ℝ) - ((i + 1 : ℕ) : ℝ)) * α *
                ((m.choose (i + 1) : ℝ) * c t ^ (i + 1) * (1 - c t) ^ (m - (i + 1))) := by ring
        _ = ((m : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) * α *
              ((m.choose i : ℝ) * c t ^ i * ((1 - c t) ^ (m - (i + 1)) * (1 - c t))) -
            ((m : ℝ) - ((i + 1 : ℕ) : ℝ)) * α *
              ((m.choose (i + 1) : ℝ) * c t ^ (i + 1) * (1 - c t) ^ (m - (i + 1))) := by
              rw [hchoose, hcast1]; ring
    · have hgt : m < i + 1 := Nat.lt_of_not_ge hle
      have hfn : (fun s ↦ binomTerm m (i + 1) (c s)) = fun _ ↦ 0 := by
        ext s; simp [binomTerm, Nat.choose_eq_zero_of_lt hgt]
      rw [hfn]
      refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      dsimp [binomTerm]
      rw [Nat.choose_eq_zero_of_lt hgt]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hgt2
      · have hm : m = i := Nat.succ.inj heq
        subst hm
        push_cast
        ring
      · have hgt_i : m < i := by omega
        rw [Nat.choose_eq_zero_of_lt hgt_i]
        simp

/-- Differential-difference master equation (`eq:balance`): `evolvingJointMass P n k nMax kMax`
solves `∂_t u = masterEqRHS ...` at every `t ≥ 0` and for all `(n, k, nMax, kMax) : ℕ⁴`. -/
theorem hasDerivAt_evolvingJointMass (P : PMF (ℕ × ℕ))
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t)
    (n k nMax kMax : ℕ) :
    HasDerivAt (evolvingJointMass P n k nMax kMax)
      (masterEqRHS (moment P 0 1) (moment P 1 0)
        (meanEdges (moment P 0 1) (moment P 1 0) t) nMax kMax
        (fun n' k' ↦ evolvingJointMass P n' k' nMax kMax t) n k) t := by
  have hfn : evolvingJointMass P n k nMax kMax = fun s ↦
      (binomTerm nMax n (inSpotFraction P s) *
        binomTerm kMax k (outSpotFraction P s)) * probMass P nMax kMax := by
    ext s; rw [evolvingJointMass_def]; dsimp [binomTerm]; ring
  have hdn := hasDerivAt_binomTerm nMax n (hasDerivAt_inSpotFraction P h₁₀ h₀₁ ht)
  have hdk := hasDerivAt_binomTerm kMax k (hasDerivAt_outSpotFraction P h₁₀ h₀₁ ht)
  have hd := (hdn.mul hdk).mul_const (probMass P nMax kMax)
  rw [hfn]
  refine hd.congr_deriv ?_
  rw [masterEqRHS_def]
  simp only [evolvingJointMass_def, binomTerm]
  split_ifs <;> ring

end Papers.arxiv_1607_03793
