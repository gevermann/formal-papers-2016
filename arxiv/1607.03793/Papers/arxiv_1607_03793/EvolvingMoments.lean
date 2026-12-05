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

public import Papers.arxiv_1607_03793.MasterEquation

/-!
# Evolving Moments of Bounded-Degree Directed Random Graphs

Exact second moments and summability under standard Lean axioms for the evolving degree
distribution `evolvingDegreePMF` of Section III.B (`GWC.tex`, lines 467-479, `eq:mom2`) in Ivan
Kryven, *Emergence of the giant weak-component in directed random graphs with arbitrary degree
distributions* (`arXiv:1607.03793v1`, Physical Review E 94, 012315, 2016).

## Main results

- `Papers.arxiv_1607_03793.meanDegree_evolvingDegreePMF`: exact evolving mean degree
  `meanDegree (evolvingDegreePMF P h₁₀ h₀₁ ht) = μ(t)` derived from `MasterEquation`.
- `Papers.arxiv_1607_03793.hasSecondMoments_evolvingDegreePMF`,
  `moment_evolvingDegreePMF_zero_two`, `moment_evolvingDegreePMF_two_zero`,
  `moment_evolvingDegreePMF_one_one`: finiteness and exact closed forms of the evolving
  second moments `μ_{0,2}(t)`, `μ_{2,0}(t)`, and `μ_{1,1}(t)` (`eq:mom2`).

## Source correspondence

- `GWC.tex` lines 290-291: edge-balance conservation `μ(t) = μ_{1,0}(t) = μ_{0,1}(t)` for `t ≥ 0`.
- `GWC.tex` lines 467-479 (`eq:mom2`): second moments `μ_{0,2}(t)`, `μ_{2,0}(t)`, and
  `μ_{1,1}(t)` in terms of `c_n(t)`, `c_k(t)`, and initial bound moments `ν_{i,j}`.
-/

public section

namespace Papers.arxiv_1607_03793

open scoped ENNReal NNReal

/-! ### Algebraic Binomial Moment Sums -/

private lemma natCast_choose_succ_eq (m n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * ((m + 1).choose (n + 1) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (m.choose n : ℝ) := by
  exact_mod_cast (Nat.mul_comm (n + 1) _).trans (Nat.add_one_mul_choose_eq m n).symm

private lemma sum_range_binomial_zero (m : ℕ) (p : ℝ) :
    (∑ n ∈ Finset.range (m + 1),
      (n : ℝ) ^ 0 * ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n))) = 1 := by
  calc
    (∑ n ∈ Finset.range (m + 1),
        (n : ℝ) ^ 0 * ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n)))
        = ∑ n ∈ Finset.range (m + 1), p ^ n * (1 - p) ^ (m - n) * (m.choose n : ℝ) :=
          Finset.sum_congr rfl fun n _ ↦ by ring
    _ = (p + (1 - p)) ^ m := (add_pow p (1 - p) m).symm
    _ = 1 := by simp

private lemma sum_range_binomial_first (m : ℕ) (p : ℝ) :
    (∑ n ∈ Finset.range (m + 1),
      (n : ℝ) ^ 1 * ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n))) = (m : ℝ) * p := by
  rcases m with _ | m
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero 0), zero_mul, add_zero]
    calc
      (∑ n ∈ Finset.range (m + 1),
          ((n + 1 : ℕ) : ℝ) ^ 1 *
            (((m + 1).choose (n + 1) : ℝ) * p ^ (n + 1) * (1 - p) ^ (m + 1 - (n + 1))))
          = ∑ n ∈ Finset.range (m + 1),
              ((m + 1 : ℕ) : ℝ) * p *
                ((n : ℝ) ^ 0 * ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n))) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Nat.add_sub_add_right, pow_one, pow_zero, one_mul]
            calc
              ((n + 1 : ℕ) : ℝ) *
                  (((m + 1).choose (n + 1) : ℝ) * p ^ (n + 1) * (1 - p) ^ (m - n))
                  = (((n + 1 : ℕ) : ℝ) * ((m + 1).choose (n + 1) : ℝ)) *
                      p ^ (n + 1) * (1 - p) ^ (m - n) := by ring
              _ = (((m + 1 : ℕ) : ℝ) * (m.choose n : ℝ)) *
                      p ^ (n + 1) * (1 - p) ^ (m - n) := by rw [natCast_choose_succ_eq]
              _ = ((m + 1 : ℕ) : ℝ) * p *
                      ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n)) := by ring
      _ = ((m + 1 : ℕ) : ℝ) * p *
            (∑ n ∈ Finset.range (m + 1),
              (n : ℝ) ^ 0 * ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n))) := by
            rw [← Finset.mul_sum]
      _ = ((m + 1 : ℕ) : ℝ) * p := by rw [sum_range_binomial_zero, mul_one]

private lemma sum_range_binomial_second (m : ℕ) (p : ℝ) :
    (∑ n ∈ Finset.range (m + 1),
      (n : ℝ) ^ 2 * ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n))) =
      (m : ℝ) * p * (1 - p) + (m : ℝ) ^ 2 * p ^ 2 := by
  rcases m with _ | m
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero 1), zero_mul, add_zero]
    calc
      (∑ n ∈ Finset.range (m + 1),
          ((n + 1 : ℕ) : ℝ) ^ 2 *
            (((m + 1).choose (n + 1) : ℝ) * p ^ (n + 1) * (1 - p) ^ (m + 1 - (n + 1))))
          = ∑ n ∈ Finset.range (m + 1),
              ((m + 1 : ℕ) : ℝ) * p *
                ((n : ℝ) ^ 1 * ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n)) +
                 (n : ℝ) ^ 0 * ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n))) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Nat.add_sub_add_right, pow_one, pow_zero]
            calc
              ((n + 1 : ℕ) : ℝ) ^ 2 *
                  (((m + 1).choose (n + 1) : ℝ) * p ^ (n + 1) * (1 - p) ^ (m - n))
                  = ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * ((m + 1).choose (n + 1) : ℝ)) *
                      p ^ (n + 1) * (1 - p) ^ (m - n) := by push_cast; ring
              _ = ((n : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) * (m.choose n : ℝ)) *
                      p ^ (n + 1) * (1 - p) ^ (m - n) := by rw [natCast_choose_succ_eq]
              _ = ((m + 1 : ℕ) : ℝ) * p *
                      ((n : ℝ) * ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n)) +
                       1 * ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n))) := by ring
      _ = ((m + 1 : ℕ) : ℝ) * p *
            ((∑ n ∈ Finset.range (m + 1),
                (n : ℝ) ^ 1 * ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n))) +
             (∑ n ∈ Finset.range (m + 1),
                (n : ℝ) ^ 0 * ((m.choose n : ℝ) * p ^ n * (1 - p) ^ (m - n)))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = ((m + 1 : ℕ) : ℝ) * p * ((m : ℝ) * p + 1) := by
            rw [sum_range_binomial_first, sum_range_binomial_zero]
      _ = ((m + 1 : ℕ) : ℝ) * p * (1 - p) + ((m + 1 : ℕ) : ℝ) ^ 2 * p ^ 2 := by
            push_cast; ring

/-! ### Tonelli Interchange and General Evolving-Moment Lemma -/

private lemma tsum_swap_nonneg_col {α β : Type*} {f : α → β → ℝ}
    (hnn : ∀ a b, 0 ≤ f a b) (ha_sum : ∀ a, Summable (f a))
    (hcol_sum : Summable (fun a ↦ ∑' b, f a b)) :
    Summable (fun b ↦ ∑' a, f a b) ∧
      (∑' b, ∑' a, f a b) = ∑' a, ∑' b, f a b := by
  let F : α → β → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal (f a b)
  have hF_row : ∀ a, (∑' b, F a b) = ENNReal.ofReal (∑' b, f a b) := fun a ↦
    (ENNReal.ofReal_tsum_of_nonneg (hnn a) (ha_sum a)).symm
  have hF_tot : (∑' a, ∑' b, F a b) = ENNReal.ofReal (∑' a, ∑' b, f a b) := by
    have h1 : (fun a ↦ ∑' b, F a b) = fun a ↦ ENNReal.ofReal (∑' b, f a b) :=
      funext hF_row
    rw [h1]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun a ↦ tsum_nonneg (hnn a)) hcol_sum).symm
  have hcomm : (∑' b, ∑' a, F a b) = ∑' a, ∑' b, F a b := tsum_comm
  have htop_ba : (∑' b, ∑' a, F a b) ≠ ⊤ := by
    rw [hcomm, hF_tot]
    exact ENNReal.ofReal_ne_top
  have htop_col : ∀ b, (∑' a, F a b) ≠ ⊤ := fun b ↦
    ne_top_of_le_ne_top htop_ba (le_tsum (fun b ↦ ∑' a, F a b) b)
  have hcol_toReal : ∀ b, (∑' a, F a b).toReal = ∑' a, f a b := fun b ↦ by
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun a ↦ ENNReal.toReal_ofReal (hnn a b)
  have hs_col : Summable (fun b ↦ ∑' a, f a b) :=
    (ENNReal.summable_toReal htop_ba).congr hcol_toReal
  refine ⟨hs_col, ?_⟩
  have hval := congrArg ENNReal.toReal hcomm
  rw [ENNReal.tsum_toReal_eq htop_col, hF_tot,
    ENNReal.toReal_ofReal (tsum_nonneg fun a ↦ tsum_nonneg (hnn a))] at hval
  rw [← hval]
  exact tsum_congr fun b ↦ (hcol_toReal b).symm

private lemma hasMoment_and_moment_evolvingDegreePMF
    {P : PMF (ℕ × ℕ)} (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) (i j : ℕ) {fi fj : ℕ → ℝ}
    (hfi : ∀ r, (∑ n ∈ Finset.range (r + 1),
      (n : ℝ) ^ i * ((r.choose n : ℝ) * inSpotFraction P t ^ n *
        (1 - inSpotFraction P t) ^ (r - n))) = fi r)
    (hfj : ∀ r, (∑ k ∈ Finset.range (r + 1),
      (k : ℝ) ^ j * ((r.choose k : ℝ) * outSpotFraction P t ^ k *
        (1 - outSpotFraction P t) ^ (r - k))) = fj r)
    (hsum : Summable (fun m : ℕ × ℕ ↦ fi m.1 * fj m.2 * (P m).toReal)) :
    HasMoment (evolvingDegreePMF P h₁₀ h₀₁ ht) i j ∧
      moment (evolvingDegreePMF P h₁₀ h₀₁ ht) i j =
        ∑' m : ℕ × ℕ, fi m.1 * fj m.2 * (P m).toReal := by
  let f : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun m q ↦
    (q.1 : ℝ) ^ i * (q.2 : ℝ) ^ j * evolvingJointMass P q.1 q.2 m.1 m.2 t
  have hnn : ∀ m q : ℕ × ℕ, 0 ≤ f m q := fun m q ↦
    mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))
      (evolvingJointMass_nonneg P h₁₀ h₀₁ ht q.1 q.2 m.1 m.2)
  have hfin_zero : ∀ m q : ℕ × ℕ,
      q ∉ Finset.range (m.1 + 1) ×ˢ Finset.range (m.2 + 1) → f m q = 0 := by
    intro m q hq
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, not_and_or, not_le] at hq
    dsimp [f]
    rw [evolvingJointMass_def]
    rcases hq with h1 | h2
    · rw [Nat.choose_eq_zero_of_lt h1]; simp
    · rw [Nat.choose_eq_zero_of_lt h2]; simp
  have hrow_sum : ∀ m : ℕ × ℕ,
      (∑' q : ℕ × ℕ, f m q) = fi m.1 * fj m.2 * (P m).toReal := fun m ↦ by
    rw [tsum_eq_sum (hfin_zero m), Finset.sum_product]
    calc
      (∑ x ∈ Finset.range (m.1 + 1), ∑ y ∈ Finset.range (m.2 + 1), f m (x, y))
          = (∑ x ∈ Finset.range (m.1 + 1),
              (x : ℝ) ^ i * ((m.1.choose x : ℝ) * inSpotFraction P t ^ x *
                (1 - inSpotFraction P t) ^ (m.1 - x))) *
            (∑ y ∈ Finset.range (m.2 + 1),
              (y : ℝ) ^ j * ((m.2.choose y : ℝ) * outSpotFraction P t ^ y *
                (1 - outSpotFraction P t) ^ (m.2 - y))) * (P m).toReal := by
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            dsimp [f]
            rw [evolvingJointMass_def, probMass_apply]
            ring
      _ = fi m.1 * fj m.2 * (P m).toReal := by rw [hfi m.1, hfj m.2]
  have hcol_sum : ∀ q : ℕ × ℕ,
      (∑' m : ℕ × ℕ, f m q) =
        (q.1 : ℝ) ^ i * (q.2 : ℝ) ^ j * (evolvingDegreePMF P h₁₀ h₀₁ ht q).toReal := fun q ↦ by
    dsimp [f]
    rw [tsum_mul_left, ← probMass_evolvingDegreePMF P h₁₀ h₀₁ ht q.1 q.2, probMass_apply]
  have ha_sum : ∀ m : ℕ × ℕ, Summable (f m) := fun m ↦
    summable_of_ne_finset_zero (hfin_zero m)
  have htot_sum : Summable (fun m : ℕ × ℕ ↦ ∑' q : ℕ × ℕ, f m q) :=
    hsum.congr fun m ↦ (hrow_sum m).symm
  have hswap := tsum_swap_nonneg_col hnn ha_sum htot_sum
  refine ⟨hasMoment_iff.mpr (hswap.1.congr hcol_sum), ?_⟩
  rw [moment_apply]
  calc
    (∑' q : ℕ × ℕ, (q.1 : ℝ) ^ i * (q.2 : ℝ) ^ j * (evolvingDegreePMF P h₁₀ h₀₁ ht q).toReal)
        = ∑' q : ℕ × ℕ, ∑' m : ℕ × ℕ, f m q := tsum_congr fun q ↦ (hcol_sum q).symm
    _ = ∑' m : ℕ × ℕ, ∑' q : ℕ × ℕ, f m q := hswap.2
    _ = ∑' m : ℕ × ℕ, fi m.1 * fj m.2 * (P m).toReal := tsum_congr hrow_sum

private lemma evolvingDegreePMF_zero_two_aux {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasMoment (evolvingDegreePMF P h₁₀ h₀₁ ht) 0 2 ∧
      moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 0 2 =
        outSpotFraction P t * moment P 0 1 - outSpotFraction P t ^ 2 * moment P 0 1 +
          outSpotFraction P t ^ 2 * moment P 0 2 := by
  have hs₁ := (hasMoment_iff.mp hP.zero_one).mul_left
    (outSpotFraction P t * (1 - outSpotFraction P t))
  have hs₂ := (hasMoment_iff.mp hP.zero_two).mul_left (outSpotFraction P t ^ 2)
  have hs : Summable (fun m : ℕ × ℕ ↦
      1 * ((m.2 : ℝ) * outSpotFraction P t * (1 - outSpotFraction P t) +
        (m.2 : ℝ) ^ 2 * outSpotFraction P t ^ 2) * (P m).toReal) :=
    (hs₁.add hs₂).congr fun _ ↦ by ring
  have hm := hasMoment_and_moment_evolvingDegreePMF h₁₀ h₀₁ ht 0 2
    (fun r ↦ sum_range_binomial_zero r _) (fun r ↦ sum_range_binomial_second r _) hs
  refine ⟨hm.1, hm.2.trans ?_⟩
  have hsplit : (∑' m : ℕ × ℕ,
      1 * ((m.2 : ℝ) * outSpotFraction P t * (1 - outSpotFraction P t) +
        (m.2 : ℝ) ^ 2 * outSpotFraction P t ^ 2) * (P m).toReal) =
      outSpotFraction P t * (1 - outSpotFraction P t) * moment P 0 1 +
        outSpotFraction P t ^ 2 * moment P 0 2 := by
    calc
      (∑' m : ℕ × ℕ,
          1 * ((m.2 : ℝ) * outSpotFraction P t * (1 - outSpotFraction P t) +
            (m.2 : ℝ) ^ 2 * outSpotFraction P t ^ 2) * (P m).toReal)
          = ∑' m : ℕ × ℕ,
              (outSpotFraction P t * (1 - outSpotFraction P t) *
                ((m.1 : ℝ) ^ 0 * (m.2 : ℝ) ^ 1 * (P m).toReal) +
              outSpotFraction P t ^ 2 *
                ((m.1 : ℝ) ^ 0 * (m.2 : ℝ) ^ 2 * (P m).toReal)) :=
            tsum_congr fun _ ↦ by ring
      _ = (∑' m : ℕ × ℕ, outSpotFraction P t * (1 - outSpotFraction P t) *
            ((m.1 : ℝ) ^ 0 * (m.2 : ℝ) ^ 1 * (P m).toReal)) +
          (∑' m : ℕ × ℕ, outSpotFraction P t ^ 2 *
            ((m.1 : ℝ) ^ 0 * (m.2 : ℝ) ^ 2 * (P m).toReal)) := hs₁.tsum_add hs₂
      _ = outSpotFraction P t * (1 - outSpotFraction P t) * moment P 0 1 +
            outSpotFraction P t ^ 2 * moment P 0 2 := by
        rw [tsum_mul_left, tsum_mul_left, ← moment_apply, ← moment_apply]
  rw [hsplit]
  ring

private lemma evolvingDegreePMF_two_zero_aux {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasMoment (evolvingDegreePMF P h₁₀ h₀₁ ht) 2 0 ∧
      moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 2 0 =
        inSpotFraction P t * moment P 1 0 - inSpotFraction P t ^ 2 * moment P 1 0 +
          inSpotFraction P t ^ 2 * moment P 2 0 := by
  have hs₁ := (hasMoment_iff.mp hP.one_zero).mul_left
    (inSpotFraction P t * (1 - inSpotFraction P t))
  have hs₂ := (hasMoment_iff.mp hP.two_zero).mul_left (inSpotFraction P t ^ 2)
  have hs : Summable (fun m : ℕ × ℕ ↦
      ((m.1 : ℝ) * inSpotFraction P t * (1 - inSpotFraction P t) +
        (m.1 : ℝ) ^ 2 * inSpotFraction P t ^ 2) * 1 * (P m).toReal) :=
    (hs₁.add hs₂).congr fun _ ↦ by ring
  have hm := hasMoment_and_moment_evolvingDegreePMF h₁₀ h₀₁ ht 2 0
    (fun r ↦ sum_range_binomial_second r _) (fun r ↦ sum_range_binomial_zero r _) hs
  refine ⟨hm.1, hm.2.trans ?_⟩
  have hsplit : (∑' m : ℕ × ℕ,
      ((m.1 : ℝ) * inSpotFraction P t * (1 - inSpotFraction P t) +
        (m.1 : ℝ) ^ 2 * inSpotFraction P t ^ 2) * 1 * (P m).toReal) =
      inSpotFraction P t * (1 - inSpotFraction P t) * moment P 1 0 +
        inSpotFraction P t ^ 2 * moment P 2 0 := by
    calc
      (∑' m : ℕ × ℕ,
          ((m.1 : ℝ) * inSpotFraction P t * (1 - inSpotFraction P t) +
            (m.1 : ℝ) ^ 2 * inSpotFraction P t ^ 2) * 1 * (P m).toReal)
          = ∑' m : ℕ × ℕ,
              (inSpotFraction P t * (1 - inSpotFraction P t) *
                ((m.1 : ℝ) ^ 1 * (m.2 : ℝ) ^ 0 * (P m).toReal) +
              inSpotFraction P t ^ 2 *
                ((m.1 : ℝ) ^ 2 * (m.2 : ℝ) ^ 0 * (P m).toReal)) :=
            tsum_congr fun _ ↦ by ring
      _ = (∑' m : ℕ × ℕ, inSpotFraction P t * (1 - inSpotFraction P t) *
            ((m.1 : ℝ) ^ 1 * (m.2 : ℝ) ^ 0 * (P m).toReal)) +
          (∑' m : ℕ × ℕ, inSpotFraction P t ^ 2 *
            ((m.1 : ℝ) ^ 2 * (m.2 : ℝ) ^ 0 * (P m).toReal)) := hs₁.tsum_add hs₂
      _ = inSpotFraction P t * (1 - inSpotFraction P t) * moment P 1 0 +
            inSpotFraction P t ^ 2 * moment P 2 0 := by
        rw [tsum_mul_left, tsum_mul_left, ← moment_apply, ← moment_apply]
  rw [hsplit]
  ring

/-! ### Public Evolving Mean Degree and Second Moments (`eq:mom2`) -/

/-- Mean degree `meanDegree (evolvingDegreePMF P h₁₀ h₀₁ ht) = μ(t)`. -/
theorem meanDegree_evolvingDegreePMF {P : PMF (ℕ × ℕ)} (h₁₀_has : HasMoment P 1 0)
    (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1) {t : ℝ} (ht : 0 ≤ t) :
    meanDegree (evolvingDegreePMF P h₁₀ h₀₁ ht) =
      meanEdges (moment P 0 1) (moment P 1 0) t := by
  rw [meanDegree_def]
  exact moment_evolvingDegreePMF_one_zero P h₁₀_has h₁₀ h₀₁ ht

/-- Finite second moments of `P` imply finite second moments of `evolvingDegreePMF P`
at every `t ≥ 0`. -/
theorem hasSecondMoments_evolvingDegreePMF {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasSecondMoments (evolvingDegreePMF P h₁₀ h₀₁ ht) := by
  rw [hasSecondMoments_iff]
  exact ⟨(evolvingDegreePMF_two_zero_aux hP h₁₀ h₀₁ ht).1,
    (evolvingDegreePMF_zero_two_aux hP h₁₀ h₀₁ ht).1⟩

/-- Second pure out-moment `μ_{0,2}(t) = c_k(t) ν_{0,1} - c_k(t)^2 ν_{0,1} + c_k(t)^2 ν_{0,2}`
(`eq:mom2`). -/
theorem moment_evolvingDegreePMF_zero_two {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 0 2 =
      outSpotFraction P t * moment P 0 1 - outSpotFraction P t ^ 2 * moment P 0 1 +
        outSpotFraction P t ^ 2 * moment P 0 2 :=
  (evolvingDegreePMF_zero_two_aux hP h₁₀ h₀₁ ht).2

/-- Second pure in-moment `μ_{2,0}(t) = c_n(t) ν_{1,0} - c_n(t)^2 ν_{1,0} + c_n(t)^2 ν_{2,0}`
(`eq:mom2`). -/
theorem moment_evolvingDegreePMF_two_zero {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 2 0 =
      inSpotFraction P t * moment P 1 0 - inSpotFraction P t ^ 2 * moment P 1 0 +
        inSpotFraction P t ^ 2 * moment P 2 0 :=
  (evolvingDegreePMF_two_zero_aux hP h₁₀ h₀₁ ht).2

/-- Mixed second moment `μ_{1,1}(t) = c_n(t) c_k(t) ν_{1,1}` (`eq:mom2`). -/
theorem moment_evolvingDegreePMF_one_one {P : PMF (ℕ × ℕ)}
    (hP : HasSecondMoments P) (h₁₀ : 0 < moment P 1 0) (h₀₁ : 0 < moment P 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 1 1 =
      inSpotFraction P t * outSpotFraction P t * moment P 1 1 := by
  have hs₁ := (hasMoment_iff.mp hP.one_one).mul_left
    (inSpotFraction P t * outSpotFraction P t)
  have hs : Summable (fun m : ℕ × ℕ ↦
      ((m.1 : ℝ) * inSpotFraction P t) * ((m.2 : ℝ) * outSpotFraction P t) * (P m).toReal) :=
    hs₁.congr fun _ ↦ by ring
  have hm := (hasMoment_and_moment_evolvingDegreePMF h₁₀ h₀₁ ht 1 1
    (fun r ↦ sum_range_binomial_first r _) (fun r ↦ sum_range_binomial_first r _) hs).2
  rw [hm]
  calc
    (∑' m : ℕ × ℕ,
        ((m.1 : ℝ) * inSpotFraction P t) * ((m.2 : ℝ) * outSpotFraction P t) * (P m).toReal)
        = inSpotFraction P t * outSpotFraction P t *
            ∑' m : ℕ × ℕ, (m.1 : ℝ) ^ 1 * (m.2 : ℝ) ^ 1 * (P m).toReal := by
          rw [← tsum_mul_left]
          exact tsum_congr fun _ ↦ by ring
    _ = inSpotFraction P t * outSpotFraction P t * moment P 1 1 := by rw [← moment_apply]

end Papers.arxiv_1607_03793
