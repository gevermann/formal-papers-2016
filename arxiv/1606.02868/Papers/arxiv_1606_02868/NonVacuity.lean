module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Fici, Antonio Restivo, Manuel
   Silva, Luca Q. Zamboni, "Anti-Powers in Infinite Words", arXiv:1606.02868 (v3),
   https://arxiv.org/abs/1606.02868, DOI: https://doi.org/10.1016/j.jcta.2018.02.009. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1606_02868.ThueMorse
public import Mathlib.Data.Nat.Choose.Basic
import Papers.arxiv_1606_02868.Unavoidable
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Non-vacuity witnesses

The hypotheses of the main theorems with custom predicates are satisfiable by non-degenerate
examples:

- `antiPower_example`: the paper's example `aab · aaa · bbb · aba` is a `4`-anti-power.
- `theorem_4_hyps`: `boolExampleWord` over `Finite Bool` satisfies the density hypothesis of
  Theorem 4 (with `k = 4`), with `3 ∈ AP boolExampleWord 4` (nonempty `AP` set).
- `exists_gap_of_lowerDensity_lt_hyps`: `X = {n : ℕ | 3 ∣ n}` with `t = 2` satisfies
  `0 < lowerDensity X ∧ lowerDensity X < (2 : ℝ)⁻¹`.
- `theorem_6_hyps`: the Thue–Morse word over the finite alphabet `Bool` is `ω`-power-free.
- `prop_12_hyps`: `β i = 5^i` satisfies the hypotheses of `sparseWord_avoids` and
  `sparseWord_not_isUltPeriodic`.
-/

public section

namespace Papers.arxiv_1606_02868

/-- The word `aabaaabbbaba` (followed by `a`s). -/
def exampleWord (n : ℕ) : Char := "aabaaabbbaba".toList.getD n 'a'

/-- `boolExampleWord`: the `Bool`-valued `aabaaabbbaba` (`true` for `'a'`, `false` for `'b'`),
followed by `false`s. -/
def boolExampleWord (n : ℕ) : Bool :=
  [true, true, false, true, true, true, false, false, false, true, false, true].getD n false

/-- **Non-vacuity of `IsAntiPowerAt`.** The example of the introduction: `aabaaabbbaba` is a
`4`-anti-power. -/
theorem antiPower_example : IsAntiPowerAt exampleWord 0 3 4 := by
  refine isAntiPowerAt_iff.mpr ⟨by norm_num, fun i j hi hj hij ↦ ?_⟩
  rw [Ne, blk_eq_blk_iff]
  interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | decide

private theorem boolExampleWord_eq_false {k : ℕ} (hk : 12 ≤ k) :
    boolExampleWord k = false := by
  simp only [boolExampleWord, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by simp; omega)]
  rfl

private theorem lowerDensity_eq_zero_of_subset_Iic {X : Set ℕ} {M : ℕ}
    (hX : X ⊆ Set.Iic M) : lowerDensity X = 0 := by
  rw [lowerDensity_def]
  have hle : Filter.liminf (fun n : ℕ ↦ ((X ∩ Set.Icc 1 n).ncard : ℝ) / n) Filter.atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine Filter.liminf_le_of_frequently_le ?_ (Filter.isBoundedUnder_of_eventually_ge
      (a := (0 : ℝ)) (Filter.Eventually.of_forall fun n ↦ by positivity))
    refine (Filter.eventually_atTop.mpr ⟨⌈(M + 1 : ℝ) / ε⌉₊ + 1, fun n hn ↦ ?_⟩).frequently
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hcard : (X ∩ Set.Icc 1 n).ncard ≤ M + 1 := by
      calc (X ∩ Set.Icc 1 n).ncard ≤ (Set.Iic M).ncard :=
            Set.ncard_le_ncard (Set.inter_subset_left.trans hX) (Set.finite_Iic M)
        _ = M + 1 := by rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
    have h1 : ((X ∩ Set.Icc 1 n).ncard : ℝ) ≤ M + 1 := by exact_mod_cast hcard
    have h2 : (M + 1 : ℝ) / ε ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(M + 1 : ℝ) / ε⌉₊ ≤ n))
    rw [div_le_iff₀ hn0]
    rw [div_le_iff₀ hε] at h2
    linarith
  have hge : 0 ≤ Filter.liminf (fun n : ℕ ↦ ((X ∩ Set.Icc 1 n).ncard : ℝ) / n) Filter.atTop :=
    Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le (x := (1 : ℝ)) Filter.atTop fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Nat.cast_zero, div_zero]
        norm_num
      · have hcard : (X ∩ Set.Icc 1 n).ncard ≤ n := by
          calc (X ∩ Set.Icc 1 n).ncard ≤ (Set.Icc 1 n).ncard :=
                Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 n)
            _ = n := by rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        rw [div_le_one hnR]
        exact_mod_cast hcard)
      (Filter.Eventually.of_forall fun n ↦ by positivity)
  linarith

/-- **Non-vacuity of `theorem_4`.** -/
theorem theorem_4_hyps :
    Finite Bool ∧ 3 ∈ AP boolExampleWord 4 ∧
      lowerDensity (AP boolExampleWord 4) < (1 + ((4 : ℕ).choose 2 : ℝ))⁻¹ := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [mem_AP, isAntiPowerAt_iff]
    refine ⟨by norm_num, fun i j hi hj hij ↦ ?_⟩
    rw [Ne, blk_eq_blk_iff]
    interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | decide
  · have hsub : AP boolExampleWord 4 ⊆ Set.Iic 11 := by
      intro m hm
      by_contra hlt
      simp only [Set.mem_Iic, not_le] at hlt
      obtain ⟨-, hd⟩ := isAntiPowerAt_iff.mp (mem_AP.mp hm)
      refine hd 1 2 (by norm_num) (by norm_num) (by norm_num) (blk_eq_blk_iff.mpr fun t _ ↦ ?_)
      rw [boolExampleWord_eq_false (by omega), boolExampleWord_eq_false (by omega)]
    rw [lowerDensity_eq_zero_of_subset_Iic hsub]
    positivity

/-- **Non-vacuity of `exists_gap_of_lowerDensity_lt` and `lowerDensity`.** -/
theorem exists_gap_of_lowerDensity_lt_hyps :
    let X : Set ℕ := {n : ℕ | 3 ∣ n}
    0 < lowerDensity X ∧ lowerDensity X < (2 : ℝ)⁻¹ := by
  intro X
  have hcard : ∀ n, (X ∩ Set.Icc 1 n).ncard = n / 3 := by
    intro n
    have hset : X ∩ Set.Icc 1 n = (Finset.image (3 * ·) (Finset.Icc 1 (n / 3)) : Set ℕ) := by
      ext k
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Finset.coe_image,
        Finset.coe_Icc, Set.mem_image, X]
      constructor
      · rintro ⟨⟨q, rfl⟩, hk1, hkn⟩
        exact ⟨q, ⟨by omega, (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)⟩, rfl⟩
      · rintro ⟨q, ⟨hq1, hqn⟩, rfl⟩
        exact ⟨⟨q, rfl⟩, by omega, by have := Nat.div_mul_le_self n 3; omega⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun a b h ↦ by omega),
      Nat.card_Icc]
    omega
  have hbdd_le : ∀ n : ℕ, ((X ∩ Set.Icc 1 n).ncard : ℝ) / n ≤ 1 := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [div_le_one (by exact_mod_cast hn), hcard n]
      exact_mod_cast Nat.div_le_self n 3
  have hbdd_ge : ∀ n : ℕ, (0 : ℝ) ≤ ((X ∩ Set.Icc 1 n).ncard : ℝ) / n :=
    fun n ↦ by positivity
  have hlo : (1 / 4 : ℝ) ≤ lowerDensity X := by
    rw [lowerDensity_def]
    refine Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le Filter.atTop hbdd_le) ?_
    refine Filter.eventually_atTop.mpr ⟨12, fun n hn ↦ ?_⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [hcard n, le_div_iff₀ hnR]
    have h1 : n ≤ 4 * (n / 3) := by omega
    have h1R : (n : ℝ) ≤ 4 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hhi : lowerDensity X ≤ (2 / 5 : ℝ) := by
    rw [lowerDensity_def]
    refine Filter.liminf_le_of_frequently_le ?_ (Filter.isBoundedUnder_of_eventually_ge
      (a := (0 : ℝ)) (Filter.Eventually.of_forall hbdd_ge))
    refine (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩).frequently
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hcard n, div_le_iff₀ hnR]
    have h1 : 5 * (n / 3) ≤ 2 * n := by omega
    have h1R : 5 * ((n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
    linarith
  exact ⟨by linarith, by linarith⟩

/-- **Non-vacuity of `theorem_6`.** -/
theorem theorem_6_hyps : Finite Bool ∧ OmegaPowerFree thueMorse :=
  ⟨inferInstance, thueMorse_omegaPowerFree⟩

/-- **Non-vacuity of `sparseWord_avoids` and `sparseWord_not_isUltPeriodic`.** -/
theorem prop_12_hyps : 1 ≤ (5 : ℕ) ^ 0 ∧ ∀ i, 5 * 5 ^ i ≤ (5 : ℕ) ^ (i + 1) :=
  ⟨by norm_num, fun i ↦ by rw [pow_succ, mul_comm]⟩

end Papers.arxiv_1606_02868
