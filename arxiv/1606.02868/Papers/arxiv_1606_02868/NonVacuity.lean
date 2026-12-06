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

public import Papers.arxiv_1606_02868.Avoid
public import Papers.arxiv_1606_02868.ThueMorse
import Mathlib.Tactic.IntervalCases

/-!
# Non-vacuity witnesses

The hypotheses of the main theorems with custom predicates are satisfiable by non-degenerate
examples:

- `antiPower_example`: the paper's example `aab · aaa · bbb · aba` is a `4`-anti-power.
- `theorem_3_2_hyps`: a constant word over `Bool` satisfies the density hypothesis of
  Theorem 3.2 (with `k = 2`), as `AP(x, 2) = ∅`.
- `theorem_3_4_hyps`: the Thue–Morse word over the finite alphabet `Bool` is `ω`-power-free.
- `prop_4_5_hyps`: `β i = 5^i` satisfies the hypotheses of `sparseWord_avoids` and
  `sparseWord_not_isUltPeriodic`.
-/

public section

namespace Papers.arxiv_1606_02868

/-- The word `aabaaabbbaba` (followed by `a`s). -/
def exampleWord (n : ℕ) : Char := "aabaaabbbaba".toList.getD n 'a'

/-- **Non-vacuity of `IsAntiPowerAt`.** The example of the introduction: `aabaaabbbaba` is a
`4`-anti-power. -/
theorem antiPower_example : IsAntiPowerAt exampleWord 0 3 4 := by
  refine isAntiPowerAt_iff.mpr ⟨by norm_num, fun i j hi hj hij ↦ ?_⟩
  rw [Ne, blk_eq_blk_iff]
  interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | decide

/-- **Non-vacuity of `theorem_3_2`.** -/
theorem theorem_3_2_hyps :
    lowerDensity (AP (fun _ : ℕ ↦ true) 2) < (1 + ((2 : ℕ).choose 2 : ℝ))⁻¹ := by
  have hAP : AP (fun _ : ℕ ↦ true) 2 = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun m hm ↦ ?_
    obtain ⟨-, hd⟩ := isAntiPowerAt_iff.mp (mem_AP.mp hm)
    exact hd 0 1 (by norm_num) (by norm_num) (by norm_num)
      (blk_eq_blk_iff.mpr fun _ _ ↦ rfl)
  rw [hAP, lowerDensity_empty]
  positivity

/-- **Non-vacuity of `theorem_3_4`.** -/
theorem theorem_3_4_hyps : Finite Bool ∧ OmegaPowerFree thueMorse :=
  ⟨inferInstance, thueMorse_omegaPowerFree⟩

/-- **Non-vacuity of `sparseWord_avoids` and `sparseWord_not_isUltPeriodic`.** -/
theorem prop_4_5_hyps : 1 ≤ (5 : ℕ) ^ 0 ∧ ∀ i, 5 * 5 ^ i ≤ (5 : ℕ) ^ (i + 1) :=
  ⟨by norm_num, fun i ↦ by rw [pow_succ, mul_comm]⟩

end Papers.arxiv_1606_02868
