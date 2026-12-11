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

public import Papers.arxiv_1606_02868.Basic
import Papers.arxiv_1606_02868.Unavoidable

/-!
# Anti-powers in the Thue–Morse word

The introduction of Fici–Restivo–Silva–Zamboni, *Anti-Powers in Infinite Words*
(`Antipowers_jv_rev1.tex:99–124, 157–159, 242–255`), asks whether the Thue–Morse word has
a `k`-anti-power prefix for every `k`, and answers it via Theorem 6 (`thm:main2`) and
Corollary 7 (`cor:ur`). Here we prove directly that the Thue–Morse word is `ω`-power-free,
so that Theorem 6 applies to it.

## Main declarations

- `thueMorse`: the Thue–Morse word `t`, with `t(2n) = t(n)` and `t(2n+1) = ¬t(n)`.
- `thueMorse_omegaPowerFree`: `t` is `ω`-power-free.
- `thueMorse_antiPower`: for every `k`, a `k`-anti-power of `t` starts at every position.
-/

public section

namespace Papers.arxiv_1606_02868

/-- The Thue–Morse word: `t(n)` is the parity of the number of `1`s in the binary expansion
of `n`. -/
def thueMorse : ℕ → Bool
  | 0 => false
  | n + 1 => ((n + 1) % 2 == 1) ^^ thueMorse ((n + 1) / 2)
decreasing_by omega

theorem thueMorse_zero : thueMorse 0 = false := by
  rw [thueMorse]

theorem thueMorse_two_mul (n : ℕ) : thueMorse (2 * n) = thueMorse n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
    rw [hm, thueMorse, ← hm, Nat.mul_mod_right, Nat.mul_div_cancel_left n (by omega)]
    simp

theorem thueMorse_two_mul_add_one (n : ℕ) : thueMorse (2 * n + 1) = !thueMorse n := by
  rw [thueMorse, Nat.mul_add_mod, Nat.mul_add_div (by omega)]
  simp

theorem thueMorse_pair (n : ℕ) : thueMorse (2 * n) ≠ thueMorse (2 * n + 1) := by
  rw [thueMorse_two_mul, thueMorse_two_mul_add_one]
  cases thueMorse n <;> decide

/-- `t` has no factor `aaa`. -/
theorem thueMorse_no_cube (n : ℕ) :
    thueMorse n ≠ thueMorse (n + 1) ∨ thueMorse (n + 1) ≠ thueMorse (n + 2) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact Or.inl (thueMorse_pair m)
  · right
    have := thueMorse_pair (m + 1)
    rwa [show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      show 2 * m + 1 + 1 + 1 = 2 * m + 1 + 2 by ring] at this

theorem bool_eq_of_not_ne {b c : Bool} (h : (!b) ≠ c) : b = c := by
  cases b <;> cases c <;> simp_all

/-- `t` has no factor `ababa` with `a ≠ b`. -/
theorem thueMorse_no_alternating (a : ℕ) :
    ¬∀ i < 4, thueMorse (a + i) ≠ thueMorse (a + i + 1) := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m, a = 2 * m ∨ a = 2 * m + 1 := Nat.even_or_odd' a
  have key : (!thueMorse m) ≠ thueMorse (m + 1) → (!thueMorse (m + 1)) ≠ thueMorse (m + 2) →
      False := by
    intro h1 h2
    rcases thueMorse_no_cube m with h3 | h3
    · exact h3 (bool_eq_of_not_ne h1)
    · exact h3 (bool_eq_of_not_ne h2)
  have e1 : thueMorse (2 * m + 2) = thueMorse (m + 1) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, thueMorse_two_mul]
  have e2 : thueMorse (2 * m + 4) = thueMorse (m + 2) := by
    rw [show 2 * m + 4 = 2 * (m + 2) by ring, thueMorse_two_mul]
  have e3 : thueMorse (2 * m + 3) = !thueMorse (m + 1) := by
    rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring, thueMorse_two_mul_add_one]
  rcases hm with rfl | rfl
  · have h1 := h 1 (by omega)
    have h3 := h 3 (by omega)
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, e1, thueMorse_two_mul_add_one] at h1
    rw [show 2 * m + 3 + 1 = 2 * m + 4 by ring, e2, e3] at h3
    exact key h1 h3
  · have h1 := h 0 (by omega)
    have h3 := h 2 (by omega)
    rw [show 2 * m + 1 + 0 + 1 = 2 * m + 2 by ring, e1, Nat.add_zero,
      thueMorse_two_mul_add_one] at h1
    rw [show 2 * m + 1 + 2 + 1 = 2 * m + 4 by ring, show 2 * m + 1 + 2 = 2 * m + 3 by ring, e2,
      e3] at h3
    exact key h1 h3

/-- For every period `p ≥ 1`, the Thue–Morse word has no factor of length `L` (depending on
`p`) with period `p`. -/
theorem thueMorse_not_periodic (p : ℕ) (hp : 0 < p) :
    ∃ L, ∀ a, ∃ t, t + p < L ∧ thueMorse (a + t + p) ≠ thueMorse (a + t) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' p
  · obtain ⟨L, hL⟩ := ih q (by omega) (by omega)
    refine ⟨2 * L + 2, fun a ↦ ?_⟩
    obtain ⟨t, ht, hne⟩ := hL ((a + 1) / 2)
    refine ⟨2 * ((a + 1) / 2) - a + 2 * t, by omega, ?_⟩
    rw [show a + (2 * ((a + 1) / 2) - a + 2 * t) + 2 * q =
        2 * ((a + 1) / 2 + t + q) by omega,
      show a + (2 * ((a + 1) / 2) - a + 2 * t) = 2 * ((a + 1) / 2 + t) by omega,
      thueMorse_two_mul, thueMorse_two_mul]
    exact hne
  · refine ⟨2 * q + 1 + 5, fun a ↦ ?_⟩
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    refine thueMorse_no_alternating a fun i hi ↦ ?_
    obtain ⟨n, hn | hn⟩ := Nat.even_or_odd' (a + i)
    · rw [hn]
      exact thueMorse_pair n
    · rw [← hc i (by omega), show a + i + 1 = a + (i + 1) by omega, ← hc (i + 1) (by omega),
        show a + i + (2 * q + 1) = 2 * (n + q + 1) by omega,
        show a + (i + 1) + (2 * q + 1) = 2 * (n + q + 1) + 1 by omega]
      exact thueMorse_pair _

/-- The Thue–Morse word is `ω`-power-free. -/
theorem thueMorse_omegaPowerFree : OmegaPowerFree thueMorse := by
  rw [omegaPowerFree_iff]
  intro u hu _
  by_contra hc
  simp only [not_exists, not_not] at hc
  have hp : 0 < u.length := List.length_pos_iff.mpr hu
  obtain ⟨L, hL⟩ := thueMorse_not_periodic u.length hp
  obtain ⟨a, ha⟩ := isFactor_iff.mp (hc (L + 1))
  obtain ⟨t, ht, hne⟩ := hL a
  have hlen : L + 1 ≤ (L + 1) * u.length := Nat.le_mul_of_pos_right _ hp
  have h1 := ha (t + u.length) (by rw [length_wpow]; omega)
  have h2 := ha t (by rw [length_wpow]; omega)
  rw [getElem?_wpow _ _ (by omega), Nat.add_mod_right, ← getElem?_wpow u (L + 1)
    (by omega : t < (L + 1) * u.length), h2, ← Nat.add_assoc] at h1
  exact hne (Option.some_injective _ h1).symm

/-- **The Thue–Morse word has anti-powers of every order starting at every position**
(Theorem 6 applied to the Thue–Morse word; it answers the question asked in the
introduction). -/
theorem thueMorse_antiPower (k a : ℕ) : ∃ m, IsAntiPowerAt thueMorse a m k :=
  theorem_6 thueMorse_omegaPowerFree k a

end Papers.arxiv_1606_02868
