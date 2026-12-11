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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Monotone.Basic

/-!
# Avoiding anti-powers

Proposition 12 and the lower bound of Theorem 14 of Fici–Restivo–Silva–Zamboni, *Anti-Powers
in Infinite Words* (`Antipowers_jv_rev1.tex:301–311, 347–356`).

## Main declarations

- `sparseWord β`: the word of Proposition 12, with `x_n = 1` iff `n = α_i` for some `i`
  (here position `n` carries `true` iff `n + 1 = β i`).
- `sparseWord_avoids`, `sparseWord_not_isUltPeriodic`: if `β 0 ≥ 1` and `β (i+1) ≥ 5 β i`,
  then `sparseWord β` avoids `4`-anti-powers and is aperiodic.
- `prop_12`: **Proposition 12.** There are aperiodic words avoiding `4`-anti-powers.
- `lbWord k`: the word `(0^{k-1} 1)^{k-2} 0^{k-2} 1 0^{k-1}` of length `k^2 - 2` (followed by
  `0`s).
- `lbWord_no_power`, `lbWord_no_antiPower`: for `k ≥ 3`, the prefix of length `k^2 - 2` of
  `lbWord k` contains neither a `k`-power nor a `k`-anti-power, so `N(k, k) ≥ k^2 - 1`
  (Theorem 14, lower bound).
-/

public section

namespace Papers.arxiv_1606_02868

section Sparse

/-- The word of Proposition 12: position `n` carries `true` (the letter `1`) iff
`n + 1 = β i` for some `i`, that is, iff the paper's letter `x_{n+1}` has index `α_{i+1}`. -/
noncomputable def sparseWord (β : ℕ → ℕ) (n : ℕ) : Bool := by
  classical exact decide (∃ i, β i = n + 1)

theorem sparseWord_eq_true {β : ℕ → ℕ} {n : ℕ} : sparseWord β n = true ↔ ∃ i, β i = n + 1 := by
  unfold sparseWord
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

variable {β : ℕ → ℕ} (hβ0 : 1 ≤ β 0) (hβ : ∀ i, 5 * β i ≤ β (i + 1))
include hβ0 hβ

theorem one_le_of_growth (i : ℕ) : 1 ≤ β i := by
  induction i with
  | zero => exact hβ0
  | succ i ih => have := hβ i; omega

theorem strictMono_of_growth : StrictMono β :=
  strictMono_nat_of_lt_succ fun i ↦ by
    have := one_le_of_growth hβ0 hβ i
    have := hβ i
    omega

/-- If the factor `x_{a+1} ⋯ x_{a+n}` contains two `1`s, then `4 (a + 1) < n`. -/
theorem four_mul_lt_of_two_ones {a n p q : ℕ} (hpq : p < q) (hap : a ≤ p) (hqn : q < a + n)
    (hp : sparseWord β p = true) (hq : sparseWord β q = true) : 4 * (a + 1) < n := by
  obtain ⟨i, hi⟩ := sparseWord_eq_true.mp hp
  obtain ⟨i', hi'⟩ := sparseWord_eq_true.mp hq
  have hmono := strictMono_of_growth hβ0 hβ
  have hii' : i < i' := hmono.lt_iff_lt.mp (by omega)
  have h1 : β (i + 1) ≤ β i' := hmono.monotone hii'
  have h2 := hβ i
  omega

/-- `sparseWord β` avoids `4`-anti-powers. -/
theorem sparseWord_avoids : AvoidsAntiPowers (sparseWord β) 4 := by
  rw [avoidsAntiPowers_iff]
  intro a n h
  obtain ⟨hn, hd⟩ := isAntiPowerAt_iff.mp h
  have hzero : ∀ j, (∀ t < n, sparseWord β (a + j * n + t) = false) →
      blk (sparseWord β) a n j = fun _ ↦ false := by
    intro j hj
    funext t
    rw [blk_apply]
    exact hj t t.2
  have hone : ∀ j₁ j₂, j₁ ≠ j₂ → j₁ < 4 → j₂ < 4 →
      (∃ t < n, sparseWord β (a + j₁ * n + t) = true) ∨
        ∃ t < n, sparseWord β (a + j₂ * n + t) = true := by
    intro j₁ j₂ hne h1 h2
    by_contra hc
    simp only [not_or, not_exists, not_and, Bool.not_eq_true] at hc
    exact hd j₁ j₂ h1 h2 hne ((hzero j₁ hc.1).trans (hzero j₂ hc.2).symm)
  have key : ∀ p q, a + n ≤ p → p < q → q < a + 4 * n → sparseWord β p = true →
      sparseWord β q = true → False := by
    intro p q hp hpq hq hxp hxq
    have := four_mul_lt_of_two_ones hβ0 hβ (a := a + n) (n := 3 * n) hpq hp (by omega) hxp hxq
    omega
  rcases hone 1 2 (by decide) (by decide) (by decide) with ⟨t₁, ht₁, hx₁⟩ | ⟨t₂, ht₂, hx₂⟩
  · rcases hone 2 3 (by decide) (by decide) (by decide) with ⟨t₂, ht₂, hx₂⟩ | ⟨t₃, ht₃, hx₃⟩
    · exact key _ _ (by omega) (by omega) (by omega) hx₁ hx₂
    · exact key _ _ (by omega) (by omega) (by omega) hx₁ hx₃
  · rcases hone 1 3 (by decide) (by decide) (by decide) with ⟨t₁, ht₁, hx₁⟩ | ⟨t₃, ht₃, hx₃⟩
    · exact key _ _ (by omega) (by omega) (by omega) hx₁ hx₂
    · exact key _ _ (by omega) (by omega) (by omega) hx₂ hx₃

/-- `sparseWord β` is aperiodic (not ultimately periodic). -/
theorem sparseWord_not_isUltPeriodic : ¬IsUltPeriodic (sparseWord β) := by
  intro hx
  obtain ⟨N, p, hp, hper⟩ := isUltPeriodic_iff.mp hx
  have hmono := strictMono_of_growth hβ0 hβ
  have hi : N + p ≤ β (N + p) := hmono.le_apply
  have hx : sparseWord β (β (N + p) - 1) = true := sparseWord_eq_true.mpr ⟨N + p, by omega⟩
  have h := hper (β (N + p) - 1) (by omega)
  rw [hx] at h
  obtain ⟨i', hi'⟩ := sparseWord_eq_true.mp h
  have hii' : N + p < i' := hmono.lt_iff_lt.mp (by omega)
  have h1 : β (N + p + 1) ≤ β i' := hmono.monotone hii'
  have h2 := hβ (N + p)
  omega

end Sparse

/-- **Proposition 12.** There exist aperiodic words avoiding `4`-anti-powers. -/
theorem prop_12 : ∃ x : ℕ → Bool, AvoidsAntiPowers x 4 ∧ ¬IsUltPeriodic x :=
  ⟨sparseWord (5 ^ ·), sparseWord_avoids (by simp) (fun i ↦ by rw [pow_succ, mul_comm]),
    sparseWord_not_isUltPeriodic (by simp) (fun i ↦ by rw [pow_succ, mul_comm])⟩

section LowerBound

/-- The word `(0^{k-1} 1)^{k-2} 0^{k-2} 1 0^{k-1}` of length `k^2 - 2` from the proof of
Theorem 14, followed by `0`s: position `n` carries `true` (the letter `1`) iff
`n + 1 ∈ {k, 2k, …, (k-2)k}` or `n + 1 = (k - 1)k - 1`. -/
def lbWord (k n : ℕ) : Bool :=
  ((n + 1) % k == 0 && decide (n + 1 ≤ (k - 2) * k)) || (n + 1 == (k - 1) * k - 1)

theorem lbWord_eq_true {k n : ℕ} : lbWord k n = true ↔
    ((n + 1) % k = 0 ∧ n + 1 ≤ (k - 2) * k) ∨ n + 1 = (k - 1) * k - 1 := by
  simp [lbWord]

/-- The prefix of length `k^2 - 2 = 7` of `lbWord 3` is `(001)^1 0^1 1 0^2`. -/
theorem lbWord_three : (List.range 7).map (lbWord 3) =
    wpow [false, false, true] 1 ++ [false] ++ [true] ++ [false, false] := by
  simp only [wpow_succ, wpow_zero]
  decide

/-- The prefix of length `k^2 - 2 = 14` of `lbWord 4` is `(0001)^2 0^2 1 0^3`. -/
theorem lbWord_four : (List.range 14).map (lbWord 4) =
    wpow [false, false, false, true] 2 ++ [false, false] ++ [true] ++ [false, false, false] := by
  simp only [wpow_succ, wpow_zero]
  decide

theorem mul_eq_aux {k : ℕ} (hk : 3 ≤ k) :
    (k - 1) * k = (k - 2) * k + k ∧ k ^ 2 = (k - 2) * k + 2 * k ∧ k ≤ (k - 2) * k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have e1 : j + 3 - 1 = j + 2 := by omega
  have e2 : j + 3 - 2 = j + 1 := by omega
  rw [e1, e2]
  refine ⟨by ring, by ring, ?_⟩
  nlinarith

/-- Two `1`s of `lbWord k` are at distance at least `k - 1`, with equality only for the last
two `1`s. -/
theorem lbWord_gap {k y y' : ℕ} (hk : 3 ≤ k) (hyy : y < y') (hy : lbWord k y = true)
    (hy' : lbWord k y' = true) : k - 1 ≤ y' - y ∧ (y' - y = k - 1 → y + 1 = (k - 2) * k) := by
  obtain ⟨hK1, -, hK2⟩ := mul_eq_aux hk
  rw [lbWord_eq_true] at hy hy'
  rcases hy with ⟨hy1, hy2⟩ | hy <;> rcases hy' with ⟨hy1', hy2'⟩ | hy'
  · have e := Nat.div_add_mod (y + 1) k
    have e' := Nat.div_add_mod (y' + 1) k
    rw [hy1] at e
    rw [hy1'] at e'
    have hq : (y + 1) / k + 1 ≤ (y' + 1) / k := by
      by_contra hc
      have : k * ((y' + 1) / k) ≤ k * ((y + 1) / k) := Nat.mul_le_mul_left k (by omega)
      omega
    have h := Nat.mul_le_mul_left k hq
    rw [Nat.mul_succ] at h
    constructor <;> omega
  · constructor <;> omega
  · omega
  · omega

/-- Every `k` consecutive letters inside the prefix of length `k^2 - 2` of `lbWord k` contain a
`1`. -/
theorem lbWord_window {k a : ℕ} (hk : 3 ≤ k) (ha : a + k ≤ k ^ 2 - 2) :
    ∃ t < k, lbWord k (a + t) = true := by
  obtain ⟨hK1, hsq, hK2⟩ := mul_eq_aux hk
  have e := Nat.div_add_mod a k
  have hlt := Nat.mod_lt a (by omega : 0 < k)
  by_cases hq : a / k + 1 ≤ k - 2
  · have h1 : k * (a / k + 1) ≤ (k - 2) * k := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right k hq
    rw [Nat.mul_succ] at h1
    refine ⟨k * (a / k) + k - 1 - a, by omega, ?_⟩
    rw [lbWord_eq_true]
    left
    have h2 : a + (k * (a / k) + k - 1 - a) + 1 = k * (a / k + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [h2, Nat.mul_mod_right]
    exact ⟨rfl, by rw [Nat.mul_succ]; omega⟩
  · have h1 : (k - 2) * k ≤ k * (a / k) := by
      rw [Nat.mul_comm (k - 2)]
      exact Nat.mul_le_mul_left k (by omega)
    refine ⟨(k - 1) * k - 2 - a, by omega, ?_⟩
    rw [lbWord_eq_true]
    right
    omega

/-- The prefix of length `k^2 - 2` of `lbWord k` contains no `k`-power (`k ≥ 3`). -/
theorem lbWord_no_power {k a p : ℕ} (hk : 3 ≤ k) (h : a + k * p ≤ k ^ 2 - 2) :
    ¬IsPowerAt (lbWord k) a p k := by
  intro hx
  obtain ⟨hp, hpow⟩ := isPowerAt_iff.mp hx
  have hsq : k ^ 2 = k * k := sq k
  have h9 : 3 * 3 ≤ k * k := Nat.mul_le_mul hk hk
  have h9 : 3 * 3 ≤ k * k := Nat.mul_le_mul hk hk
  have hpk : p < k := by
    by_contra hc
    have : k * k ≤ k * p := Nat.mul_le_mul_left k (by omega)
    omega
  have hkp : k * 1 ≤ k * p := Nat.mul_le_mul_left k hp
  by_cases hone : ∃ t < p, lbWord k (a + t) = true
  · obtain ⟨t, ht, hxt⟩ := hone
    have h3p : 3 * p ≤ k * p := Nat.mul_le_mul_right p hk
    have e1 : lbWord k (a + (t + p)) = true := by
      rw [hpow (t + p) (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      exact hxt
    have e2 : lbWord k (a + (t + 2 * p)) = true := by
      rw [hpow (t + 2 * p) (by omega), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
      exact hxt
    obtain ⟨g1, g1'⟩ := lbWord_gap hk (by omega : a + t < a + (t + p)) hxt e1
    obtain ⟨g2, g2'⟩ := lbWord_gap hk (by omega : a + (t + p) < a + (t + 2 * p)) e1 e2
    have h1 := g1' (by omega)
    have h2 := g2' (by omega)
    omega
  · simp only [not_exists, not_and, Bool.not_eq_true] at hone
    obtain ⟨t, htk, hxt⟩ := lbWord_window hk (by omega : a + k ≤ k ^ 2 - 2)
    rw [hpow t (by omega), hone _ (Nat.mod_lt _ hp)] at hxt
    exact Bool.false_ne_true hxt

/-- Uniqueness of `1`s in a block of `lbWord k` of length `< k`. -/
private theorem lbWord_unique_true_in_blk {k a m : ℕ} (hk : 3 ≤ k)
    (hm : m < k) {j t t' : ℕ} (ht : t < m) (ht' : t' < m)
    (h1 : lbWord k (a + j * m + t) = true) (h2 : lbWord k (a + j * m + t') = true) : t = t' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨hgap, -⟩ := lbWord_gap hk (by omega : a + j * m + t < a + j * m + t') h1 h2
    omega
  · obtain ⟨hgap, -⟩ := lbWord_gap hk (by omega : a + j * m + t' < a + j * m + t) h2 h1
    omega

private theorem lbWord_blk_eq_of_iff {k a m j j' : ℕ}
    (hjj : ∀ t < m, lbWord k (a + j * m + t) = true ↔ lbWord k (a + j' * m + t) = true) :
    blk (lbWord k) a m j = blk (lbWord k) a m j' := by
  funext t
  rw [blk_apply, blk_apply]
  exact Bool.eq_iff_iff.mpr (hjj t t.isLt)

/-- Pigeonhole step: any `k`-anti-power in the prefix of length `k^2 - 2` of `lbWord k` must have
block length `m = k - 1`. -/
private theorem lbWord_antiPower_length_eq {k a m : ℕ} (hk : 3 ≤ k)
    (h : a + k * m ≤ k ^ 2 - 2) (hx : IsAntiPowerAt (lbWord k) a m k) : m = k - 1 := by
  classical
  obtain ⟨hm, hd⟩ := isAntiPowerAt_iff.mp hx
  have hsq : k ^ 2 = k * k := sq k
  have h9 : 3 * 3 ≤ k * k := Nat.mul_le_mul hk hk
  have hmk : m < k := by
    by_contra hc
    have : k * k ≤ k * m := Nat.mul_le_mul_left k (by omega)
    omega
  let τ : Fin k → Option (Fin m) := fun j ↦
    if h : ∃ t < m, lbWord k (a + j * m + t) = true then some ⟨h.choose, h.choose_spec.1⟩
    else none
  have hτ : Function.Injective τ := by
    intro j j' hjj
    by_contra hne
    refine hd j j' j.isLt j'.isLt (fun heq ↦ hne (Fin.ext heq))
      (lbWord_blk_eq_of_iff fun t ht ↦ ?_)
    by_cases h1 : ∃ t < m, lbWord k (a + j * m + t) = true <;>
      by_cases h2 : ∃ t < m, lbWord k (a + j' * m + t) = true
    · obtain ⟨ht₁, hxt₁⟩ := h1.choose_spec
      obtain ⟨ht₂, hxt₂⟩ := h2.choose_spec
      simp only [τ, h1, h2, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at hjj
      constructor
      · intro hx1
        rw [lbWord_unique_true_in_blk hk hmk ht ht₁ hx1 hxt₁, hjj]
        exact hxt₂
      · intro hx2
        rw [lbWord_unique_true_in_blk hk hmk ht ht₂ hx2 hxt₂, ← hjj]
        exact hxt₁
    · simp [τ, h1, h2] at hjj
    · simp [τ, h1, h2] at hjj
    · simp only [not_exists, not_and, Bool.not_eq_true] at h1 h2
      rw [h1 t ht, h2 t ht]
  have hcard := Fintype.card_le_of_injective τ hτ
  rw [Fintype.card_fin, Fintype.card_option, Fintype.card_fin] at hcard
  omega

/-- The last two `1`s of `lbWord k` are at distance `k - 1` and collide in consecutive blocks
when `m = k - 1`. -/
private theorem lbWord_last_two_ones_collide {k a : ℕ} (hk : 3 ≤ k)
    (h : a + k * (k - 1) ≤ k ^ 2 - 2) : ¬IsAntiPowerAt (lbWord k) a (k - 1) k := by
  intro hx
  obtain ⟨hm, hd⟩ := isAntiPowerAt_iff.mp hx
  obtain ⟨hK1, hsq', hK2⟩ := mul_eq_aux hk
  have hsq : k ^ 2 = k * k := sq k
  have h9 : 3 * 3 ≤ k * k := Nat.mul_le_mul hk hk
  have hkm : k * (k - 1) = (k - 2) * k + k := by rw [Nat.mul_comm]; exact hK1
  have hP1 : lbWord k ((k - 2) * k - 1) = true := by
    rw [lbWord_eq_true]
    left
    rw [Nat.sub_add_cancel (by omega)]
    exact ⟨Nat.mul_mod_left _ _, le_rfl⟩
  have hP2 : lbWord k ((k - 2) * k - 1 + (k - 1)) = true := by
    rw [lbWord_eq_true]
    right
    omega
  have e := Nat.div_add_mod ((k - 2) * k - 1 - a) (k - 1)
  have ho := Nat.mod_lt ((k - 2) * k - 1 - a) hm
  set j := ((k - 2) * k - 1 - a) / (k - 1)
  set o := ((k - 2) * k - 1 - a) % (k - 1)
  have hjm : (k - 1) * j = j * (k - 1) := Nat.mul_comm _ _
  have hj1 : (j + 1) * (k - 1) = j * (k - 1) + (k - 1) := Nat.succ_mul j (k - 1)
  have hjk : j + 1 < k := by
    have : (k - 1) * (j + 1) < (k - 1) * k := by
      rw [Nat.mul_succ, Nat.mul_comm (k - 1) k]
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hP1' : lbWord k (a + j * (k - 1) + o) = true := by
    have : a + j * (k - 1) + o = (k - 2) * k - 1 := by omega
    rw [this]; exact hP1
  have hP2' : lbWord k (a + (j + 1) * (k - 1) + o) = true := by
    have : a + (j + 1) * (k - 1) + o = (k - 2) * k - 1 + (k - 1) := by omega
    rw [this]; exact hP2
  refine hd j (j + 1) (by omega) hjk (by omega) (lbWord_blk_eq_of_iff fun t ht ↦ ⟨fun hx1 ↦ ?_,
    fun hx2 ↦ ?_⟩)
  · rw [lbWord_unique_true_in_blk hk (by omega) ht ho hx1 hP1']
    exact hP2'
  · rw [lbWord_unique_true_in_blk hk (by omega) ht ho hx2 hP2']
    exact hP1'

/-- The prefix of length `k^2 - 2` of `lbWord k` contains no `k`-anti-power (`k ≥ 3`). -/
theorem lbWord_no_antiPower {k a m : ℕ} (hk : 3 ≤ k) (h : a + k * m ≤ k ^ 2 - 2) :
    ¬IsAntiPowerAt (lbWord k) a m k := by
  intro hx
  obtain rfl := lbWord_antiPower_length_eq hk h hx
  exact lbWord_last_two_ones_collide hk h hx

/-- **Theorem 14, lower bound** `N(k, k) ≥ k^2 - 1` for `k > 2`: the word
`(0^{k-1} 1)^{k-2} 0^{k-2} 1 0^{k-1}` of length `k^2 - 2` contains neither a `k`-power nor a
`k`-anti-power. -/
theorem theorem_14_lower {k : ℕ} (hk : 3 ≤ k) :
    ∃ x : ℕ → Bool, (∀ a p, a + k * p ≤ k ^ 2 - 2 → ¬IsPowerAt x a p k) ∧
      ∀ a m, a + k * m ≤ k ^ 2 - 2 → ¬IsAntiPowerAt x a m k :=
  ⟨lbWord k, fun _ _ h ↦ lbWord_no_power hk h, fun _ _ h ↦ lbWord_no_antiPower hk h⟩

end LowerBound

end Papers.arxiv_1606_02868
