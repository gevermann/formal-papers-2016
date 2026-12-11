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
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unavoidability of powers or anti-powers

Section 3 and Theorem 14 of Fici–Restivo–Silva–Zamboni, *Anti-Powers in Infinite Words*
(`Antipowers_jv_rev1.tex:163–244, 347–354`).

Throughout, `C = k(k-1)/2 = (k choose 2)` and `M = (k - 1) C`.

## Main declarations

- `isPowerAt_of_pairs`, `core`: the combinatorial heart of the proof of Theorem 4. If for every
  `r ∈ [m, m + C]` two of the first `k` blocks of length `r` coincide and `m ≥ (l + 1) M`, then
  `x` contains `u^l` for a word `u` with `1 ≤ |u| ≤ M`.
- `exists_gap_of_lowerDensity_lt`: if `d(X) < 1/t`, then `X` misses windows of `t` consecutive
  integers arbitrarily far out.
- `theorem_4_pow`: **Theorem 4** for each exponent `l` separately (any alphabet).
- `theorem_4`: **Theorem 4** (one word `u` for all `l`), for finite alphabets.
- `theorem_1`: **Theorem 1.** Every infinite word contains powers of every order or
  anti-powers of every order.
- `theorem_6`: **Theorem 6.** An `ω`-power-free word over a finite alphabet has a
  `k`-anti-power starting at every position, for every `k`.
- `theorem_14`, `theorem_14_upper`: **Theorem 14** (finite version): `N(l, k)` exists, and
  `N(k, k) ≤ k^3 (k choose 2)`.
-/

public section

open Finset Filter

namespace Papers.arxiv_1606_02868

variable {α : Type*}

/-- **The border argument of Theorem 4.** Let `i < j < k`, `1 ≤ d ≤ C`, `r ≥ (l + 1) M`,
and suppose that the blocks satisfy `U_{i,r} = U_{j,r}` and `U_{i,r+d} = U_{j,r+d}`. Then
`w = x_{i(r+d)+1} ⋯ x_{(i+1)r}` begins with `u^l` for its prefix `u` of length
`(j - i) d ≤ M`. -/
theorem isPowerAt_of_pairs {x : ℕ → α} {k i j r d l : ℕ} (hij : i < j) (hjk : j < k)
    (hd : 0 < d) (hdC : d ≤ k.choose 2) (hr : (l + 1) * ((k - 1) * k.choose 2) ≤ r)
    (h1 : ∀ t < r, x (i * r + t) = x (j * r + t))
    (h2 : ∀ t < r + d, x (i * (r + d) + t) = x (j * (r + d) + t)) :
    ∃ a p, 0 < p ∧ p ≤ (k - 1) * k.choose 2 ∧ a + l * p ≤ (i + 1) * r ∧
      IsPowerAt x a p l := by
  set M := (k - 1) * k.choose 2 with hM
  set p := (j - i) * d with hp_def
  have hjd : j * d ≤ M := Nat.mul_le_mul (by omega) hdC
  have hid : i * d ≤ j * d := Nat.mul_le_mul_right d hij.le
  have hp : p = j * d - i * d := by rw [hp_def, Nat.sub_mul]
  have hp0 : 0 < p := Nat.mul_pos (by omega) hd
  have hpM : p ≤ M := by omega
  have hlp : l * p ≤ l * M := Nat.mul_le_mul_left l hpM
  have hlM : (l + 1) * M = l * M + M := Nat.succ_mul l M
  have hird : i * (r + d) = i * r + i * d := Nat.mul_add i r d
  have hjrd : j * (r + d) = j * r + j * d := Nat.mul_add j r d
  have hir : (i + 1) * r = i * r + r := Nat.succ_mul i r
  -- `w = x[a, (i+1) r)` has period `p` on its whole length `(r - j d) + p`.
  have hshift : ∀ t, t + p < r - j * d + p →
      x (i * (r + d) + (t + p)) = x (i * (r + d) + t) := by
    intro t ht
    have e1 : i * (r + d) + (t + p) = i * r + (j * d + t) := by omega
    rw [e1, h1 _ (by omega), h2 t (by omega)]
    congr 1
    omega
  have hper := eq_mod_of_shift (fun t ↦ x (i * (r + d) + t)) hp0 hshift
  exact ⟨i * (r + d), p, hp0, hpM, by omega,
    isPowerAt_iff.mpr ⟨hp0, fun t ht ↦ hper t (by omega)⟩⟩

theorem pair_eq_pair {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset ℕ) = {c, d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : Finset ℕ) := h ▸ mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset ℕ) := h ▸ mem_insert_of_mem (mem_singleton_self b)
  have hc : c ∈ ({a, b} : Finset ℕ) := h.symm ▸ mem_insert_self c {d}
  have hd : d ∈ ({a, b} : Finset ℕ) := h.symm ▸ mem_insert_of_mem (mem_singleton_self d)
  simp only [mem_insert, mem_singleton] at ha hb hc hd
  omega

/-- **Core of Theorem 4 (and of Theorem 14).** If `m ≥ (l + 1) M` and, for every
`r ∈ [m, m + C]`, two of the first `k` blocks of `x` of length `r` coincide, then `x` contains an
`l`-th power `u^l` with `1 ≤ |u| ≤ M` inside its prefix of length `k (m + C)`. -/
theorem core {x : ℕ → α} {k m l : ℕ} (hm : (l + 1) * ((k - 1) * k.choose 2) ≤ m)
    (hwin : ∀ r, m ≤ r → r ≤ m + k.choose 2 →
      ∃ i j, i < j ∧ j < k ∧ blk x 0 r i = blk x 0 r j) :
    ∃ a p, 0 < p ∧ p ≤ (k - 1) * k.choose 2 ∧ a + l * p ≤ k * (m + k.choose 2) ∧
      IsPowerAt x a p l := by
  choose! fi fj hfij hfjk hfeq using hwin
  have key : ∀ r s, m ≤ r → r < s → s ≤ m + k.choose 2 → fi r = fi s → fj r = fj s →
      ∃ a p, 0 < p ∧ p ≤ (k - 1) * k.choose 2 ∧ a + l * p ≤ k * (m + k.choose 2) ∧
        IsPowerAt x a p l := by
    intro r s hr hrs hs hi hj
    have hr' := blk_eq_blk_iff.mp (hfeq r hr (by omega))
    have hs' := blk_eq_blk_iff.mp (hfeq s (by omega) hs)
    obtain ⟨d, rfl⟩ : ∃ d, s = r + d := ⟨s - r, by omega⟩
    rw [← hi, ← hj] at hs'
    have hij := hfij r hr (by omega)
    have hjk := hfjk r hr (by omega)
    obtain ⟨a, p, hp0, hpM, hap, hpow⟩ := isPowerAt_of_pairs hij hjk (by omega : 0 < d)
      (by omega) (le_trans hm hr) (fun t ht ↦ by simpa using hr' t ht)
      (fun t ht ↦ by simpa using hs' t ht)
    exact ⟨a, p, hp0, hpM, le_trans hap (Nat.mul_le_mul (by omega) (by omega)), hpow⟩
  have hmaps : ∀ r ∈ Icc m (m + k.choose 2),
      ({fi r, fj r} : Finset ℕ) ∈ powersetCard 2 (range k) := by
    intro r hr
    rw [mem_Icc] at hr
    have h1 := hfij r hr.1 hr.2
    have h2 := hfjk r hr.1 hr.2
    rw [mem_powersetCard, card_pair h1.ne]
    refine ⟨fun y hy ↦ ?_, rfl⟩
    simp only [mem_insert, mem_singleton] at hy
    rw [mem_range]
    omega
  have hcard : (powersetCard 2 (range k)).card < (Icc m (m + k.choose 2)).card := by
    rw [card_powersetCard, card_range, Nat.card_Icc]
    omega
  obtain ⟨r, hr, s, hs, hne, hrs⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [mem_Icc] at hr hs
  obtain ⟨hi, hj⟩ := pair_eq_pair (hfij r hr.1 hr.2) (hfij s hs.1 hs.2) hrs
  rcases lt_or_gt_of_ne hne with h | h
  · exact key r s hr.1 h hs.2 hi hj
  · exact key s r hs.1 h hr.2 hi.symm hj.symm

/-- Window-hitting counting bound: if every window `{m, …, m + t - 1}` for `m > N` meets `X`,
then `(n - N) / t ≤ |X ∩ [1, n]|`. -/
private theorem window_hitting_card_le {X : Set ℕ} {t N : ℕ} (ht : 0 < t)
    (e : ℕ → ℕ) (he : ∀ m, N < m → e m < t) (heX : ∀ m, N < m → m + e m ∈ X)
    {n : ℕ} : (n - N) / t ≤ (X ∩ Set.Icc 1 n).ncard := by
  set q := (n - N) / t
  have hqt : q * t ≤ n - N := Nat.div_mul_le_self _ _
  have hle : ((range q : Finset ℕ) : Set ℕ).ncard ≤ (X ∩ Set.Icc 1 n).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun a ↦ N + 1 + a * t + e (N + 1 + a * t)) ?_ ?_
      ((Set.finite_Icc 1 n).subset Set.inter_subset_right)
    · intro a ha
      have ha' : a < q := by simpa using ha
      have h1 := he (N + 1 + a * t) (by omega)
      have hat : (a + 1) * t ≤ q * t := Nat.mul_le_mul_right t ha'
      rw [Nat.succ_mul] at hat
      refine ⟨heX _ (by omega), ?_, ?_⟩ <;> omega
    · intro a ha b hb hab
      simp only at hab
      have ha1 := he (N + 1 + a * t) (by omega)
      have hb1 := he (N + 1 + b * t) (by omega)
      have hdiv : ∀ c e', e' < t → (c * t + e') / t = c := by
        intro c e' he'
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt he', zero_add]
      rw [← hdiv a _ ha1, ← hdiv b _ hb1]
      congr 1
      omega
  rwa [Set.ncard_coe_finset, card_range] at hle

/-- The density ratio `|X ∩ [1, n]| / n` is bounded above by `1`. -/
private theorem density_ratio_le_one (X : Set ℕ) (n : ℕ) :
    ((X ∩ Set.Icc 1 n).ncard : ℝ) / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hnR]
    have hIcc : (Set.Icc 1 n).ncard = n := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
      omega
    exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 n)).trans hIcc.le

/-- If `(n - N) / t ≤ |X ∩ [1, n]|` for all `n ≥ N`, then `1 / t ≤ lowerDensity X`. -/
private theorem inv_le_lowerDensity_of_window_count {X : Set ℕ} {t N : ℕ} (ht : 0 < t)
    (hcount : ∀ n, N ≤ n → (n - N) / t ≤ (X ∩ Set.Icc 1 n).ncard) :
    (t : ℝ)⁻¹ ≤ lowerDensity X := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  set u : ℕ → ℝ := fun n ↦ ((X ∩ Set.Icc 1 n).ncard : ℝ) / n with hu
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, (t : ℝ)⁻¹ - ε ≤ u n := by
    refine eventually_atTop.mpr ⟨N + 1 + ⌈((N : ℝ) + t) / (ε * t)⌉₊, fun n hn ↦ ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hceil : ((N : ℝ) + t) / (ε * t) ≤ n := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (show ⌈((N : ℝ) + t) / (ε * t)⌉₊ ≤ n by omega)
    have hεn : (N : ℝ) + t ≤ ε * t * n := by
      rw [div_le_iff₀ (by positivity)] at hceil
      linarith
    have hq := hcount n (by omega)
    have hmod := Nat.div_add_mod (n - N) t
    have hlt := Nat.mod_lt (n - N) ht
    have hqt : (n : ℝ) - N - t ≤ ((n - N) / t : ℕ) * t := by
      have h1 : n ≤ N + (n - N) / t * t + t := by
        have : t * ((n - N) / t) = (n - N) / t * t := Nat.mul_comm _ _
        omega
      have h2 : (n : ℝ) ≤ N + ((n - N) / t : ℕ) * t + t := by exact_mod_cast h1
      linarith
    have hqc : (((n - N) / t : ℕ) : ℝ) ≤ (X ∩ Set.Icc 1 n).ncard := by exact_mod_cast hq
    rw [hu]
    simp only
    rw [le_div_iff₀ hn0]
    have hkey : ((t : ℝ)⁻¹ - ε) * n * t = n - ε * t * n := by field_simp
    have h3 : ((t : ℝ)⁻¹ - ε) * n * t ≤ (X ∩ Set.Icc 1 n).ncard * t := by
      rw [hkey]
      nlinarith
    exact le_of_mul_le_mul_right h3 htR
  have hcob : IsCoboundedUnder (· ≥ ·) atTop u :=
    isCoboundedUnder_ge_of_le atTop (density_ratio_le_one X)
  have := le_liminf_of_le hcob hev
  rw [lowerDensity_def]
  linarith

/-- If `d(X) < 1/t`, then for every `N` there is `m > N` with `{m, …, m + t - 1} ∩ X = ∅`. -/
theorem exists_gap_of_lowerDensity_lt {X : Set ℕ} {t : ℕ} (ht : 0 < t)
    (h : lowerDensity X < (t : ℝ)⁻¹) (N : ℕ) : ∃ m, N < m ∧ ∀ i < t, m + i ∉ X := by
  by_contra hc
  simp only [not_exists, not_and, not_forall, not_not] at hc
  choose! e he heX using hc
  exact absurd h (not_lt.mpr (inv_le_lowerDensity_of_window_count ht
    fun _ _ ↦ window_hitting_card_le ht e he heX))

/-- The lower density of the empty set is `0`. -/
theorem lowerDensity_empty : lowerDensity (∅ : Set ℕ) = 0 := by
  rw [lowerDensity_def]
  simp

/-- A length `r ≥ 1` outside `AP(x, k)` has two equal blocks `U_{i,r} = U_{j,r}`, `i < j`. -/
theorem exists_pair_of_not_mem_AP {x : ℕ → α} {k r : ℕ} (hr : 0 < r) (h : r ∉ AP x k) :
    ∃ i j, i < j ∧ j < k ∧ blk x 0 r i = blk x 0 r j := by
  rw [mem_AP, isAntiPowerAt_iff] at h
  simp only [hr, true_and, not_forall, not_not] at h
  obtain ⟨i, j, hi, hj, hne, heq⟩ := h
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, hj, heq⟩
  · exact ⟨j, i, h, hi, heq.symm⟩

/-- **Theorem 4 for a fixed exponent `l`** (any alphabet). If
`d(AP(x, k)) < (1 + (k choose 2))⁻¹`, then for every `l` there is a word `u` with
`1 ≤ |u| ≤ (k - 1)(k choose 2)` such that `u^l` is a factor of `x`. -/
theorem theorem_4_pow {x : ℕ → α} {k : ℕ}
    (hx : lowerDensity (AP x k) < (1 + (k.choose 2 : ℝ))⁻¹) (l : ℕ) :
    ∃ u : List α, u ≠ [] ∧ u.length ≤ (k - 1) * k.choose 2 ∧ IsFactor (wpow u l) x := by
  obtain ⟨m, hm, hgap⟩ := exists_gap_of_lowerDensity_lt (t := 1 + k.choose 2) (by omega)
    (by push_cast; exact hx) ((l + 1) * ((k - 1) * k.choose 2))
  have hwin : ∀ r, m ≤ r → r ≤ m + k.choose 2 →
      ∃ i j, i < j ∧ j < k ∧ blk x 0 r i = blk x 0 r j := by
    intro r hr1 hr2
    have := hgap (r - m) (by omega)
    rw [Nat.add_sub_cancel' hr1] at this
    exact exists_pair_of_not_mem_AP (by omega) this
  obtain ⟨a, p, hp0, hpM, -, hpow⟩ := core hm.le hwin
  refine ⟨List.ofFn fun t : Fin p ↦ x (a + t), ?_, by rw [List.length_ofFn]; exact hpM,
    isFactor_wpow_of_isPowerAt hpow⟩
  rw [← List.length_pos_iff, List.length_ofFn]
  exact hp0

/-- **Theorem 4** (`prop:luca`), for a finite alphabet. If
`d(AP(x, k)) < (1 + (k choose 2))⁻¹`, then there is a word `u` with
`1 ≤ |u| ≤ (k - 1)(k choose 2)` such that `u^l` is a factor of `x` for every `l`. -/
theorem theorem_4 [Finite α] {x : ℕ → α} {k : ℕ}
    (hx : lowerDensity (AP x k) < (1 + (k.choose 2 : ℝ))⁻¹) :
    ∃ u : List α, u ≠ [] ∧ u.length ≤ (k - 1) * k.choose 2 ∧ ∀ l, IsFactor (wpow u l) x := by
  choose g hg0 hgM hgf using theorem_4_pow hx
  let G : ℕ → {u : List α // u.length ≤ (k - 1) * k.choose 2} := fun l ↦ ⟨g l, hgM l⟩
  have : Finite {u : List α // u.length ≤ (k - 1) * k.choose 2} :=
    (List.finite_length_le α _).to_subtype
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber G
  have hy' : (G ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  obtain ⟨l₀, hl₀⟩ := hy'.nonempty
  have hGl₀ : G l₀ = y := hl₀
  refine ⟨y.1, hGl₀ ▸ hg0 l₀, y.2, fun l ↦ ?_⟩
  obtain ⟨l', hl', hll'⟩ := hy'.exists_gt l
  have hGl' : G l' = y := hl'
  rw [← hGl']
  exact (hgf l').wpow_mono hll'.le

/-- **Theorem 1** (`thm:main`). Every infinite word contains powers of every order or
anti-powers of every order. -/
theorem theorem_1 (x : ℕ → α) :
    (∀ l, ∃ u : List α, u ≠ [] ∧ IsFactor (wpow u l) x) ∨
      ∀ k, ∃ a m, IsAntiPowerAt x a m k := by
  by_cases h : ∀ k, ∃ a m, IsAntiPowerAt x a m k
  · exact Or.inr h
  · left
    simp only [not_forall, not_exists] at h
    obtain ⟨k, hk⟩ := h
    have hAP : AP x k = ∅ := Set.eq_empty_of_forall_notMem fun m hm ↦ hk 0 m (mem_AP.mp hm)
    have hd : lowerDensity (AP x k) < (1 + (k.choose 2 : ℝ))⁻¹ := by
      rw [hAP, lowerDensity_empty]
      positivity
    intro l
    obtain ⟨u, hu, -, hf⟩ := theorem_4_pow hd l
    exact ⟨u, hu, hf⟩

/-- **Theorem 6** (`thm:main2`), for a finite alphabet. If `x` is `ω`-power-free, then for
every `k` there is an occurrence of a `k`-anti-power starting at every position of `x`. -/
theorem theorem_6 [Finite α] {x : ℕ → α} (hx : OmegaPowerFree x) (k a : ℕ) :
    ∃ m, IsAntiPowerAt x a m k := by
  by_contra h
  simp only [not_exists] at h
  have hblk : ∀ m j, blk (fun n ↦ x (a + n)) 0 m j = blk x a m j := by
    intro m j
    funext t
    simp only [blk_apply, zero_add, Nat.add_assoc]
  have hAP : AP (fun n ↦ x (a + n)) k = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun m hm ↦ h m ?_
    rw [mem_AP, isAntiPowerAt_iff] at hm
    simp only [hblk] at hm
    exact isAntiPowerAt_iff.mpr hm
  obtain ⟨u, hu, -, hf⟩ := theorem_4 (x := fun n ↦ x (a + n))
    (by rw [hAP, lowerDensity_empty]; positivity)
  obtain ⟨l, hl⟩ := omegaPowerFree_iff.mp hx u hu (by simpa [wpow_one] using (hf 1).of_shift)
  exact hl (hf l).of_shift

/-- Either a `k`-anti-power prefix of block length `r ∈ [m, m + C]` exists, or the core
argument applies. -/
theorem power_or_antiPower (x : ℕ → α) {k l m : ℕ}
    (hm : (l + 1) * ((k - 1) * k.choose 2) ≤ m) (hm0 : 0 < m) :
    (∃ a p, a + l * p ≤ k * (m + k.choose 2) ∧ IsPowerAt x a p l) ∨
      (∃ a r, a + k * r ≤ k * (m + k.choose 2) ∧ IsAntiPowerAt x a r k) := by
  by_cases h : ∃ r, m ≤ r ∧ r ≤ m + k.choose 2 ∧ IsAntiPowerAt x 0 r k
  · obtain ⟨r, -, hr2, hr⟩ := h
    exact Or.inr ⟨0, r, by rw [zero_add]; exact Nat.mul_le_mul_left k hr2, hr⟩
  · left
    have hwin : ∀ r, m ≤ r → r ≤ m + k.choose 2 →
        ∃ i j, i < j ∧ j < k ∧ blk x 0 r i = blk x 0 r j := fun r h1 h2 ↦
      exists_pair_of_not_mem_AP (by omega) fun hr ↦ h ⟨r, h1, h2, mem_AP.mp hr⟩
    obtain ⟨a, p, -, -, hap, hpow⟩ := core hm hwin
    exact ⟨a, p, hap, hpow⟩

/-- **Theorem 14** (`thm:mainF`), existence of `N(l, k)`. There is `N` such that every word of
length `N` (the first `N` letters of any `x`) contains an `l`-power or a `k`-anti-power. -/
theorem theorem_14 (l k : ℕ) : ∃ N, ∀ x : ℕ → α,
    (∃ a p, a + l * p ≤ N ∧ IsPowerAt x a p l) ∨
      (∃ a m, a + k * m ≤ N ∧ IsAntiPowerAt x a m k) :=
  ⟨k * ((l + 1) * ((k - 1) * k.choose 2) + 1 + k.choose 2), fun x ↦
    power_or_antiPower x (m := (l + 1) * ((k - 1) * k.choose 2) + 1) (by omega) (by omega)⟩

/-- **Theorem 14** (`thm:mainF`), upper bound `N(k, k) ≤ k^3 (k choose 2)`. Every word of
length `k^3 (k choose 2)` contains a `k`-power or a `k`-anti-power. -/
theorem theorem_14_upper {k : ℕ} (hk : 2 ≤ k) (x : ℕ → α) :
    (∃ a p, a + k * p ≤ k ^ 3 * k.choose 2 ∧ IsPowerAt x a p k) ∨
      (∃ a m, a + k * m ≤ k ^ 3 * k.choose 2 ∧ IsAntiPowerAt x a m k) := by
  have hC : 0 < k.choose 2 := Nat.choose_pos hk
  have hN : k * ((k + 1) * ((k - 1) * k.choose 2) + k.choose 2) = k ^ 3 * k.choose 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [← hN]
  exact power_or_antiPower x le_rfl (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hC))

end Papers.arxiv_1606_02868
