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

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Words, powers and anti-powers

Definitions of Sections 2 and 3 of Fici–Restivo–Silva–Zamboni, *Anti-Powers in Infinite Words*
(`Antipowers_jv_rev1.tex:141–190`), and Lemma 3.1 (`lem:antonio`).

An infinite word is a map `x : ℕ → α`. Positions are indexed from `0`, so the paper's letter
`x_n` (`n ≥ 1`) is `x (n - 1)`. A finite word is a `List α`.

## Main declarations

- `blk x a m j`: the `j`-th block of length `m` of the suffix of `x` starting at position `a`.
- `IsPowerAt x a p k`: `x` has the `k`-th power of a word of length `p` at position `a`.
- `IsAntiPowerAt x a m k`: `x` has a `k`-anti-power with blocks of length `m` at position `a`.
- `P x k`, `AP x k`: the sets `P(x, k)` and `AP(x, k)`.
- `lowerDensity X`: the lower density `d(X) = liminf |X ∩ {1, …, n}| / n`.
- `IsFactor u x`, `wpow u l` (`u^l`), `OmegaPowerFree x`.
- `lemma_3_1`: **Lemma 3.1.** If `w = uv` and `v` is a border of `w` with `|w| ≥ l|u|`, then
  `u^l` is a prefix of `w`.
-/

public section

namespace Papers.arxiv_1606_02868

variable {α : Type*}

/-- The `j`-th block of length `m` of the suffix of `x` starting at position `a`:
`x_{a + jm + 1} ⋯ x_{a + (j+1)m}` in the paper's `1`-based indexing. -/
def blk (x : ℕ → α) (a m j : ℕ) : Fin m → α := fun t ↦ x (a + j * m + t)

/-- `x` has an occurrence of a *`k`-anti-power* with blocks of length `m ≥ 1` at position `a`:
its `k` consecutive blocks of length `m` starting at `a` are pairwise distinct. -/
def IsAntiPowerAt (x : ℕ → α) (a m k : ℕ) : Prop :=
  0 < m ∧ ∀ i j, i < k → j < k → i ≠ j → blk x a m i ≠ blk x a m j

/-- `x` has an occurrence of the `k`-th power `u^k` of a word `u` of length `p ≥ 1` at
position `a`. -/
def IsPowerAt (x : ℕ → α) (a p k : ℕ) : Prop :=
  0 < p ∧ ∀ t < k * p, x (a + t) = x (a + t % p)

/-- `P(x, k)`: the lengths `m ≥ 1` such that the prefix of length `km` is a `k`-power. -/
def P (x : ℕ → α) (k : ℕ) : Set ℕ :=
  {m | 0 < m ∧ ∀ i j, i < k → j < k → blk x 0 m i = blk x 0 m j}

/-- `AP(x, k)`: the lengths `m ≥ 1` such that the prefix of length `km` is a `k`-anti-power. -/
def AP (x : ℕ → α) (k : ℕ) : Set ℕ := {m | IsAntiPowerAt x 0 m k}

/-- The lower density `d(X) = liminf_{n → ∞} |X ∩ {1, …, n}| / n`. -/
noncomputable def lowerDensity (X : Set ℕ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ ((X ∩ Set.Icc 1 n).ncard : ℝ) / n) Filter.atTop

/-- The finite word `u` is a *factor* of the infinite word `x`. -/
def IsFactor (u : List α) (x : ℕ → α) : Prop :=
  ∃ a, ∀ t < u.length, u[t]? = some (x (a + t))

/-- The power `u^l = u u ⋯ u` (`l` copies). -/
def wpow (u : List α) (l : ℕ) : List α := (List.replicate l u).flatten

/-- `x` is *`ω`-power-free*: every nonempty factor `u` has some power `u^l` that is not a
factor. -/
def OmegaPowerFree (x : ℕ → α) : Prop :=
  ∀ u : List α, u ≠ [] → IsFactor u x → ∃ l, ¬IsFactor (wpow u l) x

/-- `x` *avoids `k`-anti-powers*: no factor of `x` is a `k`-anti-power. -/
def AvoidsAntiPowers (x : ℕ → α) (k : ℕ) : Prop := ∀ a m, ¬IsAntiPowerAt x a m k

/-- `x` is *ultimately periodic*. -/
def IsUltPeriodic (x : ℕ → α) : Prop := ∃ N p, 0 < p ∧ ∀ n, N ≤ n → x (n + p) = x n

theorem blk_apply (x : ℕ → α) (a m j : ℕ) (t : Fin m) : blk x a m j t = x (a + j * m + t) := by
  rw [blk]

theorem isAntiPowerAt_iff {x : ℕ → α} {a m k : ℕ} :
    IsAntiPowerAt x a m k ↔ 0 < m ∧ ∀ i j, i < k → j < k → i ≠ j → blk x a m i ≠ blk x a m j :=
  Iff.rfl

theorem isPowerAt_iff {x : ℕ → α} {a p k : ℕ} :
    IsPowerAt x a p k ↔ 0 < p ∧ ∀ t < k * p, x (a + t) = x (a + t % p) := Iff.rfl

theorem mem_P {x : ℕ → α} {k m : ℕ} :
    m ∈ P x k ↔ 0 < m ∧ ∀ i j, i < k → j < k → blk x 0 m i = blk x 0 m j := Iff.rfl

theorem mem_AP {x : ℕ → α} {k m : ℕ} : m ∈ AP x k ↔ IsAntiPowerAt x 0 m k := Iff.rfl

/-- `P(x, k) ∩ AP(x, k) = ∅` for `k ≥ 2`. -/
theorem P_inter_AP {x : ℕ → α} {k : ℕ} (hk : 2 ≤ k) : P x k ∩ AP x k = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun m ⟨hP, hAP⟩ ↦ ?_
  exact (isAntiPowerAt_iff.mp (mem_AP.mp hAP)).2 0 1 (by omega) (by omega) (by omega)
    ((mem_P.mp hP).2 0 1 (by omega) (by omega))

theorem lowerDensity_def (X : Set ℕ) :
    lowerDensity X =
      Filter.liminf (fun n : ℕ ↦ ((X ∩ Set.Icc 1 n).ncard : ℝ) / n) Filter.atTop := by
  rw [lowerDensity]

theorem isFactor_iff {u : List α} {x : ℕ → α} :
    IsFactor u x ↔ ∃ a, ∀ t < u.length, u[t]? = some (x (a + t)) := Iff.rfl

theorem omegaPowerFree_iff {x : ℕ → α} :
    OmegaPowerFree x ↔ ∀ u : List α, u ≠ [] → IsFactor u x → ∃ l, ¬IsFactor (wpow u l) x :=
  Iff.rfl

theorem avoidsAntiPowers_iff {x : ℕ → α} {k : ℕ} :
    AvoidsAntiPowers x k ↔ ∀ a m, ¬IsAntiPowerAt x a m k := Iff.rfl

theorem isUltPeriodic_iff {x : ℕ → α} :
    IsUltPeriodic x ↔ ∃ N p, 0 < p ∧ ∀ n, N ≤ n → x (n + p) = x n := Iff.rfl

theorem blk_eq_blk_iff {x : ℕ → α} {a m i j : ℕ} :
    blk x a m i = blk x a m j ↔ ∀ t < m, x (a + i * m + t) = x (a + j * m + t) := by
  constructor
  · intro h t ht
    exact congrFun h ⟨t, ht⟩
  · intro h
    funext t
    exact h t t.2

theorem wpow_zero (u : List α) : wpow u 0 = [] := by
  simp [wpow]

theorem wpow_succ (u : List α) (l : ℕ) : wpow u (l + 1) = u ++ wpow u l := by
  simp [wpow, List.replicate_succ]

theorem length_wpow (u : List α) (l : ℕ) : (wpow u l).length = l * u.length := by
  induction l with
  | zero => simp [wpow_zero]
  | succ l ih => rw [wpow_succ, List.length_append, ih]; ring

theorem wpow_nil (l : ℕ) : wpow ([] : List α) l = [] := by
  induction l with
  | zero => exact wpow_zero _
  | succ l ih => rw [wpow_succ, ih, List.nil_append]

/-- The letters of `u^l`: `(u^l)[t] = u[t mod |u|]`. -/
theorem getElem?_wpow (u : List α) (l : ℕ) {t : ℕ} (ht : t < l * u.length) :
    (wpow u l)[t]? = u[t % u.length]? := by
  induction l generalizing t with
  | zero => simp at ht
  | succ l ih =>
    rw [wpow_succ]
    by_cases htu : t < u.length
    · rw [List.getElem?_append_left htu, Nat.mod_eq_of_lt htu]
    · replace htu := Nat.le_of_not_lt htu
      rw [List.getElem?_append_right htu, ih (by rw [Nat.succ_mul] at ht; omega),
        ← Nat.mod_eq_sub_mod htu]

/-- A word with period `p` on `[0, L)` is determined by its first `p` letters. -/
theorem eq_mod_of_shift {β : Type*} (f : ℕ → β) {p L : ℕ} (hp : 0 < p)
    (h : ∀ t, t + p < L → f (t + p) = f t) : ∀ t < L, f t = f (t % p) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases htp : t < p
    · rw [Nat.mod_eq_of_lt htp]
    · replace htp := Nat.le_of_not_lt htp
      have e : t - p + p = t := Nat.sub_add_cancel htp
      rw [← e, h (t - p) (by omega), e, ih (t - p) (by omega) (by omega),
        ← Nat.mod_eq_sub_mod htp]

/-- **Lemma 3.1** (`lem:antonio`). Let `v` be a border of `w` and `w = uv`. If
`|w| ≥ l |u|`, then `u^l` is a prefix of `w`. -/
theorem lemma_3_1 {u v w : List α} (hw : w = u ++ v) (hv : v <+: w) {l : ℕ}
    (hl : l * u.length ≤ w.length) : wpow u l <+: w := by
  rcases Nat.eq_zero_or_pos u.length with hu | hu
  · rw [List.length_eq_zero_iff.mp hu, wpow_nil]
    exact List.nil_prefix
  have hpre : ∀ {l₁ l₂ : List α}, l₁ <+: l₂ ↔
      l₁.length ≤ l₂.length ∧ ∀ i < l₁.length, l₂[i]? = l₁[i]? := by
    intro l₁ l₂
    rw [List.prefix_iff_getElem?]
    refine ⟨fun h ↦ ⟨?_, fun i hi ↦ by rw [h i hi, List.getElem?_eq_getElem hi]⟩,
      fun h i hi ↦ by rw [h.2 i hi, List.getElem?_eq_getElem hi]⟩
    by_contra hc
    have := h l₂.length (by omega)
    rw [List.getElem?_eq_none le_rfl] at this
    simp at this
  have hper : ∀ t < w.length, w[t]? = w[t % u.length]? := by
    refine eq_mod_of_shift (fun t ↦ w[t]?) hu fun t ht ↦ ?_
    have hvt : t < v.length := by rw [hw, List.length_append] at ht; omega
    have h1 := (hpre.mp hv).2 t hvt
    rw [h1, hw, List.getElem?_append_right (by omega), Nat.add_sub_cancel]
  refine hpre.mpr ⟨by rw [length_wpow]; exact hl, fun t ht ↦ ?_⟩
  rw [length_wpow] at ht
  rw [getElem?_wpow u l ht, hper t (by omega), hw,
    List.getElem?_append_left (Nat.mod_lt _ hu)]

/-- An occurrence of a power gives the corresponding factor `u^k`. -/
theorem isFactor_wpow_of_isPowerAt {x : ℕ → α} {a p k : ℕ} (h : IsPowerAt x a p k) :
    IsFactor (wpow (List.ofFn fun t : Fin p ↦ x (a + t)) k) x := by
  obtain ⟨hp, h⟩ := h
  refine ⟨a, fun t ht ↦ ?_⟩
  rw [length_wpow, List.length_ofFn] at ht
  rw [getElem?_wpow _ _ (by rw [List.length_ofFn]; exact ht), List.length_ofFn,
    List.getElem?_ofFn, h t ht]
  simp [Nat.mod_lt _ hp]

/-- If `u^l` is a factor and `l' ≤ l`, then `u^{l'}` is a factor. -/
theorem IsFactor.wpow_mono {u : List α} {x : ℕ → α} {l l' : ℕ} (h : IsFactor (wpow u l) x)
    (hl : l' ≤ l) : IsFactor (wpow u l') x := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun t ht ↦ ?_⟩
  rw [length_wpow] at ht
  have ht' : t < l * u.length := lt_of_lt_of_le ht (Nat.mul_le_mul_right _ hl)
  rw [getElem?_wpow u l' ht, ← getElem?_wpow u l ht']
  exact ha t (by rw [length_wpow]; exact ht')

/-- A factor of a suffix of `x` is a factor of `x`. -/
theorem IsFactor.of_shift {u : List α} {x : ℕ → α} {a : ℕ} (h : IsFactor u fun n ↦ x (a + n)) :
    IsFactor u x := by
  obtain ⟨b, hb⟩ := h
  exact ⟨a + b, fun t ht ↦ by rw [hb t ht, Nat.add_assoc]⟩

/-- `u = u^1`. -/
theorem wpow_one (u : List α) : wpow u 1 = u := by
  rw [wpow_succ, wpow_zero, List.append_nil]

end Papers.arxiv_1606_02868
