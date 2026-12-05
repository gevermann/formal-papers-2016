module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonstandard Numbers and Asymptotic Notation

Ultrafilter-based nonstandard natural numbers (`UltraNat`), integers (`UltraInt`), and reals
(`UltraReal`), together with nonprincipal ultrafilters on `ℕ` and the asymptotic predicates
`IsBounded`, `IsUnbounded`, `IsInfinitesimal`, `IsBigO`, and `IsLittleO` from Section 2 of
Terence Tao and Van Vu, *Sum-avoiding sets in groups* (`arXiv:1603.03068`).

## Main declarations

* `Papers.arxiv_1603_03068.exists_nonprincipal_ultrafilter`,
  `Papers.arxiv_1603_03068.le_atTop_of_le_cofinite`: nonprincipal ultrafilters on `ℕ`.
* `Papers.arxiv_1603_03068.UltraNat`, `Papers.arxiv_1603_03068.UltraInt`,
  `Papers.arxiv_1603_03068.UltraReal`, `Papers.arxiv_1603_03068.UltraNat.toUltraReal`,
  `Papers.arxiv_1603_03068.UltraInt.toUltraReal`: nonstandard numbers and canonical embeddings
  into `*ℝ`.
* `Papers.arxiv_1603_03068.IsBounded`, `Papers.arxiv_1603_03068.IsUnbounded`,
  `Papers.arxiv_1603_03068.IsInfinitesimal`, `Papers.arxiv_1603_03068.IsBigO`,
  `Papers.arxiv_1603_03068.IsLittleO`,
  `Papers.arxiv_1603_03068.isBounded_toUltraReal_iff_exists_nat`,
  `Papers.arxiv_1603_03068.not_isLittleO_iff_exists_pos_mul_le`: asymptotic order predicates.

## Source correspondence

* `taovu2016.tex` (`arXiv:1603.03068`), Section 2
  (lines 294–320): nonprincipal ultrafilters, `*ℕ`, `*ℤ`, `*ℝ`, bounded/unbounded/infinitesimal
  numbers, and `O(·)` / `o(·)` asymptotic notation.

-/

@[expose] public section

namespace Papers.arxiv_1603_03068

open Filter

/-! ### Nonprincipal Ultrafilters and Nonstandard Numbers -/

/-- There exists a nonprincipal ultrafilter on `ℕ`, i.e., an ultrafilter finer than `cofinite`. -/
theorem exists_nonprincipal_ultrafilter :
    ∃ α : Ultrafilter ℕ, (α : Filter ℕ) ≤ Filter.cofinite :=
  @Ultrafilter.exists_le ℕ Filter.cofinite Filter.cofinite_neBot

/-- A nonprincipal ultrafilter on `ℕ` is finer than `Filter.atTop`. -/
theorem le_atTop_of_le_cofinite {α : Ultrafilter ℕ} (hα : (α : Filter ℕ) ≤ Filter.cofinite) :
    (α : Filter ℕ) ≤ Filter.atTop :=
  hα.trans_eq Nat.cofinite_eq_atTop

/-- Nonstandard natural numbers `*ℕ` formed as germs of `ℕ`-sequences at `α`. -/
abbrev UltraNat (α : Ultrafilter ℕ) : Type := Filter.Germ (α : Filter ℕ) ℕ

/-- Nonstandard integers `*ℤ` formed as germs of `ℤ`-sequences at `α`. -/
abbrev UltraInt (α : Ultrafilter ℕ) : Type := Filter.Germ (α : Filter ℕ) ℤ

/-- Nonstandard real numbers `*ℝ` formed as germs of `ℝ`-sequences at `α`. -/
abbrev UltraReal (α : Ultrafilter ℕ) : Type := Filter.Germ (α : Filter ℕ) ℝ

/-- Canonical embedding of nonstandard natural numbers into nonstandard reals. -/
def UltraNat.toUltraReal {α : Ultrafilter ℕ} : UltraNat α → UltraReal α :=
  Filter.Germ.map Nat.cast

/-- Canonical embedding of nonstandard integers into nonstandard reals. -/
def UltraInt.toUltraReal {α : Ultrafilter ℕ} : UltraInt α → UltraReal α :=
  Filter.Germ.map Int.cast

section UltraNumbers

variable {α : Ultrafilter ℕ}

private lemma ultraReal_const_zero : ((0 : ℝ) : UltraReal α) = 0 := rfl
private lemma ultraReal_const_one : ((1 : ℝ) : UltraReal α) = 1 := rfl
private lemma ultraReal_const_add (a b : ℝ) :
    ((a + b : ℝ) : UltraReal α) = (a : UltraReal α) + (b : UltraReal α) := rfl
private lemma ultraReal_const_mul (a b : ℝ) :
    ((a * b : ℝ) : UltraReal α) = (a : UltraReal α) * (b : UltraReal α) := rfl
private lemma ultraReal_const_nonneg {c : ℝ} (hc : 0 ≤ c) :
    (0 : UltraReal α) ≤ (c : UltraReal α) := Filter.Germ.const_le hc
private lemma ultraReal_const_pos {c : ℝ} (hc : 0 < c) :
    (0 : UltraReal α) < (c : UltraReal α) := Filter.Germ.const_lt hc

@[simp]
theorem UltraNat.toUltraReal_coe (f : ℕ → ℕ) :
    UltraNat.toUltraReal (f : UltraNat α) = ((fun n ↦ (f n : ℝ)) : UltraReal α) := rfl

@[simp]
theorem UltraNat.toUltraReal_zero : UltraNat.toUltraReal (0 : UltraNat α) = 0 :=
  Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ Nat.cast_zero

@[simp]
theorem UltraNat.toUltraReal_one : UltraNat.toUltraReal (1 : UltraNat α) = 1 :=
  Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ Nat.cast_one

@[simp]
theorem UltraNat.toUltraReal_natCast (n : ℕ) :
    UltraNat.toUltraReal (n : UltraNat α) = (n : UltraReal α) :=
  Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl

@[simp]
theorem UltraNat.toUltraReal_add (x y : UltraNat α) :
    UltraNat.toUltraReal (x + y) = UltraNat.toUltraReal x + UltraNat.toUltraReal y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦ Filter.Germ.coe_eq.2 <|
    Filter.Eventually.of_forall fun n ↦ Nat.cast_add (f n) (g n)

@[simp]
theorem UltraNat.toUltraReal_mul (x y : UltraNat α) :
    UltraNat.toUltraReal (x * y) = UltraNat.toUltraReal x * UltraNat.toUltraReal y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦ Filter.Germ.coe_eq.2 <|
    Filter.Eventually.of_forall fun n ↦ Nat.cast_mul (f n) (g n)

@[simp]
theorem UltraNat.toUltraReal_le_iff {x y : UltraNat α} :
    UltraNat.toUltraReal x ≤ UltraNat.toUltraReal y ↔ x ≤ y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦ by
    simp only [UltraNat.toUltraReal_coe, Filter.Germ.coe_le, Filter.EventuallyLE, Nat.cast_le]

@[simp]
theorem UltraNat.toUltraReal_lt_iff {x y : UltraNat α} :
    UltraNat.toUltraReal x < UltraNat.toUltraReal y ↔ x < y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦ by
    simp only [UltraNat.toUltraReal_coe, Filter.Germ.coe_lt, Nat.cast_lt]

@[simp]
theorem UltraNat.toUltraReal_inj {x y : UltraNat α} :
    UltraNat.toUltraReal x = UltraNat.toUltraReal y ↔ x = y := by
  simp only [le_antisymm_iff, UltraNat.toUltraReal_le_iff]

theorem UltraNat.toUltraReal_nonneg (x : UltraNat α) : 0 ≤ UltraNat.toUltraReal x := by
  rw [← UltraNat.toUltraReal_zero, UltraNat.toUltraReal_le_iff]
  exact Filter.Germ.inductionOn x fun f ↦ Filter.Eventually.of_forall fun n ↦ Nat.zero_le (f n)

theorem UltraNat.toUltraReal_pos_iff {x : UltraNat α} :
    0 < UltraNat.toUltraReal x ↔ 0 < x := by
  rw [← UltraNat.toUltraReal_zero, UltraNat.toUltraReal_lt_iff]

@[simp]
theorem UltraNat.toUltraReal_abs (x : UltraNat α) :
    |UltraNat.toUltraReal x| = UltraNat.toUltraReal x :=
  abs_of_nonneg (UltraNat.toUltraReal_nonneg x)

@[simp]
theorem UltraInt.toUltraReal_coe (f : ℕ → ℤ) :
    UltraInt.toUltraReal (f : UltraInt α) = ((fun n ↦ (f n : ℝ)) : UltraReal α) := rfl

@[simp]
theorem UltraInt.toUltraReal_zero : UltraInt.toUltraReal (0 : UltraInt α) = 0 :=
  Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ Int.cast_zero

@[simp]
theorem UltraInt.toUltraReal_one : UltraInt.toUltraReal (1 : UltraInt α) = 1 :=
  Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ Int.cast_one

@[simp]
theorem UltraInt.toUltraReal_natCast (n : ℕ) :
    UltraInt.toUltraReal (n : UltraInt α) = (n : UltraReal α) :=
  Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ Int.cast_natCast n

@[simp]
theorem UltraInt.toUltraReal_intCast (n : ℤ) :
    UltraInt.toUltraReal (n : UltraInt α) = (n : UltraReal α) :=
  Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl

@[simp]
theorem UltraInt.toUltraReal_add (x y : UltraInt α) :
    UltraInt.toUltraReal (x + y) = UltraInt.toUltraReal x + UltraInt.toUltraReal y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦ Filter.Germ.coe_eq.2 <|
    Filter.Eventually.of_forall fun n ↦ Int.cast_add (f n) (g n)

@[simp]
theorem UltraInt.toUltraReal_neg (x : UltraInt α) :
    UltraInt.toUltraReal (-x) = -UltraInt.toUltraReal x :=
  Filter.Germ.inductionOn x fun f ↦ Filter.Germ.coe_eq.2 <|
    Filter.Eventually.of_forall fun n ↦ Int.cast_neg (f n)

@[simp]
theorem UltraInt.toUltraReal_sub (x y : UltraInt α) :
    UltraInt.toUltraReal (x - y) = UltraInt.toUltraReal x - UltraInt.toUltraReal y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦ Filter.Germ.coe_eq.2 <|
    Filter.Eventually.of_forall fun n ↦ Int.cast_sub (f n) (g n)

@[simp]
theorem UltraInt.toUltraReal_mul (x y : UltraInt α) :
    UltraInt.toUltraReal (x * y) = UltraInt.toUltraReal x * UltraInt.toUltraReal y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦ Filter.Germ.coe_eq.2 <|
    Filter.Eventually.of_forall fun n ↦ Int.cast_mul (f n) (g n)

@[simp]
theorem UltraInt.toUltraReal_le_iff {x y : UltraInt α} :
    UltraInt.toUltraReal x ≤ UltraInt.toUltraReal y ↔ x ≤ y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦ by
    simp only [UltraInt.toUltraReal_coe, Filter.Germ.coe_le, Filter.EventuallyLE, Int.cast_le]

@[simp]
theorem UltraInt.toUltraReal_lt_iff {x y : UltraInt α} :
    UltraInt.toUltraReal x < UltraInt.toUltraReal y ↔ x < y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦ by
    simp only [UltraInt.toUltraReal_coe, Filter.Germ.coe_lt, Int.cast_lt]

@[simp]
theorem UltraInt.toUltraReal_inj {x y : UltraInt α} :
    UltraInt.toUltraReal x = UltraInt.toUltraReal y ↔ x = y := by
  simp only [le_antisymm_iff, UltraInt.toUltraReal_le_iff]

@[simp]
theorem UltraInt.toUltraReal_abs (x : UltraInt α) :
    |UltraInt.toUltraReal x| = UltraInt.toUltraReal |x| :=
  Filter.Germ.inductionOn x fun f ↦ by
    rw [Filter.Germ.abs_def, Filter.Germ.abs_def]
    exact Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ by
      simp only [Function.comp_apply, Int.cast_abs]

private lemma eventually_eq_const_of_eventually_le {f : ℕ → ℕ} :
    ∀ M : ℕ, (∀ᶠ n in (α : Filter ℕ), f n ≤ M) →
      ∃ m : ℕ, m ≤ M ∧ ∀ᶠ n in (α : Filter ℕ), f n = m := by
  intro M
  induction M with
  | zero =>
    intro h
    exact ⟨0, le_rfl, h.mono fun n hn ↦ Nat.le_zero.mp hn⟩
  | succ M ih =>
    intro h
    rcases α.em (fun n ↦ f n = M + 1) with heq | hne
    · exact ⟨M + 1, le_rfl, heq⟩
    · have hle : ∀ᶠ n in (α : Filter ℕ), f n ≤ M :=
        (h.and hne).mono fun n ⟨h1, h2⟩ ↦ Nat.lt_succ_iff.mp (lt_of_le_of_ne h1 h2)
      obtain ⟨m, hmle, hmeq⟩ := ih hle
      exact ⟨m, Nat.le_succ_of_le hmle, hmeq⟩

/-- Every nonstandard natural number bounded above by a standard natural number is standard. -/
theorem UltraNat.exists_eq_const_of_le_const {N : UltraNat α} {M : ℕ}
    (h : N ≤ (M : UltraNat α)) : ∃ n : ℕ, n ≤ M ∧ N = (n : UltraNat α) := by
  refine Filter.Germ.inductionOn N (fun f hf ↦ ?_) h
  rw [← Filter.Germ.natCast_def M, Filter.Germ.coe_le] at hf
  obtain ⟨n, hnle, hneq⟩ := eventually_eq_const_of_eventually_le M hf
  exact ⟨n, hnle, Filter.Germ.coe_eq.2 hneq⟩

theorem UltraNat.pos_iff_ne_zero {N : UltraNat α} : 0 < N ↔ N ≠ 0 := by
  refine Filter.Germ.inductionOn N fun f ↦ ?_
  change ((fun _ ↦ 0 : ℕ → ℕ) : UltraNat α) < f ↔
    (f : UltraNat α) ≠ ((fun _ ↦ 0 : ℕ → ℕ) : UltraNat α)
  rw [Filter.Germ.coe_lt, ne_eq, Filter.Germ.coe_eq]
  change (∀ᶠ n in (α : Filter ℕ), 0 < f n) ↔ ¬ ∀ᶠ n in (α : Filter ℕ), f n = 0
  rw [← Ultrafilter.eventually_not]
  simp only [Nat.pos_iff_ne_zero]

/-! ### Asymptotic Predicates on Nonstandard Reals -/

/-- A nonstandard real `x` is bounded if `|x| ≤ C` for some standard real `C`. -/
def IsBounded (x : UltraReal α) : Prop := ∃ C : ℝ, |x| ≤ (C : UltraReal α)

/-- A nonstandard real `x` is unbounded if it is not bounded. -/
def IsUnbounded (x : UltraReal α) : Prop := ¬ IsBounded x

/-- A nonstandard real `x` is infinitesimal if `|x| ≤ ε` for every standard real `ε > 0`. -/
def IsInfinitesimal (x : UltraReal α) : Prop := ∀ ε : ℝ, 0 < ε → |x| ≤ (ε : UltraReal α)

/-- Big-O relation `X = O(Y)` on `*ℝ`: `|X| ≤ C * Y` for some standard `C > 0`. -/
def IsBigO (X Y : UltraReal α) : Prop := ∃ C : ℝ, 0 < C ∧ |X| ≤ (C : UltraReal α) * Y

/-- Little-o relation `X = o(Y)` on `*ℝ`: `|X| ≤ ε * Y` for every standard `ε > 0`. -/
def IsLittleO (X Y : UltraReal α) : Prop := ∀ ε : ℝ, 0 < ε → |X| ≤ (ε : UltraReal α) * Y

/-- A nonstandard natural number is bounded if and only if it is standard. -/
theorem isBounded_toUltraReal_iff_exists_nat (N : UltraNat α) :
    IsBounded (UltraNat.toUltraReal N) ↔ ∃ n : ℕ, N = (n : UltraNat α) := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨M, hM⟩ := exists_nat_ge C
    have hle : UltraNat.toUltraReal N ≤ (M : UltraReal α) := by
      calc UltraNat.toUltraReal N
          = |UltraNat.toUltraReal N| := (UltraNat.toUltraReal_abs N).symm
        _ ≤ (C : UltraReal α) := hC
        _ ≤ ((M : ℝ) : UltraReal α) := Filter.Germ.const_le hM
        _ = (M : UltraReal α) := by norm_cast
    rw [← UltraNat.toUltraReal_natCast, UltraNat.toUltraReal_le_iff] at hle
    obtain ⟨n, _, rfl⟩ := UltraNat.exists_eq_const_of_le_const hle
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    rw [UltraNat.toUltraReal_abs, UltraNat.toUltraReal_natCast]
    norm_cast

/-- A nonstandard natural number is unbounded if and only if it exceeds every standard natural
number. -/
theorem isUnbounded_toUltraReal_iff_forall_lt (N : UltraNat α) :
    IsUnbounded (UltraNat.toUltraReal N) ↔ ∀ m : ℕ, (m : UltraNat α) < N := by
  rw [IsUnbounded, isBounded_toUltraReal_iff_exists_nat]
  constructor
  · intro h m
    by_contra hm
    rw [not_lt] at hm
    obtain ⟨n, _, rfl⟩ := UltraNat.exists_eq_const_of_le_const hm
    exact h ⟨n, rfl⟩
  · rintro h ⟨n, rfl⟩
    exact (lt_irrefl (n : UltraNat α)) (h n)

theorem isBigO_iff_isBounded_div {X Y : UltraReal α} (hY : 0 < Y) :
    IsBigO X Y ↔ IsBounded (X / Y) := by
  constructor
  · rintro ⟨C, _, hC⟩
    refine ⟨C, ?_⟩
    rw [abs_div, abs_of_pos hY, div_le_iff₀ hY]
    exact hC
  · rintro ⟨C, hC⟩
    refine ⟨max C 1, by positivity, ?_⟩
    rw [abs_div, abs_of_pos hY, div_le_iff₀ hY] at hC
    have hmax : (C : UltraReal α) ≤ ((max C 1 : ℝ) : UltraReal α) :=
      Filter.Germ.const_le (le_max_left C 1)
    exact hC.trans (mul_le_mul_of_nonneg_right hmax hY.le)

theorem isLittleO_iff_isInfinitesimal_div {X Y : UltraReal α} (hY : 0 < Y) :
    IsLittleO X Y ↔ IsInfinitesimal (X / Y) := by
  constructor
  · intro h ε hε
    rw [abs_div, abs_of_pos hY, div_le_iff₀ hY]
    exact h ε hε
  · intro h ε hε
    have hε' := h ε hε
    rwa [abs_div, abs_of_pos hY, div_le_iff₀ hY] at hε'

theorem isInfinitesimal_inv_of_isUnbounded {x : UltraReal α} (hx : IsUnbounded x) :
    IsInfinitesimal (1 / x) := by
  intro ε hε
  have hxpos : 0 < |x| := by
    by_contra h0
    rw [not_lt] at h0
    exact hx ⟨0, by rw [ultraReal_const_zero]; exact h0⟩
  have hlt : ((1 / ε : ℝ) : UltraReal α) < |x| := by
    by_contra hle
    rw [not_lt] at hle
    exact hx ⟨1 / ε, hle⟩
  rw [abs_div, abs_one, one_div]
  have hεpos : (0 : UltraReal α) < (ε : UltraReal α) := ultraReal_const_pos hε
  rw [inv_le_comm₀ hxpos hεpos]
  calc (ε : UltraReal α)⁻¹
      = (1 : UltraReal α) / (ε : UltraReal α) := (one_div _).symm
    _ = ((1 / ε : ℝ) : UltraReal α) := (Filter.Germ.const_div 1 ε).symm
    _ ≤ |x| := hlt.le

theorem isInfinitesimal_zero : IsInfinitesimal (0 : UltraReal α) := by
  intro ε hε
  rw [abs_zero]
  exact ultraReal_const_nonneg hε.le

theorem IsInfinitesimal.add {x y : UltraReal α} (hx : IsInfinitesimal x)
    (hy : IsInfinitesimal y) : IsInfinitesimal (x + y) := by
  intro ε hε
  have h1 := hx (ε / 2) (half_pos hε)
  have h2 := hy (ε / 2) (half_pos hε)
  calc |x + y| ≤ |x| + |y| := abs_add_le x y
    _ ≤ ((ε / 2 : ℝ) : UltraReal α) + ((ε / 2 : ℝ) : UltraReal α) := add_le_add h1 h2
    _ = (ε : UltraReal α) := by rw [← ultraReal_const_add]; congr 1; ring

theorem IsInfinitesimal.sum {ι : Type*} (s : Finset ι) {f : ι → UltraReal α}
    (hf : ∀ i ∈ s, IsInfinitesimal (f i)) : IsInfinitesimal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isInfinitesimal_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem IsBigO.refl {X : UltraReal α} (hX : 0 ≤ X) : IsBigO X X :=
  ⟨1, one_pos, by rw [ultraReal_const_one, one_mul, abs_of_nonneg hX]⟩

theorem IsBigO.trans {X Y Z : UltraReal α} (hXY : IsBigO X Y) (hYZ : IsBigO Y Z) :
    IsBigO X Z := by
  rcases hXY with ⟨C₁, hC₁, h1⟩
  rcases hYZ with ⟨C₂, hC₂, h2⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  have hC₁_nonneg : (0 : UltraReal α) ≤ (C₁ : UltraReal α) := ultraReal_const_nonneg hC₁.le
  calc |X| ≤ (C₁ : UltraReal α) * Y := h1
    _ ≤ (C₁ : UltraReal α) * |Y| := mul_le_mul_of_nonneg_left (le_abs_self Y) hC₁_nonneg
    _ ≤ (C₁ : UltraReal α) * ((C₂ : UltraReal α) * Z) := mul_le_mul_of_nonneg_left h2 hC₁_nonneg
    _ = ((C₁ * C₂ : ℝ) : UltraReal α) * Z := by rw [← mul_assoc, ← ultraReal_const_mul]

theorem IsBigO.of_le {X Y : UltraReal α} (hX : 0 ≤ X) (hXY : X ≤ Y) : IsBigO X Y :=
  ⟨1, one_pos, by rw [ultraReal_const_one, one_mul, abs_of_nonneg hX]; exact hXY⟩

theorem IsBigO.mono {X₁ X₂ Y₁ Y₂ : UltraReal α} (hX₁ : 0 ≤ X₁) (hX : X₁ ≤ X₂)
    (hY : Y₁ ≤ Y₂) (h : IsBigO X₂ Y₁) : IsBigO X₁ Y₂ := by
  rcases h with ⟨C, hC, hle⟩
  refine ⟨C, hC, ?_⟩
  calc |X₁| = X₁ := abs_of_nonneg hX₁
    _ ≤ X₂ := hX
    _ ≤ |X₂| := le_abs_self X₂
    _ ≤ (C : UltraReal α) * Y₁ := hle
    _ ≤ (C : UltraReal α) * Y₂ := mul_le_mul_of_nonneg_left hY (ultraReal_const_nonneg hC.le)

theorem IsBigO.const_mul_left {X Y : UltraReal α} {c : ℝ} (hc : 0 < c)
    (h : IsBigO X Y) : IsBigO ((c : UltraReal α) * X) Y := by
  rcases h with ⟨C, hC, hle⟩
  refine ⟨c * C, mul_pos hc hC, ?_⟩
  have hc_pos : (0 : UltraReal α) < (c : UltraReal α) := ultraReal_const_pos hc
  rw [abs_mul, abs_of_pos hc_pos, ultraReal_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle hc_pos.le

theorem IsBigO.mul {X₁ Y₁ X₂ Y₂ : UltraReal α} (h1 : IsBigO X₁ Y₁) (h2 : IsBigO X₂ Y₂)
    (hY₁ : 0 ≤ Y₁) : IsBigO (X₁ * X₂) (Y₁ * Y₂) := by
  rcases h1 with ⟨C₁, hC₁, hle1⟩
  rcases h2 with ⟨C₂, hC₂, hle2⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  rw [abs_mul, ultraReal_const_mul]
  calc |X₁| * |X₂|
      ≤ ((C₁ : UltraReal α) * Y₁) * ((C₂ : UltraReal α) * Y₂) :=
        mul_le_mul hle1 hle2 (abs_nonneg X₂)
          (mul_nonneg (ultraReal_const_nonneg hC₁.le) hY₁)
    _ = ((C₁ : UltraReal α) * (C₂ : UltraReal α)) * (Y₁ * Y₂) := by ring

theorem isLittleO_zero_left (Y : UltraReal α) (hY : 0 ≤ Y) : IsLittleO 0 Y := by
  intro ε hε
  rw [abs_zero]
  exact mul_nonneg (ultraReal_const_nonneg hε.le) hY

theorem IsLittleO.add {X₁ X₂ Y : UltraReal α} (h1 : IsLittleO X₁ Y) (h2 : IsLittleO X₂ Y) :
    IsLittleO (X₁ + X₂) Y := by
  intro ε hε
  have ha := h1 (ε / 2) (half_pos hε)
  have hb := h2 (ε / 2) (half_pos hε)
  calc |X₁ + X₂| ≤ |X₁| + |X₂| := abs_add_le X₁ X₂
    _ ≤ ((ε / 2 : ℝ) : UltraReal α) * Y + ((ε / 2 : ℝ) : UltraReal α) * Y := add_le_add ha hb
    _ = (ε : UltraReal α) * Y := by rw [← add_mul, ← ultraReal_const_add]; congr 2; ring

theorem IsLittleO.sum {ι : Type*} (s : Finset ι) {f : ι → UltraReal α} {Y : UltraReal α}
    (hY : 0 ≤ Y) (hf : ∀ i ∈ s, IsLittleO (f i) Y) : IsLittleO (∑ i ∈ s, f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLittleO_zero_left Y hY
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem IsLittleO.mono {X₁ X₂ Y₁ Y₂ : UltraReal α} (hX₁ : 0 ≤ X₁) (hX : X₁ ≤ X₂)
    (hY : Y₁ ≤ Y₂) (h : IsLittleO X₂ Y₁) : IsLittleO X₁ Y₂ := by
  intro ε hε
  calc |X₁| = X₁ := abs_of_nonneg hX₁
    _ ≤ X₂ := hX
    _ ≤ |X₂| := le_abs_self X₂
    _ ≤ (ε : UltraReal α) * Y₁ := h ε hε
    _ ≤ (ε : UltraReal α) * Y₂ := mul_le_mul_of_nonneg_left hY (ultraReal_const_nonneg hε.le)

theorem IsLittleO.trans_isBigO {X Y Z : UltraReal α} (hXY : IsLittleO X Y)
    (hYZ : IsBigO Y Z) : IsLittleO X Z := by
  rcases hYZ with ⟨C, hC, hle⟩
  intro ε hε
  have h1 := hXY (ε / C) (div_pos hε hC)
  have hq_nonneg : (0 : UltraReal α) ≤ ((ε / C : ℝ) : UltraReal α) :=
    ultraReal_const_nonneg (div_pos hε hC).le
  calc |X| ≤ ((ε / C : ℝ) : UltraReal α) * Y := h1
    _ ≤ ((ε / C : ℝ) : UltraReal α) * |Y| := mul_le_mul_of_nonneg_left (le_abs_self Y) hq_nonneg
    _ ≤ ((ε / C : ℝ) : UltraReal α) * ((C : UltraReal α) * Z) :=
      mul_le_mul_of_nonneg_left hle hq_nonneg
    _ = (ε : UltraReal α) * Z := by
      rw [← mul_assoc, ← ultraReal_const_mul, div_mul_cancel₀ _ hC.ne']

theorem IsBigO.trans_isLittleO {X Y Z : UltraReal α} (hXY : IsBigO X Y)
    (hYZ : IsLittleO Y Z) (hY : 0 ≤ Y) : IsLittleO X Z := by
  rcases hXY with ⟨C, hC, hle⟩
  intro ε hε
  have h1 := hYZ (ε / C) (div_pos hε hC)
  have hC_nonneg : (0 : UltraReal α) ≤ (C : UltraReal α) := ultraReal_const_nonneg hC.le
  calc |X| ≤ (C : UltraReal α) * Y := hle
    _ = (C : UltraReal α) * |Y| := by rw [abs_of_nonneg hY]
    _ ≤ (C : UltraReal α) * (((ε / C : ℝ) : UltraReal α) * Z) :=
      mul_le_mul_of_nonneg_left h1 hC_nonneg
    _ = (ε : UltraReal α) * Z := by
      rw [← mul_assoc, ← ultraReal_const_mul, mul_div_cancel₀ _ hC.ne']

theorem IsLittleO.not_isBigO {X Y : UltraReal α} (hY : 0 < Y) (hXY : IsLittleO X Y) :
    ¬ IsBigO Y X := by
  rintro ⟨C, hC, hle⟩
  have hε := hXY (1 / (2 * C)) (by positivity)
  have hC_nonneg : (0 : UltraReal α) ≤ (C : UltraReal α) := ultraReal_const_nonneg hC.le
  have h2 : Y ≤ ((1 / 2 : ℝ) : UltraReal α) * Y := by
    calc Y ≤ |Y| := le_abs_self Y
      _ ≤ (C : UltraReal α) * X := hle
      _ ≤ (C : UltraReal α) * |X| := mul_le_mul_of_nonneg_left (le_abs_self X) hC_nonneg
      _ ≤ (C : UltraReal α) * (((1 / (2 * C) : ℝ) : UltraReal α) * Y) :=
        mul_le_mul_of_nonneg_left hε hC_nonneg
      _ = ((1 / 2 : ℝ) : UltraReal α) * Y := by
        rw [← mul_assoc, ← ultraReal_const_mul]
        congr 2; field_simp
  have hhalf : ((1 / 2 : ℝ) : UltraReal α) * Y < ((1 : ℝ) : UltraReal α) * Y :=
    mul_lt_mul_of_pos_right (Filter.Germ.const_lt (by norm_num : (1 / 2 : ℝ) < 1)) hY
  rw [ultraReal_const_one, one_mul] at hhalf
  exact (not_lt.mpr h2) hhalf


/-- Negation of `IsLittleO X Y` for nonnegative `X` and positive `Y`: `X ≠ o(Y)` if and only if
`(c : *ℝ) * Y ≤ X` for some standard `c > 0`. -/
theorem not_isLittleO_iff_exists_pos_mul_le {X Y : UltraReal α} (hX : 0 ≤ X) (hY : 0 < Y) :
    ¬ IsLittleO X Y ↔ ∃ c : ℝ, 0 < c ∧ (c : UltraReal α) * Y ≤ X := by
  rw [IsLittleO]
  push Not
  constructor
  · rintro ⟨c, hc, hlt⟩
    exact ⟨c, hc, (hlt.trans_eq (abs_of_nonneg hX)).le⟩
  · rintro ⟨c, hc, hle⟩
    refine ⟨c / 2, half_pos hc, ?_⟩
    have hlt : ((c / 2 : ℝ) : UltraReal α) * Y < (c : UltraReal α) * Y :=
      mul_lt_mul_of_pos_right (Filter.Germ.const_lt (half_lt_self hc)) hY
    exact (abs_of_nonneg hX).symm ▸ hlt.trans_le hle

end UltraNumbers

end Papers.arxiv_1603_03068
