module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Maximizing the Sum of
   Radii of Disjoint Balls or Disks", arXiv:1607.02184, https://arxiv.org/abs/1607.02184, DOI:
   https://doi.org/10.20382/jocg.v8i1a12. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1607_02184.CloneGraphSpec
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nested `r`-Division Hierarchy and HKRS Scale Sequence

Constructs the multi-level nested region hierarchy (`RegionHierarchy`) over the degree-`≤ 3`
separator-aligned clone graph (`CloneGraphSpec.lean`) using the Henzinger–Klein–Rao–Subramanian
(1997) doubly-exponential scale sequence `r_1 = R_base`, `r_{m+1} = 2^{⌈r_m^δ⌉}`,
`α_m = (⌈r_m^δ⌉ + 1)^2` with `δ = (1 - c) / 7`.

## Main definitions

* `hkrsDelta`, `hkrsRBase`, `hkrsRSeq`, `hkrsAlphaSeq`, `hkrsLevelCount`: HKRS scale parameters.
* `IsContigPart`, `Refines`, `SepTree.truncRegions`: contiguous interval partitions of clone
  indices induced by top-down `r`-truncations of a separator tree `T`.
* `RegionHierarchy`, `RegionHierarchy.anc`, `RegionHierarchy.Valid`: multi-level nested region
  hierarchy with `O(1)` parent/child-slot/child-slice indexing.
* `buildRegionHierarchyM`: `O(n)` Real-RAM construction of `RegionHierarchy`.

## Main results

* `hkrsRSeq_sq_le_next`, `hkrsRSeq_double`, `hkrsProdAlpha_le`, `hkrsLogCap_le`,
  `hkrsGeomSum_le`: elementary HKRS scale-growth and geometric-series bounds.
* `buildRegionHierarchyM_cost`: `O(n)` Real-RAM query complexity.
* `buildRegionHierarchyM_valid`: full soundness, region-count, region-size, child-capacity,
  and cut-edge localization guarantees for `LinearSSSP.lean`.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### HKRS Doubly-Exponential Scale Sequence -/

/-- HKRS exponent `δ = (1 - c) / 7 ∈ (0, 1 / 7)`. -/
noncomputable def hkrsDelta (P : SepParams) : ℝ :=
  (1 - P.c) / 7

theorem hkrsDelta_eq (P : SepParams) : hkrsDelta P = (1 - P.c) / 7 := by rfl

theorem hkrsDelta_pos (P : SepParams) : 0 < hkrsDelta P := by
  unfold hkrsDelta; linarith [P.hc1]

theorem hkrsDelta_lt_seventh (P : SepParams) : hkrsDelta P < 1 / 7 := by
  unfold hkrsDelta; linarith [P.hc0]

/-- Taylor order `k = ⌈2 / δ⌉ + 1 ≥ 2` used to prove `r^2 ≤ (2^{⌈r^δ⌉})^δ`. -/
noncomputable def hkrsKExp (P : SepParams) : ℕ :=
  Nat.ceil (2 / hkrsDelta P) + 1

/-- Lower threshold on `x = r^δ` ensuring both `x ≥ 4` and `x ≥ k! / (δ log 2)^k`. -/
noncomputable def hkrsXBase (P : SepParams) : ℕ :=
  max 4 (Nat.ceil ((Nat.factorial (hkrsKExp P) : ℝ) /
    (hkrsDelta P * Real.log 2) ^ (hkrsKExp P)))

/-- Base scale `r_1 = R_base ≥ max(p₀, 16)` for the HKRS scale sequence. -/
noncomputable def hkrsRBase (P : SepParams) : ℕ :=
  max (max P.p₀ 16) (Nat.ceil ((hkrsXBase P : ℝ) ^ (1 / hkrsDelta P)))

/-- Multi-level HKRS scale sequence (`r_0 = 0`, `r_1 = R_base`, `r_{m+1} = 2^{⌈r_m^δ⌉}`). -/
noncomputable def hkrsRSeq (P : SepParams) : ℕ → ℕ
  | 0 => 0
  | 1 => hkrsRBase P
  | m + 2 => 2 ^ Nat.ceil ((hkrsRSeq P (m + 1) : ℝ) ^ hkrsDelta P)

/-- Per-level extraction budget `α_m = (⌈r_m^δ⌉ + 1)^2` for `m ≥ 1` (`1` at `m = 0`). -/
noncomputable def hkrsAlphaSeq (P : SepParams) (m : ℕ) : ℕ :=
  if m = 0 then 1 else (Nat.ceil ((hkrsRSeq P m : ℝ) ^ hkrsDelta P) + 1) ^ 2

theorem hkrsRBase_ge_p0 (P : SepParams) : P.p₀ ≤ hkrsRBase P :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem hkrsRBase_ge_sixteen (P : SepParams) : 16 ≤ hkrsRBase P :=
  (le_max_right _ _).trans (le_max_left _ _)

private theorem hkrs_rpow_ge_xbase (P : SepParams) {r : ℕ} (hr : hkrsRBase P ≤ r) :
    (hkrsXBase P : ℝ) ≤ (r : ℝ) ^ hkrsDelta P := by
  have hδ : 0 < hkrsDelta P := hkrsDelta_pos P
  have hx_nn : (0 : ℝ) ≤ (hkrsXBase P : ℝ) := Nat.cast_nonneg _
  have hr_ge : ((hkrsXBase P : ℝ) ^ (1 / hkrsDelta P)) ≤ (r : ℝ) := by
    calc
      (hkrsXBase P : ℝ) ^ (1 / hkrsDelta P)
          ≤ (Nat.ceil ((hkrsXBase P : ℝ) ^ (1 / hkrsDelta P)) : ℝ) := Nat.le_ceil _
      _ ≤ (hkrsRBase P : ℝ) := by exact_mod_cast le_max_right _ _
      _ ≤ (r : ℝ) := by exact_mod_cast hr
  have h1 : ((hkrsXBase P : ℝ) ^ (1 / hkrsDelta P)) ^ hkrsDelta P ≤ (r : ℝ) ^ hkrsDelta P :=
    Real.rpow_le_rpow (Real.rpow_nonneg hx_nn _) hr_ge hδ.le
  rw [← Real.rpow_mul hx_nn, one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at h1
  exact h1

/-- Core exponential domination: for any `r ≥ hkrsRBase P`, `r^2 ≤ (2^{⌈r^δ⌉})^δ`. -/
theorem hkrs_sq_le_next_rpow (P : SepParams) {r : ℕ} (hr : hkrsRBase P ≤ r) :
    (r : ℝ) ^ 2 ≤ ((2 ^ Nat.ceil ((r : ℝ) ^ hkrsDelta P) : ℕ) : ℝ) ^ hkrsDelta P := by
  have hδ : 0 < hkrsDelta P := hkrsDelta_pos P
  have hx_ge : (hkrsXBase P : ℝ) ≤ (r : ℝ) ^ hkrsDelta P := hkrs_rpow_ge_xbase P hr
  set x : ℝ := (r : ℝ) ^ hkrsDelta P
  have hx4 : (4 : ℝ) ≤ x := le_trans (by exact_mod_cast le_max_left 4 _) hx_ge
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  set k : ℕ := hkrsKExp P
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < hkrsDelta P * Real.log 2 := mul_pos hδ hlog2
  have hc_pow_pos : 0 < (hkrsDelta P * Real.log 2) ^ k := pow_pos hc_pos k
  have hx_ge_fac : (Nat.factorial k : ℝ) / (hkrsDelta P * Real.log 2) ^ k ≤ x := by
    calc
      (Nat.factorial k : ℝ) / (hkrsDelta P * Real.log 2) ^ k
          ≤ (Nat.ceil ((Nat.factorial k : ℝ) / (hkrsDelta P * Real.log 2) ^ k) : ℝ) :=
            Nat.le_ceil _
      _ ≤ (hkrsXBase P : ℝ) := by exact_mod_cast le_max_right 4 _
      _ ≤ x := hx_ge
  have hy_nn : 0 ≤ (hkrsDelta P * Real.log 2) * x := mul_nonneg hc_pos.le hx_pos.le
  have htaylor : ((hkrsDelta P * Real.log 2) * x) ^ k / (Nat.factorial k : ℝ) ≤
      Real.exp ((hkrsDelta P * Real.log 2) * x) :=
    Real.pow_div_factorial_le_exp _ hy_nn k
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hcoef_ge1 : (1 : ℝ) ≤ ((hkrsDelta P * Real.log 2) ^ k / (Nat.factorial k : ℝ)) * x := by
    have hmul : (Nat.factorial k : ℝ) ≤ (hkrsDelta P * Real.log 2) ^ k * x := by
      have := (div_le_iff₀ hc_pow_pos).mp hx_ge_fac
      linarith
    have hdiv := (le_div_iff₀ hfac_pos).mpr (by linarith :
      1 * (Nat.factorial k : ℝ) ≤ (hkrsDelta P * Real.log 2) ^ k * x)
    linarith [show ((hkrsDelta P * Real.log 2) ^ k * x) / (Nat.factorial k : ℝ) =
      ((hkrsDelta P * Real.log 2) ^ k / (Nat.factorial k : ℝ)) * x by ring]
  have hxkm1_nn : 0 ≤ x ^ (k - 1) := pow_nonneg hx_pos.le _
  have hpow_split : ((hkrsDelta P * Real.log 2) * x) ^ k / (Nat.factorial k : ℝ) =
      (((hkrsDelta P * Real.log 2) ^ k / (Nat.factorial k : ℝ)) * x) * x ^ (k - 1) := by
    rw [mul_pow]
    have hxk : x ^ k = x * x ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    rw [hxk]; ring
  have hxkm1_le_exp : x ^ (k - 1) ≤ Real.exp ((hkrsDelta P * Real.log 2) * x) := by
    calc
      x ^ (k - 1) = 1 * x ^ (k - 1) := (one_mul _).symm
      _ ≤ (((hkrsDelta P * Real.log 2) ^ k / (Nat.factorial k : ℝ)) * x) * x ^ (k - 1) :=
        mul_le_mul_of_nonneg_right hcoef_ge1 hxkm1_nn
      _ = ((hkrsDelta P * Real.log 2) * x) ^ k / (Nat.factorial k : ℝ) := hpow_split.symm
      _ ≤ Real.exp ((hkrsDelta P * Real.log 2) * x) := htaylor
  have hr2_le : (r : ℝ) ^ 2 ≤ x ^ (k - 1) := by
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hr2_eq : (r : ℝ) ^ 2 = x ^ (2 / hkrsDelta P) := by
      dsimp only [x]
      rw [← Real.rpow_mul hr_nn, show hkrsDelta P * (2 / hkrsDelta P) = (2 : ℝ) by
        field_simp [hδ.ne']]
      norm_cast
    have hexp_le : 2 / hkrsDelta P ≤ ((k - 1 : ℕ) : ℝ) := by
      have : k - 1 = Nat.ceil (2 / hkrsDelta P) := by dsimp only [k, hkrsKExp]; omega
      rw [this]; exact Nat.le_ceil _
    rw [hr2_eq, ← Real.rpow_natCast x (k - 1)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
  have hexp_le_pow : Real.exp ((hkrsDelta P * Real.log 2) * x) ≤
      ((2 ^ Nat.ceil x : ℕ) : ℝ) ^ hkrsDelta P := by
    have h1 : Real.exp ((hkrsDelta P * Real.log 2) * x) = (2 : ℝ) ^ (hkrsDelta P * x) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have h2 : (2 : ℝ) ^ (hkrsDelta P * x) ≤ (2 : ℝ) ^ (hkrsDelta P * (Nat.ceil x : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil x) hδ.le
    have h3 : (2 : ℝ) ^ (hkrsDelta P * (Nat.ceil x : ℝ)) =
        ((2 ^ Nat.ceil x : ℕ) : ℝ) ^ hkrsDelta P := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      norm_cast
    linarith
  exact (hr2_le.trans hxkm1_le_exp).trans hexp_le_pow

theorem hkrsRSeq_ge_base_and_double (P : SepParams) :
    ∀ m, 1 ≤ m → hkrsRBase P ≤ hkrsRSeq P m ∧ 2 * hkrsRSeq P m ≤ hkrsRSeq P (m + 1) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    have hge : hkrsRBase P ≤ hkrsRSeq P (m + 1) := by
      cases m with
      | zero => exact le_rfl
      | succ m' =>
        have hprev := ih (by omega)
        omega
    have hsq := hkrs_sq_le_next_rpow P hge
    have hr16 : 16 ≤ hkrsRSeq P (m + 1) := (hkrsRBase_ge_sixteen P).trans hge
    have hnext_eq : hkrsRSeq P (m + 2) = 2 ^ Nat.ceil ((hkrsRSeq P (m + 1) : ℝ) ^ hkrsDelta P) :=
      rfl
    have hnext_ge1 : (1 : ℝ) ≤ (hkrsRSeq P (m + 2) : ℝ) := by
      rw [hnext_eq]
      exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
    have hpow_le : (hkrsRSeq P (m + 2) : ℝ) ^ hkrsDelta P ≤ (hkrsRSeq P (m + 2) : ℝ) := by
      have hδ1 : hkrsDelta P ≤ 1 := by linarith [hkrsDelta_lt_seventh P]
      simpa using Real.rpow_le_rpow_of_exponent_le hnext_ge1 hδ1
    have h2r_le_sq : (2 * hkrsRSeq P (m + 1) : ℝ) ≤ (hkrsRSeq P (m + 1) : ℝ) ^ 2 := by
      have hr2 : (2 : ℝ) ≤ (hkrsRSeq P (m + 1) : ℝ) := by exact_mod_cast (by omega : 2 ≤ _)
      nlinarith
    have hdoubleR : (2 * hkrsRSeq P (m + 1) : ℝ) ≤ (hkrsRSeq P (m + 2) : ℝ) := by
      rw [← hnext_eq] at hsq
      linarith
    exact ⟨hge, by exact_mod_cast hdoubleR⟩

theorem hkrsRSeq_ge_base (P : SepParams) {m : ℕ} (hm : 1 ≤ m) : hkrsRBase P ≤ hkrsRSeq P m :=
  (hkrsRSeq_ge_base_and_double P m hm).1

theorem hkrsRSeq_double (P : SepParams) {m : ℕ} (hm : 1 ≤ m) :
    2 * hkrsRSeq P m ≤ hkrsRSeq P (m + 1) :=
  (hkrsRSeq_ge_base_and_double P m hm).2

theorem hkrsRSeq_sq_le_next (P : SepParams) {m : ℕ} (hm : 1 ≤ m) :
    (hkrsRSeq P m : ℝ) ^ 2 ≤ (hkrsRSeq P (m + 1) : ℝ) ^ hkrsDelta P := by
  cases m with
  | zero => omega
  | succ m' => exact hkrs_sq_le_next_rpow P (hkrsRSeq_ge_base P hm)

theorem hkrsRSeq_ge_two_pow (P : SepParams) {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (m - 1) ≤ hkrsRSeq P m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have := hkrsRBase_ge_sixteen P
      simp only [hkrsRSeq]; omega
    | succ m' =>
      have h1 := ih (by omega)
      have h2 := hkrsRSeq_double P (m := m' + 1) (by omega)
      have hp : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ']
      have hsub1 : m' + 1 + 1 - 1 = m' + 1 := rfl
      have hsub0 : m' + 1 - 1 = m' := rfl
      rw [hsub1, hp]; rw [hsub0] at h1; omega

theorem hkrsRSeq_mono (P : SepParams) {a b : ℕ} (hab : a ≤ b) :
    hkrsRSeq P a ≤ hkrsRSeq P b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have h1 := ih hlt
      cases b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; simp [hkrsRSeq]
      | succ b' =>
        have h2 := hkrsRSeq_double P (m := b' + 1) (by omega)
        omega
    · have : a = b + 1 := by omega
      subst this; exact le_rfl

theorem hkrsAlphaSeq_ge_rpow (P : SepParams) {m : ℕ} (hm : 1 ≤ m) :
    (hkrsRSeq P m : ℝ) ^ (2 * hkrsDelta P) ≤ (hkrsAlphaSeq P m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  unfold hkrsAlphaSeq
  rw [ite_eq_right hm0]
  have h1 : (hkrsRSeq P m : ℝ) ^ hkrsDelta P ≤
      (Nat.ceil ((hkrsRSeq P m : ℝ) ^ hkrsDelta P) : ℝ) + 1 := by
    linarith [Nat.le_ceil ((hkrsRSeq P m : ℝ) ^ hkrsDelta P)]
  have hnn : 0 ≤ (hkrsRSeq P m : ℝ) ^ hkrsDelta P := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq : ((hkrsRSeq P m : ℝ) ^ hkrsDelta P) ^ 2 ≤
      ((Nat.ceil ((hkrsRSeq P m : ℝ) ^ hkrsDelta P) : ℝ) + 1) ^ 2 := by
    nlinarith
  have hrew : ((hkrsRSeq P m : ℝ) ^ hkrsDelta P) ^ 2 = (hkrsRSeq P m : ℝ) ^ (2 * hkrsDelta P) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  rw [hrew] at hsq
  exact_mod_cast hsq

theorem hkrsAlphaSeq_le_four_rpow (P : SepParams) {m : ℕ} (hm : 1 ≤ m) :
    (hkrsAlphaSeq P m : ℝ) ≤ 4 * (hkrsRSeq P m : ℝ) ^ (2 * hkrsDelta P) := by
  have hm0 : m ≠ 0 := by omega
  unfold hkrsAlphaSeq
  rw [ite_eq_right hm0]
  set x : ℝ := (hkrsRSeq P m : ℝ) ^ hkrsDelta P
  have hx4 : (4 : ℝ) ≤ x :=
    le_trans (by exact_mod_cast le_max_left 4 _) (hkrs_rpow_ge_xbase P (hkrsRSeq_ge_base P hm))
  have hceil : (Nat.ceil x : ℝ) + 1 ≤ 2 * x := by
    have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hsq : ((Nat.ceil x : ℝ) + 1) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have hrew : x ^ 2 = (hkrsRSeq P m : ℝ) ^ (2 * hkrsDelta P) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  rw [hrew] at hsq
  exact_mod_cast hsq

/-- Product of extraction budgets up to level `m`: `∏_{ℓ=1}^m α_ℓ ≤ r_m^{3δ}`. -/
theorem hkrsProdAlpha_le (P : SepParams) {m : ℕ} (hm : 1 ≤ m) :
    ∏ ℓ ∈ Finset.Icc 1 m, (hkrsAlphaSeq P ℓ : ℝ) ≤ (hkrsRSeq P m : ℝ) ^ (3 * hkrsDelta P) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Finset.Icc_self, Finset.prod_singleton]
      have h1 := hkrsAlphaSeq_le_four_rpow P (m := 1) le_rfl
      have hx4 : (4 : ℝ) ≤ (hkrsRSeq P 1 : ℝ) ^ hkrsDelta P :=
        le_trans (by exact_mod_cast le_max_left 4 _) (hkrs_rpow_ge_xbase P le_rfl)
      have hrpos : (0 : ℝ) < (hkrsRSeq P 1 : ℝ) := by
        have := hkrsRBase_ge_sixteen P
        have h1 : 0 < hkrsRSeq P 1 := by change 0 < hkrsRBase P; omega
        exact_mod_cast h1
      have hmul : (hkrsRSeq P 1 : ℝ) ^ hkrsDelta P * (hkrsRSeq P 1 : ℝ) ^ (2 * hkrsDelta P) =
          (hkrsRSeq P 1 : ℝ) ^ (3 * hkrsDelta P) := by
        rw [← Real.rpow_add hrpos]; congr 1; ring
      have h2nn : 0 ≤ (hkrsRSeq P 1 : ℝ) ^ (2 * hkrsDelta P) := Real.rpow_nonneg hrpos.le _
      have hstep := mul_le_mul_of_nonneg_right hx4 h2nn
      linarith
    | succ m' =>
      have hIcc : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m' + 2 ∉ Finset.Icc 1 (m' + 1) := by simp
      rw [hIcc, Finset.prod_insert hnotmem]
      have hprev := ih (by omega)
      have hcur := hkrsAlphaSeq_le_four_rpow P (m := m' + 2) (by omega)
      have hprod_nn : 0 ≤ ∏ ℓ ∈ Finset.Icc 1 (m' + 1), (hkrsAlphaSeq P ℓ : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hcur_nn : (0 : ℝ) ≤ (hkrsAlphaSeq P (m' + 2) : ℝ) := Nat.cast_nonneg _
      have hmul1 : (hkrsAlphaSeq P (m' + 2) : ℝ) *
            ∏ ℓ ∈ Finset.Icc 1 (m' + 1), (hkrsAlphaSeq P ℓ : ℝ) ≤
          (4 * (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P)) *
            (hkrsRSeq P (m' + 1) : ℝ) ^ (3 * hkrsDelta P) :=
        mul_le_mul hcur hprev hprod_nn (by positivity)
      have hsq := hkrsRSeq_sq_le_next P (m := m' + 1) (by omega)
      have hr16 : 16 ≤ hkrsRSeq P (m' + 1) :=
        (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P (by omega))
      have hr1_ge1 : (1 : ℝ) ≤ (hkrsRSeq P (m' + 1) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
      have h3δ_le1 : 3 * hkrsDelta P ≤ 1 := by linarith [hkrsDelta_lt_seventh P]
      have h3δ_le : (hkrsRSeq P (m' + 1) : ℝ) ^ (3 * hkrsDelta P) ≤ (hkrsRSeq P (m' + 1) : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hr1_ge1 h3δ_le1
      have h4r_le_sq : 4 * (hkrsRSeq P (m' + 1) : ℝ) ^ (3 * hkrsDelta P) ≤
          (hkrsRSeq P (m' + 1) : ℝ) ^ 2 := by
        have hr4 : (4 : ℝ) ≤ (hkrsRSeq P (m' + 1) : ℝ) := by exact_mod_cast (by omega : 4 ≤ _)
        nlinarith
      have h4_le_next : 4 * (hkrsRSeq P (m' + 1) : ℝ) ^ (3 * hkrsDelta P) ≤
          (hkrsRSeq P (m' + 2) : ℝ) ^ hkrsDelta P := h4r_le_sq.trans hsq
      have hr2_pos : (0 : ℝ) < (hkrsRSeq P (m' + 2) : ℝ) := by
        have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P (m := m' + 2) (by omega))
        exact_mod_cast (by omega : 0 < hkrsRSeq P (m' + 2))
      have h2nn : 0 ≤ (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P) := Real.rpow_nonneg hr2_pos.le _
      have hmul2 : (4 * (hkrsRSeq P (m' + 1) : ℝ) ^ (3 * hkrsDelta P)) *
            (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P) ≤
          (hkrsRSeq P (m' + 2) : ℝ) ^ hkrsDelta P *
            (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P) :=
        mul_le_mul_of_nonneg_right h4_le_next h2nn
      have hcomb : (hkrsRSeq P (m' + 2) : ℝ) ^ hkrsDelta P *
            (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P) =
          (hkrsRSeq P (m' + 2) : ℝ) ^ (3 * hkrsDelta P) := by
        rw [← Real.rpow_add hr2_pos]; congr 1; ring
      linarith

/-- Every HKRS extraction budget `α_m` is at least `1`. -/
theorem hkrsAlphaSeq_pos (P : SepParams) (m : ℕ) : 1 ≤ hkrsAlphaSeq P m := by
  unfold hkrsAlphaSeq
  split_ifs
  · exact le_rfl
  · have : 1 ≤ Nat.ceil ((hkrsRSeq P m : ℝ) ^ hkrsDelta P) + 1 := by omega
    nlinarith

/-- Product of `2 * α_ℓ` up to level `m`: `∏_{ℓ=1}^m (2 α_ℓ) ≤ r_m^{4δ}`. -/
theorem hkrsProdTwoAlpha_le (P : SepParams) {m : ℕ} (hm : 1 ≤ m) :
    ∏ ℓ ∈ Finset.Icc 1 m, (2 * (hkrsAlphaSeq P ℓ : ℝ)) ≤
      (hkrsRSeq P m : ℝ) ^ (4 * hkrsDelta P) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Finset.Icc_self, Finset.prod_singleton]
      have h1 := hkrsAlphaSeq_le_four_rpow P (m := 1) le_rfl
      have hx4 : (4 : ℝ) ≤ (hkrsRSeq P 1 : ℝ) ^ hkrsDelta P :=
        le_trans (by exact_mod_cast le_max_left 4 _) (hkrs_rpow_ge_xbase P le_rfl)
      have hrpos : (0 : ℝ) < (hkrsRSeq P 1 : ℝ) := by
        have := hkrsRBase_ge_sixteen P
        have h1' : 0 < hkrsRSeq P 1 := by change 0 < hkrsRBase P; omega
        exact_mod_cast h1'
      have hx8 : (8 : ℝ) ≤ (hkrsRSeq P 1 : ℝ) ^ (2 * hkrsDelta P) := by
        have hsq : ((hkrsRSeq P 1 : ℝ) ^ hkrsDelta P) ^ 2 =
            (hkrsRSeq P 1 : ℝ) ^ (2 * hkrsDelta P) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]; congr 1; ring
        nlinarith
      have hmul : (hkrsRSeq P 1 : ℝ) ^ (2 * hkrsDelta P) *
            (hkrsRSeq P 1 : ℝ) ^ (2 * hkrsDelta P) =
          (hkrsRSeq P 1 : ℝ) ^ (4 * hkrsDelta P) := by
        rw [← Real.rpow_add hrpos]; congr 1; ring
      have h2nn : 0 ≤ (hkrsRSeq P 1 : ℝ) ^ (2 * hkrsDelta P) := Real.rpow_nonneg hrpos.le _
      have hstep := mul_le_mul_of_nonneg_right hx8 h2nn
      linarith
    | succ m' =>
      have hIcc : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      have hprev := ih (by omega)
      have hcur := hkrsAlphaSeq_le_four_rpow P (m := m' + 2) (by omega)
      have hprod_nn : 0 ≤ ∏ ℓ ∈ Finset.Icc 1 (m' + 1), (2 * (hkrsAlphaSeq P ℓ : ℝ)) :=
        Finset.prod_nonneg fun _ _ ↦ by positivity
      have hmul1 : (2 * (hkrsAlphaSeq P (m' + 2) : ℝ)) *
            ∏ ℓ ∈ Finset.Icc 1 (m' + 1), (2 * (hkrsAlphaSeq P ℓ : ℝ)) ≤
          (8 * (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P)) *
            (hkrsRSeq P (m' + 1) : ℝ) ^ (4 * hkrsDelta P) :=
        mul_le_mul (by linarith) hprev hprod_nn (by positivity)
      have hsq := hkrsRSeq_sq_le_next P (m := m' + 1) (by omega)
      have hr16 : 16 ≤ hkrsRSeq P (m' + 1) :=
        (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P (by omega))
      have hr1_ge1 : (1 : ℝ) ≤ (hkrsRSeq P (m' + 1) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
      have h4δ_le1 : 4 * hkrsDelta P ≤ 1 := by linarith [hkrsDelta_lt_seventh P]
      have h4δ_le : (hkrsRSeq P (m' + 1) : ℝ) ^ (4 * hkrsDelta P) ≤
          (hkrsRSeq P (m' + 1) : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hr1_ge1 h4δ_le1
      have h8r_le_sq : 8 * (hkrsRSeq P (m' + 1) : ℝ) ^ (4 * hkrsDelta P) ≤
          (hkrsRSeq P (m' + 1) : ℝ) ^ 2 := by
        have hr8 : (8 : ℝ) ≤ (hkrsRSeq P (m' + 1) : ℝ) := by exact_mod_cast (by omega : 8 ≤ _)
        nlinarith
      have h8_le_next : 8 * (hkrsRSeq P (m' + 1) : ℝ) ^ (4 * hkrsDelta P) ≤
          (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P) := by
        have hr2_ge1 : (1 : ℝ) ≤ (hkrsRSeq P (m' + 2) : ℝ) := by
          have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P (m := m' + 2) (by omega))
          exact_mod_cast (by omega : 1 ≤ hkrsRSeq P (m' + 2))
        have hmono : (hkrsRSeq P (m' + 2) : ℝ) ^ hkrsDelta P ≤
            (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P) :=
          Real.rpow_le_rpow_of_exponent_le hr2_ge1 (by linarith [hkrsDelta_pos P])
        exact (h8r_le_sq.trans hsq).trans hmono
      have hr2_pos : (0 : ℝ) < (hkrsRSeq P (m' + 2) : ℝ) := by
        have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P (m := m' + 2) (by omega))
        exact_mod_cast (by omega : 0 < hkrsRSeq P (m' + 2))
      have h2nn : 0 ≤ (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P) := Real.rpow_nonneg hr2_pos.le _
      have hmul2 : (8 * (hkrsRSeq P (m' + 1) : ℝ) ^ (4 * hkrsDelta P)) *
            (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P) ≤
          (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P) *
            (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P) :=
        mul_le_mul_of_nonneg_right h8_le_next h2nn
      have hcomb : (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P) *
            (hkrsRSeq P (m' + 2) : ℝ) ^ (2 * hkrsDelta P) =
          (hkrsRSeq P (m' + 2) : ℝ) ^ (4 * hkrsDelta P) := by
        rw [← Real.rpow_add hr2_pos]; congr 1; ring
      linarith

/-- Logarithmic heap-operation bound `Nat.clog 2 (C * r_{m+1} + 1) ≤ (clog 2 C + 4) * r_m^δ`. -/
theorem hkrsLogCap_le (P : SepParams) (C : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 (C * hkrsRSeq P (m + 1) + 1) : ℝ) ≤
      ((Nat.clog 2 C : ℝ) + 4) * (hkrsRSeq P m : ℝ) ^ hkrsDelta P := by
  cases m with
  | zero => omega
  | succ m' =>
    set e : ℕ := Nat.ceil ((hkrsRSeq P (m' + 1) : ℝ) ^ hkrsDelta P)
    have hr_eq : hkrsRSeq P (m' + 2) = 2 ^ e := rfl
    have hC_le : C ≤ 2 ^ Nat.clog 2 C := Nat.le_pow_clog (by norm_num) C
    have hprod_le : C * 2 ^ e + 1 ≤ 2 ^ (Nat.clog 2 C + e + 1) := by
      have h1 : C * 2 ^ e ≤ 2 ^ Nat.clog 2 C * 2 ^ e := Nat.mul_le_mul_right _ hC_le
      have h2 : 2 ^ Nat.clog 2 C * 2 ^ e = 2 ^ (Nat.clog 2 C + e) := (pow_add 2 _ _).symm
      have h3 : 1 ≤ 2 ^ (Nat.clog 2 C + e) := Nat.one_le_pow _ 2 (by norm_num)
      have h4 : 2 ^ (Nat.clog 2 C + e + 1) = 2 ^ (Nat.clog 2 C + e) * 2 := pow_succ 2 _
      omega
    have hclog_le : Nat.clog 2 (C * hkrsRSeq P (m' + 2) + 1) ≤ Nat.clog 2 C + e + 1 := by
      rw [hr_eq]
      exact (Nat.clog_mono_right 2 hprod_le).trans (by rw [Nat.clog_pow 2 _ (by norm_num)])
    have hx4 : (4 : ℝ) ≤ (hkrsRSeq P (m' + 1) : ℝ) ^ hkrsDelta P :=
      le_trans (by exact_mod_cast le_max_left 4 _) (hkrs_rpow_ge_xbase P (hkrsRSeq_ge_base P hm))
    have he_lt : (e : ℝ) < (hkrsRSeq P (m' + 1) : ℝ) ^ hkrsDelta P + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hclog_R : (Nat.clog 2 (C * hkrsRSeq P (m' + 2) + 1) : ℝ) ≤
        (Nat.clog 2 C : ℝ) + (e : ℝ) + 1 := by exact_mod_cast hclog_le
    have hClog_nn : (0 : ℝ) ≤ (Nat.clog 2 C : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Geometric series upper bound along the HKRS scale sequence. -/
theorem hkrsGeomSum_le (P : SepParams) {e : ℝ} (he : 0 < e) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∑ m ∈ Finset.Icc a b, ((hkrsRSeq P m : ℝ) ^ e)⁻¹ ≤
      (1 - (2 : ℝ) ^ (-e))⁻¹ * ((hkrsRSeq P a : ℝ) ^ e)⁻¹ := by
  have h2ne_lt1 : (2 : ℝ) ^ (-e) < 1 := by
    have : (2 : ℝ) ^ (-e) = ((2 : ℝ) ^ e)⁻¹ := Real.rpow_neg (by norm_num) e
    rw [this]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) he)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-e) := by linarith
  have hstep : ∀ k, a ≤ k →
      ((hkrsRSeq P k : ℝ) ^ e)⁻¹ ≤
        ((2 : ℝ) ^ (-e)) ^ (k - a) * ((hkrsRSeq P a : ℝ) ^ e)⁻¹ := by
    intro k hk
    have hpow : 2 ^ (k - a) * hkrsRSeq P a ≤ hkrsRSeq P k := by
      have haux : ∀ d, 2 ^ d * hkrsRSeq P a ≤ hkrsRSeq P (a + d) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have h1 := hkrsRSeq_double P (m := a + d) (by omega)
          have h2 : a + (d + 1) = a + d + 1 := by omega
          rw [h2, pow_succ', mul_assoc]
          have h3 : 2 * (2 ^ d * hkrsRSeq P a) ≤ 2 * hkrsRSeq P (a + d) :=
            Nat.mul_le_mul_left 2 ih
          omega
      simpa [Nat.add_sub_cancel' hk] using haux (k - a)
    have hra_pos : (0 : ℝ) < (hkrsRSeq P a : ℝ) := by
      have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P ha)
      exact_mod_cast (by omega : 0 < hkrsRSeq P a)
    have hpowR : (2 : ℝ) ^ (k - a) * (hkrsRSeq P a : ℝ) ≤ (hkrsRSeq P k : ℝ) := by
      exact_mod_cast hpow
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - a) * (hkrsRSeq P a : ℝ) := by positivity
    have hrpow_le : ((2 : ℝ) ^ (k - a) * (hkrsRSeq P a : ℝ)) ^ e ≤ (hkrsRSeq P k : ℝ) ^ e :=
      Real.rpow_le_rpow hpow_pos.le hpowR he.le
    rw [Real.mul_rpow (by positivity) hra_pos.le] at hrpow_le
    have hinv := inv_anti₀ (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos hra_pos _)) hrpow_le
    rw [mul_inv] at hinv
    have h2eq : (((2 : ℝ) ^ (k - a)) ^ e)⁻¹ = ((2 : ℝ) ^ (-e)) ^ (k - a) := by
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-e)),
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rwa [h2eq] at hinv
  have hsum_le : ∑ m ∈ Finset.Icc a b, ((hkrsRSeq P m : ℝ) ^ e)⁻¹ ≤
      (∑ m ∈ Finset.Icc a b, ((2 : ℝ) ^ (-e)) ^ (m - a)) * ((hkrsRSeq P a : ℝ) ^ e)⁻¹ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_Icc.mp hm).1
  have hgeom : ∑ m ∈ Finset.Icc a b, ((2 : ℝ) ^ (-e)) ^ (m - a) ≤ (1 - (2 : ℝ) ^ (-e))⁻¹ := by
    by_cases hab : a ≤ b
    · set len := b - a + 1
      have hbij : ∑ m ∈ Finset.Icc a b, ((2 : ℝ) ^ (-e)) ^ (m - a) =
          ∑ j ∈ Finset.range len, ((2 : ℝ) ^ (-e)) ^ j := by
        refine Finset.sum_bij (fun m _ ↦ m - a) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range, len]; omega
        · intro m1 hm1 m2 hm2 heq
          simp only [Finset.mem_Icc] at hm1 hm2; omega
        · intro j hj
          simp only [Finset.mem_range, len] at hj
          exact ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij, geom_sum_eq (ne_of_lt h2ne_lt1)]
      have hpow_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ (-e)) ^ len := by positivity
      have hrew : (((2 : ℝ) ^ (-e)) ^ len - 1) / ((2 : ℝ) ^ (-e) - 1) =
          (1 - ((2 : ℝ) ^ (-e)) ^ len) / (1 - (2 : ℝ) ^ (-e)) := by
        field_simp [hden_pos.ne', (sub_ne_zero.mpr (ne_of_lt h2ne_lt1))]; ring
      rw [hrew, div_eq_mul_inv]
      calc
        (1 - ((2 : ℝ) ^ (-e)) ^ len) * (1 - (2 : ℝ) ^ (-e))⁻¹
            ≤ 1 * (1 - (2 : ℝ) ^ (-e))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hden_pos.le)
        _ = (1 - (2 : ℝ) ^ (-e))⁻¹ := one_mul _
    · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
      rw [hemp, Finset.sum_empty]
      exact inv_nonneg.mpr hden_pos.le
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hgeom (by positivity))

private noncomputable def hkrsLevelCountAux (P : SepParams) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if n ≤ hkrsRSeq P m then m else hkrsLevelCountAux P n fuel (m + 1)

/-- Number of HKRS levels `K ≥ 1` for an `n`-vertex graph: smallest `K ≥ 1` with `n ≤ r_K`. -/
noncomputable def hkrsLevelCount (P : SepParams) (n : ℕ) : ℕ :=
  hkrsLevelCountAux P n (n + 1) 1

private theorem hkrsLevelCountAux_spec (P : SepParams) (n fuel m : ℕ) (hm : 1 ≤ m)
    (hreach : n ≤ hkrsRSeq P (m + fuel))
    (hprev : ∀ j, 1 ≤ j → j < m → hkrsRSeq P j < n) :
    let K := hkrsLevelCountAux P n fuel m
    m ≤ K ∧ K ≤ m + fuel ∧ n ≤ hkrsRSeq P K ∧ (∀ j, 1 ≤ j → j < K → hkrsRSeq P j < n) := by
  induction fuel generalizing m with
  | zero =>
    dsimp only [hkrsLevelCountAux]
    exact ⟨le_rfl, le_rfl, hreach, hprev⟩
  | succ fuel ih =>
    dsimp only [hkrsLevelCountAux]
    by_cases hle : n ≤ hkrsRSeq P m
    · rw [ite_eq_left hle]
      exact ⟨le_rfl, by omega, hle, hprev⟩
    · rw [ite_eq_right hle]
      have hres := ih (m + 1) (by omega) (by convert hreach using 2; omega)
        (fun j hj1 hjm ↦ by
          by_cases hjm' : j < m
          · exact hprev j hj1 hjm'
          · have : j = m := by omega
            subst this; omega)
      exact ⟨by omega, by omega, hres.2.2.1, hres.2.2.2⟩

theorem hkrsLevelCount_spec (P : SepParams) (n : ℕ) :
    let K := hkrsLevelCount P n
    1 ≤ K ∧ K ≤ n + 2 ∧ n ≤ hkrsRSeq P K ∧ (∀ j, 1 ≤ j → j < K → hkrsRSeq P j < n) := by
  have hreach : n ≤ hkrsRSeq P (1 + (n + 1)) := by
    have h1 := hkrsRSeq_ge_two_pow P (m := 1 + (n + 1)) (by omega)
    have h2 : n < 2 ^ (1 + (n + 1) - 1) := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      have hpow : 2 ^ n ≤ 2 ^ (1 + (n + 1) - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  unfold hkrsLevelCount
  have h := hkrsLevelCountAux_spec P n (n + 1) 1 le_rfl hreach (fun _ h1 h2 ↦ by omega)
  exact ⟨h.1, by omega, h.2.2.1, h.2.2.2⟩

/-! ### Contiguous Interval Partitions & `SepTree.truncRegions` -/

/-- `L` is a nonempty contiguous partition of `[lo, hi)` into nonempty intervals `[a_i, b_i)`. -/
structure IsContigPart (lo hi : ℕ) (L : List (ℕ × ℕ)) : Prop where
  ne_nil : L ≠ []
  pos : ∀ (i : ℕ) (hiL : i < L.length), (L[i]'hiL).1 < (L[i]'hiL).2
  start_eq : (L[0]'(List.length_pos_of_ne_nil ne_nil)).1 = lo
  end_eq : (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil ne_nil) Nat.one_pos)).2 = hi
  adj : ∀ (i : ℕ) (h : i + 1 < L.length), (L[i]'(by omega)).2 = (L[i + 1]'h).1

/-- Interval partition `L1` refines `L2`: every interval in `L1` lies inside an interval of `L2`. -/
abbrev Refines (L1 L2 : List (ℕ × ℕ)) : Prop :=
  ∀ (i : ℕ) (hi : i < L1.length), ∃ (j : ℕ) (hj : j < L2.length),
    (L2[j]'hj).1 ≤ (L1[i]'hi).1 ∧ (L1[i]'hi).2 ≤ (L2[j]'hj).2

theorem IsContigPart.lt_of_lt {lo hi : ℕ} {L : List (ℕ × ℕ)} (h : IsContigPart lo hi L)
    {i j : ℕ} (hiL : i < L.length) (hjL : j < L.length) (hij : i < j) :
    (L[i]'hiL).2 ≤ (L[j]'hjL).1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hij' : i = j
    · subst hij'; exact (h.adj i hjL).le
    · have h1 := ih (by omega) (by omega)
      have h2 := h.pos j (by omega)
      have h3 := h.adj j hjL
      omega

theorem IsContigPart.bounds {lo hi : ℕ} {L : List (ℕ × ℕ)} (h : IsContigPart lo hi L)
    {i : ℕ} (hiL : i < L.length) : lo ≤ (L[i]'hiL).1 ∧ (L[i]'hiL).2 ≤ hi := by
  constructor
  · by_cases hi0 : i = 0
    · subst hi0; exact h.start_eq.ge
    · have h1 := h.lt_of_lt (List.length_pos_of_ne_nil h.ne_nil) hiL (by omega)
      have h2 := h.pos 0 (List.length_pos_of_ne_nil h.ne_nil)
      have h3 := h.start_eq
      omega
  · by_cases hil : i = L.length - 1
    · subst hil; exact h.end_eq.le
    · have hlast := Nat.sub_lt (List.length_pos_of_ne_nil h.ne_nil) Nat.one_pos
      have h1 := h.lt_of_lt hiL hlast (by omega)
      have h2 := h.pos (L.length - 1) hlast
      have h3 := h.end_eq
      omega

theorem IsContigPart.singleton {lo hi : ℕ} (hlt : lo < hi) : IsContigPart lo hi [(lo, hi)] where
  ne_nil := List.cons_ne_nil _ _
  pos := fun i hiL ↦ by
    have : i = 0 := by simp at hiL; omega
    subst this; exact hlt
  start_eq := rfl
  end_eq := rfl
  adj := fun _ h ↦ by simp at h

theorem IsContigPart.append {a b c : ℕ} {L1 L2 : List (ℕ × ℕ)}
    (h1 : IsContigPart a b L1) (h2 : IsContigPart b c L2) :
    IsContigPart a c (L1 ++ L2) := by
  have hne : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil h1.ne_nil L2
  have hl1 : 0 < L1.length := List.length_pos_of_ne_nil h1.ne_nil
  have hl2 : 0 < L2.length := List.length_pos_of_ne_nil h2.ne_nil
  refine ⟨hne, fun i hi ↦ ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · by_cases hlt : i < L1.length
    · rw [List.getElem_append_left hlt]; exact h1.pos i hlt
    · rw [List.getElem_append_right (by omega)]; exact h2.pos (i - L1.length) (by simp at hi; omega)
  · rw [List.getElem_append_left hl1]; exact h1.start_eq
  · have hlen : (L1 ++ L2).length = L1.length + L2.length := List.length_append
    rw [List.getElem_append_right (by omega)]
    have : L1.length + L2.length - 1 - L1.length = L2.length - 1 := by omega
    convert h2.end_eq using 2
    congr 1; omega
  · by_cases hlt : i + 1 < L1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact h1.adj i hlt
    · by_cases heq : i + 1 = L1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hi1 : i = L1.length - 1 := by omega
        have hi2 : i + 1 - L1.length = 0 := by omega
        calc
          (L1[i]'(by omega)).2 = (L1[L1.length - 1]'(by omega)).2 := by simp only [hi1]
          _ = b := h1.end_eq
          _ = (L2[0]'hl2).1 := h2.start_eq.symm
          _ = (L2[i + 1 - L1.length]'(by omega)).1 := by simp only [hi2]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hsub : i + 1 - L1.length = (i - L1.length) + 1 := by omega
        convert h2.adj (i - L1.length) (by simp at hi; omega) using 2
        simp only [hsub]

theorem IsContigPart.unitRange (off len : ℕ) (hlen : 0 < len) :
    IsContigPart off (off + len) ((List.range len).map fun k ↦ (off + k, off + k + 1)) := by
  have hne : ((List.range len).map fun k ↦ (off + k, off + k + 1)) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this; omega
  refine ⟨hne, fun i hi ↦ ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · simp
  · simp
  · simp; omega
  · simp; omega

theorem IsContigPart.exists_unique_mem {lo hi : ℕ} {L : List (ℕ × ℕ)} (h : IsContigPart lo hi L)
    {x : ℕ} (hx1 : lo ≤ x) (hx2 : x < hi) :
    ∃! (i : Fin L.length), (L[i.val]'i.isLt).1 ≤ x ∧ x < (L[i.val]'i.isLt).2 := by
  have hex : ∀ k (hk : k < L.length), x < (L[k]'hk).2 →
      ∃ i : Fin L.length, (L[i.val]'i.isLt).1 ≤ x ∧ x < (L[i.val]'i.isLt).2 := by
    intro k
    induction k with
    | zero =>
      intro hk hlt
      exact ⟨⟨0, hk⟩, by rw [h.start_eq]; exact hx1, hlt⟩
    | succ k ih =>
      intro hk hlt
      by_cases hprev : x < (L[k]'(by omega)).2
      · exact ih (by omega) hprev
      · exact ⟨⟨k + 1, hk⟩, by rw [← h.adj k hk]; omega, hlt⟩
  have hlast := Nat.sub_lt (List.length_pos_of_ne_nil h.ne_nil) Nat.one_pos
  obtain ⟨i, hi1, hi2⟩ := hex (L.length - 1) hlast (by rw [h.end_eq]; exact hx2)
  refine ⟨i, ⟨hi1, hi2⟩, fun j ⟨hj1, hj2⟩ ↦ ?_⟩
  by_contra hne
  have hval : j.val ≠ i.val := fun hv ↦ hne (Fin.ext hv)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have := h.lt_of_lt j.isLt i.isLt hlt; omega
  · have := h.lt_of_lt i.isLt j.isLt hgt; omega

/-- Contiguous interval partition of `[off, off + T.cloneCount)` induced by top-down
`r`-truncation of `T` (high-separator singletons + `r`-truncation leaf blocks). -/
def SepTree.truncRegions {V : Type} (r : ℕ) : SepTree V → ℕ → List (ℕ × ℕ)
  | .leaf vs, off => [(off, off + (SepTree.leaf vs).cloneCount)]
  | .node vs l r' s tl tr, off =>
    if vs.length ≤ r then [(off, off + (SepTree.node vs l r' s tl tr).cloneCount)]
    else
      ((List.range s.length).map fun k ↦ (off + k, off + k + 1)) ++
      tl.truncRegions r (off + s.length) ++
      tr.truncRegions r (off + s.length + tl.cloneCount)

@[simp] theorem SepTree.truncRegions_leaf {V : Type} (r : ℕ) (vs : List V) (off : ℕ) :
    (SepTree.leaf vs).truncRegions r off = [(off, off + (SepTree.leaf vs).cloneCount)] := by rfl

@[simp] theorem SepTree.truncRegions_node {V : Type} (r : ℕ) (vs l r' s : List V)
    (tl tr : SepTree V) (off : ℕ) :
    (SepTree.node vs l r' s tl tr).truncRegions r off =
      if vs.length ≤ r then [(off, off + (SepTree.node vs l r' s tl tr).cloneCount)]
      else
        ((List.range s.length).map fun k ↦ (off + k, off + k + 1)) ++
        tl.truncRegions r (off + s.length) ++
        tr.truncRegions r (off + s.length + tl.cloneCount) := by rfl

theorem SepTree.truncRegions_length {V : Type} (r : ℕ) (T : SepTree V) (off : ℕ) :
    (T.truncRegions r off).length = T.truncLeafCount r + T.truncSepSum r := by
  induction T generalizing off with
  | leaf vs => simp [truncRegions, truncLeafCount_leaf, truncSepSum_leaf]
  | node vs l r' s tl tr ihl ihr =>
    unfold truncRegions
    simp only [truncLeafCount_node, truncSepSum_node]
    split_ifs
    · simp
    · simp only [List.length_append, List.length_map, List.length_range, ihl, ihr]
      omega

theorem SepTree.truncRegions_top {V : Type} {r : ℕ} {T : SepTree V} (hle : T.size ≤ r)
    (off : ℕ) : T.truncRegions r off = [(off, off + T.cloneCount)] := by
  cases T with
  | leaf vs => rfl
  | node vs l r' s tl tr =>
    simp only [SepTree.size_node] at hle
    unfold truncRegions
    rw [ite_eq_left hle]

theorem SepTree.truncRegions_isContigPart {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {P : SepParams} {U : Finset V} {T : SepTree V} (hT : IsSepHierarchyOn G P U T)
    (hU : U.Nonempty) (r off : ℕ) :
    IsContigPart off (off + T.cloneCount) (T.truncRegions r off) := by
  induction hT generalizing off with
  | @leaf U vs hnd hset hsmall =>
    have hpos := (IsSepHierarchyOn.leaf (G := G) hnd hset hsmall).cloneCount_pos hU
    exact IsContigPart.singleton (by omega)
  | @node U vs l r' s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    have hnode : IsSepHierarchyOn G P U (.node vs l r' s tl tr) :=
      .node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le hs_le htl htr
    have hpos := hnode.cloneCount_pos hU
    unfold truncRegions
    by_cases hle : vs.length ≤ r
    · rw [ite_eq_left hle]
      exact IsContigPart.singleton (by omega)
    · rw [ite_eq_right hle]
      have ⟨hUL, hUR⟩ := hnode.child_nonempty
      have hL := ihl hUL (off + s.length)
      have hR := ihr hUR (off + s.length + tl.cloneCount)
      have hLR : IsContigPart (off + s.length)
          (off + (SepTree.node vs l r' s tl tr).cloneCount)
          (tl.truncRegions r (off + s.length) ++
            tr.truncRegions r (off + s.length + tl.cloneCount)) := by
        convert hL.append hR using 1
        simp only [SepTree.cloneCount_node]; omega
      by_cases hs0 : s.length = 0
      · simp only [hs0, List.range_zero, List.map_nil, List.nil_append, add_zero] at hLR ⊢
        exact hLR
      · have hS := IsContigPart.unitRange off s.length (by omega)
        rw [List.append_assoc]
        exact hS.append hLR

theorem SepTree.truncRegions_refines {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {P : SepParams} {U : Finset V} {T : SepTree V} (hT : IsSepHierarchyOn G P U T)
    (hU : U.Nonempty) {r1 r2 : ℕ} (hr : r1 ≤ r2) (off : ℕ) :
    Refines (T.truncRegions r1 off) (T.truncRegions r2 off) := by
  induction hT generalizing off with
  | leaf _ _ _ =>
    intro i hi; exact ⟨i, hi, le_rfl, le_rfl⟩
  | @node U vs l r' s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    have hnode : IsSepHierarchyOn G P U (.node vs l r' s tl tr) :=
      .node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le hs_le htl htr
    have hpart1 := SepTree.truncRegions_isContigPart hnode hU r1 off
    by_cases hle2 : vs.length ≤ r2
    · intro i hi
      have hb := hpart1.bounds hi
      rw [truncRegions_top (by simpa [SepTree.size_node] using hle2)]
      exact ⟨0, by simp, hb.1, hb.2⟩
    · have hle1 : ¬ vs.length ≤ r1 := by omega
      have ⟨hUL, hUR⟩ := hnode.child_nonempty
      have hRL := ihl hUL (off + s.length)
      have hRR := ihr hUR (off + s.length + tl.cloneCount)
      unfold truncRegions
      rw [ite_eq_right hle1, ite_eq_right hle2]
      set S := (List.range s.length).map fun k ↦ (off + k, off + k + 1)
      set L1 := tl.truncRegions r1 (off + s.length)
      set R1 := tr.truncRegions r1 (off + s.length + tl.cloneCount)
      set L2 := tl.truncRegions r2 (off + s.length)
      set R2 := tr.truncRegions r2 (off + s.length + tl.cloneCount)
      intro i hi
      simp only [List.length_append] at hi
      by_cases hiS : i < S.length
      · refine ⟨i, by simp only [List.length_append]; omega, ?_, ?_⟩
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hiS,
            List.getElem_append_left (by simp; omega), List.getElem_append_left hiS]
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hiS,
            List.getElem_append_left (by simp; omega), List.getElem_append_left hiS]
      · by_cases hiL : i < S.length + L1.length
        · obtain ⟨j, hj, h1, h2⟩ := hRL (i - S.length) (by omega)
          refine ⟨S.length + j, by simp only [List.length_append]; omega, ?_, ?_⟩
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
              List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
            simpa [Nat.add_sub_cancel_left] using h1
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
              List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
            simpa [Nat.add_sub_cancel_left] using h2
        · obtain ⟨j, hj, h1, h2⟩ := hRR (i - (S.length + L1.length)) (by omega)
          refine ⟨S.length + L2.length + j, by simp only [List.length_append]; omega, ?_, ?_⟩
          · rw [List.getElem_append_right (by simp),
              List.getElem_append_right (by simp; omega)]
            simpa [List.length_append, Nat.add_sub_cancel_left] using h1
          · rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp)]
            simpa [List.length_append, Nat.add_sub_cancel_left] using h2

theorem SepTree.truncRegions_width_le {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {P : SepParams} {U : Finset V} {T : SepTree V} (hT : IsSepHierarchyOn G P U T)
    {r : ℕ} (hr : P.p₀ ≤ r) (off : ℕ) :
    ∀ iv ∈ T.truncRegions r off, ((iv.2 - iv.1 : ℕ) : ℝ) ≤ max 1 (P.cloneConst * (r : ℝ)) := by
  induction hT generalizing off with
  | @leaf U vs hnd hset hsmall =>
    intro iv hiv
    simp only [truncRegions, List.mem_singleton] at hiv
    subst hiv
    have hcl := cloneCount_le (IsSepHierarchyOn.leaf (G := G) hnd hset hsmall)
    simp only [SepTree.size_leaf] at hcl
    have hle : (vs.length : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hsmall.trans hr)
    have hsub : off + (SepTree.leaf vs).cloneCount - off = (SepTree.leaf vs).cloneCount := by omega
    rw [hsub]
    exact (hcl.trans (mul_le_mul_of_nonneg_left hle P.cloneConst_nonneg)).trans (le_max_right _ _)
  | @node U vs l r' s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    have hnode : IsSepHierarchyOn G P U (.node vs l r' s tl tr) :=
      .node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le hs_le htl htr
    intro iv hiv
    unfold truncRegions at hiv
    by_cases hle : vs.length ≤ r
    · rw [ite_eq_left hle, List.mem_singleton] at hiv
      subst hiv
      have hcl := cloneCount_le hnode
      simp only [SepTree.size_node] at hcl
      have hleR : (vs.length : ℝ) ≤ (r : ℝ) := by exact_mod_cast hle
      have hsub : off + (SepTree.node vs l r' s tl tr).cloneCount - off =
          (SepTree.node vs l r' s tl tr).cloneCount := by omega
      rw [hsub]
      exact (hcl.trans (mul_le_mul_of_nonneg_left hleR P.cloneConst_nonneg)).trans
        (le_max_right _ _)
    · rw [ite_eq_right hle] at hiv
      simp only [List.mem_append, List.mem_map, List.mem_range] at hiv
      rcases hiv with (⟨k, _, rfl⟩ | hL) | hR
      · have : off + k + 1 - (off + k) = 1 := by omega
        rw [this, Nat.cast_one]; exact le_max_left _ _
      · exact ihl (off + s.length) iv hL
      · exact ihr (off + s.length + tl.cloneCount) iv hR

theorem SepTree.truncRegions_same_of_inSameTruncLeaf {V : Type} {r : ℕ} {T : SepTree V}
    {off x y : ℕ} (h : T.inSameTruncLeaf r off x y) :
    ∃ (j : ℕ) (hj : j < (T.truncRegions r off).length),
      let iv := (T.truncRegions r off)[j]'hj
      iv.1 ≤ x ∧ x < iv.2 ∧ iv.1 ≤ y ∧ y < iv.2 := by
  induction T generalizing off with
  | leaf vs =>
    rw [SepTree.inSameTruncLeaf_leaf] at h
    exact ⟨0, by simp [truncRegions], h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  | node vs l r' s tl tr ihl ihr =>
    rw [SepTree.inSameTruncLeaf_node] at h
    by_cases hle : vs.length ≤ r
    · rw [ite_eq_left hle] at h
      simp only [truncRegions, hle, ↓reduceIte]
      exact ⟨0, by simp, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    · rw [ite_eq_right hle] at h
      simp only [truncRegions, hle, ↓reduceIte]
      set S := (List.range s.length).map fun k ↦ (off + k, off + k + 1)
      set L := tl.truncRegions r (off + s.length)
      set R := tr.truncRegions r (off + s.length + tl.cloneCount)
      change ∃ (j : ℕ) (hj : j < (S ++ L ++ R).length),
        let iv := (S ++ L ++ R)[j]'hj
        iv.1 ≤ x ∧ x < iv.2 ∧ iv.1 ≤ y ∧ y < iv.2
      rcases h with hL | hR
      · obtain ⟨j, hj, h1, h2, h3, h4⟩ := ihl hL
        change j < L.length at hj
        refine ⟨S.length + j, by simp only [List.length_append]; omega, ?_⟩
        dsimp only
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_right (by omega)]
        simpa [Nat.add_sub_cancel_left] using And.intro h1 (And.intro h2 (And.intro h3 h4))
      · obtain ⟨j, hj, h1, h2, h3, h4⟩ := ihr hR
        change j < R.length at hj
        refine ⟨S.length + L.length + j, by simp only [List.length_append]; omega, ?_⟩
        dsimp only
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
        simpa [List.length_append, Nat.add_sub_cancel_left] using
          And.intro h1 (And.intro h2 (And.intro h3 h4))

end Papers.arxiv_1607_02184
