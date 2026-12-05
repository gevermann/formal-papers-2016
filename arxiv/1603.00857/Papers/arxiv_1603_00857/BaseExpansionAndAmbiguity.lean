module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Chiarini, L. Cioletti, "Bounds on the
   Quenched Pressure and Main Eigenvalue of the Ruelle Operator for Brownian Type Potentials",
   arXiv:1603.00857 (v1), https://arxiv.org/abs/1603.00857v1. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1603_00857.ShiftMetricAndHolder
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.UnitInterval

/-!
# Base-$m$ Expansions, Lexicographic Order, and Ambiguity Fibers

This module formalizes the base-$m$ symbolic coding $t_m : \Omega_m \to [0, 1]$ ($m \ge 2$), the
binary specialization $t = t_2$, the lexicographic strict total order $\prec_{\mathrm{Lex}}$ on
$\Omega_m$, the ambiguity set $\mathscr{D}_m \subseteq [0, 1]$, the exact fiber dichotomy on
$t_m^{-1}(s)$, the canonical lower and upper lifts, and one-sided / continuity cylinder
neighborhood lemmas (`arXiv:1603.00857v1`).

## Main declarations

- `baseExpandVal`, `baseExpand`, `binaryExpand`, `branchUnitInterval`, `continuous_baseExpandVal`,
  `continuous_baseExpand`, `baseExpandVal_consShift`, `baseExpand_consShift`,
  `abs_baseExpandVal_sub_le`, `abs_baseExpandVal_sub_le_two_mul_shiftDist`,
  `baseExpand_surjective`: base-$m$ expansion $t_m : \Omega_m \to [0, 1]$ and its properties.
- `lexLt`, `lexLt_iff_firstDiff`, `baseExpandVal_le_of_lexLt`, `baseExpandVal_eq_iff_of_lexLt`:
  lexicographic strict total order and monotonicity / equality characterization of $t_m$.
- `ambiguitySet`, `binaryAmbiguitySet`, `lowerLift`, `upperLift`,
  `mem_ambiguitySet_iff_ncard_eq_two`, `preimage_baseExpand_eq_of_notMem`,
  `preimage_baseExpand_eq_of_mem`, `consShift_upperLift_of_lt_one`, and cylinder neighborhood
  lemmas.

## Source correspondence

Corresponds to `ruellebrownian.tex` (`arXiv:1603.00857v1`), Sections 2, 3, 4, and 7.

## Formalization notes

In Section 2 (l. 407), the bound $|t(x) - t(y)| \le d(x, y)$ holds with a factor of $2$
(`|t(x) - t(y)| \le 2 d(x, y)`) under the 1-based shift metric `d(x, y) = 2^{-N}`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_1603_00857

section BaseExpansion

/-- Real-valued base-$m$ expansion $t_m(x) = \sum_{n=0}^{\infty} x_n / m^{n+1}$. -/
noncomputable def baseExpandVal (m : ℕ) (x : ShiftSpace m) : ℝ :=
  ∑' n : ℕ, ((x.1 n : ℕ) : ℝ) / (m : ℝ) ^ (n + 1)

lemma baseExpandVal_def (m : ℕ) (x : ShiftSpace m) :
    baseExpandVal m x = ∑' n : ℕ, ((x.1 n : ℕ) : ℝ) / (m : ℝ) ^ (n + 1) := rfl

private lemma digit_cast_le_sub_one {m : ℕ} (hm : 2 ≤ m) (a : Fin m) :
    ((a : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
  have : ((a : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt a.isLt
  rwa [Nat.cast_sub (by omega), Nat.cast_one] at this

private lemma tail_bound_rew (m N : ℕ) :
    (fun k : ℕ ↦ ((m : ℝ) - 1) / (m : ℝ) ^ (N + k + 1)) =
      fun k : ℕ ↦ (((m : ℝ) - 1) * ((m : ℝ) ^ N)⁻¹ * (m : ℝ)⁻¹) * ((m : ℝ)⁻¹) ^ k := by
  ext k; rw [div_eq_mul_inv, show N + k + 1 = N + 1 + k by omega, pow_add, pow_add, pow_one,
    mul_inv, mul_inv, inv_pow]; ring

private lemma summable_tail_base_bound (m : ℕ) (hm : 2 ≤ m) (N : ℕ) :
    Summable fun k : ℕ ↦ ((m : ℝ) - 1) / (m : ℝ) ^ (N + k + 1) := by
  rw [tail_bound_rew]
  refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
  rw [inv_lt_one_iff₀]; right; exact_mod_cast (show 1 < m by omega)

private lemma tsum_tail_base_bound (m : ℕ) (hm : 2 ≤ m) (N : ℕ) :
    (∑' k : ℕ, ((m : ℝ) - 1) / (m : ℝ) ^ (N + k + 1)) = (m : ℝ) ^ (-(N : ℤ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    linarith
  rw [tail_bound_rew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < m by omega)))]
  have hmul : (m : ℝ)⁻¹ * (1 - (m : ℝ)⁻¹)⁻¹ = ((m : ℝ) - 1)⁻¹ := by field_simp [hm0, hm1]
  rw [mul_assoc, mul_assoc, hmul, ← mul_assoc, mul_comm ((m : ℝ) - 1) _, mul_assoc,
    mul_inv_cancel₀ hm1, mul_one, zpow_neg, zpow_natCast]

/-- The base-$m$ expansion series converges for every sequence in `ShiftSpace m`. -/
theorem summable_baseExpandVal (m : ℕ) (x : ShiftSpace m) :
    Summable fun n : ℕ ↦ ((x.1 n : ℕ) : ℝ) / (m : ℝ) ^ (n + 1) := by
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm1
  · have : m = 0 := by omega
    subst this; exact (x.1 0).elim0
  · have hzero : (fun n : ℕ ↦ ((x.1 n : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ^ (n + 1)) = 0 := by
      ext n; have h0 : (x.1 n : ℕ) = 0 := by omega
      rw [Pi.zero_apply, h0]; simp
    rw [hzero]; exact summable_zero
  · have hm2 : 2 ≤ m := by omega
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_tail_base_bound m hm2 0)
    simpa only [zero_add] using
      div_le_div_of_nonneg_right (digit_cast_le_sub_one hm2 (x.1 n)) (by positivity)

/-- Nonnegativity $0 \le t_m(x)$. -/
theorem baseExpandVal_nonneg (m : ℕ) (x : ShiftSpace m) : 0 ≤ baseExpandVal m x :=
  tsum_nonneg fun _ ↦ by positivity

/-- Upper bound $t_m(x) \le 1$ for $2 \le m$. -/
theorem baseExpandVal_le_one (m : ℕ) (hm : 2 ≤ m) (x : ShiftSpace m) : baseExpandVal m x ≤ 1 :=
  calc baseExpandVal m x ≤ ∑' n : ℕ, ((m : ℝ) - 1) / (m : ℝ) ^ (0 + n + 1) :=
        (summable_baseExpandVal m x).tsum_le_tsum (fun n ↦ by
          simpa [zero_add] using div_le_div_of_nonneg_right
            (digit_cast_le_sub_one hm (x.1 n)) (by positivity))
          (summable_tail_base_bound m hm 0)
    _ = 1 := by rw [tsum_tail_base_bound m hm 0]; simp

/-- The base-$m$ expansion map $t_m : \Omega_m \to [0, 1]$ for $2 \le m$. -/
noncomputable def baseExpand (m : ℕ) (hm : 2 ≤ m) (x : ShiftSpace m) : unitInterval :=
  ⟨baseExpandVal m x, baseExpandVal_nonneg m x, baseExpandVal_le_one m hm x⟩

@[simp, grind =] lemma coe_baseExpand (m : ℕ) (hm : 2 ≤ m) (x : ShiftSpace m) :
    (baseExpand m hm x : ℝ) = baseExpandVal m x := rfl

/-- The binary expansion map $t = t_2 : \Omega_2 \to [0, 1]$. -/
noncomputable def binaryExpand (x : BinaryShiftSpace) : unitInterval :=
  baseExpand 2 (by norm_num) x

lemma binaryExpand_def (x : BinaryShiftSpace) :
    binaryExpand x = baseExpand 2 (by norm_num) x := rfl

@[simp, grind =] lemma coe_binaryExpand (x : BinaryShiftSpace) :
    (binaryExpand x : ℝ) = baseExpandVal 2 x := rfl

/-- Scaled shift branch map $s \mapsto a / m + s / m$ on $[0, 1]$. -/
noncomputable def branchUnitInterval (m : ℕ) (hm : 2 ≤ m) (a : Fin m) (s : unitInterval) :
    unitInterval :=
  ⟨((a : ℕ) : ℝ) / m + (s : ℝ) / m,
    add_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (div_nonneg s.2.1 (by positivity)),
    by
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have ha : ((a : ℕ) : ℝ) ≤ (m : ℝ) - 1 := digit_cast_le_sub_one hm a
      rw [← add_div, div_le_one hm0]; linarith [s.2.2]⟩

@[simp, grind =] lemma coe_branchUnitInterval (m : ℕ) (hm : 2 ≤ m) (a : Fin m)
    (s : unitInterval) :
    (branchUnitInterval m hm a s : ℝ) = ((a : ℕ) : ℝ) / m + (s : ℝ) / m := rfl

/-- Continuity of the real-valued base-$m$ expansion $t_m : \Omega_m \to \mathbb{R}$. -/
theorem continuous_baseExpandVal (m : ℕ) (hm : 2 ≤ m) : Continuous (baseExpandVal m) :=
  continuous_tsum (fun n ↦ ((continuous_of_discreteTopology (f := fun a : Fin m ↦
    ((a : ℕ) : ℝ))).comp ((continuous_apply n).comp continuous_subtype_val)).div_const _)
    (summable_tail_base_bound m hm 0) fun n x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simpa [zero_add] using
        div_le_div_of_nonneg_right (digit_cast_le_sub_one hm (x.1 n)) (by positivity)

/-- Continuity of the base-$m$ expansion $t_m : \Omega_m \to [0, 1]$. -/
@[fun_prop] theorem continuous_baseExpand (m : ℕ) (hm : 2 ≤ m) :
    Continuous (baseExpand m hm) := (continuous_baseExpandVal m hm).subtype_mk _

/-- Continuity of the binary expansion $t : \Omega_2 \to [0, 1]$. -/
@[fun_prop] theorem continuous_binaryExpand : Continuous binaryExpand :=
  continuous_baseExpand 2 (by norm_num)

/-- Measurability of `baseExpandVal m` (`2 ≤ m`). -/
@[fun_prop] theorem measurable_baseExpandVal (m : ℕ) (hm : 2 ≤ m) :
    Measurable (baseExpandVal m) := (continuous_baseExpandVal m hm).measurable

/-- Measurability of `baseExpand m hm` (`2 ≤ m`). -/
@[fun_prop] theorem measurable_baseExpand (m : ℕ) (hm : 2 ≤ m) :
    Measurable (baseExpand m hm) := (continuous_baseExpand m hm).measurable

/-- Shift-prepend formula $t_m(ax) = a / m + t_m(x) / m$. -/
theorem baseExpandVal_consShift (m : ℕ) (a : Fin m) (x : ShiftSpace m) :
    baseExpandVal m (consShift a x) = ((a : ℕ) : ℝ) / m + baseExpandVal m x / m := by
  rw [baseExpandVal_def, (summable_baseExpandVal m _).tsum_eq_zero_add]
  have h0 : ((consShift a x).1 0 : ℕ) = (a : ℕ) := rfl
  rw [h0, zero_add, pow_one]; congr 1; rw [baseExpandVal_def, ← tsum_div_const]
  exact tsum_congr fun n ↦ by
    change ((x.1 n : ℕ) : ℝ) / (m : ℝ) ^ (n + 1 + 1) = _; rw [pow_succ, div_div]

@[simp] theorem baseExpand_consShift (m : ℕ) (hm : 2 ≤ m) (a : Fin m) (x : ShiftSpace m) :
    baseExpand m hm (consShift a x) = branchUnitInterval m hm a (baseExpand m hm x) :=
  Subtype.ext (baseExpandVal_consShift m a x)

@[simp] theorem baseExpandVal_constZero (m : ℕ) [NeZero m] :
    baseExpandVal m (constZero m) = 0 := by simp [baseExpandVal_def]

@[simp] theorem baseExpandVal_constLast (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    baseExpandVal m (constLast m) = 1 := by
  have hrew : (fun n : ℕ ↦ (((constLast m).1 n : ℕ) : ℝ) / (m : ℝ) ^ (n + 1)) =
      fun n : ℕ ↦ ((m : ℝ) - 1) / (m : ℝ) ^ (0 + n + 1) := by
    ext n; simp only [constLast_val_apply, Fin.val_mk, zero_add]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [baseExpandVal_def, hrew, tsum_tail_base_bound m hm 0]; simp

@[simp] theorem baseExpand_constZero (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    baseExpand m hm (constZero m) = 0 := Subtype.ext (baseExpandVal_constZero m)

@[simp] theorem baseExpand_constLast (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    baseExpand m hm (constLast m) = 1 := Subtype.ext (baseExpandVal_constLast m hm)

@[simp] theorem binaryExpand_constZero : binaryExpand (constZero 2) = 0 :=
  baseExpand_constZero 2 (by norm_num)

@[simp] theorem binaryExpand_constLast : binaryExpand (constLast 2) = 1 :=
  baseExpand_constLast 2 (by norm_num)

/-- Cylinder difference bound: $|t_m(x) - t_m(y)| \le m^{-\mathrm{firstDiff}(x, y)}$. -/
theorem abs_baseExpandVal_sub_le (m : ℕ) (hm : 2 ≤ m)
    {x y : ShiftSpace m} (_hxy : x ≠ y) :
    |baseExpandVal m x - baseExpandVal m y| ≤ (m : ℝ) ^ (-(PiNat.firstDiff x.1 y.1 : ℤ)) := by
  set N := PiNat.firstDiff x.1 y.1
  let d : ℕ → ℝ := fun n ↦ (((x.1 n : ℕ) : ℝ) - ((y.1 n : ℕ) : ℝ)) / (m : ℝ) ^ (n + 1)
  have hd : Summable d := by
    have hrew : d = (fun n ↦ ((x.1 n : ℕ) : ℝ) / (m : ℝ) ^ (n + 1)) -
        (fun n ↦ ((y.1 n : ℕ) : ℝ) / (m : ℝ) ^ (n + 1)) := by ext n; simp [d, sub_div]
    rw [hrew]; exact (summable_baseExpandVal m x).sub (summable_baseExpandVal m y)
  have hsub : baseExpandVal m x - baseExpandVal m y = ∑' n : ℕ, d n := by
    rw [baseExpandVal_def, baseExpandVal_def,
      ← (summable_baseExpandVal m x).tsum_sub (summable_baseExpandVal m y)]
    exact tsum_congr fun n ↦ by simp [d, sub_div]
  have hsplit := hd.sum_add_tsum_nat_add N
  rw [Finset.sum_eq_zero (fun n hn ↦ by
    simp [d, PiNat.apply_eq_of_lt_firstDiff (x := x.1) (y := y.1) (Finset.mem_range.mp hn)]),
    zero_add] at hsplit
  have hd_shift : Summable fun k : ℕ ↦ d (N + k) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff N).mpr hd
  calc |baseExpandVal m x - baseExpandVal m y| = ‖∑' k : ℕ, d (N + k)‖ := by
        rw [hsub, ← hsplit, Real.norm_eq_abs]; congr 1
        exact tsum_congr fun k ↦ by rw [Nat.add_comm]
    _ ≤ ∑' k : ℕ, ‖d (N + k)‖ := norm_tsum_le_tsum_norm hd_shift.norm
    _ ≤ ∑' k : ℕ, ((m : ℝ) - 1) / (m : ℝ) ^ (N + k + 1) := by
      refine (by simpa [Real.norm_eq_abs] using hd_shift.abs :
        Summable fun k ↦ ‖d (N + k)‖).tsum_le_tsum (fun k ↦ ?_) (summable_tail_base_bound m hm N)
      have hm_pos : (0 : ℝ) < (m : ℝ) ^ (N + k + 1) := by positivity
      rw [Real.norm_eq_abs]; dsimp only [d]; rw [abs_div, abs_of_pos hm_pos]
      refine div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨?_, ?_⟩) hm_pos.le <;>
        linarith [digit_cast_le_sub_one hm (x.1 (N + k)), digit_cast_le_sub_one hm (y.1 (N + k)),
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((x.1 (N + k) : ℕ) : ℝ)),
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((y.1 (N + k) : ℕ) : ℝ))]
    _ = (m : ℝ) ^ (-(N : ℤ)) := tsum_tail_base_bound m hm N

/-- Metric Lipschitz bound $|t_m(x) - t_m(y)| \le 2 \, d(x, y)$ for every $m \ge 2$. -/
theorem abs_baseExpandVal_sub_le_two_mul_shiftDist (m : ℕ) (hm : 2 ≤ m) (x y : ShiftSpace m) :
    |baseExpandVal m x - baseExpandVal m y| ≤ 2 * shiftDist m x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hpow : (m : ℝ) ^ (-(PiNat.firstDiff x.1 y.1 : ℤ)) ≤
        (2 : ℝ) ^ (-(PiNat.firstDiff x.1 y.1 : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ zero_le_two hm2 _)
    refine (abs_baseExpandVal_sub_le m hm hxy).trans (hpow.trans_eq ?_)
    rw [zpow_neg, zpow_natCast, shiftDist_of_ne hxy, pow_succ', one_div, inv_pow]; ring

/-- Binary cylinder difference bound $|t(x) - t(y)| \le 2^{-\mathrm{firstDiff}(x, y)}$. -/
theorem abs_binaryExpand_sub_le {x y : BinaryShiftSpace} (hxy : x ≠ y) :
    |(binaryExpand x : ℝ) - (binaryExpand y : ℝ)| ≤ (1 / 2 : ℝ) ^ (PiNat.firstDiff x.1 y.1) :=
  (abs_baseExpandVal_sub_le 2 (by norm_num) hxy).trans_eq
    (by rw [zpow_neg, zpow_natCast, one_div, inv_pow]; norm_num)

/-- Binary metric Lipschitz bound $|t(x) - t(y)| \le 2 \, d(x, y)$. -/
theorem abs_binaryExpand_sub_le_two_mul_shiftDist (x y : BinaryShiftSpace) :
    |(binaryExpand x : ℝ) - (binaryExpand y : ℝ)| ≤ 2 * shiftDist 2 x y :=
  abs_baseExpandVal_sub_le_two_mul_shiftDist 2 (by norm_num) x y

private lemma exists_baseExpandVal_eq_div_pow (m : ℕ) (hm : 2 ≤ m) :
    ∀ (N k : ℕ), k ≤ m ^ N → ∃ x : ShiftSpace m, baseExpandVal m x = (k : ℝ) / (m : ℝ) ^ N := by
  have : NeZero m := ⟨by omega⟩
  intro N; induction N with
  | zero =>
    intro k hk; rw [pow_zero] at hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact ⟨constZero m, by simp⟩
    · exact ⟨constLast m, by simp [baseExpandVal_constLast m hm]⟩
  | succ N ih =>
    intro k hk; rcases eq_or_lt_of_le hk with rfl | hlt
    · exact ⟨constLast m, by
        rw [baseExpandVal_constLast m hm]; push_cast; rw [div_self (by positivity)]⟩
    · have hm_pos : 0 < m ^ N := pow_pos (by omega) N
      obtain ⟨x, hx⟩ := ih (k % m ^ N) (Nat.mod_lt k hm_pos).le
      refine ⟨consShift ⟨k / m ^ N,
        by rw [Nat.div_lt_iff_lt_mul hm_pos]; simpa [pow_succ'] using hlt⟩ x, ?_⟩
      rw [baseExpandVal_consShift, hx]
      have hcast : ((k / m ^ N : ℕ) : ℝ) * (m : ℝ) ^ N + ((k % m ^ N : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod k (m ^ N))
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmn0 : (m : ℝ) ^ N ≠ 0 := pow_ne_zero N hm0
      calc ((k / m ^ N : ℕ) : ℝ) / (m : ℝ) + ((k % m ^ N : ℕ) : ℝ) / (m : ℝ) ^ N / (m : ℝ)
          = (((k / m ^ N : ℕ) : ℝ) * (m : ℝ) ^ N + ((k % m ^ N : ℕ) : ℝ)) /
              ((m : ℝ) * (m : ℝ) ^ N) := by field_simp [hm0, hmn0]
        _ = (k : ℝ) / (m : ℝ) ^ (N + 1) := by rw [hcast, pow_succ']

/-- Surjectivity of $t_m : \Omega_m \to [0, 1]$ for $2 \le m$. -/
theorem baseExpand_surjective (m : ℕ) (hm : 2 ≤ m) : Function.Surjective (baseExpand m hm) := by
  intro s
  have hclosed : IsClosed (Set.range (baseExpand m hm)) := by
    simpa only [Set.image_univ] using (isCompact_univ.image (continuous_baseExpand m hm)).isClosed
  rw [← Set.mem_range, ← hclosed.closure_eq, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 : ℝ) / m < 1 by
    rw [div_lt_one (by exact_mod_cast (by omega : 0 < m))]; exact_mod_cast (by omega : 1 < m))
  let k : ℕ := ⌊(s : ℝ) * (m : ℝ) ^ N⌋₊
  have hk : k ≤ m ^ N := Nat.floor_le_of_le (by
    calc (s : ℝ) * (m : ℝ) ^ N ≤ 1 * (m : ℝ) ^ N := mul_le_mul_of_nonneg_right s.2.2 (by positivity)
      _ = ((m ^ N : ℕ) : ℝ) := by push_cast; ring)
  obtain ⟨x, hx⟩ := exists_baseExpandVal_eq_div_pow m hm N k hk
  refine ⟨baseExpand m hm x, ⟨x, rfl⟩, ?_⟩
  change |(s : ℝ) - (baseExpand m hm x : ℝ)| < ε; rw [coe_baseExpand, hx]
  have hmN_pos : (0 : ℝ) < (m : ℝ) ^ N := by positivity
  have hk_le : (k : ℝ) ≤ (s : ℝ) * (m : ℝ) ^ N := Nat.floor_le (mul_nonneg s.2.1 (by positivity))
  have hk_lt : (s : ℝ) * (m : ℝ) ^ N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiff_lt : (s : ℝ) - (k : ℝ) / (m : ℝ) ^ N < 1 / (m : ℝ) ^ N := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hmN_pos]; linarith
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hmN_pos).mpr hk_le))]
  exact hdiff_lt.trans_le (by simpa only [one_div, inv_pow] using hN.le)

/-- Surjectivity of the binary expansion $t : \Omega_2 \to [0, 1]$. -/
theorem binaryExpand_surjective : Function.Surjective binaryExpand :=
  baseExpand_surjective 2 (by norm_num)

end BaseExpansion

section LexOrderAndAmbiguity

/-- Strict lexicographic order $x \prec_{\mathrm{Lex}} y$ on `ShiftSpace m`. -/
def lexLt {m : ℕ} (x y : ShiftSpace m) : Prop :=
  ∃ k : ℕ, (∀ j < k, x.1 j = y.1 j) ∧ x.1 k < y.1 k

lemma lexLt_def {m : ℕ} (x y : ShiftSpace m) :
    lexLt x y = ∃ k : ℕ, (∀ j < k, x.1 j = y.1 j) ∧ x.1 k < y.1 k := rfl

@[simp, grind =] lemma lexLt_iff {m : ℕ} {x y : ShiftSpace m} :
    lexLt x y ↔ ∃ k : ℕ, (∀ j < k, x.1 j = y.1 j) ∧ x.1 k < y.1 k := Iff.rfl

private lemma firstDiff_eq_of_prefix_ne {m : ℕ} {x y : ShiftSpace m} {k : ℕ}
    (hpref : ∀ j < k, x.1 j = y.1 j) (hne : x.1 k ≠ y.1 k) : PiNat.firstDiff x.1 y.1 = k := by
  have h1 : x.1 ≠ y.1 := fun h ↦ hne (congrFun h k)
  by_contra hne_fd
  exact (lt_or_gt_of_ne hne_fd).elim (fun h ↦ PiNat.apply_firstDiff_ne h1 (hpref _ h))
    fun h ↦ hne (PiNat.apply_eq_of_lt_firstDiff h)

/-- Characterization of $x \prec_{\mathrm{Lex}} y$ via `PiNat.firstDiff`. -/
lemma lexLt_iff_firstDiff {m : ℕ} {x y : ShiftSpace m} :
    lexLt x y ↔ x ≠ y ∧ x.1 (PiNat.firstDiff x.1 y.1) < y.1 (PiNat.firstDiff x.1 y.1) :=
  ⟨fun ⟨_, hpref, hk⟩ ↦ ⟨fun h ↦ hk.ne (by rw [h]), (firstDiff_eq_of_prefix_ne hpref hk.ne) ▸ hk⟩,
   fun ⟨_, hlt⟩ ↦ ⟨_, fun _ ↦ PiNat.apply_eq_of_lt_firstDiff, hlt⟩⟩

theorem lexLt_irrefl {m : ℕ} (x : ShiftSpace m) : ¬ lexLt x x :=
  fun ⟨_, _, hk⟩ ↦ lt_irrefl _ hk

theorem lexLt_asymm {m : ℕ} {x y : ShiftSpace m} (hxy : lexLt x y) : ¬ lexLt y x := by
  rintro ⟨k₂, h2, hk2⟩; rcases hxy with ⟨k₁, h1, hk1⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact hk1.ne (h2 k₁ hlt).symm
  · exact lt_asymm hk1 hk2
  · exact hk2.ne (h1 k₂ hgt).symm

theorem lexLt_trans {m : ℕ} {x y z : ShiftSpace m} (hxy : lexLt x y) (hyz : lexLt y z) :
    lexLt x z := by
  rcases hxy with ⟨k₁, h1, hk1⟩; rcases hyz with ⟨k₂, h2, hk2⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ⟨k₁, fun j hj ↦ (h1 j hj).trans (h2 j (hj.trans hlt)), (h2 k₁ hlt) ▸ hk1⟩
  · exact ⟨k₁, fun j hj ↦ (h1 j hj).trans (h2 j hj), hk1.trans hk2⟩
  · exact ⟨k₂, fun j hj ↦ (h1 j (hj.trans hgt)).trans (h2 j hj), (h1 k₂ hgt) ▸ hk2⟩

theorem lexLt_trichotomous {m : ℕ} (x y : ShiftSpace m) : lexLt x y ∨ x = y ∨ lexLt y x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · exact (lt_or_gt_of_ne (PiNat.apply_firstDiff_ne fun h ↦ hxy (Subtype.ext h))).elim
      (fun h ↦ Or.inl (lexLt_iff_firstDiff.mpr ⟨hxy, h⟩)) fun h ↦ Or.inr (Or.inr
        (lexLt_iff_firstDiff.mpr ⟨Ne.symm hxy, by rw [PiNat.firstDiff_comm]; exact h⟩))

scoped instance instIsStrictOrderLexLt (m : ℕ) : IsStrictOrder (ShiftSpace m) lexLt where
  irrefl := lexLt_irrefl; trans _ _ _ := lexLt_trans

scoped instance instStdTrichotomousLexLt (m : ℕ) :
    Std.Trichotomous (α := ShiftSpace m) lexLt where
  trichotomous a b h1 h2 := (lexLt_trichotomous a b).elim (fun h ↦ False.elim (h1 h))
    fun h ↦ h.elim id fun h3 ↦ False.elim (h2 h3)

scoped instance instIsStrictTotalOrderLexLt (m : ℕ) :
    IsStrictTotalOrder (ShiftSpace m) lexLt where

private noncomputable def tailDiffTerm (m : ℕ) (x y : ShiftSpace m) (d k : ℕ) : ℝ :=
  (((y.1 (d + 1 + k) : ℕ) : ℝ) - ((x.1 (d + 1 + k) : ℕ) : ℝ) + ((m : ℝ) - 1)) /
    (m : ℝ) ^ (d + 1 + k + 1)

private lemma summable_tailDiffTerm (m : ℕ) (hm : 2 ≤ m) (x y : ShiftSpace m) (d : ℕ) :
    Summable (tailDiffTerm m x y d) := by
  have hrew : tailDiffTerm m x y d = (fun k ↦ ((y.1 (k + (d + 1)) : ℕ) : ℝ) /
      (m : ℝ) ^ (k + (d + 1) + 1) - ((x.1 (k + (d + 1)) : ℕ) : ℝ) /
      (m : ℝ) ^ (k + (d + 1) + 1)) + fun k ↦ ((m : ℝ) - 1) / (m : ℝ) ^ (d + 1 + k + 1) := by
    ext k; simp only [tailDiffTerm, Pi.add_apply, Nat.add_comm k (d + 1), sub_div, add_div]
  rw [hrew]; exact (((summable_nat_add_iff (d + 1)).mpr (summable_baseExpandVal m y)).sub
    ((summable_nat_add_iff (d + 1)).mpr (summable_baseExpandVal m x))).add
    (summable_tail_base_bound m hm (d + 1))

private lemma tailDiffTerm_nonneg {m : ℕ} (hm : 2 ≤ m) (x y : ShiftSpace m) (d k : ℕ) :
    0 ≤ tailDiffTerm m x y d k := div_nonneg (by
  linarith [digit_cast_le_sub_one hm (x.1 (d + 1 + k)),
    show (0 : ℝ) ≤ ((y.1 (d + 1 + k) : ℕ) : ℝ) from Nat.cast_nonneg _]) (by positivity)

private lemma baseExpandVal_sub_eq_firstDiff {m : ℕ} (hm : 2 ≤ m) {x y : ShiftSpace m} :
    baseExpandVal m y - baseExpandVal m x =
      ((((y.1 (PiNat.firstDiff x.1 y.1) : ℕ) : ℝ) - ((x.1 (PiNat.firstDiff x.1 y.1) : ℕ) : ℝ) -
        1) / (m : ℝ) ^ (PiNat.firstDiff x.1 y.1 + 1)) +
        ∑' k : ℕ, tailDiffTerm m x y (PiNat.firstDiff x.1 y.1) k := by
  set N := PiNat.firstDiff x.1 y.1
  let e : ℕ → ℝ := fun n ↦ (((y.1 n : ℕ) : ℝ) - ((x.1 n : ℕ) : ℝ)) / (m : ℝ) ^ (n + 1)
  have he : Summable e := by
    have hrew : e = (fun n ↦ ((y.1 n : ℕ) : ℝ) / (m : ℝ) ^ (n + 1)) -
        (fun n ↦ ((x.1 n : ℕ) : ℝ) / (m : ℝ) ^ (n + 1)) := by ext n; simp [e, sub_div]
    rw [hrew]; exact (summable_baseExpandVal m y).sub (summable_baseExpandVal m x)
  have hsplit := he.sum_add_tsum_nat_add (N + 1)
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun n hn ↦ by
    simp [e, PiNat.apply_eq_of_lt_firstDiff (x := x.1) (y := y.1) (Finset.mem_range.mp hn)]),
    zero_add] at hsplit
  have hsub : baseExpandVal m y - baseExpandVal m x = ∑' n : ℕ, e n := by
    rw [baseExpandVal_def, baseExpandVal_def,
      ← (summable_baseExpandVal m y).tsum_sub (summable_baseExpandVal m x)]
    exact tsum_congr fun n ↦ by simp [e, sub_div]
  have he_shift : Summable fun k : ℕ ↦ e (N + 1 + k) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff (N + 1)).mpr he
  have htsum_add : (∑' k : ℕ, e (N + 1 + k)) + 1 / (m : ℝ) ^ (N + 1) =
      ∑' k : ℕ, tailDiffTerm m x y N k := by
    rw [← (by rw [tsum_tail_base_bound m hm (N + 1), zpow_neg, zpow_natCast, one_div] :
      (∑' k : ℕ, ((m : ℝ) - 1) / (m : ℝ) ^ (N + 1 + k + 1)) = 1 / (m : ℝ) ^ (N + 1)),
      ← he_shift.tsum_add (summable_tail_base_bound m hm (N + 1))]
    exact tsum_congr fun k ↦ by simp [e, tailDiffTerm, add_div]
  rw [hsub, ← hsplit, (tsum_congr fun k ↦ by rw [Nat.add_comm] :
    (∑' k : ℕ, e (k + (N + 1))) = ∑' k : ℕ, e (N + 1 + k)), ← htsum_add]
  dsimp only [e]; ring

/-- Monotonicity of $t_m$ with respect to `lexLt`:
$x \prec_{\mathrm{Lex}} y \implies t_m(x) \le t_m(y)$. -/
theorem baseExpandVal_le_of_lexLt (m : ℕ) (hm : 2 ≤ m) {x y : ShiftSpace m} (hxy : lexLt x y) :
    baseExpandVal m x ≤ baseExpandVal m y := by
  set N := PiNat.firstDiff x.1 y.1
  have h1 : ((x.1 N : ℕ) : ℝ) + 1 ≤ ((y.1 N : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (lexLt_iff_firstDiff.mp hxy).2
  rw [← sub_nonneg, baseExpandVal_sub_eq_firstDiff hm]
  exact add_nonneg (div_nonneg (by linarith) (by positivity))
    (tsum_nonneg (tailDiffTerm_nonneg hm x y N))

private lemma baseExpandVal_sub_ge_inv_pow {m : ℕ} (hm : 2 ≤ m) {x y : ShiftSpace m}
    (hxy : lexLt x y) {M : ℕ} (hM : PiNat.firstDiff x.1 y.1 < M)
    (hdig : (x.1 M : ℕ) < m - 1 ∨ 0 < (y.1 M : ℕ)) :
    1 / (m : ℝ) ^ (M + 1) ≤ baseExpandVal m y - baseExpandVal m x := by
  set N := PiNat.firstDiff x.1 y.1
  have h1 : ((x.1 N : ℕ) : ℝ) + 1 ≤ ((y.1 N : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (lexLt_iff_firstDiff.mp hxy).2
  let k₀ : ℕ := M - (N + 1); have hk₀ : N + 1 + k₀ = M := by omega
  have hterm : 1 / (m : ℝ) ^ (M + 1) ≤ tailDiffTerm m x y N k₀ := by
    simp only [tailDiffTerm, hk₀]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    rcases hdig with hxM | hyM
    · have h1' : ((x.1 M : ℕ) : ℝ) + 1 ≤ (m : ℝ) - 1 := by
        have : ((x.1 M : ℕ) + 1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hxM
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      linarith [show (0 : ℝ) ≤ ((y.1 M : ℕ) : ℝ) from Nat.cast_nonneg _]
    · have h1' : (1 : ℝ) ≤ ((y.1 M : ℕ) : ℝ) := by exact_mod_cast hyM
      linarith [digit_cast_le_sub_one hm (x.1 M)]
  rw [baseExpandVal_sub_eq_firstDiff hm]
  exact le_add_of_nonneg_of_le (div_nonneg (by linarith) (by positivity))
    (hterm.trans ((summable_tailDiffTerm m hm x y N).le_tsum k₀ fun j _ ↦
      tailDiffTerm_nonneg hm x y N j))

/-- Exact characterization of $t_m(x) = t_m(y)$ when $x \prec_{\mathrm{Lex}} y$. -/
theorem baseExpandVal_eq_iff_of_lexLt (m : ℕ) (hm : 2 ≤ m) {x y : ShiftSpace m} (hxy : lexLt x y) :
    baseExpandVal m x = baseExpandVal m y ↔
      let N := PiNat.firstDiff x.1 y.1
      (y.1 N : ℕ) = (x.1 N : ℕ) + 1 ∧
        ∀ k : ℕ, (x.1 (N + 1 + k) : ℕ) = m - 1 ∧ (y.1 (N + 1 + k) : ℕ) = 0 := by
  set N := PiNat.firstDiff x.1 y.1
  have hdiff := baseExpandVal_sub_eq_firstDiff hm (x := x) (y := y)
  let a : ℝ := (((y.1 N : ℕ) : ℝ) - ((x.1 N : ℕ) : ℝ) - 1) / (m : ℝ) ^ (N + 1)
  let T : ℝ := ∑' k : ℕ, tailDiffTerm m x y N k
  have h1 : ((x.1 N : ℕ) : ℝ) + 1 ≤ ((y.1 N : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (lexLt_iff_firstDiff.mp hxy).2
  have ha_nn : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hT_nn : 0 ≤ T := tsum_nonneg (tailDiffTerm_nonneg hm x y N)
  constructor
  · intro heq; have hsum0 : a + T = 0 := by rw [← hdiff, heq, sub_self]
    have ha0 : a = 0 := by linarith
    have hT0 : T = 0 := by linarith
    have hN_eq : (y.1 N : ℕ) = (x.1 N : ℕ) + 1 := by
      have hnum := (div_eq_zero_iff.mp ha0).resolve_right (by positivity)
      exact_mod_cast (show ((y.1 N : ℕ) : ℝ) = (((x.1 N : ℕ) + 1 : ℕ) : ℝ) by push_cast; linarith)
    refine ⟨hN_eq, fun k ↦ ?_⟩
    have hgk0 : tailDiffTerm m x y N k = 0 := le_antisymm
      (((summable_tailDiffTerm m hm x y N).le_tsum k
        fun j _ ↦ tailDiffTerm_nonneg hm x y N j).trans_eq hT0)
      (tailDiffTerm_nonneg hm x y N k)
    have hnum0 := (div_eq_zero_iff.mp hgk0).resolve_right (by positivity)
    have hx_le : (x.1 (N + 1 + k) : ℕ) ≤ m - 1 := Nat.le_sub_one_of_lt (x.1 (N + 1 + k)).isLt
    have hnat_eq : (y.1 (N + 1 + k) : ℕ) + (m - 1) = (x.1 (N + 1 + k) : ℕ) := by
      exact_mod_cast (show ((y.1 (N + 1 + k) : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) =
        ((x.1 (N + 1 + k) : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith)
    omega
  · rintro ⟨hN, htail⟩
    have ha0 : a = 0 := by simp only [a, hN, Nat.cast_add, Nat.cast_one]; ring
    have hg0 : ∀ k : ℕ, tailDiffTerm m x y N k = 0 := fun k ↦ by
      rcases htail k with ⟨hxk, hyk⟩; simp only [tailDiffTerm, hxk, hyk, Nat.cast_zero, zero_sub,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
    have hT0 : T = 0 := by simp [T, hg0]
    exact (sub_eq_zero.mp (by rw [hdiff]; change a + T = 0; linarith)).symm

/-- The ambiguity set $\mathscr{D}_m \subseteq [0, 1]$ of points admitting at least two distinct
base-$m$ representations. -/
def ambiguitySet (m : ℕ) (hm : 2 ≤ m) : Set unitInterval :=
  {s : unitInterval | ∃ x y, x ≠ y ∧ baseExpand m hm x = s ∧ baseExpand m hm y = s}

lemma ambiguitySet_def (m : ℕ) (hm : 2 ≤ m) : ambiguitySet m hm =
    {s : unitInterval | ∃ x y, x ≠ y ∧ baseExpand m hm x = s ∧ baseExpand m hm y = s} := rfl

@[simp, grind =] lemma mem_ambiguitySet_iff {m : ℕ} {hm : 2 ≤ m} {s : unitInterval} :
    s ∈ ambiguitySet m hm ↔
      ∃ x y, x ≠ y ∧ baseExpand m hm x = s ∧ baseExpand m hm y = s := Iff.rfl

/-- The binary ambiguity set $\mathscr{D} = \mathscr{D}_2$ of dyadic rationals in $(0, 1)$. -/
def binaryAmbiguitySet : Set unitInterval := ambiguitySet 2 (by norm_num)

lemma binaryAmbiguitySet_def : binaryAmbiguitySet = ambiguitySet 2 (by norm_num) := rfl

private lemma eq_constZero_of_baseExpand_eq_zero {m : ℕ} [NeZero m] {hm : 2 ≤ m}
    {x : ShiftSpace m} (hx : baseExpand m hm x = 0) : x = constZero m := by
  have hval : baseExpandVal m x = 0 := congrArg Subtype.val hx; rw [baseExpandVal_def] at hval
  refine Subtype.ext (funext fun n ↦ Fin.ext ?_)
  have h0 : ((x.1 n : ℕ) : ℝ) / (m : ℝ) ^ (n + 1) = 0 := le_antisymm
    (((summable_baseExpandVal m x).le_tsum n fun _ _ ↦ by positivity).trans_eq hval) (by positivity)
  simp only [constZero_val_apply, Fin.val_zero]
  exact_mod_cast (div_eq_zero_iff.mp h0).resolve_right (by positivity)

private lemma eq_constLast_of_baseExpand_eq_one {m : ℕ} [NeZero m] {hm : 2 ≤ m}
    {x : ShiftSpace m} (hx : baseExpand m hm x = 1) : x = constLast m := by
  by_contra hne
  have hlt : lexLt x (constLast m) := ⟨PiNat.firstDiff x.1 (constLast m).1,
    fun _ ↦ PiNat.apply_eq_of_lt_firstDiff, lt_of_le_of_ne (Nat.le_sub_one_of_lt (x.1 _).isLt)
      fun h ↦ PiNat.apply_firstDiff_ne (fun h' ↦ hne (Subtype.ext h'))
        (Fin.ext (by rw [h, constLast_val_apply]))⟩
  have hpos := baseExpandVal_sub_ge_inv_pow hm hlt (Nat.lt_succ_self _)
    (Or.inr (by show 0 < ((constLast m).1 _ : ℕ); rw [constLast_val_apply]; dsimp; omega))
  have h1 : baseExpandVal m x = 1 := congrArg Subtype.val hx
  rw [baseExpandVal_constLast m hm, h1, sub_self] at hpos
  exact (not_lt_of_ge hpos (by positivity)).elim

/-- $0 \notin \mathscr{D}_m$. -/
theorem notMem_ambiguitySet_zero (m : ℕ) (hm : 2 ≤ m) :
    (0 : unitInterval) ∉ ambiguitySet m hm := fun ⟨_, _, hxy, hx, hy⟩ ↦ by
  have : NeZero m := ⟨by omega⟩
  exact hxy ((eq_constZero_of_baseExpand_eq_zero hx).trans
    (eq_constZero_of_baseExpand_eq_zero hy).symm)

/-- $1 \notin \mathscr{D}_m$. -/
theorem notMem_ambiguitySet_one (m : ℕ) (hm : 2 ≤ m) :
    (1 : unitInterval) ∉ ambiguitySet m hm := fun ⟨_, _, hxy, hx, hy⟩ ↦ by
  have : NeZero m := ⟨by omega⟩
  exact hxy ((eq_constLast_of_baseExpand_eq_one hx).trans
    (eq_constLast_of_baseExpand_eq_one hy).symm)

lemma pos_of_mem_ambiguitySet {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∈ ambiguitySet m hm) : 0 < s :=
  unitInterval.pos_iff_ne_zero.mpr (ne_of_mem_of_not_mem hs (notMem_ambiguitySet_zero m hm))

lemma lt_one_of_mem_ambiguitySet {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∈ ambiguitySet m hm) : s < 1 :=
  unitInterval.lt_one_iff_ne_one.mpr (ne_of_mem_of_not_mem hs (notMem_ambiguitySet_one m hm))

private lemma fiber_eq_pair_of_lexLt {m : ℕ} (hm : 2 ≤ m) {x y z : ShiftSpace m}
    (hxy : lexLt x y) (hval : baseExpandVal m x = baseExpandVal m y)
    (hz : baseExpandVal m z = baseExpandVal m x) : z = x ∨ z = y := by
  by_contra hnot; rcases not_or.mp hnot with ⟨hzx, hzy⟩
  rcases (baseExpandVal_eq_iff_of_lexLt m hm hxy).mp hval with ⟨_, htail⟩
  set N := PiNat.firstDiff x.1 y.1
  rcases lexLt_trichotomous z x with hzx_lt | rfl | hxz_lt
  · have h1 := (((baseExpandVal_eq_iff_of_lexLt m hm hzx_lt).mp hz).2 N).2
    rw [show PiNat.firstDiff z.1 x.1 + 1 + N = N + 1 + PiNat.firstDiff z.1 x.1 by omega] at h1
    have h2 := (htail (PiNat.firstDiff z.1 x.1)).1; omega
  · exact hzx rfl
  · rcases lexLt_trichotomous z y with hzy_lt | rfl | hyz_lt
    · have h1 := (((baseExpandVal_eq_iff_of_lexLt m hm hxz_lt).mp hz.symm).2
        (PiNat.firstDiff z.1 y.1 + 1)).2
      have h2 := (((baseExpandVal_eq_iff_of_lexLt m hm hzy_lt).mp (hz.trans hval)).2
        (PiNat.firstDiff x.1 z.1 + 1)).1
      rw [show PiNat.firstDiff x.1 z.1 + 1 + (PiNat.firstDiff z.1 y.1 + 1) =
        PiNat.firstDiff z.1 y.1 + 1 + (PiNat.firstDiff x.1 z.1 + 1) by omega] at h1; omega
    · exact hzy rfl
    · have h1 := (((baseExpandVal_eq_iff_of_lexLt m hm hyz_lt).mp (hz.trans hval).symm).2 N).1
      rw [show PiNat.firstDiff y.1 z.1 + 1 + N = N + 1 + PiNat.firstDiff y.1 z.1 by omega] at h1
      have h2 := (htail (PiNat.firstDiff y.1 z.1)).2; omega

private lemma fiber_dichotomy (m : ℕ) (hm : 2 ≤ m) (s : unitInterval) :
    ∃ x y : ShiftSpace m, (x = y ∨ lexLt x y) ∧ baseExpand m hm x = s ∧ baseExpand m hm y = s ∧
      ∀ z, baseExpand m hm z = s → z = x ∨ z = y := by
  by_cases hs : s ∈ ambiguitySet m hm
  · rcases hs with ⟨a, b, hab, has, hbs⟩
    rcases lexLt_trichotomous a b with hlt | rfl | hgt
    · exact ⟨a, b, Or.inr hlt, has, hbs, fun z hz ↦ fiber_eq_pair_of_lexLt hm hlt
        (by rw [← coe_baseExpand m hm, ← coe_baseExpand m hm, has, hbs])
        (by rw [← coe_baseExpand m hm, ← coe_baseExpand m hm, hz, has])⟩
    · exact False.elim (hab rfl)
    · exact ⟨b, a, Or.inr hgt, hbs, has, fun z hz ↦ fiber_eq_pair_of_lexLt hm hgt
        (by rw [← coe_baseExpand m hm, ← coe_baseExpand m hm, hbs, has])
        (by rw [← coe_baseExpand m hm, ← coe_baseExpand m hm, hz, hbs])⟩
  · obtain ⟨a, has⟩ := baseExpand_surjective m hm s
    exact ⟨a, a, Or.inl rfl, has, has, fun z hzs ↦ Or.inl (by
      by_contra hne; exact hs ⟨z, a, hne, hzs, has⟩)⟩

lemma exists_unique_lexMin_preimage (m : ℕ) (hm : 2 ≤ m) (s : unitInterval) :
    ∃! x : ShiftSpace m,
      baseExpand m hm x = s ∧ ∀ z, baseExpand m hm z = s → z = x ∨ lexLt x z := by
  rcases fiber_dichotomy m hm s with ⟨x, _, hxy, hx, _, hpair⟩
  refine ⟨x, ⟨hx, fun z hzs ↦ (hpair z hzs).elim Or.inl
    fun h ↦ h ▸ hxy.elim (fun heq ↦ Or.inl heq.symm) Or.inr⟩, fun x' hx' ↦ ?_⟩
  rcases hpair x' hx'.1 with rfl | rfl
  · rfl
  · exact (hx'.2 x hx).elim Eq.symm fun h ↦
      False.elim (hxy.elim (fun heq ↦ lexLt_irrefl x (heq ▸ h)) fun hlt ↦ lexLt_asymm hlt h)

lemma exists_unique_lexMax_preimage (m : ℕ) (hm : 2 ≤ m) (s : unitInterval) :
    ∃! y : ShiftSpace m,
      baseExpand m hm y = s ∧ ∀ z, baseExpand m hm z = s → z = y ∨ lexLt z y := by
  rcases fiber_dichotomy m hm s with ⟨_, y, hxy, _, hy, hpair⟩
  refine ⟨y, ⟨hy, fun z hzs ↦ (hpair z hzs).elim
    (fun h ↦ h ▸ hxy.elim Or.inl Or.inr) Or.inl⟩, fun y' hy' ↦ ?_⟩
  rcases hpair y' hy'.1 with rfl | rfl
  · exact (hy'.2 y hy).elim Eq.symm fun h ↦
      False.elim (hxy.elim (fun heq ↦ lexLt_irrefl y (heq ▸ h)) fun hlt ↦ lexLt_asymm hlt h)
  · rfl

/-- The lexicographically smallest base-$m$ lift $t_m^{-1}(s)_\flat$ of $s \in [0, 1]$. -/
noncomputable def lowerLift (m : ℕ) (hm : 2 ≤ m) (s : unitInterval) : ShiftSpace m :=
  Classical.choose (exists_unique_lexMin_preimage m hm s).exists

/-- The lexicographically largest base-$m$ lift $t_m^{-1}(s)^\sharp$ of $s \in [0, 1]$. -/
noncomputable def upperLift (m : ℕ) (hm : 2 ≤ m) (s : unitInterval) : ShiftSpace m :=
  Classical.choose (exists_unique_lexMax_preimage m hm s).exists

@[simp] theorem baseExpand_lowerLift (m : ℕ) (hm : 2 ≤ m) (s : unitInterval) :
    baseExpand m hm (lowerLift m hm s) = s :=
  (Classical.choose_spec (exists_unique_lexMin_preimage m hm s).exists).1

@[simp] theorem baseExpand_upperLift (m : ℕ) (hm : 2 ≤ m) (s : unitInterval) :
    baseExpand m hm (upperLift m hm s) = s :=
  (Classical.choose_spec (exists_unique_lexMax_preimage m hm s).exists).1

theorem lowerLift_le_of_baseExpand_eq {m : ℕ} {hm : 2 ≤ m} {s : unitInterval} {z : ShiftSpace m}
    (hz : baseExpand m hm z = s) : z = lowerLift m hm s ∨ lexLt (lowerLift m hm s) z :=
  (Classical.choose_spec (exists_unique_lexMin_preimage m hm s).exists).2 z hz

theorem le_upperLift_of_baseExpand_eq {m : ℕ} {hm : 2 ≤ m} {s : unitInterval} {z : ShiftSpace m}
    (hz : baseExpand m hm z = s) : z = upperLift m hm s ∨ lexLt z (upperLift m hm s) :=
  (Classical.choose_spec (exists_unique_lexMax_preimage m hm s).exists).2 z hz

theorem eq_upperLift_of_lexMax {m : ℕ} {hm : 2 ≤ m} {s : unitInterval} {y : ShiftSpace m}
    (hy : baseExpand m hm y = s) (hmax : ∀ z, baseExpand m hm z = s → z = y ∨ lexLt z y) :
    y = upperLift m hm s :=
  (exists_unique_lexMax_preimage m hm s).unique ⟨hy, hmax⟩
    (Classical.choose_spec (exists_unique_lexMax_preimage m hm s).exists)

/-- Outside $\mathscr{D}_m$, $t_m^{-1}(s)$ is a singleton and `lowerLift` equals `upperLift`. -/
theorem lowerLift_eq_upperLift_of_notMem {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∉ ambiguitySet m hm) : lowerLift m hm s = upperLift m hm s := by
  by_contra hne
  exact hs ⟨lowerLift m hm s, upperLift m hm s, hne,
    baseExpand_lowerLift m hm s, baseExpand_upperLift m hm s⟩

theorem eq_lowerLift_of_notMem {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∉ ambiguitySet m hm) {z : ShiftSpace m} (hz : baseExpand m hm z = s) :
    z = lowerLift m hm s := by
  by_contra hne; exact hs ⟨z, lowerLift m hm s, hne, hz, baseExpand_lowerLift m hm s⟩

theorem eq_upperLift_of_notMem {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∉ ambiguitySet m hm) {z : ShiftSpace m} (hz : baseExpand m hm z = s) :
    z = upperLift m hm s :=
  (eq_lowerLift_of_notMem hs hz).trans (lowerLift_eq_upperLift_of_notMem hs)

/-- On $\mathscr{D}_m$, `lowerLift s` is strictly smaller than `upperLift s` in `lexLt`. -/
theorem lexLt_lowerLift_upperLift_of_mem {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∈ ambiguitySet m hm) : lexLt (lowerLift m hm s) (upperLift m hm s) := by
  rcases hs with ⟨a, b, hab, has, hbs⟩
  refine (lowerLift_le_of_baseExpand_eq (baseExpand_upperLift m hm s)).elim (fun heq ↦ ?_) id
  exfalso; apply hab
  have ha := (lowerLift_le_of_baseExpand_eq has).elim id fun h1 ↦ False.elim
    ((le_upperLift_of_baseExpand_eq has).elim (fun h2 ↦ lexLt_irrefl _ (heq ▸ h2 ▸ h1))
      fun h2 ↦ lexLt_asymm h1 (heq ▸ h2))
  have hb := (lowerLift_le_of_baseExpand_eq hbs).elim id fun h1 ↦ False.elim
    ((le_upperLift_of_baseExpand_eq hbs).elim (fun h2 ↦ lexLt_irrefl _ (heq ▸ h2 ▸ h1))
      fun h2 ↦ lexLt_asymm h1 (heq ▸ h2))
  exact ha.trans hb.symm

/-- Fiber characterization outside $\mathscr{D}_m$: $t_m^{-1}(s) = \{\mathrm{lowerLift}(s)\}$. -/
theorem preimage_baseExpand_eq_of_notMem {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∉ ambiguitySet m hm) : baseExpand m hm ⁻¹' {s} = {lowerLift m hm s} := by
  ext z; simp only [mem_preimage, mem_singleton_iff]
  exact ⟨eq_lowerLift_of_notMem hs, fun h ↦ h ▸ baseExpand_lowerLift m hm s⟩

/-- Exact fiber dichotomy on $\mathscr{D}_m$:
$t_m^{-1}(s) = \{\mathrm{lowerLift}(s), \mathrm{upperLift}(s)\}$. -/
theorem preimage_baseExpand_eq_of_mem {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∈ ambiguitySet m hm) :
    baseExpand m hm ⁻¹' {s} = {lowerLift m hm s, upperLift m hm s} := by
  ext z; simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  refine ⟨fun hz ↦ fiber_eq_pair_of_lexLt hm (lexLt_lowerLift_upperLift_of_mem hs)
    (by rw [← coe_baseExpand m hm, ← coe_baseExpand m hm, baseExpand_lowerLift,
      baseExpand_upperLift])
    (by rw [← coe_baseExpand m hm, ← coe_baseExpand m hm, hz, baseExpand_lowerLift]), fun h ↦ ?_⟩
  rcases h with rfl | rfl <;> simp

theorem ncard_preimage_baseExpand_of_notMem {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∉ ambiguitySet m hm) : Set.ncard (baseExpand m hm ⁻¹' {s}) = 1 := by
  rw [preimage_baseExpand_eq_of_notMem hs, Set.ncard_singleton]

theorem ncard_preimage_baseExpand_of_mem {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∈ ambiguitySet m hm) : Set.ncard (baseExpand m hm ⁻¹' {s}) = 2 := by
  rw [preimage_baseExpand_eq_of_mem hs,
    Set.ncard_pair (lexLt_iff_firstDiff.mp (lexLt_lowerLift_upperLift_of_mem hs)).1]

/-- Equivalence with the cardinality characterization
$\mathscr{D}_m = \{s : \# t_m^{-1}(s) = 2\}$. -/
theorem mem_ambiguitySet_iff_ncard_eq_two {m : ℕ} {hm : 2 ≤ m} {s : unitInterval} :
    s ∈ ambiguitySet m hm ↔ Set.ncard (baseExpand m hm ⁻¹' {s}) = 2 :=
  ⟨ncard_preimage_baseExpand_of_mem, fun hcard ↦ by
    by_contra hs; rw [ncard_preimage_baseExpand_of_notMem hs] at hcard; omega⟩

/-- Canonical digits of the two lifts for $s \in \mathscr{D}_m$. -/
theorem lift_digits_of_mem_ambiguitySet {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∈ ambiguitySet m hm) :
    let x := lowerLift m hm s; let y := upperLift m hm s; let N := PiNat.firstDiff x.1 y.1
    (y.1 N : ℕ) = (x.1 N : ℕ) + 1 ∧
      ∀ k : ℕ, (x.1 (N + 1 + k) : ℕ) = m - 1 ∧ (y.1 (N + 1 + k) : ℕ) = 0 := by
  refine (baseExpandVal_eq_iff_of_lexLt m hm (lexLt_lowerLift_upperLift_of_mem hs)).mp ?_
  rw [← coe_baseExpand m hm, ← coe_baseExpand m hm, baseExpand_lowerLift, baseExpand_upperLift]

@[simp] theorem lowerLift_zero (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    lowerLift m hm 0 = constZero m :=
  eq_constZero_of_baseExpand_eq_zero (baseExpand_lowerLift m hm 0)

@[simp] theorem upperLift_zero (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    upperLift m hm 0 = constZero m :=
  eq_constZero_of_baseExpand_eq_zero (baseExpand_upperLift m hm 0)

@[simp] theorem lowerLift_one (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    lowerLift m hm 1 = constLast m :=
  eq_constLast_of_baseExpand_eq_one (baseExpand_lowerLift m hm 1)

@[simp] theorem upperLift_one (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    upperLift m hm 1 = constLast m :=
  eq_constLast_of_baseExpand_eq_one (baseExpand_upperLift m hm 1)

/-- For $s < 1$, prepending symbol $a$ preserves `upperLift`:
`consShift a (upperLift m hm s) = upperLift m hm (branchUnitInterval m hm a s)`. -/
theorem consShift_upperLift_of_lt_one {m : ℕ} {hm : 2 ≤ m} (a : Fin m) {s : unitInterval}
    (hs : s < 1) :
    consShift a (upperLift m hm s) = upperLift m hm (branchUnitInterval m hm a s) := by
  refine eq_upperLift_of_lexMax (by simp) fun z hz ↦ ?_
  have hz_val : ((z.1 0 : ℕ) : ℝ) / m + baseExpandVal m (shiftMap m z) / m =
      ((a : ℕ) : ℝ) / m + (s : ℝ) / m := by
    have h1 := congrArg Subtype.val hz
    rw [coe_baseExpand, coe_branchUnitInterval] at h1
    have hval := baseExpandVal_consShift m (z.1 0) (shiftMap m z)
    rw [consShift_shiftMap z, h1] at hval
    exact hval.symm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rcases lt_trichotomy (z.1 0) a with hlt | heq | hgt
  · exact Or.inr ⟨0, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, by simpa using hlt⟩
  · have hs_shift : baseExpand m hm (shiftMap m z) = s := by
      refine Subtype.ext ?_; rw [coe_baseExpand]
      have hcz : ((z.1 0 : ℕ) : ℝ) = ((a : ℕ) : ℝ) := by rw [heq]
      rw [hcz] at hz_val
      have hdiv : baseExpandVal m (shiftMap m z) / m = (s : ℝ) / m := by linarith
      exact (div_left_inj₀ hm0.ne').mp hdiv
    rcases le_upperLift_of_baseExpand_eq hs_shift with hsz | hlt_sz
    · exact Or.inl (by rw [← consShift_shiftMap z, heq, hsz])
    · rcases hlt_sz with ⟨k, hpref, hk⟩
      exact Or.inr ⟨k + 1, fun j hj ↦ by
        cases j with
        | zero => simp [heq]
        | succ j' => simpa [shiftMap_val_apply] using hpref j' (Nat.succ_lt_succ_iff.mp hj),
        by simpa [shiftMap_val_apply] using hk⟩
  · exfalso
    have hge : ((a : ℕ) : ℝ) + 1 ≤ ((z.1 0 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hnn := baseExpandVal_nonneg m (shiftMap m z)
    have h1 : (s : ℝ) < 1 := hs
    have hmul : ((z.1 0 : ℕ) : ℝ) + baseExpandVal m (shiftMap m z) = ((a : ℕ) : ℝ) + (s : ℝ) := by
      have : (((z.1 0 : ℕ) : ℝ) + baseExpandVal m (shiftMap m z)) / m =
          (((a : ℕ) : ℝ) + (s : ℝ)) / m := by rw [add_div, add_div]; exact hz_val
      exact (div_left_inj₀ hm0.ne').mp this
    linarith

/-- Explicit witness at $1/m$: `upperLift` of `branchUnitInterval m hm a 0` for $a > 0$ equals
`consShift a (constZero m)`. -/
theorem upperLift_branchUnitInterval_zero {m : ℕ} [NeZero m] {hm : 2 ≤ m} (a : Fin m) :
    upperLift m hm (branchUnitInterval m hm a 0) = consShift a (constZero m) := by
  have h1 := (consShift_upperLift_of_lt_one (m := m) (hm := hm) a (s := 0)
    (Subtype.coe_lt_coe.mpr zero_lt_one)).symm
  rwa [upperLift_zero m hm] at h1

theorem cylinder_mem_nhds {m : ℕ} (x : ShiftSpace m) (N : ℕ) :
    {z : ShiftSpace m | ∀ j < N, z.1 j = x.1 j} ∈ 𝓝 x := by
  have heq : {z : ShiftSpace m | ∀ j < N, z.1 j = x.1 j} =
      ⋂ (j : Fin N), (fun z : ShiftSpace m ↦ z.1 j.1) ⁻¹' {x.1 j.1} := by
    ext z; simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h j ↦ h j.1 j.2, fun h j hj ↦ h ⟨j, hj⟩⟩
  rw [heq]
  exact (isOpen_iInter_of_finite fun j : Fin N ↦
    (isOpen_discrete _).preimage ((continuous_apply j.1).comp continuous_subtype_val)).mem_nhds
    (mem_iInter.mpr fun _ ↦ rfl)

theorem exists_cylinder_subset_nhds {m : ℕ} {x : ShiftSpace m} {U : Set (ShiftSpace m)}
    (hU : U ∈ 𝓝 x) : ∃ N : ℕ, {z : ShiftSpace m | ∀ j < N, z.1 j = x.1 j} ⊆ U := by
  rw [nhds_subtype_eq_comap] at hU; rcases Filter.mem_comap.mp hU with ⟨V, hV, hVU⟩
  rw [nhds_pi, Filter.mem_pi] at hV; rcases hV with ⟨S, hS_fin, t, ht, hStV⟩
  refine ⟨hS_fin.toFinset.sup (· + 1), fun z hz ↦ hVU (hStV fun i hi ↦ ?_)⟩
  exact (singleton_subset_iff.mpr (mem_of_mem_nhds (ht i))) (hz i (Nat.lt_of_lt_of_le
    (Nat.lt_succ_self i) (Finset.le_sup (f := fun n : ℕ ↦ n + 1) (hS_fin.mem_toFinset.mpr hi))))

private lemma exists_digit_lt_of_upperLift_of_lt_one {m : ℕ} {hm : 2 ≤ m}
    {s : unitInterval} (hs : s < 1) (N : ℕ) :
    ∃ M ≥ N, ((upperLift m hm s).1 M : ℕ) < m - 1 := by
  have : NeZero m := ⟨by omega⟩
  set y := upperLift m hm s; by_contra hnot; push Not at hnot
  have hall : ∀ M ≥ N, (y.1 M : ℕ) = m - 1 := fun M hM ↦
    le_antisymm (Nat.le_sub_one_of_lt (y.1 M).isLt) (hnot M hM)
  by_cases hpref : ∀ j < N, (y.1 j : ℕ) = m - 1
  · refine hs.ne ?_; rw [← baseExpand_upperLift m hm s, ← baseExpand_constLast m hm]
    exact congrArg (baseExpand m hm) (Subtype.ext (funext fun n ↦
      Fin.ext (by rw [constLast_val_apply]; exact (lt_or_ge n N).elim (hpref n) (hall n))))
  · push Not at hpref
    let S := (Finset.range N).filter fun j ↦ ((y.1 j : ℕ) < m - 1)
    have hS_ne : S.Nonempty := let ⟨j, hjN, hj⟩ := hpref; ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hjN, lt_of_le_of_ne (Nat.le_sub_one_of_lt (y.1 j).isLt) hj⟩⟩
    let j₀ := S.max' hS_ne
    have hj₀ : (y.1 j₀ : ℕ) < m - 1 := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    let y' : ShiftSpace m := ⟨fun j ↦
      if j < j₀ then y.1 j else if j = j₀ then ⟨(y.1 j₀ : ℕ) + 1, by omega⟩ else ⟨0, by omega⟩,
      fun _ ↦ trivial⟩
    have hyy' : lexLt y y' := ⟨j₀, fun j hj ↦ by simp [y', hj],
      Fin.lt_def.mpr (by simp [y'])⟩
    have hfd : PiNat.firstDiff y.1 y'.1 = j₀ := firstDiff_eq_of_prefix_ne
      (fun j hj ↦ by simp [y', hj]) (fun h ↦ by simp [y', Fin.ext_iff] at h)
    have hval : baseExpandVal m y = baseExpandVal m y' := by
      rw [baseExpandVal_eq_iff_of_lexLt m hm hyy', hfd]
      refine ⟨by simp [y'], fun k ↦ ⟨(lt_or_ge (j₀ + 1 + k) N).elim (fun hk ↦ by
        have hm' : j₀ + 1 + k ∉ S := fun h ↦ by have := Finset.le_max' S _ h; omega
        simp only [S, Finset.mem_filter, Finset.mem_range, hk, true_and, not_lt] at hm'
        exact le_antisymm (Nat.le_sub_one_of_lt (y.1 _).isLt) hm') (hall _),
        by simp [y', show ¬ (j₀ + 1 + k < j₀) by omega, show j₀ + 1 + k ≠ j₀ by omega]⟩⟩
    exact (le_upperLift_of_baseExpand_eq (Subtype.ext (by
      rw [coe_baseExpand m hm, ← hval, ← coe_baseExpand m hm, baseExpand_upperLift]))).elim
      (fun h ↦ lexLt_irrefl _ (h ▸ hyy')) (lexLt_asymm hyy')

private lemma exists_digit_pos_of_lowerLift_of_pos {m : ℕ} {hm : 2 ≤ m}
    {s : unitInterval} (hs : 0 < s) (N : ℕ) :
    ∃ M ≥ N, 0 < ((lowerLift m hm s).1 M : ℕ) := by
  have : NeZero m := ⟨by omega⟩
  set x := lowerLift m hm s; by_contra hnot; push Not at hnot
  have hall : ∀ M ≥ N, (x.1 M : ℕ) = 0 := fun M hM ↦ Nat.eq_zero_of_le_zero (hnot M hM)
  by_cases hpref : ∀ j < N, (x.1 j : ℕ) = 0
  · refine hs.ne' ?_; rw [← baseExpand_lowerLift m hm s, ← baseExpand_constZero m hm]
    exact congrArg (baseExpand m hm) (Subtype.ext (funext fun n ↦
      Fin.ext (by rw [constZero_val_apply]; exact (lt_or_ge n N).elim (hpref n) (hall n))))
  · push Not at hpref
    let S := (Finset.range N).filter fun j ↦ (0 < (x.1 j : ℕ))
    have hS_ne : S.Nonempty := let ⟨j, hjN, hj⟩ := hpref
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, Nat.pos_of_ne_zero hj⟩⟩
    let j₀ := S.max' hS_ne
    have hj₀ : 0 < (x.1 j₀ : ℕ) := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    let x' : ShiftSpace m := ⟨fun j ↦
      if j < j₀ then x.1 j else if j = j₀ then ⟨(x.1 j₀ : ℕ) - 1, by omega⟩ else ⟨m - 1, by omega⟩,
      fun _ ↦ trivial⟩
    have hx'x : lexLt x' x := ⟨j₀, fun j hj ↦ by simp [x', hj], by
      simp only [x', lt_irrefl, ↓reduceIte]; change (x.1 j₀ : ℕ) - 1 < (x.1 j₀ : ℕ); omega⟩
    have hfd : PiNat.firstDiff x'.1 x.1 = j₀ := firstDiff_eq_of_prefix_ne
      (fun j hj ↦ by simp [x', hj]) (fun h ↦ by simp [x', Fin.ext_iff] at h; omega)
    have hval : baseExpandVal m x' = baseExpandVal m x := by
      rw [baseExpandVal_eq_iff_of_lexLt m hm hx'x, hfd]
      refine ⟨by simp only [x', lt_irrefl, ↓reduceIte, Fin.val_mk]; omega, fun k ↦
        ⟨by simp [x', show ¬ (j₀ + 1 + k < j₀) by omega, show j₀ + 1 + k ≠ j₀ by omega],
        (lt_or_ge (j₀ + 1 + k) N).elim (fun hk ↦ by
          have hm' : j₀ + 1 + k ∉ S := fun h ↦ by have := Finset.le_max' S _ h; omega
          simpa [S, hk] using hm') (hall _)⟩⟩
    exact (lowerLift_le_of_baseExpand_eq (Subtype.ext (by
      rw [coe_baseExpand m hm, hval, ← coe_baseExpand m hm, baseExpand_lowerLift]))).elim
      (fun h ↦ lexLt_irrefl _ (h ▸ hx'x)) (lexLt_asymm hx'x)

/-- Right-limit cylinder control around `upperLift m hm s` for $s < 1$. -/
theorem exists_delta_cylinder_upperLift_of_lt_one {m : ℕ} {hm : 2 ≤ m}
    {s : unitInterval} (hs : s < 1) (N : ℕ) :
    ∃ δ > 0, ∀ z : ShiftSpace m,
      s < baseExpand m hm z → (baseExpand m hm z : ℝ) - (s : ℝ) < δ →
        ∀ j < N, z.1 j = (upperLift m hm s).1 j := by
  set y := upperLift m hm s; obtain ⟨M, hNM, hM⟩ := exists_digit_lt_of_upperLift_of_lt_one hs N
  refine ⟨1 / (m : ℝ) ^ (M + 1), by positivity, fun z hsz hdist ↦ ?_⟩; by_contra hnot
  have hyz : lexLt y z := (lexLt_trichotomous y z).elim id fun h ↦ h.elim
    (fun heq ↦ False.elim (by rw [← heq, baseExpand_upperLift] at hsz; exact lt_irrefl _ hsz))
    fun hgt ↦ False.elim (not_lt_of_ge ((baseExpandVal_le_of_lexLt m hm hgt).trans_eq
      (congrArg Subtype.val (baseExpand_upperLift m hm s))) hsz)
  have hd_lt_N : PiNat.firstDiff y.1 z.1 < N := by
    by_contra hnot_lt
    exact hnot fun j hj ↦ (PiNat.apply_eq_of_lt_firstDiff (hj.trans_le (not_lt.mp hnot_lt))).symm
  have hge := baseExpandVal_sub_ge_inv_pow hm hyz (hd_lt_N.trans_le hNM) (Or.inl hM)
  rw [← coe_baseExpand m hm, ← coe_baseExpand m hm, baseExpand_upperLift] at hge
  exact not_lt_of_ge hge hdist

/-- Left-limit cylinder control around `lowerLift m hm s` for $0 < s$. -/
theorem exists_delta_cylinder_lowerLift_of_pos {m : ℕ} {hm : 2 ≤ m}
    {s : unitInterval} (hs : 0 < s) (N : ℕ) :
    ∃ δ > 0, ∀ z : ShiftSpace m,
      baseExpand m hm z < s → (s : ℝ) - (baseExpand m hm z : ℝ) < δ →
        ∀ j < N, z.1 j = (lowerLift m hm s).1 j := by
  set x := lowerLift m hm s; obtain ⟨M, hNM, hM⟩ := exists_digit_pos_of_lowerLift_of_pos hs N
  refine ⟨1 / (m : ℝ) ^ (M + 1), by positivity, fun z hzs hdist ↦ ?_⟩; by_contra hnot
  have hzx : lexLt z x := (lexLt_trichotomous z x).elim id fun h ↦ h.elim
    (fun heq ↦ False.elim (by rw [heq, baseExpand_lowerLift] at hzs; exact lt_irrefl _ hzs))
    fun hgt ↦ False.elim (not_lt_of_ge ((baseExpandVal_le_of_lexLt m hm hgt).trans_eq'
      (congrArg Subtype.val (baseExpand_lowerLift m hm s))) hzs)
  have hd_lt_N : PiNat.firstDiff z.1 x.1 < N := by
    by_contra hnot_lt
    exact hnot fun j hj ↦ PiNat.apply_eq_of_lt_firstDiff (hj.trans_le (not_lt.mp hnot_lt))
  have hge := baseExpandVal_sub_ge_inv_pow hm hzx (hd_lt_N.trans_le hNM) (Or.inr hM)
  rw [← coe_baseExpand m hm, ← coe_baseExpand m hm, baseExpand_lowerLift] at hge
  exact not_lt_of_ge hge hdist

/-- Any preimage of $r \in (s, s + \delta)$ lies near `upperLift m hm s`. -/
theorem exists_delta_nhds_upperLift_of_lt_one {m : ℕ} {hm : 2 ≤ m}
    {s : unitInterval} (hs : s < 1) {U : Set (ShiftSpace m)} (hU : U ∈ 𝓝 (upperLift m hm s)) :
    ∃ δ > 0, ∀ r : unitInterval, s < r → (r : ℝ) - (s : ℝ) < δ →
      ∀ z, baseExpand m hm z = r → z ∈ U :=
  let ⟨N, hNU⟩ := exists_cylinder_subset_nhds hU
  let ⟨δ, hδ, hcyl⟩ := exists_delta_cylinder_upperLift_of_lt_one hs N
  ⟨δ, hδ, fun _ hsr hrs z hzr ↦ hNU (hcyl z (hzr ▸ hsr) (hzr ▸ hrs))⟩

/-- Any preimage of $r \in (s - \delta, s)$ lies near `lowerLift m hm s`. -/
theorem exists_delta_nhds_lowerLift_of_pos {m : ℕ} {hm : 2 ≤ m}
    {s : unitInterval} (hs : 0 < s) {U : Set (ShiftSpace m)} (hU : U ∈ 𝓝 (lowerLift m hm s)) :
    ∃ δ > 0, ∀ r : unitInterval, r < s → (s : ℝ) - (r : ℝ) < δ →
      ∀ z, baseExpand m hm z = r → z ∈ U :=
  let ⟨N, hNU⟩ := exists_cylinder_subset_nhds hU
  let ⟨δ, hδ, hcyl⟩ := exists_delta_cylinder_lowerLift_of_pos hs N
  ⟨δ, hδ, fun _ hrs hsr z hzr ↦ hNU (hcyl z (hzr ▸ hrs) (hzr ▸ hsr))⟩

/-- Continuity cylinder control at $s \notin \mathscr{D}_m$. -/
theorem exists_delta_cylinder_of_notMem {m : ℕ} {hm : 2 ≤ m}
    {s : unitInterval} (hs : s ∉ ambiguitySet m hm) (N : ℕ) :
    ∃ δ > 0, ∀ z : ShiftSpace m,
      |(baseExpand m hm z : ℝ) - (s : ℝ)| < δ → ∀ j < N, z.1 j = (lowerLift m hm s).1 j := by
  have hup : ∃ δ₁ > 0, ∀ z, s < baseExpand m hm z → (baseExpand m hm z : ℝ) - (s : ℝ) < δ₁ →
      ∀ j < N, z.1 j = (lowerLift m hm s).1 j := if hs1 : s < 1 then by
    obtain ⟨δ₁, hδ₁, hc⟩ := exists_delta_cylinder_upperLift_of_lt_one hs1 N
    rw [← lowerLift_eq_upperLift_of_notMem hs] at hc; exact ⟨δ₁, hδ₁, hc⟩
  else ⟨1, one_pos, fun z hsz _ ↦ False.elim (hs1 (hsz.trans_le unitInterval.le_one'))⟩
  have hlo : ∃ δ₂ > 0, ∀ z, baseExpand m hm z < s → (s : ℝ) - (baseExpand m hm z : ℝ) < δ₂ →
      ∀ j < N, z.1 j = (lowerLift m hm s).1 j := if hs0 : 0 < s then
    exists_delta_cylinder_lowerLift_of_pos hs0 N
  else ⟨1, one_pos, fun z hzs _ ↦ False.elim (hs0 (unitInterval.nonneg'.trans_lt hzs))⟩
  obtain ⟨δ₁, hδ₁, hc₁⟩ := hup; obtain ⟨δ₂, hδ₂, hc₂⟩ := hlo
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hdist ↦ ?_⟩
  rcases lt_trichotomy (baseExpand m hm z) s with hlt | heq | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt))] at hdist
    exact hc₂ z hlt (hdist.trans_le (min_le_right _ _))
  · rw [eq_lowerLift_of_notMem hs heq]; exact fun _ _ ↦ rfl
  · rw [abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hgt))] at hdist
    exact hc₁ z hgt (hdist.trans_le (min_le_left _ _))

/-- If $s \notin \mathscr{D}_m$ and $t_m(z_i) \to s$, then $z_i$ converges to the unique
preimage of $s$. -/
theorem tendsto_of_tendsto_baseExpand_of_notMem {m : ℕ} {hm : 2 ≤ m} {α : Type*} {F : Filter α}
    {z : α → ShiftSpace m} {s : unitInterval} (hs : s ∉ ambiguitySet m hm)
    (ht : Tendsto (fun i ↦ baseExpand m hm (z i)) F (𝓝 s)) :
    Tendsto z F (𝓝 (lowerLift m hm s)) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro n; rw [nhds_discrete, tendsto_pure]
  obtain ⟨δ, hδ, hcyl⟩ := exists_delta_cylinder_of_notMem hs (n + 1)
  exact ((Metric.tendsto_nhds.mp ht δ hδ).mono fun _ hi ↦ by
    simpa [Subtype.dist_eq, Real.dist_eq] using hi).mono fun i hi ↦
    hcyl (z i) hi n (Nat.lt_succ_self n)

/-- Sequence specialization: if $s \notin \mathscr{D}_m$ and $t_m(z_n) \to s$, then $z_n$
converges to the unique preimage of $s$. -/
theorem tendsto_atTop_of_tendsto_baseExpand_of_notMem {m : ℕ} {hm : 2 ≤ m} {z : ℕ → ShiftSpace m}
    {s : unitInterval} (hs : s ∉ ambiguitySet m hm)
    (ht : Tendsto (fun n ↦ baseExpand m hm (z n)) atTop (𝓝 s)) :
    Tendsto z atTop (𝓝 (lowerLift m hm s)) := tendsto_of_tendsto_baseExpand_of_notMem hs ht

/-- Cylinder neighborhood around `lowerLift s` ($s \in \mathscr{D}_m$) forcing $t_m(z) \le s$. -/
theorem baseExpand_le_of_cylinder_lowerLift {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∈ ambiguitySet m hm) {z : ShiftSpace m}
    (hz : ∀ j < PiNat.firstDiff (lowerLift m hm s).1 (upperLift m hm s).1 + 1,
      z.1 j = (lowerLift m hm s).1 j) : baseExpand m hm z ≤ s := by
  set x := lowerLift m hm s; set y := upperLift m hm s; set N := PiNat.firstDiff x.1 y.1
  by_cases hzx : z = x
  · rw [hzx, baseExpand_lowerLift]
  · have h1 : z.1 ≠ x.1 := fun h ↦ hzx (Subtype.ext h)
    have hd_ge : N + 1 ≤ PiNat.firstDiff z.1 x.1 := by
      by_contra hnot; exact PiNat.apply_firstDiff_ne h1 (hz _ (not_le.mp hnot))
    let k := PiNat.firstDiff z.1 x.1 - (N + 1)
    have hk : PiNat.firstDiff z.1 x.1 = N + 1 + k := by omega
    have hxm : (x.1 (N + 1 + k) : ℕ) = m - 1 := ((lift_digits_of_mem_ambiguitySet hs).2 k).1
    have hne : (z.1 (N + 1 + k) : ℕ) ≠ (x.1 (N + 1 + k) : ℕ) :=
      fun h ↦ PiNat.apply_firstDiff_ne h1 (hk ▸ Fin.ext h)
    have hlt_m : (z.1 (N + 1 + k) : ℕ) < m := (z.1 _).isLt
    have hzlt : (z.1 (PiNat.firstDiff z.1 x.1) : ℕ) < (x.1 (PiNat.firstDiff z.1 x.1) : ℕ) :=
      hk ▸ (by omega)
    exact (baseExpandVal_le_of_lexLt m hm (lexLt_iff_firstDiff.mpr ⟨hzx, hzlt⟩)).trans_eq
      (congrArg Subtype.val (baseExpand_lowerLift m hm s))

/-- Cylinder neighborhood around `upperLift s` ($s \in \mathscr{D}_m$) forcing $s \le t_m(z)$. -/
theorem le_baseExpand_of_cylinder_upperLift {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∈ ambiguitySet m hm) {z : ShiftSpace m}
    (hz : ∀ j < PiNat.firstDiff (lowerLift m hm s).1 (upperLift m hm s).1 + 1,
      z.1 j = (upperLift m hm s).1 j) : s ≤ baseExpand m hm z := by
  set x := lowerLift m hm s; set y := upperLift m hm s; set N := PiNat.firstDiff x.1 y.1
  by_cases hzy : z = y
  · rw [hzy, baseExpand_upperLift]
  · have h1 : y.1 ≠ z.1 := fun h ↦ hzy (Subtype.ext h.symm)
    have hd_ge : N + 1 ≤ PiNat.firstDiff y.1 z.1 := by
      by_contra hnot; exact PiNat.apply_firstDiff_ne h1 (hz _ (not_le.mp hnot)).symm
    let k := PiNat.firstDiff y.1 z.1 - (N + 1)
    have hk : PiNat.firstDiff y.1 z.1 = N + 1 + k := by omega
    have hy0 : (y.1 (N + 1 + k) : ℕ) = 0 := ((lift_digits_of_mem_ambiguitySet hs).2 k).2
    have hne : (y.1 (N + 1 + k) : ℕ) ≠ (z.1 (N + 1 + k) : ℕ) :=
      fun h ↦ PiNat.apply_firstDiff_ne h1 (hk ▸ Fin.ext h)
    have hylt : (y.1 (PiNat.firstDiff y.1 z.1) : ℕ) < (z.1 (PiNat.firstDiff y.1 z.1) : ℕ) :=
      hk ▸ (by omega)
    exact (congrArg Subtype.val (baseExpand_upperLift m hm s)).symm.trans_le
      (baseExpandVal_le_of_lexLt m hm (lexLt_iff_firstDiff.mpr ⟨fun h ↦ hzy h.symm, hylt⟩))

/-- Near `lowerLift m hm s` ($s \in \mathscr{D}_m$), $t_m(z) \le s$. -/
theorem eventually_baseExpand_le_of_mem_ambiguitySet {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∈ ambiguitySet m hm) : ∀ᶠ z in 𝓝 (lowerLift m hm s), baseExpand m hm z ≤ s :=
  Filter.mem_of_superset (cylinder_mem_nhds (lowerLift m hm s)
    (PiNat.firstDiff (lowerLift m hm s).1 (upperLift m hm s).1 + 1))
    fun _ hz ↦ baseExpand_le_of_cylinder_lowerLift hs hz

/-- Near `upperLift m hm s` ($s \in \mathscr{D}_m$), $s \le t_m(z)$. -/
theorem eventually_le_baseExpand_of_mem_ambiguitySet {m : ℕ} {hm : 2 ≤ m} {s : unitInterval}
    (hs : s ∈ ambiguitySet m hm) : ∀ᶠ z in 𝓝 (upperLift m hm s), s ≤ baseExpand m hm z :=
  Filter.mem_of_superset (cylinder_mem_nhds (upperLift m hm s)
    (PiNat.firstDiff (lowerLift m hm s).1 (upperLift m hm s).1 + 1))
    fun _ hz ↦ le_baseExpand_of_cylinder_upperLift hs hz

end LexOrderAndAmbiguity

end Papers.arxiv_1603_00857
