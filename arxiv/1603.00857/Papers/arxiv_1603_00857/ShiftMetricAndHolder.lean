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

public import PaperLib.Dynamics.HyperbolicMarkovCoding.BranchEntropy
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Shift Metric and $\gamma$-Hölder Spaces on Full Shifts

Section 1 shift space, shift metric, dense sequence, and $\gamma$-Hölder Banach space
$C^\gamma(\Omega_m, \mathbb{K})$ for Chiarini–Cioletti (`arXiv:1603.00857v1`) on the $m$-ary
one-sided full shift $\Omega_m = \{0, \dots, m - 1\}^{\mathbb{N}}$ (`m ≥ 1`, specializing to the
binary shift $\Omega_2 = \{0, 1\}^{\mathbb{N}}$), together with the symbolic and metric Hölder
bridges.

## Main declarations
- Shift carrier & metric: `ShiftSpace`, `BinaryShiftSpace`, `shiftMap`, `consShift`, `constZero`,
  `constOne`, `constLast`, `shiftDist`, `instMetricSpaceShiftSpace`, `denseSeq`,
  `denseRange_denseSeq`, `instCompleteSpaceContinuousMap`, `completeSpace_continuousMap`.
- $\gamma$-Hölder space: `IsHolderOnShift`, `holderSeminorm`, `holderNorm`,
  `holderSeminorm_eq_two_rpow_mul_oneSidedHolderSeminorm`, `isHolderOnShift_iff_isOneSidedHolder`,
  `isHolderOnShift_iff_isMetricHolder`, `HolderContinuous`, `HolderContinuous.toComplex`,
  `HolderContinuous.rePart`, `HolderContinuous.imPart`, `isHolderOnShift_of_locallyConstant`.

## Source correspondence
- `ruellebrownian.tex` (`arXiv:1603.00857v1`), Section 1 (ll. 115–174) and Section 7
  (ll. 1001–1008).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_1603_00857

/-! ### 1. Symbolic Shift Space, Shift Metric, and Dense Sequence -/

section ShiftSpaceAndMetric

/-- The $m$-ary one-sided full shift space $\Omega_m = \{0, \dots, m - 1\}^{\mathbb{N}}$. -/
abbrev ShiftSpace (m : ℕ) := Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin m))

/-- The binary one-sided full shift space $\Omega = \{0, 1\}^{\mathbb{N}}$. -/
abbrev BinaryShiftSpace := ShiftSpace 2

/-- Left shift $\sigma : \Omega_m \to \Omega_m$, $(\sigma x)_n = x_{n+1}$. -/
def shiftMap (m : ℕ) (x : ShiftSpace m) : ShiftSpace m :=
  Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin m)) x

@[simp, grind =] lemma shiftMap_val_apply (m : ℕ) (x : ShiftSpace m) (n : ℕ) :
    (shiftMap m x).1 n = x.1 (n + 1) := rfl

theorem continuous_shiftMap (m : ℕ) : Continuous (shiftMap m) :=
  Dynamics.continuous_oneSidedMarkovShift (Dynamics.FullRel (Fin m))

theorem measurable_shiftMap (m : ℕ) : Measurable (shiftMap m) :=
  Dynamics.measurable_oneSidedMarkovShift (Dynamics.FullRel (Fin m))

/-- Prepend symbol `a : Fin m` to `x : ShiftSpace m`, giving `ax = (a, x₀, x₁, ...)`. -/
def consShift {m : ℕ} (a : Fin m) (x : ShiftSpace m) : ShiftSpace m :=
  Dynamics.oneSidedMarkovCons a x trivial

@[simp, grind =] lemma consShift_val_zero {m : ℕ} (a : Fin m) (x : ShiftSpace m) :
    (consShift a x).1 0 = a := rfl
@[simp, grind =] lemma consShift_val_succ {m : ℕ} (a : Fin m) (x : ShiftSpace m) (n : ℕ) :
    (consShift a x).1 (n + 1) = x.1 n := rfl
@[simp, grind =] theorem shiftMap_consShift {m : ℕ} (a : Fin m) (x : ShiftSpace m) :
    shiftMap m (consShift a x) = x :=
  Dynamics.oneSidedMarkovShift_oneSidedMarkovCons a x trivial
@[simp] theorem consShift_shiftMap {m : ℕ} (x : ShiftSpace m) :
    consShift (x.1 0) (shiftMap m x) = x :=
  Dynamics.oneSidedMarkovCons_oneSidedMarkovShift x

theorem consShift_injective {m : ℕ} (a : Fin m) : Function.Injective (consShift a) :=
  fun _ _ h ↦ by simpa only [shiftMap_consShift] using congrArg (shiftMap m) h

theorem consShift_ne_of_ne {m : ℕ} {a b : Fin m} (hab : a ≠ b) (x y : ShiftSpace m) :
    consShift a x ≠ consShift b y :=
  fun h ↦ hab (by simpa only [consShift_val_zero] using congrArg (fun z : ShiftSpace m ↦ z.1 0) h)

/-- Constant zero sequence `(0, 0, ...) : ShiftSpace m`. -/
def constZero (m : ℕ) [NeZero m] : ShiftSpace m := Dynamics.constOneSidedFull (0 : Fin m)
@[simp, grind =] lemma constZero_val_apply (m : ℕ) [NeZero m] (n : ℕ) :
    (constZero m).1 n = 0 := rfl

/-- Constant one sequence `(1, 1, ...) : ShiftSpace m`. -/
def constOne (m : ℕ) [NeZero m] : ShiftSpace m := Dynamics.constOneSidedFull (1 : Fin m)
@[simp, grind =] lemma constOne_val_apply (m : ℕ) [NeZero m] (n : ℕ) :
    (constOne m).1 n = 1 := rfl

/-- Constant `(m - 1)` sequence `(m - 1, m - 1, ...) : ShiftSpace m`. -/
def constLast (m : ℕ) [NeZero m] : ShiftSpace m :=
  Dynamics.constOneSidedFull ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
@[simp, grind =] lemma constLast_val_apply (m : ℕ) [NeZero m] (n : ℕ) :
    (constLast m).1 n = ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ := rfl

theorem constZero_ne_constOne {m : ℕ} [NeZero m] (hm : 2 ≤ m) : constZero m ≠ constOne m := by
  intro h
  have h0 : (0 : ℕ) = 1 % m := by
    simpa [Fin.ext_iff] using congrArg (fun z : ShiftSpace m ↦ z.1 0) h
  rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at h0; omega

theorem constZero_ne_constLast {m : ℕ} [NeZero m] (hm : 2 ≤ m) : constZero m ≠ constLast m := by
  intro h
  have h0 := congrArg (fun z : ShiftSpace m ↦ (z.1 0).val) h
  simp only [constZero_val_apply, Fin.val_zero, constLast_val_apply] at h0; omega

/-- Shift metric `d(x, y) = 2^{-(N + 1)}` where `N = PiNat.firstDiff x.1 y.1`. -/
noncomputable def shiftDist (m : ℕ) (x y : ShiftSpace m) : ℝ := by
  classical exact if x = y then 0 else (1 / 2 : ℝ) ^ (PiNat.firstDiff x.1 y.1 + 1)

lemma shiftDist_def (m : ℕ) (x y : ShiftSpace m) :
    shiftDist m x y =
      (by classical exact if x = y then 0 else (1 / 2 : ℝ) ^ (PiNat.firstDiff x.1 y.1 + 1)) := rfl

@[simp] lemma shiftDist_self (m : ℕ) (x : ShiftSpace m) : shiftDist m x x = 0 := by
  classical simp [shiftDist_def]

lemma shiftDist_of_ne {m : ℕ} {x y : ShiftSpace m} (hxy : x ≠ y) :
    shiftDist m x y = (1 / 2 : ℝ) ^ (PiNat.firstDiff x.1 y.1 + 1) := by
  classical rw [shiftDist_def, ite_eq_right hxy]

lemma shiftDist_comm (m : ℕ) (x y : ShiftSpace m) : shiftDist m x y = shiftDist m y x := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [shiftDist_of_ne hxy, shiftDist_of_ne (Ne.symm hxy), PiNat.firstDiff_comm]

lemma shiftDist_nonneg (m : ℕ) (x y : ShiftSpace m) : 0 ≤ shiftDist m x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [shiftDist_of_ne hxy]; positivity

theorem shiftDist_pos {m : ℕ} {x y : ShiftSpace m} (hxy : x ≠ y) : 0 < shiftDist m x y := by
  rw [shiftDist_of_ne hxy]; positivity

theorem eq_of_shiftDist_eq_zero {m : ℕ} {x y : ShiftSpace m} (h : shiftDist m x y = 0) : x = y :=
  by_contra fun hne ↦ (shiftDist_pos hne).ne' h

theorem shiftDist_le_half (m : ℕ) (x y : ShiftSpace m) : shiftDist m x y ≤ 1 / 2 := by
  by_cases hxy : x = y; · subst hxy; norm_num
  · rw [shiftDist_of_ne hxy, pow_succ']
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem shiftDist_lt_one (m : ℕ) (x y : ShiftSpace m) : shiftDist m x y < 1 :=
  (shiftDist_le_half m x y).trans_lt (by norm_num)

theorem shiftDist_triangle_nonarch (m : ℕ) (x y z : ShiftSpace m) :
    shiftDist m x z ≤ max (shiftDist m x y) (shiftDist m y z) := by
  rcases eq_or_ne x z with rfl | hxz; · simp [shiftDist_nonneg]
  rcases eq_or_ne x y with rfl | hxy; · simp
  rcases eq_or_ne y z with rfl | hyz; · simp
  rw [shiftDist_of_ne hxz, shiftDist_of_ne hxy, shiftDist_of_ne hyz]
  rcases min_le_iff.mp (PiNat.min_firstDiff_le x.1 y.1 z.1 (fun h ↦ hxz (Subtype.ext h)))
    with h | h
  · exact le_max_of_le_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  · exact le_max_of_le_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

theorem shiftDist_triangle (m : ℕ) (x y z : ShiftSpace m) :
    shiftDist m x z ≤ shiftDist m x y + shiftDist m y z :=
  (shiftDist_triangle_nonarch m x y z).trans
    (max_le_add_of_nonneg (shiftDist_nonneg m x y) (shiftDist_nonneg m y z))

private lemma firstDiff_ge_iff_oneSidedAgreesUpTo {m : ℕ} {x y : ShiftSpace m} (hxy : x ≠ y)
    (n : ℕ) : n ≤ PiNat.firstDiff x.1 y.1 ↔ Dynamics.OneSidedAgreesUpTo n x y := by
  rw [Dynamics.oneSidedAgreesUpTo_iff]
  exact ⟨fun h _ hk ↦ PiNat.apply_eq_of_lt_firstDiff (hk.trans_le h), fun h ↦ by
    by_contra! hlt; exact PiNat.apply_firstDiff_ne (fun e ↦ hxy (Subtype.ext e)) (h _ hlt)⟩

theorem shiftDist_lt_iff_oneSidedAgreesUpTo {m : ℕ} {x y : ShiftSpace m} {n : ℕ} :
    shiftDist m x y < (1 / 2 : ℝ) ^ n ↔ Dynamics.OneSidedAgreesUpTo n x y := by
  by_cases hxy : x = y; · subst hxy; simp [Dynamics.oneSidedAgreesUpTo_iff]
  · rw [shiftDist_of_ne hxy, ← firstDiff_ge_iff_oneSidedAgreesUpTo hxy n]
    refine ⟨fun h ↦ by by_contra! hlt; exact h.not_ge (pow_le_pow_of_le_one
      (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by omega)),
      fun h ↦ pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

theorem shiftDist_le_iff_oneSidedAgreesUpTo {m : ℕ} {x y : ShiftSpace m} {n : ℕ} :
    shiftDist m x y ≤ (1 / 2 : ℝ) ^ (n + 1) ↔ Dynamics.OneSidedAgreesUpTo n x y := by
  by_cases hxy : x = y; · subst hxy; simp [Dynamics.oneSidedAgreesUpTo_iff]
  · rw [shiftDist_of_ne hxy, ← firstDiff_ge_iff_oneSidedAgreesUpTo hxy n]
    refine ⟨fun h ↦ by by_contra! hlt; exact h.not_gt (pow_lt_pow_right_of_lt_one₀
      (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by omega)),
      fun h ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)⟩

theorem shiftDist_consShift {m : ℕ} (a : Fin m) (x y : ShiftSpace m) :
    shiftDist m (consShift a x) (consShift a y) = (1 / 2 : ℝ) * shiftDist m x y := by
  by_cases hxy : x = y; · subst hxy; simp
  · have hne : consShift a x ≠ consShift a y := fun h ↦ hxy (consShift_injective a h)
    have hxy1 : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hne1 : (consShift a x).1 ≠ (consShift a y).1 := fun h ↦ hne (Subtype.ext h)
    have hfd : PiNat.firstDiff (consShift a x).1 (consShift a y).1 =
        PiNat.firstDiff x.1 y.1 + 1 := by
      apply le_antisymm
      · by_contra! hgt
        have heq := PiNat.apply_eq_of_lt_firstDiff hgt
        simp only [consShift_val_succ] at heq; exact PiNat.apply_firstDiff_ne hxy1 heq
      · by_contra! hlt
        rcases Nat.eq_zero_or_pos (PiNat.firstDiff (consShift a x).1 (consShift a y).1)
          with h0 | hpos
        · have h0ne := PiNat.apply_firstDiff_ne hne1; rw [h0] at h0ne; exact h0ne rfl
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          have hkne := PiNat.apply_firstDiff_ne hne1
          rw [hk] at hkne; simp only [consShift_val_succ] at hkne
          exact hkne (PiNat.apply_eq_of_lt_firstDiff (by omega))
    rw [shiftDist_of_ne hne, shiftDist_of_ne hxy, hfd, pow_succ']

theorem shiftDist_consShift_ne {m : ℕ} {a b : Fin m} (hab : a ≠ b) (x y : ShiftSpace m) :
    shiftDist m (consShift a x) (consShift b y) = 1 / 2 := by
  have hfd : PiNat.firstDiff (consShift a x).1 (consShift b y).1 = 0 := by
    by_contra h0
    have heq := PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero h0)
    simp only [consShift_val_zero] at heq; exact hab heq
  rw [shiftDist_of_ne (consShift_ne_of_ne hab x y), hfd, zero_add, pow_one]

private lemma isOpen_oneSidedAgreesUpTo (m : ℕ) (x : ShiftSpace m) (n : ℕ) :
    IsOpen {y : ShiftSpace m | Dynamics.OneSidedAgreesUpTo n x y} := by
  have heq : {y : ShiftSpace m | Dynamics.OneSidedAgreesUpTo n x y} =
      ⋂ k : Fin n, (fun y : ShiftSpace m ↦ y.1 k.1) ⁻¹' {x.1 k.1} := by
    ext y; simp only [Set.mem_ofPred_eq, Dynamics.oneSidedAgreesUpTo_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h k ↦ (h k.1 k.2).symm, fun h k hk ↦ (h ⟨k, hk⟩).symm⟩
  rw [heq]; exact isOpen_iInter_of_finite fun k ↦
    (isOpen_discrete _).preimage ((continuous_apply k.1).comp continuous_subtype_val)

theorem isOpen_iff_shiftDist (m : ℕ) (s : Set (ShiftSpace m)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, shiftDist m x y < ε → y ∈ s := by
  constructor
  · intro hs x hx; obtain ⟨U, hU_open, rfl⟩ := isOpen_induced_iff.mp hs
    have hU := hU_open.mem_nhds hx; rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨F, t, ht, hFt⟩ := hU
    let n : ℕ := if hF : F.Nonempty then F.sup' hF id + 1 else 0
    refine ⟨(1 / 2 : ℝ) ^ n, by positivity, fun y hy ↦ hFt fun k hk ↦ ?_⟩
    have hkn : k < n := by
      have hne : F.Nonempty := ⟨k, hk⟩; simp only [n, dite_eq_left hne]
      exact Nat.lt_succ_of_le (Finset.le_sup' id hk)
    rw [← (shiftDist_lt_iff_oneSidedAgreesUpTo.mp hy) k hkn]; exact mem_of_mem_nhds (ht k)
  · intro h; rw [isOpen_iff_mem_nhds]; intro x hx; obtain ⟨ε, hε, hball⟩ := h x hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact Filter.mem_of_superset ((isOpen_oneSidedAgreesUpTo m x n).mem_nhds fun _ _ ↦ rfl)
      fun y hy ↦ hball y ((shiftDist_lt_iff_oneSidedAgreesUpTo.mpr hy).trans hn)

/-- Scoped metric space instance on `ShiftSpace m` induced by `shiftDist m`. -/
noncomputable scoped instance instMetricSpaceShiftSpace (m : ℕ) : MetricSpace (ShiftSpace m) :=
  MetricSpace.ofDistTopology (shiftDist m) (shiftDist_self m) (shiftDist_comm m)
    (shiftDist_triangle m) (isOpen_iff_shiftDist m) (fun _ _ ↦ eq_of_shiftDist_eq_zero)

lemma dist_shiftSpace_eq (m : ℕ) (x y : ShiftSpace m) : dist x y = shiftDist m x y := rfl

theorem lipschitzWith_consShift (m : ℕ) (a : Fin m) :
    LipschitzWith (1 / 2 : ℝ≥0) (consShift a) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_shiftSpace_eq, dist_shiftSpace_eq, shiftDist_consShift]; norm_num

theorem continuous_consShift (m : ℕ) (a : Fin m) : Continuous (consShift a) :=
  (lipschitzWith_consShift m a).continuous

theorem measurable_consShift (m : ℕ) (a : Fin m) : Measurable (consShift a) :=
  (continuous_consShift m a).measurable

/-- Explicit countable dense sequence in `ShiftSpace m` (`1 ≤ m`). -/
def denseSeq (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : ShiftSpace m :=
  ⟨fun i ↦ if i < (Nat.unpair k).1 then
      ⟨((Nat.unpair k).2 / m ^ i) % m, Nat.mod_lt _ hm⟩
    else ⟨0, hm⟩, fun _ ↦ trivial⟩

private lemma exists_baseEncode {m : ℕ} (hm : 1 ≤ m) :
    ∀ (n : ℕ) (w : Fin n → Fin m), ∃ c : ℕ, ∀ j : Fin n, (c / m ^ j.1) % m = (w j).val
  | 0, _ => ⟨0, fun j ↦ Fin.elim0 j⟩
  | n + 1, w => by
    obtain ⟨c', hc'⟩ := exists_baseEncode hm n (fun j : Fin n ↦ w j.succ)
    refine ⟨(w 0).val + m * c', fun j ↦ ?_⟩
    cases j using Fin.cases with
    | zero => simp [Nat.mod_eq_of_lt (w 0).isLt]
    | succ k =>
      simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (w 0).isLt, zero_add]; exact hc' k

theorem denseRange_denseSeq (m : ℕ) (hm : 1 ≤ m) : DenseRange (denseSeq m hm) := by
  rw [Metric.denseRange_iff]; intro x ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨c, hc⟩ := exists_baseEncode hm n (fun j : Fin n ↦ x.1 j.1)
  refine ⟨Nat.pair n c, ?_⟩; rw [dist_shiftSpace_eq]
  refine (shiftDist_lt_iff_oneSidedAgreesUpTo.mpr fun j hj ↦ ?_).trans hn
  simp only [denseSeq, Nat.unpair_pair, hj, ↓reduceIte]
  exact Fin.ext (hc ⟨j, hj⟩).symm

/-- Scoped `CompleteSpace C(ShiftSpace m, 𝕜)` instance. -/
scoped instance instCompleteSpaceContinuousMap (m : ℕ) (𝕜 : Type*) [NormedAddCommGroup 𝕜]
    [CompleteSpace 𝕜] : CompleteSpace C(ShiftSpace m, 𝕜) :=
  (ContinuousMap.isometryEquivBoundedOfCompact (ShiftSpace m) 𝕜).completeSpace_iff.mpr
    inferInstance

theorem completeSpace_continuousMap (m : ℕ) (𝕜 : Type*) [NormedAddCommGroup 𝕜] [CompleteSpace 𝕜] :
    CompleteSpace C(ShiftSpace m, 𝕜) := inferInstance

end ShiftSpaceAndMetric

/-! ### 2. $\gamma$-Hölder Space $C^\gamma(\Omega_m, \mathbb{K})$ and Symbolic Bridge -/

section HolderSpace

/-- Set of $\gamma$-Hölder difference quotients `‖f x - f y‖ / shiftDist m x y ^ γ` for `x ≠ y`. -/
def holderQuotSet (m : ℕ) (γ : ℝ) {𝕜 : Type*} [NormedAddCommGroup 𝕜] (f : ShiftSpace m → 𝕜) :
    Set ℝ := {r : ℝ | ∃ x y : ShiftSpace m, x ≠ y ∧ r = ‖f x - f y‖ / shiftDist m x y ^ γ}

@[simp, grind =] lemma mem_holderQuotSet_iff {m : ℕ} {γ : ℝ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {f : ShiftSpace m → 𝕜} {r : ℝ} :
    r ∈ holderQuotSet m γ f ↔
      ∃ x y : ShiftSpace m, x ≠ y ∧ r = ‖f x - f y‖ / shiftDist m x y ^ γ := Iff.rfl

/-- $\gamma$-Hölder seminorm $\mathrm{Hol}(f) = \sup_{x \neq y} |f(x) - f(y)| / d(x, y)^\gamma$. -/
noncomputable def holderSeminorm (m : ℕ) (γ : ℝ) (f : ShiftSpace m → ℝ) : ℝ :=
  sSup (holderQuotSet m γ f)

/-- Total $\gamma$-Hölder norm $\|f\|_\gamma = \|f\|_\infty + \mathrm{Hol}(f)$ on `ShiftSpace m`. -/
noncomputable def holderNorm (m : ℕ) (γ : ℝ) (f : ShiftSpace m → ℝ) : ℝ :=
  Dynamics.oneSidedSupNorm f + holderSeminorm m γ f

/-- $\gamma$-Hölder regularity predicate on `ShiftSpace m` with respect to `shiftDist m`. -/
def IsHolderOnShift (m : ℕ) (γ : ℝ) (f : ShiftSpace m → ℝ) : Prop :=
  0 < γ ∧ BddAbove (Set.range fun x : ShiftSpace m ↦ |f x|) ∧ BddAbove (holderQuotSet m γ f)

@[simp, grind =] lemma isHolderOnShift_iff {m : ℕ} {γ : ℝ} {f : ShiftSpace m → ℝ} :
    IsHolderOnShift m γ f ↔
      0 < γ ∧ BddAbove (Set.range fun x : ShiftSpace m ↦ |f x|) ∧
        BddAbove (holderQuotSet m γ f) := Iff.rfl

private lemma holderQuotSet_nonneg {m : ℕ} {γ : ℝ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {f : ShiftSpace m → 𝕜} {r : ℝ} (hr : r ∈ holderQuotSet m γ f) : 0 ≤ r := by
  obtain ⟨x, y, _, rfl⟩ := hr
  exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (shiftDist_nonneg m x y) γ)

lemma holderSeminorm_nonneg (m : ℕ) (γ : ℝ) (f : ShiftSpace m → ℝ) :
    0 ≤ holderSeminorm m γ f := Real.sSup_nonneg fun _ hr ↦ holderQuotSet_nonneg hr

private lemma shiftDist_rpow_eq {m : ℕ} {γ : ℝ} {x y : ShiftSpace m} (hxy : x ≠ y) :
    shiftDist m x y ^ γ = (2 : ℝ) ^ (-γ) * ((2 : ℝ) ^ (-γ)) ^ PiNat.firstDiff x.1 y.1 := by
  let d := PiNat.firstDiff x.1 y.1; rw [shiftDist_of_ne hxy]
  have h12 : (1 / 2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ (-((d : ℝ) + 1)) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]; push_cast; rfl
  rw [h12, ← Real.rpow_mul zero_le_two,
    show -((d : ℝ) + 1) * γ = -γ + (-γ) * (d : ℝ) by ring,
    Real.rpow_add zero_lt_two, Real.rpow_mul zero_le_two, Real.rpow_natCast]

private lemma two_rpow_mul_neg (γ : ℝ) : (2 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) = 1 := by
  rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]

private lemma bddAbove_range_abs_of_bddAbove_holderQuotSet {m : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    {f : ShiftSpace m → ℝ} (hbdd : BddAbove (holderQuotSet m γ f)) :
    BddAbove (Set.range fun x : ShiftSpace m ↦ |f x|) := by
  rcases isEmpty_or_nonempty (ShiftSpace m) with hemp | ⟨⟨x₀⟩⟩
  · exact ⟨0, by rintro _ ⟨x, _⟩; exact hemp.elim x⟩
  · obtain ⟨M, hM⟩ := hbdd; have hM0 : 0 ≤ max M 0 := le_max_right M 0
    refine ⟨|f x₀| + max M 0 * (1 / 2 : ℝ) ^ γ, ?_⟩; rintro _ ⟨x, rfl⟩
    by_cases hxx₀ : x = x₀
    · subst hxx₀; linarith [mul_nonneg hM0 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) γ)]
    · have hsub : |f x - f x₀| ≤ max M 0 * (1 / 2 : ℝ) ^ γ :=
        ((div_le_iff₀ (Real.rpow_pos_of_pos (shiftDist_pos hxx₀) γ)).mp
          ((hM ⟨x, x₀, hxx₀, rfl⟩).trans (le_max_left M 0))).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (shiftDist_nonneg m x x₀)
            (shiftDist_le_half m x x₀) hγ0.le) hM0)
      linarith [abs_sub_abs_le_abs_sub (f x) (f x₀)]

private lemma holderQuot_le_of_oneSided {m : ℕ} {γ : ℝ} {f : ShiftSpace m → ℝ}
    (hOS : Dynamics.IsOneSidedHolder ((2 : ℝ) ^ (-γ)) f) {x y : ShiftSpace m} (hxy : x ≠ y) :
    |f x - f y| / shiftDist m x y ^ γ ≤
      (2 : ℝ) ^ γ * Dynamics.oneSidedHolderSeminorm ((2 : ℝ) ^ (-γ)) f := by
  have hag : Dynamics.OneSidedAgreesUpTo (PiNat.firstDiff x.1 y.1) x y :=
    Dynamics.oneSidedAgreesUpTo_iff.mpr fun _ hk ↦ PiNat.apply_eq_of_lt_firstDiff hk
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (shiftDist_pos hxy) γ), shiftDist_rpow_eq hxy]
  calc |f x - f y| ≤ Dynamics.oneSidedHolderSeminorm ((2 : ℝ) ^ (-γ)) f *
          ((2 : ℝ) ^ (-γ)) ^ PiNat.firstDiff x.1 y.1 :=
        Dynamics.abs_sub_le_oneSidedHolderSeminorm_mul_pow hOS hag
    _ = ((2 : ℝ) ^ γ * Dynamics.oneSidedHolderSeminorm ((2 : ℝ) ^ (-γ)) f) *
          ((2 : ℝ) ^ (-γ) * ((2 : ℝ) ^ (-γ)) ^ PiNat.firstDiff x.1 y.1) := by
        rw [mul_assoc, mul_left_comm (Dynamics.oneSidedHolderSeminorm _ f), ← mul_assoc,
          two_rpow_mul_neg, one_mul]

private lemma oneSided_sub_le_of_holderQuot_bound {m : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    {f : ShiftSpace m → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x y : ShiftSpace m, x ≠ y → |f x - f y| / shiftDist m x y ^ γ ≤ M)
    {n : ℕ} {x y : ShiftSpace m} (hxy : Dynamics.OneSidedAgreesUpTo n x y) :
    |f x - f y| ≤ (2 : ℝ) ^ (-γ) * M * ((2 : ℝ) ^ (-γ)) ^ n := by
  let ρ : ℝ := (2 : ℝ) ^ (-γ)
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos zero_lt_two (-γ)
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  by_cases heq : x = y
  · subst heq; simp only [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hρ0.le hM0) (pow_nonneg hρ0.le n)
  · have hfd := (firstDiff_ge_iff_oneSidedAgreesUpTo heq n).mpr hxy
    have hdiv : |f x - f y| ≤ M * shiftDist m x y ^ γ :=
      (div_le_iff₀ (Real.rpow_pos_of_pos (shiftDist_pos heq) γ)).mp (hM x y heq)
    rw [shiftDist_rpow_eq heq] at hdiv
    exact hdiv.trans (by
      calc M * (ρ * ρ ^ PiNat.firstDiff x.1 y.1) ≤ M * (ρ * ρ ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hρ0.le hρ1.le hfd) hρ0.le) hM0
        _ = ρ * M * ρ ^ n := by ring)

theorem isHolderOnShift_iff_isOneSidedHolder {m : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    {f : ShiftSpace m → ℝ} :
    IsHolderOnShift m γ f ↔ Dynamics.IsOneSidedHolder ((2 : ℝ) ^ (-γ)) f := by
  let ρ : ℝ := (2 : ℝ) ^ (-γ); have hρ0 : 0 < ρ := Real.rpow_pos_of_pos zero_lt_two (-γ)
  constructor
  · rintro ⟨_, hsup, ⟨M, hM⟩⟩
    refine (Dynamics.isOneSidedHolder_iff).mpr ⟨hρ0, hsup, ⟨ρ * max M 0, ?_⟩⟩
    rintro _ ⟨n, rfl⟩; refine (div_le_iff₀ (pow_pos hρ0 n)).mpr (Real.sSup_le ?_
      (mul_nonneg (mul_nonneg hρ0.le (le_max_right M 0)) (pow_nonneg hρ0.le n)))
    rintro _ ⟨x, y, hxy, rfl⟩; exact oneSided_sub_le_of_holderQuot_bound hγ0 (le_max_right M 0)
      (fun a b hab ↦ (hM ⟨a, b, hab, rfl⟩).trans (le_max_left M 0)) hxy
  · intro hOS; refine ⟨hγ0, (Dynamics.isOneSidedHolder_iff.mp hOS).2.1,
      ⟨(2 : ℝ) ^ γ * Dynamics.oneSidedHolderSeminorm ρ f, ?_⟩⟩
    rintro _ ⟨x, y, hxy, rfl⟩; exact holderQuot_le_of_oneSided hOS hxy

private lemma oneSidedVar_eq_zero_of_not_bddAbove {m : ℕ} {f : ShiftSpace m → ℝ}
    (hsup : ¬ BddAbove (Set.range fun x : ShiftSpace m ↦ |f x|)) (n : ℕ) :
    Dynamics.oneSidedVar n f = 0 := by
  have hne_sp : Nonempty (ShiftSpace m) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hsup ⟨0, by rintro _ ⟨x, _⟩; exact hemp.elim x⟩
  have hne_fin : Nonempty (Fin m) := ⟨hne_sp.some.1 0⟩
  have hunb : ∃ w : Fin n → Fin m, ¬ BddAbove (Set.range fun x :
      Dynamics.oneSidedCylinder (Dynamics.FullRel (Fin m)) w ↦ |f x.1|) := by
    by_contra! hall; choose M hM using hall; apply hsup
    refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun w : Fin n → Fin m ↦ max (M w) 0), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (hM (fun j ↦ x.1 j.1)
      ⟨⟨x, Dynamics.mem_oneSidedCylinder_iff.mpr fun _ ↦ rfl⟩, rfl⟩).trans
      ((le_max_left _ 0).trans (Finset.le_sup' (fun w ↦ max (M w) 0) (Finset.mem_univ _)))
  obtain ⟨w, hw⟩ := hunb
  obtain ⟨x₀, hx₀⟩ : (Dynamics.oneSidedCylinder (Dynamics.FullRel (Fin m)) w).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hw ⟨0, by rintro _ ⟨⟨x, hx⟩, _⟩; rw [hemp] at hx; exact False.elim hx⟩
  rw [Dynamics.oneSidedVar_def, Real.sSup_of_not_bddAbove]; rintro ⟨B, hB⟩; apply hw
  refine ⟨B + |f x₀|, ?_⟩; rintro _ ⟨⟨x, hx⟩, rfl⟩
  have hag : Dynamics.OneSidedAgreesUpTo n x x₀ := Dynamics.oneSidedAgreesUpTo_iff.mpr fun k hk ↦
    ((Dynamics.mem_oneSidedCylinder_iff.mp hx) ⟨k, hk⟩).trans
      ((Dynamics.mem_oneSidedCylinder_iff.mp hx₀) ⟨k, hk⟩).symm
  linarith [abs_sub_abs_le_abs_sub (f x) (f x₀), hB ⟨x, x₀, hag, rfl⟩]

theorem holderSeminorm_eq_two_rpow_mul_oneSidedHolderSeminorm {m : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (f : ShiftSpace m → ℝ) :
    holderSeminorm m γ f =
      (2 : ℝ) ^ γ * Dynamics.oneSidedHolderSeminorm ((2 : ℝ) ^ (-γ)) f := by
  let ρ : ℝ := (2 : ℝ) ^ (-γ); have hρ0 : 0 < ρ := Real.rpow_pos_of_pos zero_lt_two (-γ)
  by_cases hf : IsHolderOnShift m γ f
  · have hOS := (isHolderOnShift_iff_isOneSidedHolder hγ0).mp hf
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ (mul_nonneg (Real.rpow_nonneg zero_le_two γ)
        (Dynamics.oneSidedHolderSeminorm_nonneg hρ0 f))
      rintro _ ⟨x, y, hxy, rfl⟩; exact holderQuot_le_of_oneSided hOS hxy
    · rw [← mul_le_mul_iff_right₀ hρ0, ← mul_assoc, mul_comm ρ, two_rpow_mul_neg, one_mul,
        Dynamics.oneSidedHolderSeminorm_def]
      refine Real.sSup_le ?_ (mul_nonneg hρ0.le (holderSeminorm_nonneg m γ f))
      rintro _ ⟨n, rfl⟩; rw [div_le_iff₀ (pow_pos hρ0 n), Dynamics.oneSidedVar_def]
      refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg hρ0.le (holderSeminorm_nonneg m γ f))
        (pow_nonneg hρ0.le n))
      rintro _ ⟨x, y, hxy, rfl⟩
      exact oneSided_sub_le_of_holderQuot_bound hγ0 (holderSeminorm_nonneg m γ f)
        (fun a b hab ↦ le_csSup hf.2.2 ⟨a, b, hab, rfl⟩) hxy
  · have hnotq : ¬ BddAbove (holderQuotSet m γ f) := fun hq ↦
      hf ⟨hγ0, bddAbove_range_abs_of_bddAbove_holderQuotSet hγ0 hq, hq⟩
    rw [holderSeminorm, Real.sSup_of_not_bddAbove hnotq]
    by_cases hsup : BddAbove (Set.range fun x : ShiftSpace m ↦ |f x|)
    · have hnotr : ¬ BddAbove (Set.range fun n : ℕ ↦ Dynamics.oneSidedVar n f / ρ ^ n) :=
        fun hr ↦ (mt (isHolderOnShift_iff_isOneSidedHolder hγ0).mpr hf)
          ((Dynamics.isOneSidedHolder_iff).mpr ⟨hρ0, hsup, hr⟩)
      rw [Dynamics.oneSidedHolderSeminorm_def, Real.sSup_of_not_bddAbove hnotr, mul_zero]
    · simp [Dynamics.oneSidedHolderSeminorm_def, oneSidedVar_eq_zero_of_not_bddAbove hsup]

theorem IsHolderOnShift.continuous {m : ℕ} {γ : ℝ} {f : ShiftSpace m → ℝ}
    (hf : IsHolderOnShift m γ f) : Continuous f :=
  ((isHolderOnShift_iff_isOneSidedHolder hf.1).mp hf).continuous
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hf.1]))

theorem IsHolderOnShift.isOneSidedHolder {m : ℕ} {γ : ℝ} {f : ShiftSpace m → ℝ}
    (hf : IsHolderOnShift m γ f) : Dynamics.IsOneSidedHolder ((2 : ℝ) ^ (-γ)) f :=
  (isHolderOnShift_iff_isOneSidedHolder hf.1).mp hf

theorem isHolderOnShift_iff_isMetricHolder {m : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {f : ShiftSpace m → ℝ} : IsHolderOnShift m γ f ↔ Dynamics.IsMetricHolder γ f := by
  rw [Dynamics.isMetricHolder_iff, Dynamics.isMetricHolderOn_iff, isHolderOnShift_iff]
  have hq : Dynamics.metricHolderQuotientSet γ Set.univ f = holderQuotSet m γ f := by
    ext r; simp only [Dynamics.mem_metricHolderQuotientSet_iff, Set.mem_univ, true_and,
      mem_holderQuotSet_iff, dist_shiftSpace_eq, ne_eq]
    exact ⟨fun ⟨x, y, hd, hr⟩ ↦ ⟨x, y, fun hxy ↦ hd (by subst hxy; simp), hr⟩,
      fun ⟨x, y, hxy, hr⟩ ↦ ⟨x, y, (shiftDist_pos hxy).ne', hr⟩⟩
  rw [Set.image_univ, hq]
  exact ⟨fun ⟨_, hsup, hb⟩ ↦ ⟨hγ0, hγ1, hsup, hb⟩, fun ⟨_, _, hsup, hb⟩ ↦ ⟨hγ0, hsup, hb⟩⟩

/-- Bundled Banach space $C^\gamma(\Omega_m, \mathbb{K})$ of $\gamma$-Hölder continuous functions
on `ShiftSpace m` taking values in a normed group `𝕜`. -/
structure HolderContinuous (m : ℕ) (γ : ℝ) (𝕜 : Type*) [NormedAddCommGroup 𝕜] : Type _ where
  /-- Underlying continuous function on `ShiftSpace m`. -/
  toContinuousMap : C(ShiftSpace m, 𝕜)
  /-- Upper bound witness for all $\gamma$-Hölder difference quotients. -/
  bddQuot : BddAbove (holderQuotSet m γ toContinuousMap)

namespace HolderContinuous

section BasicInstances
variable {m : ℕ} {γ : ℝ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]

instance instFunLike : FunLike (HolderContinuous m γ 𝕜) (ShiftSpace m) 𝕜 where
  coe f := f.toContinuousMap
  coe_injective f g h := by
    obtain ⟨f, _⟩ := f; obtain ⟨g, _⟩ := g; congr 1; exact ContinuousMap.coe_injective h

instance instContinuousMapClass : ContinuousMapClass (HolderContinuous m γ 𝕜) (ShiftSpace m) 𝕜 where
  map_continuous f := f.toContinuousMap.continuous

@[ext] theorem ext {f g : HolderContinuous m γ 𝕜} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h
@[simp] lemma coe_toContinuousMap (f : HolderContinuous m γ 𝕜) :
    (f.toContinuousMap : ShiftSpace m → 𝕜) = f := rfl
lemma coe_mk (f : C(ShiftSpace m, 𝕜)) (hbdd : BddAbove (holderQuotSet m γ f)) :
    ((⟨f, hbdd⟩ : HolderContinuous m γ 𝕜) : ShiftSpace m → 𝕜) = f := rfl
protected lemma continuous (f : HolderContinuous m γ 𝕜) : Continuous f :=
  f.toContinuousMap.continuous

/-- The $\gamma$-Hölder quotient supremum $\sup_{x \neq y} \|f(x) - f(y)\| / d(x, y)^\gamma$. -/
noncomputable def holderQuotSup (f : HolderContinuous m γ 𝕜) : ℝ := sSup (holderQuotSet m γ f)
lemma holderQuotSup_nonneg (f : HolderContinuous m γ 𝕜) : 0 ≤ holderQuotSup f :=
  Real.sSup_nonneg fun _ hr ↦ holderQuotSet_nonneg hr

lemma norm_sub_le_holderQuotSup_mul (f : HolderContinuous m γ 𝕜) (x y : ShiftSpace m) :
    ‖f x - f y‖ ≤ holderQuotSup f * shiftDist m x y ^ γ := by
  by_cases hxy : x = y
  · subst hxy; simp only [sub_self, norm_zero]
    exact mul_nonneg (holderQuotSup_nonneg f) (Real.rpow_nonneg (shiftDist_nonneg m x x) γ)
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (shiftDist_pos hxy) γ)).mp
      (le_csSup f.bddQuot ⟨x, y, hxy, rfl⟩)

lemma holderQuotSup_le {f : HolderContinuous m γ 𝕜} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : ShiftSpace m, x ≠ y → ‖f x - f y‖ / shiftDist m x y ^ γ ≤ C) :
    holderQuotSup f ≤ C := Real.sSup_le (by rintro _ ⟨x, y, hxy, rfl⟩; exact h x y hxy) hC

instance instZero : Zero (HolderContinuous m γ 𝕜) where
  zero := ⟨0, by exact ⟨0, by rintro _ ⟨_, _, _, rfl⟩; simp⟩⟩

instance instAdd : Add (HolderContinuous m γ 𝕜) where
  add f g := ⟨f.toContinuousMap + g.toContinuousMap, by
    refine ⟨holderQuotSup f + holderQuotSup g, ?_⟩; rintro _ ⟨x, y, hxy, rfl⟩
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, add_sub_add_comm,
      div_le_iff₀ (Real.rpow_pos_of_pos (shiftDist_pos hxy) γ)]
    calc ‖f x - f y + (g x - g y)‖ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
      _ ≤ holderQuotSup f * shiftDist m x y ^ γ + holderQuotSup g * shiftDist m x y ^ γ :=
          add_le_add (norm_sub_le_holderQuotSup_mul f x y) (norm_sub_le_holderQuotSup_mul g x y)
      _ = _ := by ring⟩

instance instNeg : Neg (HolderContinuous m γ 𝕜) where
  neg f := ⟨-f.toContinuousMap, by
    refine ⟨holderQuotSup f, ?_⟩; rintro _ ⟨x, y, hxy, rfl⟩
    rw [ContinuousMap.neg_apply, ContinuousMap.neg_apply, neg_sub_neg, ← norm_neg, neg_sub]
    exact le_csSup f.bddQuot ⟨x, y, hxy, rfl⟩⟩

instance instSub : Sub (HolderContinuous m γ 𝕜) where
  sub f g := ⟨f.toContinuousMap - g.toContinuousMap, by
    refine ⟨holderQuotSup f + holderQuotSup g, ?_⟩; rintro _ ⟨x, y, hxy, rfl⟩
    rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, sub_sub_sub_comm,
      div_le_iff₀ (Real.rpow_pos_of_pos (shiftDist_pos hxy) γ)]
    calc ‖(f x - f y) - (g x - g y)‖ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_sub_le _ _
      _ ≤ holderQuotSup f * shiftDist m x y ^ γ + holderQuotSup g * shiftDist m x y ^ γ :=
          add_le_add (norm_sub_le_holderQuotSup_mul f x y) (norm_sub_le_holderQuotSup_mul g x y)
      _ = _ := by ring⟩

@[simp] lemma coe_zero : ((0 : HolderContinuous m γ 𝕜) : ShiftSpace m → 𝕜) = 0 := rfl
@[simp] lemma coe_add (f g : HolderContinuous m γ 𝕜) : ⇑(f + g) = f + g := rfl
@[simp] lemma coe_neg (f : HolderContinuous m γ 𝕜) : ⇑(-f) = -f := rfl
@[simp] lemma coe_sub (f g : HolderContinuous m γ 𝕜) : ⇑(f - g) = f - g := rfl
@[simp] lemma zero_apply (x : ShiftSpace m) : (0 : HolderContinuous m γ 𝕜) x = 0 := rfl
@[simp] lemma add_apply (f g : HolderContinuous m γ 𝕜) (x : ShiftSpace m) :
    (f + g) x = f x + g x := rfl
@[simp] lemma neg_apply (f : HolderContinuous m γ 𝕜) (x : ShiftSpace m) : (-f) x = -f x := rfl
@[simp] lemma sub_apply (f g : HolderContinuous m γ 𝕜) (x : ShiftSpace m) :
    (f - g) x = f x - g x := rfl

instance instAddCommGroup : AddCommGroup (HolderContinuous m γ 𝕜) where
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  neg_add_cancel f := ext fun x ↦ neg_add_cancel (f x)
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)
  sub_eq_add_neg f g := ext fun x ↦ sub_eq_add_neg (f x) (g x)
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance instNorm : Norm (HolderContinuous m γ 𝕜) where
  norm f := ‖f.toContinuousMap‖ + holderQuotSup f
noncomputable instance instDist : Dist (HolderContinuous m γ 𝕜) where dist f g := ‖f - g‖
lemma norm_def (f : HolderContinuous m γ 𝕜) : ‖f‖ = ‖f.toContinuousMap‖ + holderQuotSup f := rfl
lemma dist_def (f g : HolderContinuous m γ 𝕜) : dist f g = ‖f - g‖ := rfl
lemma toContinuousMap_norm_le (f : HolderContinuous m γ 𝕜) : ‖f.toContinuousMap‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right (holderQuotSup_nonneg f)
lemma holderQuotSup_le_norm (f : HolderContinuous m γ 𝕜) : holderQuotSup f ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg f.toContinuousMap)
lemma norm_apply_le_norm (f : HolderContinuous m γ 𝕜) (x : ShiftSpace m) : ‖f x‖ ≤ ‖f‖ :=
  (f.toContinuousMap.norm_coe_le_norm x).trans (toContinuousMap_norm_le f)

@[simp] lemma holderQuotSup_zero : holderQuotSup (0 : HolderContinuous m γ 𝕜) = 0 :=
  le_antisymm (holderQuotSup_le le_rfl fun _ _ _ ↦ by simp) (holderQuotSup_nonneg _)

@[simp] lemma holderQuotSup_neg (f : HolderContinuous m γ 𝕜) :
    holderQuotSup (-f) = holderQuotSup f := by
  simp only [holderQuotSup, holderQuotSet]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  exact exists₂_congr fun _ _ ↦ and_congr_right fun _ ↦ by
    rw [neg_apply, neg_apply, neg_sub_neg, ← norm_neg, neg_sub]

lemma holderQuotSup_add_le (f g : HolderContinuous m γ 𝕜) :
    holderQuotSup (f + g) ≤ holderQuotSup f + holderQuotSup g :=
  holderQuotSup_le (add_nonneg (holderQuotSup_nonneg f) (holderQuotSup_nonneg g)) fun x y hxy ↦ by
    rw [add_apply, add_apply, add_sub_add_comm,
      div_le_iff₀ (Real.rpow_pos_of_pos (shiftDist_pos hxy) γ)]
    calc ‖f x - f y + (g x - g y)‖ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
      _ ≤ holderQuotSup f * shiftDist m x y ^ γ + holderQuotSup g * shiftDist m x y ^ γ :=
          add_le_add (norm_sub_le_holderQuotSup_mul f x y) (norm_sub_le_holderQuotSup_mul g x y)
      _ = _ := by ring

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HolderContinuous m γ 𝕜) where
  dist_self f := by
    rw [dist_def, sub_self, norm_def,
      show (0 : HolderContinuous m γ 𝕜).toContinuousMap = 0 from rfl,
      norm_zero, holderQuotSup_zero, add_zero]
  dist_comm f g := by
    rw [dist_def, dist_def, show f - g = -(g - f) from (neg_sub g f).symm, norm_def, norm_def,
      show (-(g - f)).toContinuousMap = -(g - f).toContinuousMap from rfl, norm_neg,
      holderQuotSup_neg]
  dist_triangle f g h := by
    rw [dist_def, dist_def, dist_def, show f - h = (f - g) + (g - h) from by abel,
      norm_def, norm_def, norm_def,
      show ((f - g) + (g - h)).toContinuousMap =
        (f - g).toContinuousMap + (g - h).toContinuousMap from rfl]
    linarith [norm_add_le (f - g).toContinuousMap (g - h).toContinuousMap,
      holderQuotSup_add_le (f - g) (g - h)]
  edist_dist _ _ := rfl
  dist_eq f g := by
    rw [dist_def, neg_add_eq_sub, show g - f = -(f - g) from (neg_sub f g).symm, norm_def,
      norm_def, show (-(f - g)).toContinuousMap = -(f - g).toContinuousMap from rfl, norm_neg,
      holderQuotSup_neg]
  eq_of_dist_eq_zero {f g} h := by
    rw [dist_def, norm_def] at h
    have h0 : ‖(f - g).toContinuousMap‖ = 0 :=
      le_antisymm (by linarith [holderQuotSup_nonneg (f - g)]) (norm_nonneg _)
    ext x; have hx := DFunLike.congr_fun (norm_eq_zero.mp h0) x
    simp only [ContinuousMap.zero_apply] at hx; exact sub_eq_zero.mp hx

end BasicInstances

section ScalarAndCompleteness
variable {m : ℕ} {γ : ℝ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]

instance instSMul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜] :
    SMul 𝕜' (HolderContinuous m γ 𝕜) where
  smul c f := ⟨c • f.toContinuousMap, by
    refine ⟨‖c‖ * holderQuotSup f, ?_⟩; rintro _ ⟨x, y, hxy, rfl⟩
    rw [ContinuousMap.smul_apply, ContinuousMap.smul_apply, ← smul_sub, norm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_csSup f.bddQuot ⟨x, y, hxy, rfl⟩) (norm_nonneg c)⟩

@[simp] lemma coe_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜] (c : 𝕜')
    (f : HolderContinuous m γ 𝕜) : ⇑(c • f) = c • ⇑f := rfl
@[simp] lemma smul_apply {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜] (c : 𝕜')
    (f : HolderContinuous m γ 𝕜) (x : ShiftSpace m) : (c • f) x = c • f x := rfl

instance instModule {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜] :
    Module 𝕜' (HolderContinuous m γ 𝕜) where
  one_smul f := ext fun x ↦ one_smul 𝕜' (f x)
  mul_smul a b f := ext fun x ↦ mul_smul a b (f x)
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a f g := ext fun x ↦ smul_add a (f x) (g x)
  add_smul a b f := ext fun x ↦ add_smul a b (f x)
  zero_smul f := ext fun x ↦ zero_smul 𝕜' (f x)

instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] [SMul 𝕜₁ 𝕜₂]
    [NormedSpace 𝕜₁ 𝕜] [NormedSpace 𝕜₂ 𝕜] [IsScalarTower 𝕜₁ 𝕜₂ 𝕜] :
    IsScalarTower 𝕜₁ 𝕜₂ (HolderContinuous m γ 𝕜) :=
  ⟨fun a b f ↦ ext fun x ↦ smul_assoc a b (f x)⟩

lemma holderQuotSup_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜] (c : 𝕜')
    (f : HolderContinuous m γ 𝕜) : holderQuotSup (c • f) = ‖c‖ * holderQuotSup f := by
  refine le_antisymm ?_ ?_
  · exact holderQuotSup_le (mul_nonneg (norm_nonneg c) (holderQuotSup_nonneg f)) fun x y hxy ↦ by
      rw [smul_apply, smul_apply, ← smul_sub, norm_smul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_csSup f.bddQuot ⟨x, y, hxy, rfl⟩) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hle : holderQuotSup f ≤ ‖c‖⁻¹ * holderQuotSup (c • f) := by
        refine holderQuotSup_le (mul_nonneg (inv_nonneg.mpr hpos.le)
          (holderQuotSup_nonneg (c • f))) fun x y hxy ↦ ?_
        have hmem : ‖(c • f) x - (c • f) y‖ / shiftDist m x y ^ γ ≤ holderQuotSup (c • f) :=
          le_csSup (c • f).bddQuot ⟨x, y, hxy, rfl⟩
        rw [smul_apply, smul_apply, ← smul_sub, norm_smul, mul_div_assoc] at hmem
        calc ‖f x - f y‖ / shiftDist m x y ^ γ
            = ‖c‖⁻¹ * (‖c‖ * (‖f x - f y‖ / shiftDist m x y ^ γ)) := by field_simp [hpos.ne']
          _ ≤ ‖c‖⁻¹ * holderQuotSup (c • f) :=
              mul_le_mul_of_nonneg_left hmem (inv_nonneg.mpr hpos.le)
      calc ‖c‖ * holderQuotSup f ≤ ‖c‖ * (‖c‖⁻¹ * holderQuotSup (c • f)) :=
            mul_le_mul_of_nonneg_left hle (norm_nonneg c)
        _ = holderQuotSup (c • f) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

lemma norm_smul_eq {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜] (c : 𝕜')
    (f : HolderContinuous m γ 𝕜) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rw [norm_def, norm_def, show (c • f).toContinuousMap = c • f.toContinuousMap from rfl,
    norm_smul, holderQuotSup_smul, mul_add]

instance instNormedSpace {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜] :
    NormedSpace 𝕜' (HolderContinuous m γ 𝕜) :=
  { instModule with norm_smul_le := fun c f ↦ (norm_smul_eq c f).le }

/-- Completeness of `HolderContinuous m γ 𝕜` whenever `𝕜` is complete. -/
instance instCompleteSpaceHolderContinuous [CompleteSpace 𝕜] :
    CompleteSpace (HolderContinuous m γ 𝕜) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauC : CauchySeq (fun n ↦ (u n).toContinuousMap) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun n hn k hk ↦ by
        have hlt := hN n hn k hk; rw [dist_eq_norm] at hlt
        rw [dist_eq_norm]; exact (toContinuousMap_norm_le (u n - u k)).trans_lt hlt⟩
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hcauC
  have hf_pt (x : ShiftSpace m) : Tendsto (fun n ↦ u n x) atTop (𝓝 (f₀ x)) :=
    (continuous_eval_const x).tendsto f₀ |>.comp hf₀
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have hbdd_seq : ∀ n ≥ N₀, holderQuotSup (u n) ≤ ‖u N₀‖ + 1 := fun n hn ↦ by
    have hlt := hN₀ n hn N₀ le_rfl; rw [dist_eq_norm] at hlt
    calc holderQuotSup (u n) ≤ ‖u n‖ := holderQuotSup_le_norm (u n)
      _ = ‖(u n - u N₀) + u N₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖u n - u N₀‖ + ‖u N₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖u N₀‖ := by linarith
      _ = ‖u N₀‖ + 1 := add_comm _ _
  have hbdd₀ : BddAbove (holderQuotSet m γ f₀) := by
    refine ⟨‖u N₀‖ + 1, ?_⟩; rintro _ ⟨x, y, hxy, rfl⟩
    have ht : Tendsto (fun n ↦ ‖u n x - u n y‖ / shiftDist m x y ^ γ) atTop
        (𝓝 (‖f₀ x - f₀ y‖ / shiftDist m x y ^ γ)) := (((hf_pt x).sub (hf_pt y)).norm).div_const _
    exact le_of_tendsto ht (eventually_atTop.mpr ⟨N₀, fun n hn ↦
      (le_csSup (u n).bddQuot ⟨x, y, hxy, rfl⟩).trans (hbdd_seq n hn)⟩)
  let f : HolderContinuous m γ 𝕜 := ⟨f₀, hbdd₀⟩
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hf₀ (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩; rw [dist_eq_norm, norm_def]
  have hsup : ‖(u n - f).toContinuousMap‖ < ε / 2 := by
    change ‖(u n).toContinuousMap - f₀‖ < ε / 2
    rw [← dist_eq_norm]; exact hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have hsemi : holderQuotSup (u n - f) ≤ ε / 2 := by
    refine holderQuotSup_le (half_pos hε).le fun x y hxy ↦ ?_
    have ht : Tendsto (fun k ↦ ‖(u n - u k) x - (u n - u k) y‖ / shiftDist m x y ^ γ) atTop
        (𝓝 (‖(u n - f) x - (u n - f) y‖ / shiftDist m x y ^ γ)) :=
      (((tendsto_const_nhds (x := u n x)).sub (hf_pt x)).sub
        ((tendsto_const_nhds (x := u n y)).sub (hf_pt y))).norm.div_const _
    refine le_of_tendsto ht (eventually_atTop.mpr ⟨N₂, fun k hk ↦ ?_⟩)
    have hnk := hN₂ n (le_trans (le_max_right N₁ N₂) hn) k hk; rw [dist_eq_norm] at hnk
    exact (le_csSup (u n - u k).bddQuot ⟨x, y, hxy, rfl⟩).trans
      ((holderQuotSup_le_norm (u n - u k)).trans hnk.le)
  linarith

end ScalarAndCompleteness

/-- Constant function in `HolderContinuous m γ 𝕜`. -/
def const (m : ℕ) (γ : ℝ) {𝕜 : Type*} [NormedAddCommGroup 𝕜] (c : 𝕜) :
    HolderContinuous m γ 𝕜 :=
  ⟨ContinuousMap.const _ c, by exact ⟨0, by rintro _ ⟨_, _, _, rfl⟩; simp⟩⟩

@[simp] lemma const_apply {m : ℕ} {γ : ℝ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] (c : 𝕜)
    (x : ShiftSpace m) : (const m γ c) x = c := rfl
@[simp] lemma holderQuotSup_const {m : ℕ} {γ : ℝ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] (c : 𝕜) :
    holderQuotSup (const m γ c) = 0 :=
  le_antisymm (holderQuotSup_le le_rfl fun _ _ _ ↦ by simp) (holderQuotSup_nonneg _)
@[simp] lemma norm_const {m : ℕ} [NeZero m] {γ : ℝ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] (c : 𝕜) :
    ‖const m γ c‖ = ‖c‖ := by
  have hne : Nonempty (ShiftSpace m) := ⟨constZero m⟩
  rw [norm_def, holderQuotSup_const, add_zero, show (const m γ c).toContinuousMap =
    ContinuousMap.const _ c from rfl, ContinuousMap.norm_eq_iSup_norm]; simp

section RealComplexBridges
variable {m : ℕ} {γ : ℝ}

lemma holderQuotSup_eq_holderSeminorm (f : HolderContinuous m γ ℝ) :
    holderQuotSup f = holderSeminorm m γ f := rfl

lemma oneSidedSupNorm_eq_norm_toContinuousMap (f : C(ShiftSpace m, ℝ)) :
    Dynamics.oneSidedSupNorm f = ‖f‖ := by
  rw [Dynamics.oneSidedSupNorm_def, ContinuousMap.norm_eq_iSup_norm]
  rcases isEmpty_or_nonempty (ShiftSpace m) with hemp | _
  · rw [Set.range_eq_empty, Real.sSup_empty, Real.iSup_of_isEmpty]
  · simp only [Real.norm_eq_abs, iSup]

lemma norm_eq_holderNorm (f : HolderContinuous m γ ℝ) : ‖f‖ = holderNorm m γ f := by
  rw [norm_def, holderNorm, ← oneSidedSupNorm_eq_norm_toContinuousMap f.toContinuousMap]; rfl

lemma oneSidedHolderNorm_le_norm (hγ0 : 0 < γ) (f : HolderContinuous m γ ℝ) :
    Dynamics.oneSidedHolderNorm ((2 : ℝ) ^ (-γ)) f ≤ ‖f‖ := by
  rw [Dynamics.oneSidedHolderNorm_def, norm_eq_holderNorm, holderNorm,
    holderSeminorm_eq_two_rpow_mul_oneSidedHolderSeminorm hγ0]
  have h1 : 1 ≤ (2 : ℝ) ^ γ := Real.one_le_rpow one_le_two hγ0.le
  have hnn := Dynamics.oneSidedHolderSeminorm_nonneg
    (Real.rpow_pos_of_pos zero_lt_two (-γ)) (f : ShiftSpace m → ℝ)
  nlinarith

lemma norm_le_two_rpow_mul_oneSidedHolderNorm (hγ0 : 0 < γ) (f : HolderContinuous m γ ℝ) :
    ‖f‖ ≤ (2 : ℝ) ^ γ * Dynamics.oneSidedHolderNorm ((2 : ℝ) ^ (-γ)) f := by
  rw [Dynamics.oneSidedHolderNorm_def, norm_eq_holderNorm, holderNorm,
    holderSeminorm_eq_two_rpow_mul_oneSidedHolderSeminorm hγ0, mul_add]
  have h1 : 1 ≤ (2 : ℝ) ^ γ := Real.one_le_rpow one_le_two hγ0.le
  have hnn := Dynamics.oneSidedSupNorm_nonneg (f : ShiftSpace m → ℝ)
  nlinarith

lemma isHolderOnShift (hγ0 : 0 < γ) (f : HolderContinuous m γ ℝ) : IsHolderOnShift m γ f := by
  refine ⟨hγ0, ⟨‖f.toContinuousMap‖, ?_⟩, f.bddQuot⟩
  rintro _ ⟨x, rfl⟩
  simpa only [Real.norm_eq_abs, coe_toContinuousMap] using f.toContinuousMap.norm_coe_le_norm x

lemma isOneSidedHolder (hγ0 : 0 < γ) (f : HolderContinuous m γ ℝ) :
    Dynamics.IsOneSidedHolder ((2 : ℝ) ^ (-γ)) f := (f.isHolderOnShift hγ0).isOneSidedHolder

/-- Construct a `HolderContinuous m γ ℝ` from `IsHolderOnShift m γ f`. -/
noncomputable def ofIsHolderOnShift {f : ShiftSpace m → ℝ} (hf : IsHolderOnShift m γ f) :
    HolderContinuous m γ ℝ := ⟨⟨f, by exact hf.continuous⟩, by exact hf.2.2⟩

@[simp] lemma ofIsHolderOnShift_apply {f : ShiftSpace m → ℝ} (hf : IsHolderOnShift m γ f)
    (x : ShiftSpace m) : ofIsHolderOnShift hf x = f x := rfl

private lemma bddAbove_comp_lip {𝕜₁ 𝕜₂ : Type*} [NormedAddCommGroup 𝕜₁] [NormedAddCommGroup 𝕜₂]
    (g : 𝕜₁ → 𝕜₂) (hg : ∀ u v, ‖g u - g v‖ ≤ ‖u - v‖) (f : HolderContinuous m γ 𝕜₁) :
    BddAbove (holderQuotSet m γ (fun x ↦ g (f x))) := by
  refine ⟨holderQuotSup f, ?_⟩; rintro _ ⟨x, y, hxy, rfl⟩
  exact (div_le_div_of_nonneg_right (hg (f x) (f y))
    (Real.rpow_pos_of_pos (shiftDist_pos hxy) γ).le).trans (le_csSup f.bddQuot ⟨x, y, hxy, rfl⟩)

/-- Embed real $\gamma$-Hölder functions into complex $\gamma$-Hölder functions. -/
noncomputable def toComplex : HolderContinuous m γ ℝ →ₗ[ℝ] HolderContinuous m γ ℂ where
  toFun f := ⟨⟨fun x ↦ (f x : ℂ), by exact Complex.continuous_ofReal.comp f.continuous⟩,
    by exact bddAbove_comp_lip (fun r : ℝ ↦ (r : ℂ)) (fun u v ↦ by
      rw [← Complex.ofReal_sub, Complex.norm_real]) f⟩
  map_add' f g := ext fun x ↦ Complex.ofReal_add (f x) (g x)
  map_smul' r f := ext fun x ↦ by
    change ((r * f x : ℝ) : ℂ) = r • (f x : ℂ); rw [Complex.real_smul, Complex.ofReal_mul]

@[simp] lemma toComplex_apply (f : HolderContinuous m γ ℝ) (x : ShiftSpace m) :
    toComplex f x = (f x : ℂ) := rfl

lemma toComplex_injective : Function.Injective (toComplex (m := m) (γ := γ)) :=
  fun _ _ h ↦ ext fun x ↦ Complex.ofReal_inj.mp (DFunLike.congr_fun h x)

lemma norm_toComplex (f : HolderContinuous m γ ℝ) : ‖toComplex f‖ = ‖f‖ := by
  have hC : ‖(toComplex f).toContinuousMap‖ = ‖f.toContinuousMap‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.norm_eq_iSup_norm]
    congr 1; ext x; simp [toComplex_apply]
  have hQ : holderQuotSup (toComplex f) = holderQuotSup f := by
    simp only [holderQuotSup, holderQuotSet]; congr 1; ext r
    refine exists₂_congr fun x y ↦ and_congr_right fun _ ↦ ?_
    rw [toComplex_apply, toComplex_apply, ← Complex.ofReal_sub, Complex.norm_real]
  rw [norm_def, norm_def, hC, hQ]

/-- Real part map `HolderContinuous m γ ℂ →ₗ[ℝ] HolderContinuous m γ ℝ`. -/
noncomputable def rePart : HolderContinuous m γ ℂ →ₗ[ℝ] HolderContinuous m γ ℝ where
  toFun f := ⟨⟨fun x ↦ (f x).re, by exact Complex.continuous_re.comp f.continuous⟩,
    by exact bddAbove_comp_lip Complex.re (fun u v ↦ by
      simpa only [Real.norm_eq_abs, ← Complex.sub_re] using Complex.abs_re_le_norm (u - v)) f⟩
  map_add' f g := ext fun x ↦ Complex.add_re (f x) (g x)
  map_smul' r f := ext fun x ↦ by
    change (r • f x).re = r * (f x).re; rw [Complex.real_smul, Complex.re_ofReal_mul]

/-- Imaginary part map `HolderContinuous m γ ℂ →ₗ[ℝ] HolderContinuous m γ ℝ`. -/
noncomputable def imPart : HolderContinuous m γ ℂ →ₗ[ℝ] HolderContinuous m γ ℝ where
  toFun f := ⟨⟨fun x ↦ (f x).im, by exact Complex.continuous_im.comp f.continuous⟩,
    by exact bddAbove_comp_lip Complex.im (fun u v ↦ by
      simpa only [Real.norm_eq_abs, ← Complex.sub_im] using Complex.abs_im_le_norm (u - v)) f⟩
  map_add' f g := ext fun x ↦ Complex.add_im (f x) (g x)
  map_smul' r f := ext fun x ↦ by
    change (r • f x).im = r * (f x).im; rw [Complex.real_smul, Complex.im_ofReal_mul]

@[simp] lemma rePart_apply (f : HolderContinuous m γ ℂ) (x : ShiftSpace m) :
    rePart f x = (f x).re := rfl
@[simp] lemma imPart_apply (f : HolderContinuous m γ ℂ) (x : ShiftSpace m) :
    imPart f x = (f x).im := rfl
@[simp] lemma rePart_toComplex (f : HolderContinuous m γ ℝ) : rePart (toComplex f) = f :=
  ext fun x ↦ Complex.ofReal_re (f x)
@[simp] lemma imPart_toComplex (f : HolderContinuous m γ ℝ) : imPart (toComplex f) = 0 :=
  ext fun x ↦ Complex.ofReal_im (f x)

lemma eq_rePart_add_I_smul_imPart (f : HolderContinuous m γ ℂ) :
    f = toComplex (rePart f) + Complex.I • toComplex (imPart f) :=
  ext fun x ↦ by
    simp only [add_apply, toComplex_apply, rePart_apply, smul_apply, smul_eq_mul, imPart_apply]
    rw [mul_comm Complex.I]; exact (Complex.re_add_im (f x)).symm

private lemma norm_proj_le (g : ℂ → ℝ) (hg_norm : ∀ z, |g z| ≤ ‖z‖)
    (hg_sub : ∀ u v, |g u - g v| ≤ ‖u - v‖)
    (f : HolderContinuous m γ ℂ) (pf : HolderContinuous m γ ℝ)
    (hpf : ∀ x, pf x = g (f x)) : ‖pf‖ ≤ ‖f‖ := by
  have hC : ‖pf.toContinuousMap‖ ≤ ‖f.toContinuousMap‖ :=
    ContinuousMap.norm_le _ (norm_nonneg _) |>.mpr fun x ↦ by
      rw [coe_toContinuousMap, hpf, Real.norm_eq_abs]
      exact (hg_norm (f x)).trans (f.toContinuousMap.norm_coe_le_norm x)
  have hQ : holderQuotSup pf ≤ holderQuotSup f :=
    holderQuotSup_le (holderQuotSup_nonneg f) fun x y hxy ↦ by
      rw [hpf, hpf, Real.norm_eq_abs]
      exact (div_le_div_of_nonneg_right (hg_sub (f x) (f y))
        (Real.rpow_pos_of_pos (shiftDist_pos hxy) γ).le).trans
        (le_csSup f.bddQuot ⟨x, y, hxy, rfl⟩)
  rw [norm_def, norm_def]; exact add_le_add hC hQ

lemma norm_rePart_le (f : HolderContinuous m γ ℂ) : ‖rePart f‖ ≤ ‖f‖ :=
  norm_proj_le Complex.re Complex.abs_re_le_norm
    (fun u v ↦ by simpa only [← Complex.sub_re] using Complex.abs_re_le_norm (u - v))
    f (rePart f) (fun _ ↦ rfl)

lemma norm_imPart_le (f : HolderContinuous m γ ℂ) : ‖imPart f‖ ≤ ‖f‖ :=
  norm_proj_le Complex.im Complex.abs_im_le_norm
    (fun u v ↦ by simpa only [← Complex.sub_im] using Complex.abs_im_le_norm (u - v))
    f (imPart f) (fun _ ↦ rfl)

end RealComplexBridges
end HolderContinuous

theorem isHolderOnShift_of_locallyConstant {m : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    {g : ShiftSpace m → ℝ} {N : ℕ}
    (hconst : ∀ x y : ShiftSpace m, Dynamics.OneSidedAgreesUpTo N x y → g x = g y)
    (hbdd : ∃ B : ℝ, ∀ x, |g x| ≤ B) : IsHolderOnShift m γ g := by
  obtain ⟨B, hB⟩ := hbdd; have hB0 : 0 ≤ max B 0 := le_max_right B 0
  have hd_pos : 0 < ((1 / 2 : ℝ) ^ N) ^ γ := by positivity
  refine ⟨hγ0, ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩, ⟨2 * max B 0 / ((1 / 2 : ℝ) ^ N) ^ γ, ?_⟩⟩
  rintro _ ⟨x, y, hxy, rfl⟩; rw [Real.norm_eq_abs]
  by_cases hag : Dynamics.OneSidedAgreesUpTo N x y
  · rw [hconst x y hag, sub_self, abs_zero, zero_div]; positivity
  · have hfd : PiNat.firstDiff x.1 y.1 < N := by
      by_contra! hle; exact hag ((firstDiff_ge_iff_oneSidedAgreesUpTo hxy N).mp hle)
    have hrpow : ((1 / 2 : ℝ) ^ N) ^ γ ≤ shiftDist m x y ^ γ :=
      Real.rpow_le_rpow (by positivity)
        (by
          rw [shiftDist_of_ne hxy]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        hγ0.le
    calc |g x - g y| / shiftDist m x y ^ γ
        ≤ (2 * max B 0) / shiftDist m x y ^ γ :=
          div_le_div_of_nonneg_right ((abs_sub (g x) (g y)).trans
            (by linarith [hB x, hB y, le_max_left B 0]))
            (Real.rpow_nonneg (shiftDist_nonneg m x y) γ)
      _ ≤ 2 * max B 0 / ((1 / 2 : ℝ) ^ N) ^ γ :=
          div_le_div_of_nonneg_left (by positivity) hd_pos hrpow

end HolderSpace

end Papers.arxiv_1603_00857
