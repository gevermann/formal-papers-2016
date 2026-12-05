module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Mlaiki, N. Souayah, K. Abodayeh, T.
   Abdeljawad, "Contraction Principles in $M_s$-metric Spaces", arXiv:1610.02582 (v1),
   https://arxiv.org/abs/1610.02582. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See the companion README.md.
-/

public import PaperLib.Topology.MetricSpace.SMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.SMetricSpace.PartialSMetric
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# $M_s$-Metric Spaces, Convergence, Completeness, and Sequential Continuity

This module formalizes Section 1 of N. Mlaiki, N. Souayah, K. Abodayeh, and T. Abdeljawad,
*Contraction Principles in $M_s$-metric Spaces* (`arXiv:1610.02582v1`), under standard Lean axioms:

1. **Diagonal minimum, maximum, and offset notation** (Section 1, Notation):
   `msMin` ($m_{s_{x,y,z}} = \min\{m_s(x,x,x), m_s(y,y,y), m_s(z,z,z)\}$),
   `msMax` ($M_{s_{x,y,z}} = \max\{m_s(x,x,x), m_s(y,y,y), m_s(z,z,z)\}$), and
   `msOffset` ($m_s(x,y,z) - m_{s_{x,y,z}}$), together with diagonal, symmetry, and bound lemmas.
2. **$M_s$-metric spaces and bridges** (Definition 2):
   `IsMsMetric`, projection and derived offset triangle inequalities, injective restriction
   (`IsMsMetric.restrict`), positive scaling (`IsMsMetric.const_mul`), and bridges from
   $S$-metrics (`isMsMetric_of_isSMetric`) and metric spaces (`isMsMetric_fromMetricSum`,
   `isMsMetric_fromMetricMax`).
3. **Separating three-point $M_s$-metric** (Example 1.1):
   `finThreeMsMetric` on `Fin 3`, proving `isMsMetric_finThreeMsMetric` and showing that it is not
   a partial $S$-metric (`not_isPartialSMetric_finThreeMsMetric`).
4. **Convergence, $M_s$-Cauchy sequences, completeness, balls, and topology** (Definition 3):
   `MsConvergesTo`, `IsMsCauchySeq`, `IsMsComplete`, `msClosedBall`, `msOpenBall`, `msTopology`,
   limit uniqueness (`IsMsMetric.msConvergesTo_unique`), vanishing of $M_s$-Cauchy double limits,
   and completeness of metric-induced $M_s$-metric spaces (`isMsComplete_fromMetricSum`,
   `isMsComplete_fromMetricMax`).
5. **Sequential continuity of the $M_s$-offset** (Lemma 1.2):
   `IsMsMetric.abs_msOffset_sub_le` and `IsMsMetric.tendsto_msOffset_of_convergesTo`.
-/

public section

namespace Papers.arxiv_1610_02582

open Filter Set PaperLib
open scoped Topology

/-! ### Diagonal Minimum, Maximum, and Offset Notation -/

section Notation

variable {X : Type*}

/-- Diagonal minimum $m_{s_{x,y,z}} := \min \{m_s(x,x,x), m_s(y,y,y), m_s(z,z,z)\}$. -/
def msMin (m : X → X → X → ℝ) (x y z : X) : ℝ :=
  min (m x x x) (min (m y y y) (m z z z))

/-- Definitional unfolding of `msMin`. -/
lemma msMin_def (m : X → X → X → ℝ) (x y z : X) :
    msMin m x y z = min (m x x x) (min (m y y y) (m z z z)) := by
  unfold msMin; rfl

/-- Pointwise evaluation of `msMin`. -/
@[simp, grind =]
lemma msMin_apply (m : X → X → X → ℝ) (x y z : X) :
    msMin m x y z = min (m x x x) (min (m y y y) (m z z z)) := by
  unfold msMin; rfl

/-- Diagonal maximum $M_{s_{x,y,z}} := \max \{m_s(x,x,x), m_s(y,y,y), m_s(z,z,z)\}$. -/
def msMax (m : X → X → X → ℝ) (x y z : X) : ℝ :=
  max (m x x x) (max (m y y y) (m z z z))

/-- Definitional unfolding of `msMax`. -/
lemma msMax_def (m : X → X → X → ℝ) (x y z : X) :
    msMax m x y z = max (m x x x) (max (m y y y) (m z z z)) := by
  unfold msMax; rfl

/-- Pointwise evaluation of `msMax`. -/
@[simp, grind =]
lemma msMax_apply (m : X → X → X → ℝ) (x y z : X) :
    msMax m x y z = max (m x x x) (max (m y y y) (m z z z)) := by
  unfold msMax; rfl

/-- The $M_s$-metric offset $m_s(x,y,z) - m_{s_{x,y,z}}$. -/
def msOffset (m : X → X → X → ℝ) (x y z : X) : ℝ :=
  m x y z - msMin m x y z

/-- Definitional unfolding of `msOffset`. -/
lemma msOffset_def (m : X → X → X → ℝ) (x y z : X) :
    msOffset m x y z = m x y z - msMin m x y z := by
  unfold msOffset; rfl

/-- Pointwise evaluation of `msOffset`. -/
@[simp, grind =]
lemma msOffset_apply (m : X → X → X → ℝ) (x y z : X) :
    msOffset m x y z = m x y z - msMin m x y z := by
  unfold msOffset; rfl

/-- On a diagonal triple $(x, x, x)$, `msMin` equals $m(x, x, x)$. -/
lemma msMin_self (m : X → X → X → ℝ) (x : X) :
    msMin m x x x = m x x x := by
  simp [msMin_apply]

/-- On a diagonal triple $(x, x, x)$, `msMax` equals $m(x, x, x)$. -/
lemma msMax_self (m : X → X → X → ℝ) (x : X) :
    msMax m x x x = m x x x := by
  simp [msMax_apply]

/-- On a two-point triple $(x, x, y)$, `msMin` simplifies to $\min\{m(x,x,x), m(y,y,y)\}$. -/
lemma msMin_self_left (m : X → X → X → ℝ) (x y : X) :
    msMin m x x y = min (m x x x) (m y y y) := by
  rw [msMin_apply, ← min_assoc, min_self]

/-- On a two-point triple $(x, x, y)$, `msMax` simplifies to $\max\{m(x,x,x), m(y,y,y)\}$. -/
lemma msMax_self_left (m : X → X → X → ℝ) (x y : X) :
    msMax m x x y = max (m x x x) (m y y y) := by
  rw [msMax_apply, ← max_assoc, max_self]

/-- `msMin m x y z` is bounded above by $m(x, x, x)$. -/
lemma msMin_le_left (m : X → X → X → ℝ) (x y z : X) :
    msMin m x y z ≤ m x x x :=
  min_le_left _ _

/-- `msMin m x y z` is bounded above by $m(y, y, y)$. -/
lemma msMin_le_middle (m : X → X → X → ℝ) (x y z : X) :
    msMin m x y z ≤ m y y y :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- `msMin m x y z` is bounded above by $m(z, z, z)$. -/
lemma msMin_le_right (m : X → X → X → ℝ) (x y z : X) :
    msMin m x y z ≤ m z z z :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- $m(x, x, x)$ is bounded above by `msMax m x y z`. -/
lemma le_msMax_left (m : X → X → X → ℝ) (x y z : X) :
    m x x x ≤ msMax m x y z :=
  le_max_left _ _

/-- $m(y, y, y)$ is bounded above by `msMax m x y z`. -/
lemma le_msMax_middle (m : X → X → X → ℝ) (x y z : X) :
    m y y y ≤ msMax m x y z :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- $m(z, z, z)$ is bounded above by `msMax m x y z`. -/
lemma le_msMax_right (m : X → X → X → ℝ) (x y z : X) :
    m z z z ≤ msMax m x y z :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- `msMin m x y z` is always at most `msMax m x y z`. -/
lemma msMin_le_msMax (m : X → X → X → ℝ) (x y z : X) :
    msMin m x y z ≤ msMax m x y z :=
  (msMin_le_left m x y z).trans (le_msMax_left m x y z)

/-- Nonnegativity of `msMin` when diagonal values are nonnegative. -/
lemma msMin_nonneg (m : X → X → X → ℝ) (h0 : ∀ x, 0 ≤ m x x x) (x y z : X) :
    0 ≤ msMin m x y z :=
  le_min (h0 x) (le_min (h0 y) (h0 z))

/-- Nonnegativity of `msMax` when diagonal values are nonnegative. -/
lemma msMax_nonneg (m : X → X → X → ℝ) (h0 : ∀ x, 0 ≤ m x x x) (x y z : X) :
    0 ≤ msMax m x y z :=
  (h0 x).trans (le_msMax_left m x y z)

/-- Two-point symmetry of `msMin`: $m_{s_{x,x,y}} = m_{s_{y,y,x}}$. -/
lemma msMin_comm_left_right (m : X → X → X → ℝ) (x y : X) :
    msMin m x x y = msMin m y y x := by
  rw [msMin_self_left, msMin_self_left, min_comm]

/-- Two-point symmetry of `msMax`: $M_{s_{x,x,y}} = M_{s_{y,y,x}}$. -/
lemma msMax_comm_left_right (m : X → X → X → ℝ) (x y : X) :
    msMax m x x y = msMax m y y x := by
  rw [msMax_self_left, msMax_self_left, max_comm]

/-- The offset at any diagonal triple $(x, x, x)$ vanishes. -/
lemma msOffset_self (m : X → X → X → ℝ) (x : X) :
    msOffset m x x x = 0 := by
  simp [msOffset_apply]

/-- Two-point symmetry of `msOffset` whenever $m(x,x,y) = m(y,y,x)$. -/
lemma msOffset_symm_self (m : X → X → X → ℝ) (hsym : ∀ x y, m x x y = m y y x) (x y : X) :
    msOffset m x x y = msOffset m y y x := by
  rw [msOffset_apply, msOffset_apply, hsym x y, msMin_comm_left_right]

/-- Difference between two-point `msMax` and `msMin` equals $|m(x,x,x) - m(y,y,y)|$. -/
lemma msMax_sub_msMin_self_left (m : X → X → X → ℝ) (x y : X) :
    msMax m x x y - msMin m x x y = |m x x x - m y y y| := by
  rw [msMax_self_left, msMin_self_left, max_sub_min_eq_abs, abs_sub_comm]

end Notation

/-! ### Definition 2: $M_s$-Metric Spaces and Bridges -/

section DefinitionAndProperties

variable {X : Type*}

/-- An $M_s$-metric on $X$ (Definition 2): a nonnegative function $m_s : X^3 \to \mathbb{R}$
satisfying:
1. $m_s(x,x,x) = m_s(y,y,y) = m_s(x,x,y) \iff x = y$,
2. $m_{s_{x,y,z}} \le m_s(x,y,z)$,
3. $m_s(x,x,y) = m_s(y,y,x)$,
4. $m_s(x,y,z) - m_{s_{x,y,z}} \le (m_s(x,x,t) - m_{s_{x,x,t}}) + (m_s(y,y,t) - m_{s_{y,y,t}})
   + (m_s(z,z,t) - m_{s_{z,z,t}})$. -/
def IsMsMetric {X : Type*} (m : X → X → X → ℝ) : Prop :=
  (∀ x y z, 0 ≤ m x y z) ∧
    (∀ x y, m x x x = m y y y ∧ m y y y = m x x y ↔ x = y) ∧
    (∀ x y z, msMin m x y z ≤ m x y z) ∧
    (∀ x y, m x x y = m y y x) ∧
    ∀ x y z t, m x y z - msMin m x y z ≤
      (m x x t - msMin m x x t) + (m y y t - msMin m y y t) + (m z z t - msMin m z z t)

/-- Definitional unfolding of `IsMsMetric`. -/
lemma isMsMetric_def (m : X → X → X → ℝ) :
    IsMsMetric m =
      ((∀ x y z, 0 ≤ m x y z) ∧
        (∀ x y, m x x x = m y y y ∧ m y y y = m x x y ↔ x = y) ∧
        (∀ x y z, msMin m x y z ≤ m x y z) ∧
        (∀ x y, m x x y = m y y x) ∧
        ∀ x y z t, m x y z - msMin m x y z ≤
          (m x x t - msMin m x x t) + (m y y t - msMin m y y t) + (m z z t - msMin m z z t)) := by
  unfold IsMsMetric; rfl

/-- Unfolding characterization of `IsMsMetric`. -/
@[simp, grind =]
lemma isMsMetric_iff {m : X → X → X → ℝ} :
    IsMsMetric m ↔
      (∀ x y z, 0 ≤ m x y z) ∧
        (∀ x y, m x x x = m y y y ∧ m y y y = m x x y ↔ x = y) ∧
        (∀ x y z, msMin m x y z ≤ m x y z) ∧
        (∀ x y, m x x y = m y y x) ∧
        ∀ x y z t, m x y z - msMin m x y z ≤
          (m x x t - msMin m x x t) + (m y y t - msMin m y y t) + (m z z t - msMin m z z t) := by
  unfold IsMsMetric; rfl

/-- Nonnegativity of an $M_s$-metric. -/
lemma IsMsMetric.nonneg {m : X → X → X → ℝ} (hm : IsMsMetric m) (x y z : X) :
    0 ≤ m x y z :=
  hm.1 x y z

/-- Identity of indiscernibles (Axiom 1 of Definition 2). -/
lemma IsMsMetric.eq_iff {m : X → X → X → ℝ} (hm : IsMsMetric m) {x y : X} :
    m x x x = m y y y ∧ m y y y = m x x y ↔ x = y :=
  hm.2.1 x y

/-- Forward direction of Axiom 1 of Definition 2. -/
lemma IsMsMetric.eq_of_self_eq {m : X → X → X → ℝ} (hm : IsMsMetric m) {x y : X}
    (h1 : m x x x = m y y y) (h2 : m y y y = m x x y) : x = y :=
  hm.eq_iff.mp ⟨h1, h2⟩

/-- Remark in Definition 2: triple diagonal equality implies pairwise identity of
indiscernibles (Condition 1). -/
lemma triple_eq_implies_eq {m : X → X → X → ℝ}
    (h : ∀ x y z, m x x x = m y y y ∧ m y y y = m z z z ∧ m z z z = m x y z ↔ x = y ∧ y = z)
    {x y : X} : m x x x = m y y y ∧ m y y y = m x x y ↔ x = y := by
  have h1 := h x x y
  simp only [true_and] at h1
  exact h1

/-- Diagonal minimum lower bound (Axiom 2 of Definition 2). -/
lemma IsMsMetric.min_le {m : X → X → X → ℝ} (hm : IsMsMetric m) (x y z : X) :
    msMin m x y z ≤ m x y z :=
  hm.2.2.1 x y z

/-- Two-point symmetry (Axiom 3 of Definition 2). -/
lemma IsMsMetric.symm_self {m : X → X → X → ℝ} (hm : IsMsMetric m) (x y : X) :
    m x x y = m y y x :=
  hm.2.2.2.1 x y

/-- Offset triangle inequality (Axiom 4 of Definition 2). -/
lemma IsMsMetric.triangle {m : X → X → X → ℝ} (hm : IsMsMetric m) (x y z t : X) :
    m x y z - msMin m x y z ≤
      (m x x t - msMin m x x t) + (m y y t - msMin m y y t) + (m z z t - msMin m z z t) :=
  hm.2.2.2.2 x y z t

/-- The $M_s$-offset $m_s(x, y, z) - m_{s_{x,y,z}}$ is always nonnegative. -/
lemma IsMsMetric.offset_nonneg {m : X → X → X → ℝ} (hm : IsMsMetric m) (x y z : X) :
    0 ≤ msOffset m x y z :=
  sub_nonneg.mpr (hm.min_le x y z)

/-- Two-point symmetry of `msOffset` in an $M_s$-metric space. -/
lemma IsMsMetric.offset_symm_self {m : X → X → X → ℝ} (hm : IsMsMetric m) (x y : X) :
    msOffset m x x y = msOffset m y y x :=
  msOffset_symm_self m hm.symm_self x y

/-- Offset triangle inequality stated directly in terms of `msOffset`. -/
lemma IsMsMetric.offset_triangle {m : X → X → X → ℝ} (hm : IsMsMetric m) (x y z t : X) :
    msOffset m x y z ≤ msOffset m x x t + msOffset m y y t + msOffset m z z t :=
  hm.triangle x y z t

/-- Two-point relaxed offset triangle inequality with weight $2$ on the first leg. -/
theorem IsMsMetric.offset_triangle_two {m : X → X → X → ℝ} (hm : IsMsMetric m) (x y z : X) :
    msOffset m x x z ≤ 2 * msOffset m x x y + msOffset m y y z := by
  have htri := hm.offset_triangle x x z y
  rw [hm.offset_symm_self z y] at htri
  linarith

/-- Two-point relaxed offset triangle inequality with weight $2$ on the second leg. -/
theorem IsMsMetric.offset_triangle_two' {m : X → X → X → ℝ} (hm : IsMsMetric m) (x y z : X) :
    msOffset m x x z ≤ msOffset m x x y + 2 * msOffset m y y z := by
  rw [hm.offset_symm_self x z, hm.offset_symm_self x y, hm.offset_symm_self y z]
  linarith [hm.offset_triangle_two z y x]

/-- Four-point offset inequality bounding `msOffset m x x y` via intermediate points $z, w$. -/
theorem IsMsMetric.offset_triangle_four {m : X → X → X → ℝ} (hm : IsMsMetric m) (x y z w : X) :
    msOffset m x x y ≤
      2 * msOffset m x x z + 2 * msOffset m y y w + msOffset m z z w := by
  have h1 := hm.offset_triangle_two x z y
  have h2 := hm.offset_triangle_two' z w y
  rw [hm.offset_symm_self w y] at h2
  linarith

/-- Vanishing of `msOffset m x x y` together with diagonal equality $m(x,x,x) = m(y,y,y)$
implies $x = y$. -/
theorem IsMsMetric.eq_of_offset_eq_zero_of_self_eq {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {x y : X} (hoff : msOffset m x x y = 0) (hdiag : m x x x = m y y y) : x = y := by
  have hmxy : m x x y = msMin m x x y := sub_eq_zero.mp hoff
  rw [msMin_self_left, hdiag, min_self] at hmxy
  exact hm.eq_of_self_eq hdiag hmxy.symm

/-- Characterization of equality $x = y$ via vanishing two-point offset and diagonal agreement. -/
theorem IsMsMetric.eq_iff_offset_eq_zero_and_self_eq {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {x y : X} : msOffset m x x y = 0 ∧ m x x x = m y y y ↔ x = y :=
  ⟨fun ⟨hoff, hdiag⟩ ↦ hm.eq_of_offset_eq_zero_of_self_eq hoff hdiag,
    fun h ↦ h ▸ ⟨msOffset_self m x, rfl⟩⟩

/-- Characterization of equality $x = y$ via vanishing two-point offset and
$M_{s_{x,x,y}} = m_{s_{x,x,y}}$. -/
theorem IsMsMetric.eq_iff_offset_eq_zero_and_max_eq_min {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {x y : X} : msOffset m x x y = 0 ∧ msMax m x x y = msMin m x x y ↔ x = y := by
  rw [← hm.eq_iff_offset_eq_zero_and_self_eq]
  refine and_congr_right fun _ ↦ ?_
  rw [← sub_eq_zero, msMax_sub_msMin_self_left, abs_eq_zero, sub_eq_zero]

/-- Pulling back an $M_s$-metric along an injective map $f : Y \to X$ yields an $M_s$-metric. -/
theorem IsMsMetric.restrict {Y : Type*} {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {f : Y → X} (hf : Function.Injective f) :
    IsMsMetric (fun x y z ↦ m (f x) (f y) (f z)) := by
  refine ⟨fun x y z ↦ hm.nonneg _ _ _, fun x y ↦ ?_, fun x y z ↦ hm.min_le _ _ _,
    fun x y ↦ hm.symm_self _ _, fun x y z t ↦ hm.triangle _ _ _ _⟩
  rw [hm.eq_iff]
  exact ⟨fun h ↦ hf h, fun h ↦ congrArg f h⟩

/-- Scaling an $M_s$-metric by a strictly positive constant $c > 0$ yields an $M_s$-metric. -/
theorem IsMsMetric.const_mul {m : X → X → X → ℝ} (hm : IsMsMetric m) {c : ℝ} (hc : 0 < c) :
    IsMsMetric (fun x y z ↦ c * m x y z) := by
  have hmin (x y z : X) :
      msMin (fun a b d ↦ c * m a b d) x y z = c * msMin m x y z := by
    simp only [msMin_apply, mul_min_of_nonneg _ _ hc.le]
  refine ⟨fun x y z ↦ mul_nonneg hc.le (hm.nonneg x y z), fun x y ↦ ?_, fun x y z ↦ ?_,
    fun x y ↦ by dsimp only; rw [hm.symm_self], fun x y z t ↦ ?_⟩
  · simp only [mul_eq_mul_left_iff, hc.ne', or_false]
    exact hm.eq_iff
  · rw [hmin]
    exact mul_le_mul_of_nonneg_left (hm.min_le x y z) hc.le
  · simp only [hmin]
    have htri := mul_le_mul_of_nonneg_left (hm.triangle x y z t) hc.le
    linarith

/-- Every Sedghi–Shobe–Aliouche $S$-metric is an $M_s$-metric. -/
theorem isMsMetric_of_isSMetric {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S) :
    IsMsMetric S := by
  have hmin (x y z : X) : msMin S x y z = 0 := by
    simp [msMin_apply, hS.self]
  refine ⟨hS.nonneg, fun x y ↦ ?_, fun x y z ↦ ?_, hS.symm_self, fun x y z t ↦ ?_⟩
  · simp [hS.self, hS.pair_eq_zero_iff, eq_comm]
  · rw [hmin]
    exact hS.nonneg x y z
  · simp only [hmin, sub_zero]
    exact hS.triangle x y z t

/-- On any metric space, `SMetric.fromMetricSum dist` is an $M_s$-metric. -/
theorem isMsMetric_fromMetricSum [MetricSpace X] :
    IsMsMetric (SMetric.fromMetricSum (dist : X → X → ℝ)) :=
  isMsMetric_of_isSMetric SMetric.isSMetric_fromMetricSum

/-- On any metric space, `SMetric.fromMetricMax dist` is an $M_s$-metric. -/
theorem isMsMetric_fromMetricMax [MetricSpace X] :
    IsMsMetric (SMetric.fromMetricMax (dist : X → X → ℝ)) :=
  isMsMetric_of_isSMetric SMetric.isSMetric_fromMetricMax

end DefinitionAndProperties

/-! ### Example 1.1: Three-Point $M_s$-Metric That Is Not a Partial $S$-Metric -/

section ExampleThreePoint

private def finThreeMsMetricNat (x y z : Fin 3) : ℕ :=
  if x = y ∧ y = z then
    if x = 0 then 8 else if x = 1 then 9 else 5
  else if x ≠ y ∧ y ≠ z ∧ x ≠ z then
    6
  else if x ≠ 2 ∧ y ≠ 2 ∧ z ≠ 2 then
    8
  else
    7

/-- Three-point $M_s$-metric on `Fin 3` (Example 1.1, identifying $0, 1, 2$ with $1, 2, 3$):
- $m_s(0,1,2) = 6$ (and all permutations with pairwise distinct entries),
- $m_s(0,0,1) = m_s(1,1,0) = m_s(0,0,0) = 8$,
- $m_s(1,1,1) = 9$, $m_s(2,2,2) = 5$,
- $m_s(0,0,2) = m_s(2,2,0) = m_s(2,2,1) = m_s(1,1,2) = 7$. -/
def finThreeMsMetric (x y z : Fin 3) : ℝ :=
  (finThreeMsMetricNat x y z : ℝ)

/-- Definitional unfolding of `finThreeMsMetric`. -/
lemma finThreeMsMetric_def (x y z : Fin 3) :
    finThreeMsMetric x y z =
      if x = y ∧ y = z then
        if x = 0 then 8 else if x = 1 then 9 else 5
      else if x ≠ y ∧ y ≠ z ∧ x ≠ z then
        6
      else if x ≠ 2 ∧ y ≠ 2 ∧ z ≠ 2 then
        8
      else
        7 := by
  unfold finThreeMsMetric finThreeMsMetricNat
  split_ifs <;> norm_num

/-- Evaluation of `finThreeMsMetric` at `(0, 1, 2)`. -/
@[simp]
lemma finThreeMsMetric_0_1_2 : finThreeMsMetric 0 1 2 = 6 := by
  simp [finThreeMsMetric, finThreeMsMetricNat]

/-- Evaluation of `finThreeMsMetric` at `(0, 0, 0)`. -/
@[simp]
lemma finThreeMsMetric_0_0_0 : finThreeMsMetric 0 0 0 = 8 := by
  simp [finThreeMsMetric, finThreeMsMetricNat]

/-- Evaluation of `finThreeMsMetric` at `(1, 1, 1)`. -/
@[simp]
lemma finThreeMsMetric_1_1_1 : finThreeMsMetric 1 1 1 = 9 := by
  simp [finThreeMsMetric, finThreeMsMetricNat]

/-- Evaluation of `finThreeMsMetric` at `(2, 2, 2)`. -/
@[simp]
lemma finThreeMsMetric_2_2_2 : finThreeMsMetric 2 2 2 = 5 := by
  simp [finThreeMsMetric, finThreeMsMetricNat]

/-- Evaluation of `finThreeMsMetric` at `(0, 0, 1)`. -/
@[simp]
lemma finThreeMsMetric_0_0_1 : finThreeMsMetric 0 0 1 = 8 := by
  simp [finThreeMsMetric, finThreeMsMetricNat]

/-- Evaluation of `finThreeMsMetric` at `(1, 1, 0)`. -/
@[simp]
lemma finThreeMsMetric_1_1_0 : finThreeMsMetric 1 1 0 = 8 := by
  simp [finThreeMsMetric, finThreeMsMetricNat]

/-- Evaluation of `finThreeMsMetric` at `(0, 0, 2)`. -/
@[simp]
lemma finThreeMsMetric_0_0_2 : finThreeMsMetric 0 0 2 = 7 := by
  simp [finThreeMsMetric, finThreeMsMetricNat]

/-- Evaluation of `finThreeMsMetric` at `(2, 2, 0)`. -/
@[simp]
lemma finThreeMsMetric_2_2_0 : finThreeMsMetric 2 2 0 = 7 := by
  simp [finThreeMsMetric, finThreeMsMetricNat]

/-- Evaluation of `finThreeMsMetric` at `(2, 2, 1)`. -/
@[simp]
lemma finThreeMsMetric_2_2_1 : finThreeMsMetric 2 2 1 = 7 := by
  simp [finThreeMsMetric, finThreeMsMetricNat]

/-- Evaluation of `finThreeMsMetric` at `(1, 1, 2)`. -/
@[simp]
lemma finThreeMsMetric_1_1_2 : finThreeMsMetric 1 1 2 = 7 := by
  simp [finThreeMsMetric, finThreeMsMetricNat]

private def finThreeMsMinNat (x y z : Fin 3) : ℕ :=
  min (finThreeMsMetricNat x x x) (min (finThreeMsMetricNat y y y) (finThreeMsMetricNat z z z))

private lemma msMin_finThreeMsMetric_eq (x y z : Fin 3) :
    msMin finThreeMsMetric x y z = (finThreeMsMinNat x y z : ℝ) := by
  simp only [msMin_apply, finThreeMsMetric, finThreeMsMinNat, Nat.cast_min]

/-- `finThreeMsMetric` is an $M_s$-metric on `Fin 3` (Example 1.1). -/
theorem isMsMetric_finThreeMsMetric : IsMsMetric finThreeMsMetric := by
  refine ⟨fun x y z ↦ Nat.cast_nonneg _, fun x y ↦ ?_, fun x y z ↦ ?_, fun x y ↦ ?_,
    fun x y z t ↦ ?_⟩
  · simp only [finThreeMsMetric, Nat.cast_inj]
    revert x y
    decide
  · rw [msMin_finThreeMsMetric_eq, finThreeMsMetric, Nat.cast_le]
    revert x y z
    decide
  · simp only [finThreeMsMetric, Nat.cast_inj]
    revert x y
    decide
  · simp only [msMin_finThreeMsMetric_eq, finThreeMsMetric]
    have hnat :
        finThreeMsMetricNat x y z + finThreeMsMinNat x x t +
          finThreeMsMinNat y y t + finThreeMsMinNat z z t ≤
        finThreeMsMinNat x y z + finThreeMsMetricNat x x t +
          finThreeMsMetricNat y y t + finThreeMsMetricNat z z t := by
      revert x y z t
      decide
    have hcast :
        ((finThreeMsMetricNat x y z + finThreeMsMinNat x x t +
          finThreeMsMinNat y y t + finThreeMsMinNat z z t : ℕ) : ℝ) ≤
        ((finThreeMsMinNat x y z + finThreeMsMetricNat x x t +
          finThreeMsMetricNat y y t + finThreeMsMetricNat z z t : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hcast
    linarith

/-- `finThreeMsMetric` is not a partial $S$-metric, because
$m_s(0, 0, 0) = 8 \not\le 6 = m_s(0, 1, 2)$ (Example 1.1). -/
theorem not_isPartialSMetric_finThreeMsMetric :
    ¬ SMetric.IsPartialSMetric finThreeMsMetric := by
  intro hP
  have hle := hP.self_le 0 1 2
  rw [finThreeMsMetric_0_0_0, finThreeMsMetric_0_1_2] at hle
  norm_num at hle

end ExampleThreePoint

/-! ### Definition 3: Convergence, $M_s$-Cauchy Sequences, Completeness, Balls, and Topology -/

section ConvergenceAndTopology

variable {X : Type*}

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ converges to $x_0$ in $(X, m_s)$ if and only if
$\lim_{n \to \infty} (m_s(x_n, x_n, x_0) - m_{s_{x_n, x_n, x_0}}) = 0$ (Definition 3(1)). -/
def MsConvergesTo (m : X → X → X → ℝ) (x : ℕ → X) (x₀ : X) : Prop :=
  Tendsto (fun n ↦ msOffset m (x n) (x n) x₀) atTop (𝓝 0)

/-- Definitional unfolding of `MsConvergesTo`. -/
lemma msConvergesTo_def (m : X → X → X → ℝ) (x : ℕ → X) (x₀ : X) :
    MsConvergesTo m x x₀ = Tendsto (fun n ↦ msOffset m (x n) (x n) x₀) atTop (𝓝 0) := by
  unfold MsConvergesTo; rfl

/-- Unfolding characterization of `MsConvergesTo`. -/
@[simp, grind =]
lemma msConvergesTo_iff {m : X → X → X → ℝ} {x : ℕ → X} {x₀ : X} :
    MsConvergesTo m x x₀ ↔ Tendsto (fun n ↦ msOffset m (x n) (x n) x₀) atTop (𝓝 0) := by
  unfold MsConvergesTo; rfl

/-- $\varepsilon$-$N$ characterization of `MsConvergesTo` in an $M_s$-metric space. -/
theorem IsMsMetric.msConvergesTo_iff_forall {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {x : ℕ → X} {x₀ : X} :
    MsConvergesTo m x x₀ ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, msOffset m (x n) (x n) x₀ < ε := by
  rw [msConvergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ (h ε hε).imp fun N hN n hn ↦ ?_,
    fun h ε hε ↦ (h ε hε).imp fun N hN n hn ↦ ?_⟩
  · have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm.offset_nonneg _ _ _)] at h1
    exact h1
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm.offset_nonneg _ _ _)]
    exact hN n hn

/-- Every constant sequence converges to its constant value. -/
theorem msConvergesTo_const (m : X → X → X → ℝ) (x₀ : X) :
    MsConvergesTo m (fun _ ↦ x₀) x₀ := by
  simp [msConvergesTo_iff]

/-- Shifting a convergent sequence preserves its $M_s$-limit. -/
theorem MsConvergesTo.shift {m : X → X → X → ℝ} {x : ℕ → X} {x₀ : X}
    (hx : MsConvergesTo m x x₀) (k : ℕ) :
    MsConvergesTo m (fun n ↦ x (n + k)) x₀ :=
  hx.comp (tendsto_add_atTop_nat k)

/-- Passing to a subsequence preserves $M_s$-limits. -/
theorem MsConvergesTo.subseq {m : X → X → X → ℝ} {x : ℕ → X} {x₀ : X}
    (hx : MsConvergesTo m x x₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    MsConvergesTo m (x ∘ φ) x₀ :=
  hx.comp hφ

/-- If $x_n \to x$ and $x_n \to y$ in an $M_s$-metric space, then `msOffset m x x y = 0`. -/
theorem IsMsMetric.offset_eq_zero_of_convergesTo {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {x : ℕ → X} {x₀ y₀ : X} (hx : MsConvergesTo m x x₀) (hy : MsConvergesTo m x y₀) :
    msOffset m x₀ x₀ y₀ = 0 := by
  have h0 : 0 ≤ msOffset m x₀ x₀ y₀ := hm.offset_nonneg x₀ x₀ y₀
  have hlim : Tendsto (fun n ↦ 2 * msOffset m (x n) (x n) x₀ + msOffset m (x n) (x n) y₀)
      atTop (𝓝 0) := by
    simpa using (hx.const_mul 2).add hy
  have hle : msOffset m x₀ x₀ y₀ ≤ 0 := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦ ?_
    have htri := hm.offset_triangle_two x₀ (x n) y₀
    rw [hm.offset_symm_self x₀ (x n)] at htri
    linarith
  linarith

/-- Uniqueness of $M_s$-limits when the two candidate limits share the same diagonal value. -/
theorem IsMsMetric.msConvergesTo_unique_of_self_eq {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {x : ℕ → X} {x₀ y₀ : X} (hx : MsConvergesTo m x x₀) (hy : MsConvergesTo m x y₀)
    (hdiag : m x₀ x₀ x₀ = m y₀ y₀ y₀) : x₀ = y₀ :=
  hm.eq_of_offset_eq_zero_of_self_eq (hm.offset_eq_zero_of_convergesTo hx hy) hdiag

/-- Uniqueness of limits satisfying the completeness oscillation condition
$\lim_{n\to\infty}(M_{s_{x_n,x_n,l}} - m_{s_{x_n,x_n,l}}) = 0$. -/
theorem IsMsMetric.msConvergesTo_unique {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {x : ℕ → X} {x₀ y₀ : X}
    (hx : MsConvergesTo m x x₀) (hy : MsConvergesTo m x y₀)
    (hx_osc : Tendsto (fun n ↦ msMax m (x n) (x n) x₀ - msMin m (x n) (x n) x₀) atTop (𝓝 0))
    (hy_osc : Tendsto (fun n ↦ msMax m (x n) (x n) y₀ - msMin m (x n) (x n) y₀) atTop (𝓝 0)) :
    x₀ = y₀ := by
  have htx : Tendsto (fun n ↦ m (x n) (x n) (x n)) atTop (𝓝 (m x₀ x₀ x₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [Real.norm_eq_abs, ← msMax_sub_msMin_self_left]
    exact hx_osc
  have hty : Tendsto (fun n ↦ m (x n) (x n) (x n)) atTop (𝓝 (m y₀ y₀ y₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [Real.norm_eq_abs, ← msMax_sub_msMin_self_left]
    exact hy_osc
  exact hm.msConvergesTo_unique_of_self_eq hx hy (tendsto_nhds_unique htx hty)

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ is $M_s$-Cauchy if both double limits
$\lim_{n,m \to \infty}(m_s(x_n,x_n,x_m) - m_{s_{x_n,x_n,x_m}})$ and
$\lim_{n,m \to \infty}(M_{s_{x_n,x_n,x_m}} - m_{s_{x_n,x_n,x_m}})$ exist and are finite
(Definition 3(2)). -/
def IsMsCauchySeq (m : X → X → X → ℝ) (x : ℕ → X) : Prop :=
  (∃ L₁ : ℝ, Tendsto (fun p : ℕ × ℕ ↦ msOffset m (x p.1) (x p.1) (x p.2)) atTop (𝓝 L₁)) ∧
    ∃ L₂ : ℝ, Tendsto
      (fun p : ℕ × ℕ ↦ msMax m (x p.1) (x p.1) (x p.2) - msMin m (x p.1) (x p.1) (x p.2))
      atTop (𝓝 L₂)

/-- Definitional unfolding of `IsMsCauchySeq`. -/
lemma isMsCauchySeq_def (m : X → X → X → ℝ) (x : ℕ → X) :
    IsMsCauchySeq m x =
      ((∃ L₁ : ℝ, Tendsto (fun p : ℕ × ℕ ↦ msOffset m (x p.1) (x p.1) (x p.2)) atTop (𝓝 L₁)) ∧
        ∃ L₂ : ℝ, Tendsto
          (fun p : ℕ × ℕ ↦ msMax m (x p.1) (x p.1) (x p.2) - msMin m (x p.1) (x p.1) (x p.2))
          atTop (𝓝 L₂)) := by
  unfold IsMsCauchySeq; rfl

/-- Unfolding characterization of `IsMsCauchySeq`. -/
@[simp, grind =]
lemma isMsCauchySeq_iff {m : X → X → X → ℝ} {x : ℕ → X} :
    IsMsCauchySeq m x ↔
      (∃ L₁ : ℝ, Tendsto (fun p : ℕ × ℕ ↦ msOffset m (x p.1) (x p.1) (x p.2)) atTop (𝓝 L₁)) ∧
        ∃ L₂ : ℝ, Tendsto
          (fun p : ℕ × ℕ ↦ msMax m (x p.1) (x p.1) (x p.2) - msMin m (x p.1) (x p.1) (x p.2))
          atTop (𝓝 L₂) := by
  unfold IsMsCauchySeq; rfl

/-- A sequence whose offset and diagonal-oscillation double limits both tend to $0$ is
$M_s$-Cauchy. -/
theorem IsMsCauchySeq.of_tendsto_zero {m : X → X → X → ℝ} {x : ℕ → X}
    (h₁ : Tendsto (fun p : ℕ × ℕ ↦ msOffset m (x p.1) (x p.1) (x p.2)) atTop (𝓝 0))
    (h₂ : Tendsto
      (fun p : ℕ × ℕ ↦ msMax m (x p.1) (x p.1) (x p.2) - msMin m (x p.1) (x p.1) (x p.2))
      atTop (𝓝 0)) :
    IsMsCauchySeq m x :=
  ⟨⟨0, h₁⟩, ⟨0, h₂⟩⟩

private lemma tendsto_diag_nat_atTop : Tendsto (fun n : ℕ ↦ (n, n)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun p ↦ ⟨max p.1 p.2, fun _ hn ↦
    ⟨le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn⟩⟩

/-- For any $M_s$-Cauchy sequence, the double limit of `msOffset` necessarily equals $0$. -/
theorem IsMsCauchySeq.tendsto_offset_zero {m : X → X → X → ℝ} {x : ℕ → X}
    (hx : IsMsCauchySeq m x) :
    Tendsto (fun p : ℕ × ℕ ↦ msOffset m (x p.1) (x p.1) (x p.2)) atTop (𝓝 0) := by
  rcases hx.1 with ⟨L₁, hL₁⟩
  have hcomp : Tendsto (fun n : ℕ ↦ msOffset m (x n) (x n) (x n)) atTop (𝓝 L₁) :=
    hL₁.comp tendsto_diag_nat_atTop
  simp only [msOffset_self] at hcomp
  have h0 : L₁ = 0 := tendsto_nhds_unique hcomp tendsto_const_nhds
  rwa [h0] at hL₁

/-- For any $M_s$-Cauchy sequence, the double limit of $M_{s_{x_n,x_n,x_m}} - m_{s_{x_n,x_n,x_m}}$
necessarily equals $0$. -/
theorem IsMsCauchySeq.tendsto_max_sub_min_zero {m : X → X → X → ℝ} {x : ℕ → X}
    (hx : IsMsCauchySeq m x) :
    Tendsto
      (fun p : ℕ × ℕ ↦ msMax m (x p.1) (x p.1) (x p.2) - msMin m (x p.1) (x p.1) (x p.2))
      atTop (𝓝 0) := by
  rcases hx.2 with ⟨L₂, hL₂⟩
  have hcomp : Tendsto
      (fun n : ℕ ↦ msMax m (x n) (x n) (x n) - msMin m (x n) (x n) (x n)) atTop (𝓝 L₂) :=
    hL₂.comp tendsto_diag_nat_atTop
  simp only [msMax_self, msMin_self, sub_self] at hcomp
  have h0 : L₂ = 0 := tendsto_nhds_unique hcomp tendsto_const_nhds
  rwa [h0] at hL₂

/-- Every constant sequence is $M_s$-Cauchy. -/
theorem isMsCauchySeq_const (m : X → X → X → ℝ) (x₀ : X) :
    IsMsCauchySeq m (fun _ ↦ x₀) :=
  IsMsCauchySeq.of_tendsto_zero (by simp) (by simp)

/-- An $M_s$-metric space $(X, m_s)$ is complete if every $M_s$-Cauchy sequence $\{x_n\}$
converges to a point $x_0$ such that both $\lim_{n\to\infty}(m_s(x_n,x_n,x_0) - m_{s_{x_n,x_n,x_0}})
= 0$ and $\lim_{n\to\infty}(M_{s_{x_n,x_n,x_0}} - m_{s_{x_n,x_n,x_0}}) = 0$ (Definition 3(3)). -/
def IsMsComplete (m : X → X → X → ℝ) : Prop :=
  ∀ x : ℕ → X, IsMsCauchySeq m x →
    ∃ x₀ : X, MsConvergesTo m x x₀ ∧
      Tendsto (fun n ↦ msMax m (x n) (x n) x₀ - msMin m (x n) (x n) x₀) atTop (𝓝 0)

/-- Definitional unfolding of `IsMsComplete`. -/
lemma isMsComplete_def (m : X → X → X → ℝ) :
    IsMsComplete m =
      (∀ x : ℕ → X, IsMsCauchySeq m x →
        ∃ x₀ : X, MsConvergesTo m x x₀ ∧
          Tendsto (fun n ↦ msMax m (x n) (x n) x₀ - msMin m (x n) (x n) x₀) atTop (𝓝 0)) := by
  unfold IsMsComplete; rfl

/-- Unfolding characterization of `IsMsComplete`. -/
@[simp, grind =]
lemma isMsComplete_iff {m : X → X → X → ℝ} :
    IsMsComplete m ↔
      ∀ x : ℕ → X, IsMsCauchySeq m x →
        ∃ x₀ : X, MsConvergesTo m x x₀ ∧
          Tendsto (fun n ↦ msMax m (x n) (x n) x₀ - msMin m (x n) (x n) x₀) atTop (𝓝 0) := by
  unfold IsMsComplete; rfl

/-- Completeness of `SMetric.fromMetricSum dist` induced by a complete metric space. -/
theorem isMsComplete_fromMetricSum [MetricSpace X] [CompleteSpace X] :
    IsMsComplete (SMetric.fromMetricSum (dist : X → X → ℝ)) := by
  intro x hx
  have hoff := hx.tendsto_offset_zero
  have hdist : Tendsto (fun p : ℕ × ℕ ↦ dist (x p.1) (x p.2)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun p : ℕ × ℕ ↦
        (1 / 2 : ℝ) * msOffset (SMetric.fromMetricSum (dist : X → X → ℝ)) (x p.1) (x p.1) (x p.2))
        atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
      hoff.const_mul (1 / 2 : ℝ)
    have heq : (fun p : ℕ × ℕ ↦
        (1 / 2 : ℝ) * msOffset (SMetric.fromMetricSum (dist : X → X → ℝ)) (x p.1) (x p.1) (x p.2)) =
        fun p : ℕ × ℕ ↦ dist (x p.1) (x p.2) := by
      ext p
      simp [msOffset_apply, msMin_apply, SMetric.fromMetricSum_apply]
      ring
    rw [heq, mul_zero] at hmul
    exact hmul
  have hcauchy : CauchySeq x := cauchySeq_iff_tendsto_dist_atTop_0.mpr hdist
  rcases CompleteSpace.complete hcauchy with ⟨x₀, hx₀⟩
  refine ⟨x₀, ?_, ?_⟩
  · rw [msConvergesTo_iff]
    have hlim : Tendsto (fun n ↦ 2 * dist (x n) x₀) atTop (𝓝 (2 * 0)) :=
      (tendsto_iff_dist_tendsto_zero.mp hx₀).const_mul 2
    have heq : (fun n ↦ msOffset (SMetric.fromMetricSum (dist : X → X → ℝ)) (x n) (x n) x₀) =
        fun n ↦ 2 * dist (x n) x₀ := by
      ext n
      simp [msOffset_apply, msMin_apply, SMetric.fromMetricSum_apply]
      ring
    rw [heq]
    rwa [mul_zero] at hlim
  · simp [msMax_apply, msMin_apply, SMetric.fromMetricSum_apply]

/-- Completeness of `SMetric.fromMetricMax dist` induced by a complete metric space. -/
theorem isMsComplete_fromMetricMax [MetricSpace X] [CompleteSpace X] :
    IsMsComplete (SMetric.fromMetricMax (dist : X → X → ℝ)) := by
  intro x hx
  have hoff := hx.tendsto_offset_zero
  have hdist : Tendsto (fun p : ℕ × ℕ ↦ dist (x p.1) (x p.2)) atTop (𝓝 0) := by
    have heq : (fun p : ℕ × ℕ ↦
        msOffset (SMetric.fromMetricMax (dist : X → X → ℝ)) (x p.1) (x p.1) (x p.2)) =
        fun p : ℕ × ℕ ↦ dist (x p.1) (x p.2) := by
      ext p
      simp [msOffset_apply, msMin_apply, SMetric.fromMetricMax_apply]
    rwa [heq] at hoff
  have hcauchy : CauchySeq x := cauchySeq_iff_tendsto_dist_atTop_0.mpr hdist
  rcases CompleteSpace.complete hcauchy with ⟨x₀, hx₀⟩
  refine ⟨x₀, ?_, ?_⟩
  · rw [msConvergesTo_iff]
    have heq : (fun n ↦ msOffset (SMetric.fromMetricMax (dist : X → X → ℝ)) (x n) (x n) x₀) =
        fun n ↦ dist (x n) x₀ := by
      ext n
      simp [msOffset_apply, msMin_apply, SMetric.fromMetricMax_apply]
    rw [heq]
    exact tendsto_iff_dist_tendsto_zero.mp hx₀
  · simp [msMax_apply, msMin_apply, SMetric.fromMetricMax_apply]

/-- Closed $M_s$-ball $B_s[x, \eta] = \{y \in X \mid m_s(x,x,y) - m_{s_{x,x,y}} \le \eta\}$
(Definition 3). -/
def msClosedBall (m : X → X → X → ℝ) (x : X) (η : ℝ) : Set X :=
  {y | msOffset m x x y ≤ η}

/-- Definitional unfolding of `msClosedBall`. -/
lemma msClosedBall_def (m : X → X → X → ℝ) (x : X) (η : ℝ) :
    msClosedBall m x η = {y | msOffset m x x y ≤ η} := by
  unfold msClosedBall; rfl

/-- Membership criterion for `msClosedBall`. -/
@[simp, grind =]
lemma mem_msClosedBall_iff {m : X → X → X → ℝ} {x y : X} {η : ℝ} :
    y ∈ msClosedBall m x η ↔ msOffset m x x y ≤ η := by
  unfold msClosedBall; rfl

/-- Open $M_s$-ball $B_s(x, \eta) = \{y \in X \mid m_s(x,x,y) - m_{s_{x,x,y}} < \eta\}$. -/
def msOpenBall (m : X → X → X → ℝ) (x : X) (η : ℝ) : Set X :=
  {y | msOffset m x x y < η}

/-- Definitional unfolding of `msOpenBall`. -/
lemma msOpenBall_def (m : X → X → X → ℝ) (x : X) (η : ℝ) :
    msOpenBall m x η = {y | msOffset m x x y < η} := by
  unfold msOpenBall; rfl

/-- Membership criterion for `msOpenBall`. -/
@[simp, grind =]
lemma mem_msOpenBall_iff {m : X → X → X → ℝ} {x y : X} {η : ℝ} :
    y ∈ msOpenBall m x η ↔ msOffset m x x y < η := by
  unfold msOpenBall; rfl

/-- The topology on $X$ generated by the family $\beta = \{B_s[x, \eta] : x \in X, \eta > 0\}$
(Definition 3). -/
@[instance_reducible]
def msTopology (m : X → X → X → ℝ) : TopologicalSpace X :=
  TopologicalSpace.generateFrom {B | ∃ (x : X) (η : ℝ), 0 < η ∧ B = msClosedBall m x η}

/-- Definitional unfolding of `msTopology`. -/
lemma msTopology_def (m : X → X → X → ℝ) :
    msTopology m =
      TopologicalSpace.generateFrom {B | ∃ (x : X) (η : ℝ), 0 < η ∧ B = msClosedBall m x η} := by
  unfold msTopology; rfl

/-- Every generating ball $B_s[x, \eta]$ with $\eta > 0$ is open in `msTopology m`. -/
theorem isOpen_msClosedBall_msTopology (m : X → X → X → ℝ) (x : X) {η : ℝ} (hη : 0 < η) :
    @IsOpen X (msTopology m) (msClosedBall m x η) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, η, hη, rfl⟩

end ConvergenceAndTopology

/-! ### Lemma 1.2: Sequential Continuity of the $M_s$-Offset -/

section SequentialContinuity

variable {X : Type*}

/-- Key inequality of Lemma 1.2: in any $M_s$-metric space,
$|(m_s(x,x,y) - m_{s_{x,x,y}}) - (m_s(x_0,x_0,y_0) - m_{s_{x_0,x_0,y_0}})|
\le 2\bigl[(m_s(x,x,x_0) - m_{s_{x,x,x_0}}) + (m_s(y,y,y_0) - m_{s_{y,y,y_0}})\bigr]$. -/
theorem IsMsMetric.abs_msOffset_sub_le {m : X → X → X → ℝ} (hm : IsMsMetric m)
    (x x₀ y y₀ : X) :
    |msOffset m x x y - msOffset m x₀ x₀ y₀| ≤
      2 * (msOffset m x x x₀ + msOffset m y y y₀) := by
  rw [abs_le]
  constructor
  · have htri := hm.offset_triangle_four x₀ y₀ x y
    rw [hm.offset_symm_self x₀ x, hm.offset_symm_self y₀ y] at htri
    linarith
  · have htri := hm.offset_triangle_four x y x₀ y₀
    linarith

/-- Sequential continuity of the $M_s$-offset (Lemma 1.2): if $x_n \to x_0$ and $y_n \to y_0$
in $(X, m_s)$, then $\lim_{n \to \infty}(m_s(x_n,x_n,y_n) - m_{s_{x_n,x_n,y_n}})
= m_s(x_0,x_0,y_0) - m_{s_{x_0,x_0,y_0}}$. -/
theorem IsMsMetric.tendsto_msOffset_of_convergesTo {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {x y : ℕ → X} {x₀ y₀ : X}
    (hx : MsConvergesTo m x x₀) (hy : MsConvergesTo m y y₀) :
    Tendsto (fun n ↦ msOffset m (x n) (x n) (y n)) atTop (𝓝 (msOffset m x₀ x₀ y₀)) := by
  have hsum : Tendsto (fun n ↦ 2 * (msOffset m (x n) (x n) x₀ + msOffset m (y n) (y n) y₀))
      atTop (𝓝 0) := by
    simpa using (hx.add hy).const_mul 2
  rw [Metric.tendsto_atTop] at hsum ⊢
  intro ε hε
  rcases hsum ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ 2 * (msOffset m (x n) (x n) x₀ + msOffset m (y n) (y n) y₀) :=
    mul_nonneg (by norm_num) (add_nonneg (hm.offset_nonneg _ _ _) (hm.offset_nonneg _ _ _))
  have hbnd : 2 * (msOffset m (x n) (x n) x₀ + msOffset m (y n) (y n) y₀) < ε := by
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h1
    exact h1
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hm.abs_msOffset_sub_le (x n) x₀ (y n) y₀) hbnd

end SequentialContinuity

end Papers.arxiv_1610_02582
