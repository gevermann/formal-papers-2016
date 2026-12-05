module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Mlaiki, N. Souayah, K. Abodayeh, T.
   Abdeljawad, "Contraction Principles in $M_s$-metric Spaces", arXiv:1610.02582 (v1),
   https://arxiv.org/abs/1610.02582. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See the companion README.md.
-/

public import Papers.arxiv_1610_02582.MsMetric

import Mathlib.Tactic

/-!
# Banach and Kannan Contraction Principles in $M_s$-Metric Spaces

This module formalizes Theorems 1 and 2 of N. Mlaiki, N. Souayah, K. Abodayeh, and T.
Abdeljawad, *Contraction Principles in $M_s$-metric Spaces* (`arXiv:1610.02582v1`), under
standard Lean axioms:

1. **Banach-type $M_s$-contraction principle** (Theorem 1):
   `IsMsContraction`, iterate contraction bounds, vanishing of $m_s(u, u, u)$ at fixed points
   (`IsMsMetric.fixedPt_self_eq_zero_of_contraction`), existence and uniqueness of a fixed point
   via closed $M_s$-ball invariance for a high iterate $F = T^{[n_0]}$ and sequential continuity
   of the $M_s$-offset (`IsMsMetric.existsUnique_fixedPt_of_contraction` and
   `IsMsMetric.existsUnique_isFixedPt_of_contraction`), plus a concrete witness on
   $(\mathbb{R}, S_{\mathrm{sum}})$ (`exists_nontrivial_msContraction_fixedPt`).
2. **Kannan-type $M_s$-contraction principle** (Theorem 2):
   `IsMsKannanContraction`, geometric decay of $m_s(x_n, x_n, x_{n+1})$ with ratio
   $\mu = \lambda / (1 - \lambda) < 1$, vanishing of $m_s(u, u, u)$ at fixed points
   (`IsMsMetric.fixedPt_self_eq_zero_of_kannanContraction`), existence and uniqueness of a fixed
   point (`IsMsMetric.existsUnique_fixedPt_of_kannanContraction` and
   `IsMsMetric.existsUnique_isFixedPt_of_kannanContraction`), plus a discontinuous Kannan
   contraction on $(\mathbb{R}, S_{\mathrm{sum}})$ that is not a Banach $M_s$-contraction for
   any $k \in [0, 1)$ (`exists_nontrivial_msKannanContraction_not_msContraction`).
-/

public section

namespace Papers.arxiv_1610_02582

open Filter Set PaperLib
open scoped Topology

/-! ### Banach-Type $M_s$-Contractions -/

section BanachContraction

variable {X : Type*}

/-- A self-map $T : X \to X$ is an $M_s$-contraction with constant $k \in [0, 1)$ if
$m_s(Tx, Tx, Ty) \le k \, m_s(x, x, y)$ for all $x, y \in X$. -/
def IsMsContraction {X : Type*} (m : X → X → X → ℝ) (T : X → X) (k : ℝ) : Prop :=
  0 ≤ k ∧ k < 1 ∧ ∀ x y : X, m (T x) (T x) (T y) ≤ k * m x x y

/-- Definitional unfolding of `IsMsContraction`. -/
lemma isMsContraction_def (m : X → X → X → ℝ) (T : X → X) (k : ℝ) :
    IsMsContraction m T k = (0 ≤ k ∧ k < 1 ∧ ∀ x y : X, m (T x) (T x) (T y) ≤ k * m x x y) := by
  unfold IsMsContraction; rfl

/-- Unfolding characterization of `IsMsContraction`. -/
@[simp, grind =]
lemma isMsContraction_iff {m : X → X → X → ℝ} {T : X → X} {k : ℝ} :
    IsMsContraction m T k ↔ 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, m (T x) (T x) (T y) ≤ k * m x x y := by
  unfold IsMsContraction; rfl

/-- Nonnegativity of the contraction constant $k$. -/
lemma IsMsContraction.nonneg {m : X → X → X → ℝ} {T : X → X} {k : ℝ}
    (hcont : IsMsContraction m T k) : 0 ≤ k :=
  hcont.1

/-- Strict upper bound $k < 1$ on the contraction constant. -/
lemma IsMsContraction.lt_one {m : X → X → X → ℝ} {T : X → X} {k : ℝ}
    (hcont : IsMsContraction m T k) : k < 1 :=
  hcont.2.1

/-- Contraction inequality $m_s(Tx, Tx, Ty) \le k \, m_s(x, x, y)$. -/
lemma IsMsContraction.bound {m : X → X → X → ℝ} {T : X → X} {k : ℝ}
    (hcont : IsMsContraction m T k) (x y : X) :
    m (T x) (T x) (T y) ≤ k * m x x y :=
  hcont.2.2 x y

/-- Iterated $M_s$-contraction inequality:
$m_s(T^{[n]} x, T^{[n]} x, T^{[n]} y) \le k^n \, m_s(x, x, y)$ for every $n \in \mathbb{N}$. -/
theorem IsMsContraction.iterate {m : X → X → X → ℝ} {T : X → X} {k : ℝ}
    (hcont : IsMsContraction m T k) (n : ℕ) (x y : X) :
    m (T^[n] x) (T^[n] x) (T^[n] y) ≤ k ^ n * m x x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc
      m (T (T^[n] x)) (T (T^[n] x)) (T (T^[n] y)) ≤ k * m (T^[n] x) (T^[n] x) (T^[n] y) :=
        hcont.bound _ _
      _ ≤ k * (k ^ n * m x x y) :=
        mul_le_mul_of_nonneg_left ih hcont.nonneg
      _ = k * k ^ n * m x x y := by
        ring

/-- Any fixed point $u$ of an $M_s$-contraction satisfies $m_s(u, u, u) = 0$. -/
theorem IsMsMetric.fixedPt_self_eq_zero_of_contraction {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {T : X → X} {k : ℝ} (hcont : IsMsContraction m T k)
    {u : X} (hu : Function.IsFixedPt T u) :
    m u u u = 0 := by
  have h0 : 0 ≤ m u u u := hm.nonneg u u u
  have hbnd : m u u u ≤ k * m u u u := by
    conv_lhs => rw [← hu.eq]
    exact hcont.bound u u
  nlinarith [hcont.lt_one]

private lemma msContraction_unique_fixedPt {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {T : X → X} {k : ℝ} (hcont : IsMsContraction m T k)
    {u v : X} (hu : Function.IsFixedPt T u) (hv : Function.IsFixedPt T v) :
    u = v := by
  have hu0 : m u u u = 0 := hm.fixedPt_self_eq_zero_of_contraction hcont hu
  have hv0 : m v v v = 0 := hm.fixedPt_self_eq_zero_of_contraction hcont hv
  have h0 : 0 ≤ m u u v := hm.nonneg u u v
  have hbnd : m u u v ≤ k * m u u v := by
    conv_lhs => rw [← hu.eq, ← hv.eq]
    exact hcont.bound u v
  have huv0 : m u u v = 0 := by nlinarith [hcont.lt_one]
  exact hm.eq_of_self_eq (hu0.trans hv0.symm) (hv0.trans huv0.symm)

private lemma exists_fixedPt_of_msContraction {m : X → X → X → ℝ} (hm : IsMsMetric m)
    (hcomp : IsMsComplete m) {T : X → X} {k : ℝ} (hcont : IsMsContraction m T k) (x₀ : X) :
    ∃ u : X, Function.IsFixedPt T u ∧ m u u u = 0 := by
  have hpow : Tendsto (fun n : ℕ ↦ k ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hcont.nonneg hcont.lt_one
  rw [Metric.tendsto_atTop] at hpow
  rcases hpow (1 / 16) (by norm_num) with ⟨n₀, hn₀⟩
  have hqn₀ : k ^ n₀ < 1 / 16 := by
    have h1 := hn₀ n₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hcont.nonneg n₀)] at h1
    exact h1
  set q : ℝ := k ^ n₀
  have hq_nonneg : 0 ≤ q := pow_nonneg hcont.nonneg n₀
  have hq_lt_one : q < 1 := by linarith
  set F : X → X := T^[n₀]
  set y : ℕ → X := fun i ↦ F^[i] x₀
  have hF_contr : IsMsContraction m F q :=
    ⟨hq_nonneg, hq_lt_one, fun a b ↦ hcont.iterate n₀ a b⟩
  have hstep_lim : Tendsto (fun i : ℕ ↦ m (y (i + 1)) (y (i + 1)) (y i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun i ↦ q ^ i * m (y 1) (y 1) (y 0)) ?_
      (fun i ↦ hm.nonneg _ _ _) (fun i ↦ ?_)
    · simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const (m (y 1) (y 1) (y 0))
    · have hy1 : y (i + 1) = F^[i] (y 1) := by
        dsimp only [y]
        rw [Function.iterate_one]
        exact Function.iterate_succ_apply F i x₀
      rw [hy1]
      exact hF_contr.iterate i (y 1) (y 0)
  have hdiag_lim : Tendsto (fun i : ℕ ↦ m (y i) (y i) (y i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun i ↦ q ^ i * m x₀ x₀ x₀) ?_
      (fun i ↦ hm.nonneg _ _ _) (fun i ↦ hF_contr.iterate i x₀ x₀)
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const (m x₀ x₀ x₀)
  have hy_cauchy : IsMsCauchySeq m y := by
    refine IsMsCauchySeq.of_tendsto_zero ?_ ?_
    · rw [Metric.tendsto_atTop] at hstep_lim hdiag_lim ⊢
      intro δ hδ
      let ε : ℝ := min (δ / 2) (1 / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
      have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      rcases hstep_lim (ε / 8) (by positivity) with ⟨N₁, hN₁⟩
      rcases hdiag_lim (ε / 4) (by positivity) with ⟨N₂, hN₂⟩
      let l : ℕ := max N₁ N₂
      have hstep_l : m (y (l + 1)) (y (l + 1)) (y l) < ε / 8 := by
        have h1 := hN₁ l (le_max_left _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm.nonneg _ _ _)] at h1
        exact h1
      have hdiag_l : m (y l) (y l) (y l) < ε / 4 := by
        have h1 := hN₂ l (le_max_right _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm.nonneg _ _ _)] at h1
        exact h1
      let η : ℝ := ε / 2 + m (y l) (y l) (y l)
      have hball_inv : ∀ z ∈ msClosedBall m (y l) η, F z ∈ msClosedBall m (y l) η := by
        intro z hz
        rw [mem_msClosedBall_iff, hm.offset_symm_self (y l) (F z), msOffset_apply]
        rw [mem_msClosedBall_iff, msOffset_apply] at hz
        have hm_z_yl : m (y l) (y l) z < ε := by
          have hmin_le := msMin_le_left m (y l) (y l) z
          dsimp only [η] at hz
          linarith
        have hFz_Fyl : m (F z) (F z) (F (y l)) ≤ (1 / 16) * ε := by
          calc
            m (F z) (F z) (F (y l)) ≤ q * m z z (y l) := hF_contr.bound z (y l)
            _ = q * m (y l) (y l) z := by rw [hm.symm_self z (y l)]
            _ ≤ (1 / 16) * ε :=
              mul_le_mul hqn₀.le hm_z_yl.le (hm.nonneg _ _ _) (by norm_num)
        have htri := hm.offset_triangle_two (F z) (F (y l)) (y l)
        rw [msOffset_apply, msOffset_apply, msOffset_apply] at htri
        have hoff1 : m (F z) (F z) (F (y l)) - msMin m (F z) (F z) (F (y l)) ≤
            m (F z) (F z) (F (y l)) := by
          linarith [msMin_nonneg m (fun a ↦ hm.nonneg a a a) (F z) (F z) (F (y l))]
        have hoff2 : m (F (y l)) (F (y l)) (y l) - msMin m (F (y l)) (F (y l)) (y l) ≤
            m (y (l + 1)) (y (l + 1)) (y l) := by
          have hFy : F (y l) = y (l + 1) := by
            simp only [y, ← Function.iterate_succ_apply']
          rw [hFy]
          linarith [msMin_nonneg m (fun a ↦ hm.nonneg a a a) (y (l + 1)) (y (l + 1)) (y l)]
        dsimp only [η]
        linarith [hm.nonneg (y l) (y l) (y l)]
      have hy_in_ball : ∀ r : ℕ, y (l + r) ∈ msClosedBall m (y l) η := by
        intro r
        induction r with
        | zero =>
          rw [Nat.add_zero, mem_msClosedBall_iff, msOffset_self]
          dsimp only [η]
          linarith [hm.nonneg (y l) (y l) (y l)]
        | succ r ih =>
          have hstep : y (l + (r + 1)) = F (y (l + r)) := by
            rw [← Nat.add_assoc]
            simp only [y, ← Function.iterate_succ_apply']
          rw [hstep]
          exact hball_inv _ ih
      have hyl_bound : ∀ p ≥ l, m (y l) (y l) (y p) < δ := by
        intro p hp
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
        have hb := hy_in_ball r
        rw [mem_msClosedBall_iff, msOffset_apply] at hb
        have hmin_le := msMin_le_left m (y l) (y l) (y (l + r))
        dsimp only [η] at hb
        linarith
      have hy_pair_bound : ∀ a b : ℕ, l ≤ a → l ≤ b → m (y a) (y a) (y b) < δ := by
        suffices hle : ∀ a b : ℕ, l ≤ a → a ≤ b → m (y a) (y a) (y b) < δ by
          intro a b ha hb
          rcases le_total a b with hab | hba
          · exact hle a b ha hab
          · rw [hm.symm_self]
            exact hle b a hb hba
        intro a b ha hab
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
        have hya : y (l + i) = F^[i] (y l) := by
          rw [Nat.add_comm]
          simp only [y, Function.iterate_add_apply]
        have hyb : y (l + i + j) = F^[i] (y (l + j)) := by
          have hidx : l + i + j = i + (l + j) := by omega
          rw [hidx]
          simp only [y, Function.iterate_add_apply]
        rw [hya, hyb]
        calc
          m (F^[i] (y l)) (F^[i] (y l)) (F^[i] (y (l + j))) ≤
              q ^ i * m (y l) (y l) (y (l + j)) := hF_contr.iterate i _ _
          _ ≤ 1 * m (y l) (y l) (y (l + j)) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hq_nonneg hq_lt_one.le) (hm.nonneg _ _ _)
          _ = m (y l) (y l) (y (l + j)) := one_mul _
          _ < δ := hyl_bound (l + j) (Nat.le_add_right l j)
      refine ⟨(l, l), fun p hp ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm.offset_nonneg _ _ _), msOffset_apply]
      have hmin_nonneg := msMin_nonneg m (fun a ↦ hm.nonneg a a a) (y p.1) (y p.1) (y p.2)
      linarith [hy_pair_bound p.1 p.2 hp.1 hp.2]
    · rw [Metric.tendsto_atTop] at hdiag_lim ⊢
      intro δ hδ
      rcases hdiag_lim δ hδ with ⟨N, hN⟩
      refine ⟨(N, N), fun p hp ↦ ?_⟩
      have h1 : m (y p.1) (y p.1) (y p.1) < δ := by
        have h := hN p.1 hp.1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm.nonneg _ _ _)] at h
        exact h
      have h2 : m (y p.2) (y p.2) (y p.2) < δ := by
        have h := hN p.2 hp.2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm.nonneg _ _ _)] at h
        exact h
      have hnonneg : 0 ≤ msMax m (y p.1) (y p.1) (y p.2) - msMin m (y p.1) (y p.1) (y p.2) :=
        sub_nonneg.mpr (msMin_le_msMax m (y p.1) (y p.1) (y p.2))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, msMax_self_left]
      have hmin_nonneg := msMin_nonneg m (fun a ↦ hm.nonneg a a a) (y p.1) (y p.1) (y p.2)
      have hmax_lt : max (m (y p.1) (y p.1) (y p.1)) (m (y p.2) (y p.2) (y p.2)) < δ :=
        max_lt h1 h2
      linarith
  rcases isMsComplete_iff.mp hcomp y hy_cauchy with ⟨u, hyu, hyu_osc⟩
  have hu_self : m u u u = 0 := by
    have hlim_u : Tendsto (fun i ↦ m (y i) (y i) (y i)) atTop (𝓝 (m u u u)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [Real.norm_eq_abs, ← msMax_sub_msMin_self_left]
      exact hyu_osc
    exact tendsto_nhds_unique hlim_u hdiag_lim
  have hmin_u : ∀ i : ℕ, msMin m (y i) (y i) u = 0 := by
    intro i
    rw [msMin_self_left, hu_self, min_eq_right (hm.nonneg _ _ _)]
  have hm_yu_lim : Tendsto (fun i ↦ m (y i) (y i) u) atTop (𝓝 0) := by
    have heq : (fun i ↦ m (y i) (y i) u) = fun i ↦ msOffset m (y i) (y i) u := by
      ext i
      rw [msOffset_apply, hmin_u, sub_zero]
    rw [heq]
    exact msConvergesTo_iff.mp hyu
  have hFy_Fu : MsConvergesTo m (fun i ↦ F (y i)) (F u) := by
    rw [msConvergesTo_iff]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun i ↦ q * m (y i) (y i) u) ?_
      (fun i ↦ hm.offset_nonneg _ _ _) (fun i ↦ ?_)
    · simpa using hm_yu_lim.const_mul q
    · rw [msOffset_apply]
      have hmin_nonneg := msMin_nonneg m (fun a ↦ hm.nonneg a a a) (F (y i)) (F (y i)) (F u)
      linarith [hF_contr.bound (y i) u]
  have hy_shift : MsConvergesTo m (fun i ↦ F (y i)) u := by
    have heq : (fun i ↦ F (y i)) = fun i ↦ y (i + 1) := by
      ext i
      simp only [y, ← Function.iterate_succ_apply']
    rw [heq]
    exact hyu.shift 1
  have hFu_off : msOffset m (F u) (F u) u = 0 := by
    have h1 := hm.tendsto_msOffset_of_convergesTo hFy_Fu hy_shift
    have h2 := hm.tendsto_msOffset_of_convergesTo hy_shift hy_shift
    rw [msOffset_self] at h2
    exact tendsto_nhds_unique h1 h2
  have hFu_self : m (F u) (F u) (F u) = 0 := by
    have h0 : 0 ≤ m (F u) (F u) (F u) := hm.nonneg _ _ _
    have hbnd : m (F u) (F u) (F u) ≤ q * m u u u := hF_contr.bound u u
    rw [hu_self, mul_zero] at hbnd
    linarith
  have hFu_eq : Function.IsFixedPt F u :=
    hm.eq_of_offset_eq_zero_of_self_eq hFu_off (hFu_self.trans hu_self.symm)
  have hFTu_eq : Function.IsFixedPt F (T u) := by
    rw [Function.IsFixedPt] at hFu_eq ⊢
    calc
      F (T u) = T^[n₀] (T u) := rfl
      _ = T^[n₀ + 1] u := (Function.iterate_succ_apply T n₀ u).symm
      _ = T (T^[n₀] u) := Function.iterate_succ_apply' T n₀ u
      _ = T (F u) := rfl
      _ = T u := by rw [hFu_eq]
  have hTu_eq : Function.IsFixedPt T u :=
    msContraction_unique_fixedPt hm hF_contr hFTu_eq hFu_eq
  exact ⟨u, hTu_eq, hu_self⟩

/-- Banach contraction principle in complete $M_s$-metric spaces: every $M_s$-contraction $T$
on a nonempty complete $M_s$-metric space $(X, m_s)$ has a unique fixed point $u \in X$, and
moreover $m_s(u, u, u) = 0$. -/
theorem IsMsMetric.existsUnique_fixedPt_of_contraction {m : X → X → X → ℝ} [Nonempty X]
    (hm : IsMsMetric m) (hcomp : IsMsComplete m)
    {T : X → X} {k : ℝ} (hcont : IsMsContraction m T k) :
    ∃! u : X, Function.IsFixedPt T u ∧ m u u u = 0 := by
  rcases exists_fixedPt_of_msContraction hm hcomp hcont (Classical.arbitrary X) with ⟨u, hu, hu0⟩
  exact ⟨u, ⟨hu, hu0⟩, fun v ⟨hv, _⟩ ↦ msContraction_unique_fixedPt hm hcont hv hu⟩

/-- Existence and uniqueness of a fixed point for an $M_s$-contraction on a nonempty complete
$M_s$-metric space. -/
theorem IsMsMetric.existsUnique_isFixedPt_of_contraction {m : X → X → X → ℝ} [Nonempty X]
    (hm : IsMsMetric m) (hcomp : IsMsComplete m)
    {T : X → X} {k : ℝ} (hcont : IsMsContraction m T k) :
    ∃! u : X, Function.IsFixedPt T u := by
  rcases hm.existsUnique_fixedPt_of_contraction hcomp hcont with ⟨u, ⟨hu, _⟩, huniq⟩
  exact ⟨u, hu, fun v hv ↦
    huniq v ⟨hv, hm.fixedPt_self_eq_zero_of_contraction hcont hv⟩⟩

/-- Concrete non-trivial witness on $(\mathbb{R}, S_{\mathrm{sum}})$: $T(x) = x / 2$ is an
$M_s$-contraction with constant $k = 1 / 2$ possessing a unique fixed point $u = 0$ with
$m_s(u, u, u) = 0$. -/
theorem exists_nontrivial_msContraction_fixedPt :
    ∃ (m : ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ) (k : ℝ),
      IsMsMetric m ∧ IsMsComplete m ∧ IsMsContraction m T k ∧
        (∃ x y : ℝ, x ≠ y ∧ m x x y ≠ 0) ∧
        (∃! u : ℝ, Function.IsFixedPt T u ∧ m u u u = 0) := by
  have hcontr : IsMsContraction (SMetric.fromMetricSum (dist : ℝ → ℝ → ℝ))
      (fun x : ℝ ↦ x / 2) (1 / 2) := by
    refine ⟨by norm_num, by norm_num, fun x y : ℝ ↦ ?_⟩
    rw [SMetric.fromMetricSum_self_eq, SMetric.fromMetricSum_self_eq, Real.dist_eq, Real.dist_eq]
    have habs : |x / 2 - y / 2| = (1 / 2 : ℝ) * |x - y| := by
      have heq : x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  refine ⟨SMetric.fromMetricSum (dist : ℝ → ℝ → ℝ), fun x : ℝ ↦ x / 2, 1 / 2,
    isMsMetric_fromMetricSum, isMsComplete_fromMetricSum, hcontr, ?_,
    isMsMetric_fromMetricSum.existsUnique_fixedPt_of_contraction
      isMsComplete_fromMetricSum hcontr⟩
  refine ⟨0, 1, zero_ne_one, ?_⟩
  rw [SMetric.fromMetricSum_self_eq]
  norm_num

end BanachContraction

/-! ### Kannan-Type $M_s$-Contractions -/

section KannanContraction

variable {X : Type*}

/-- A self-map $T : X \to X$ is a Kannan $M_s$-contraction with constant $\lambda \in [0, 1/2)$ if
$m_s(Tx, Tx, Ty) \le \lambda \bigl(m_s(x, x, Tx) + m_s(y, y, Ty)\bigr)$ for all $x, y \in X$. -/
def IsMsKannanContraction {X : Type*} (m : X → X → X → ℝ) (T : X → X) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ lam < 1 / 2 ∧ ∀ x y : X, m (T x) (T x) (T y) ≤ lam * (m x x (T x) + m y y (T y))

/-- Definitional unfolding of `IsMsKannanContraction`. -/
lemma isMsKannanContraction_def (m : X → X → X → ℝ) (T : X → X) (lam : ℝ) :
    IsMsKannanContraction m T lam =
      (0 ≤ lam ∧ lam < 1 / 2 ∧
        ∀ x y : X, m (T x) (T x) (T y) ≤ lam * (m x x (T x) + m y y (T y))) := by
  unfold IsMsKannanContraction; rfl

/-- Unfolding characterization of `IsMsKannanContraction`. -/
@[simp, grind =]
lemma isMsKannanContraction_iff {m : X → X → X → ℝ} {T : X → X} {lam : ℝ} :
    IsMsKannanContraction m T lam ↔
      0 ≤ lam ∧ lam < 1 / 2 ∧
        ∀ x y : X, m (T x) (T x) (T y) ≤ lam * (m x x (T x) + m y y (T y)) := by
  unfold IsMsKannanContraction; rfl

/-- Nonnegativity of the Kannan constant $\lambda$. -/
lemma IsMsKannanContraction.nonneg {m : X → X → X → ℝ} {T : X → X} {lam : ℝ}
    (hcont : IsMsKannanContraction m T lam) : 0 ≤ lam :=
  hcont.1

/-- Strict upper bound $\lambda < 1 / 2$ on the Kannan constant. -/
lemma IsMsKannanContraction.lt_half {m : X → X → X → ℝ} {T : X → X} {lam : ℝ}
    (hcont : IsMsKannanContraction m T lam) : lam < 1 / 2 :=
  hcont.2.1

/-- Kannan contraction inequality
$m_s(Tx, Tx, Ty) \le \lambda \bigl(m_s(x, x, Tx) + m_s(y, y, Ty)\bigr)$. -/
lemma IsMsKannanContraction.bound {m : X → X → X → ℝ} {T : X → X} {lam : ℝ}
    (hcont : IsMsKannanContraction m T lam) (x y : X) :
    m (T x) (T x) (T y) ≤ lam * (m x x (T x) + m y y (T y)) :=
  hcont.2.2 x y

/-- Any fixed point $u$ of a Kannan $M_s$-contraction satisfies $m_s(u, u, u) = 0$. -/
theorem IsMsMetric.fixedPt_self_eq_zero_of_kannanContraction {m : X → X → X → ℝ}
    (hm : IsMsMetric m) {T : X → X} {lam : ℝ} (hcont : IsMsKannanContraction m T lam)
    {u : X} (hu : Function.IsFixedPt T u) :
    m u u u = 0 := by
  have h0 : 0 ≤ m u u u := hm.nonneg u u u
  have hbnd : m u u u ≤ lam * (m u u u + m u u u) := by
    have hb := hcont.bound u u
    rwa [hu.eq] at hb
  nlinarith [hcont.lt_half]

private lemma msKannanContraction_unique_fixedPt {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {T : X → X} {lam : ℝ} (hcont : IsMsKannanContraction m T lam)
    {u v : X} (hu : Function.IsFixedPt T u) (hv : Function.IsFixedPt T v) :
    u = v := by
  have hu0 : m u u u = 0 := hm.fixedPt_self_eq_zero_of_kannanContraction hcont hu
  have hv0 : m v v v = 0 := hm.fixedPt_self_eq_zero_of_kannanContraction hcont hv
  have h0 : 0 ≤ m u u v := hm.nonneg u u v
  have hbnd : m u u v ≤ lam * (m u u u + m v v v) := by
    have hb := hcont.bound u v
    rwa [hu.eq, hv.eq] at hb
  rw [hu0, hv0, add_zero, mul_zero] at hbnd
  have huv0 : m u u v = 0 := le_antisymm hbnd h0
  exact hm.eq_of_self_eq (hu0.trans hv0.symm) (hv0.trans huv0.symm)

private lemma exists_fixedPt_of_msKannanContraction {m : X → X → X → ℝ} (hm : IsMsMetric m)
    (hcomp : IsMsComplete m) {T : X → X} {lam : ℝ} (hcont : IsMsKannanContraction m T lam)
    (x₀ : X) :
    ∃ u : X, Function.IsFixedPt T u ∧ m u u u = 0 := by
  set x : ℕ → X := fun n ↦ T^[n] x₀
  set d : ℕ → ℝ := fun n ↦ m (x n) (x n) (x (n + 1))
  have hd_nonneg : ∀ n : ℕ, 0 ≤ d n := fun n ↦ hm.nonneg _ _ _
  have h1_sub_pos : 0 < 1 - lam := by linarith [hcont.lt_half]
  set μ : ℝ := lam / (1 - lam)
  have hμ_nonneg : 0 ≤ μ := div_nonneg hcont.nonneg h1_sub_pos.le
  have hμ_lt_one : μ < 1 := by
    rw [div_lt_one h1_sub_pos]
    linarith [hcont.lt_half]
  have hd_step : ∀ n : ℕ, d (n + 1) ≤ μ * d n := by
    intro n
    have hx_succ : ∀ r : ℕ, T (x r) = x (r + 1) := fun r ↦ by
      simp only [x, ← Function.iterate_succ_apply']
    have hb : d (n + 1) ≤ lam * (d n + d (n + 1)) := by
      simpa only [d, hx_succ] using hcont.bound (x n) (x (n + 1))
    have hmul : (1 - lam) * d (n + 1) ≤ lam * d n := by linarith
    calc
      d (n + 1) = (lam * d n + (1 - lam) * d (n + 1) - lam * d n) / (1 - lam) := by
        field_simp [h1_sub_pos.ne']
        ring
      _ ≤ (lam * d n) / (1 - lam) :=
        div_le_div_of_nonneg_right (by linarith [hmul]) h1_sub_pos.le
      _ = μ * d n := by
        simp only [μ, div_mul_eq_mul_div]
  have hd_geom : ∀ n : ℕ, d n ≤ μ ^ n * d 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      calc
        d (n + 1) ≤ μ * d n := hd_step n
        _ ≤ μ * (μ ^ n * d 0) := mul_le_mul_of_nonneg_left ih hμ_nonneg
        _ = μ * μ ^ n * d 0 := by ring
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ μ ^ n * d 0) ?_ hd_nonneg hd_geom
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ_nonneg hμ_lt_one).mul_const (d 0)
  have hdiag_succ_le : ∀ n : ℕ, m (x (n + 1)) (x (n + 1)) (x (n + 1)) ≤ d n := by
    intro n
    have hx_succ : T (x n) = x (n + 1) := by
      simp only [x, ← Function.iterate_succ_apply']
    have hb : m (x (n + 1)) (x (n + 1)) (x (n + 1)) ≤ lam * (d n + d n) := by
      simpa only [d, hx_succ] using hcont.bound (x n) (x n)
    nlinarith [hcont.lt_half, hd_nonneg n]
  have hx_cauchy : IsMsCauchySeq m x := by
    refine IsMsCauchySeq.of_tendsto_zero ?_ ?_
    · rw [Metric.tendsto_atTop] at hd_lim ⊢
      intro ε hε
      rcases hd_lim ε hε with ⟨N, hN⟩
      refine ⟨(N + 1, N + 1), fun p hp ↦ ?_⟩
      rcases hp with ⟨hp1, hp2⟩
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.1 ≠ 0)
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.2 ≠ 0)
      have hda : d a < ε := by
        have h := hN a (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg a)] at h
        exact h
      have hdb : d b < ε := by
        have h := hN b (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg b)] at h
        exact h
      have hx_succ : ∀ r : ℕ, T (x r) = x (r + 1) := fun r ↦ by
        simp only [x, ← Function.iterate_succ_apply']
      have hpair : m (x (a + 1)) (x (a + 1)) (x (b + 1)) ≤ lam * (d a + d b) := by
        simpa only [d, hx_succ] using hcont.bound (x a) (x b)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm.offset_nonneg _ _ _), msOffset_apply, ha, hb]
      have hmin_nonneg := msMin_nonneg m (fun z ↦ hm.nonneg z z z)
        (x (a + 1)) (x (a + 1)) (x (b + 1))
      nlinarith [hcont.nonneg, hcont.lt_half, hd_nonneg a, hd_nonneg b]
    · rw [Metric.tendsto_atTop] at hd_lim ⊢
      intro ε hε
      rcases hd_lim ε hε with ⟨N, hN⟩
      refine ⟨(N + 1, N + 1), fun p hp ↦ ?_⟩
      rcases hp with ⟨hp1, hp2⟩
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.1 ≠ 0)
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.2 ≠ 0)
      have hda : d a < ε := by
        have h := hN a (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg a)] at h
        exact h
      have hdb : d b < ε := by
        have h := hN b (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg b)] at h
        exact h
      have hnonneg : 0 ≤ msMax m (x p.1) (x p.1) (x p.2) - msMin m (x p.1) (x p.1) (x p.2) :=
        sub_nonneg.mpr (msMin_le_msMax m (x p.1) (x p.1) (x p.2))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, msMax_self_left, ha, hb]
      have hmin_nonneg := msMin_nonneg m (fun z ↦ hm.nonneg z z z)
        (x (a + 1)) (x (a + 1)) (x (b + 1))
      have hmax_lt : max (m (x (a + 1)) (x (a + 1)) (x (a + 1)))
          (m (x (b + 1)) (x (b + 1)) (x (b + 1))) < ε :=
        max_lt (lt_of_le_of_lt (hdiag_succ_le a) hda) (lt_of_le_of_lt (hdiag_succ_le b) hdb)
      linarith
  rcases isMsComplete_iff.mp hcomp x hx_cauchy with ⟨u, hxu, hxu_osc⟩
  have hdiag_lim : Tendsto (fun n : ℕ ↦ m (x n) (x n) (x n)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ m (x (n + 1)) (x (n + 1)) (x (n + 1))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd_lim
        (fun n ↦ hm.nonneg _ _ _) hdiag_succ_le
    exact (tendsto_add_atTop_iff_nat (f := fun n ↦ m (x n) (x n) (x n)) 1).mp hshift
  have hu_self : m u u u = 0 := by
    have hlim_u : Tendsto (fun n ↦ m (x n) (x n) (x n)) atTop (𝓝 (m u u u)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [Real.norm_eq_abs, ← msMax_sub_msMin_self_left]
      exact hxu_osc
    exact tendsto_nhds_unique hlim_u hdiag_lim
  have hmin_Tu_u : msMin m (T u) (T u) u = 0 := by
    rw [msMin_self_left, hu_self, min_eq_right (hm.nonneg _ _ _)]
  have hTu_u_le : m (T u) (T u) u ≤ 2 * lam * m u u (T u) := by
    have hlim_rhs : Tendsto
        (fun n : ℕ ↦ 2 * (lam * (m u u (T u) + d n)) + msOffset m (x (n + 1)) (x (n + 1)) u)
        atTop (𝓝 (2 * (lam * (m u u (T u) + 0)) + 0)) :=
      (((tendsto_const_nhds.add hd_lim).const_mul lam).const_mul 2).add
        (msConvergesTo_iff.mp (hxu.shift 1))
    have hle_seq : ∀ n : ℕ, m (T u) (T u) u ≤
        2 * (lam * (m u u (T u) + d n)) + msOffset m (x (n + 1)) (x (n + 1)) u := by
      intro n
      have htri := hm.offset_triangle_two (T u) (x (n + 1)) u
      rw [msOffset_apply, hmin_Tu_u, sub_zero] at htri
      have hx_succ : x (n + 1) = T (x n) := by
        simp only [x, ← Function.iterate_succ_apply']
      have hbnd : msOffset m (T u) (T u) (x (n + 1)) ≤ lam * (m u u (T u) + d n) := by
        rw [msOffset_apply, hx_succ]
        have hmin_nonneg := msMin_nonneg m (fun z ↦ hm.nonneg z z z) (T u) (T u) (T (x n))
        have hb := hcont.bound u (x n)
        have hd_eq : m (x n) (x n) (T (x n)) = d n := by
          dsimp only [d]
          rw [hx_succ]
        rw [hd_eq] at hb
        linarith
      linarith
    have hlim_le := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_rhs hle_seq
    linarith
  have hu_Tu_zero : m u u (T u) = 0 := by
    have h0 : 0 ≤ m u u (T u) := hm.nonneg u u (T u)
    have hsym : m (T u) (T u) u = m u u (T u) := hm.symm_self (T u) u
    nlinarith [hcont.lt_half]
  have hTu_self : m (T u) (T u) (T u) = 0 := by
    have h0 : 0 ≤ m (T u) (T u) (T u) := hm.nonneg _ _ _
    have hb := hcont.bound u u
    rw [hu_Tu_zero, add_zero, mul_zero] at hb
    linarith
  have hTu_eq : Function.IsFixedPt T u :=
    hm.eq_of_self_eq (hTu_self.trans hu_self.symm)
      (hu_self.trans ((hm.symm_self (T u) u).trans hu_Tu_zero).symm)
  exact ⟨u, hTu_eq, hu_self⟩

/-- Kannan contraction principle in complete $M_s$-metric spaces: every Kannan $M_s$-contraction
$T$ on a nonempty complete $M_s$-metric space $(X, m_s)$ has a unique fixed point $u \in X$, and
moreover $m_s(u, u, u) = 0$. -/
theorem IsMsMetric.existsUnique_fixedPt_of_kannanContraction {m : X → X → X → ℝ} [Nonempty X]
    (hm : IsMsMetric m) (hcomp : IsMsComplete m)
    {T : X → X} {lam : ℝ} (hcont : IsMsKannanContraction m T lam) :
    ∃! u : X, Function.IsFixedPt T u ∧ m u u u = 0 := by
  rcases exists_fixedPt_of_msKannanContraction hm hcomp hcont (Classical.arbitrary X) with
    ⟨u, hu, hu0⟩
  exact ⟨u, ⟨hu, hu0⟩, fun v ⟨hv, _⟩ ↦ msKannanContraction_unique_fixedPt hm hcont hv hu⟩

/-- Existence and uniqueness of a fixed point for a Kannan $M_s$-contraction on a nonempty
complete $M_s$-metric space. -/
theorem IsMsMetric.existsUnique_isFixedPt_of_kannanContraction {m : X → X → X → ℝ} [Nonempty X]
    (hm : IsMsMetric m) (hcomp : IsMsComplete m)
    {T : X → X} {lam : ℝ} (hcont : IsMsKannanContraction m T lam) :
    ∃! u : X, Function.IsFixedPt T u := by
  rcases hm.existsUnique_fixedPt_of_kannanContraction hcomp hcont with ⟨u, ⟨hu, _⟩, huniq⟩
  exact ⟨u, hu, fun v hv ↦
    huniq v ⟨hv, hm.fixedPt_self_eq_zero_of_kannanContraction hcont hv⟩⟩

/-- Concrete non-trivial witness on $(\mathbb{R}, S_{\mathrm{sum}})$ separating Kannan
$M_s$-contractions from Banach $M_s$-contractions: the discontinuous step map
$T(x) = \text{if } x \le 1 \text{ then } 0 \text{ else } 1 / 4$ is a Kannan $M_s$-contraction
with $\lambda = 1 / 3$ (having unique fixed point $u = 0$), yet fails `IsMsContraction` for
every $k \in \mathbb{R}$. -/
theorem exists_nontrivial_msKannanContraction_not_msContraction :
    ∃ (m : ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ) (lam : ℝ),
      IsMsMetric m ∧ IsMsComplete m ∧ IsMsKannanContraction m T lam ∧
        (∀ k : ℝ, ¬ IsMsContraction m T k) ∧
        (∃! u : ℝ, Function.IsFixedPt T u ∧ m u u u = 0) := by
  let m : ℝ → ℝ → ℝ → ℝ := SMetric.fromMetricSum (dist : ℝ → ℝ → ℝ)
  let T : ℝ → ℝ := fun x ↦ if x ≤ 1 then 0 else 1 / 4
  have hkannan : IsMsKannanContraction m T (1 / 3) := by
    refine ⟨by norm_num, by norm_num, fun x y : ℝ ↦ ?_⟩
    simp only [m, T, SMetric.fromMetricSum_self_eq, Real.dist_eq]
    by_cases hx : x ≤ 1 <;> by_cases hy : y ≤ 1 <;> simp only [hx, hy, ↓reduceIte]
    · norm_num
      positivity
    · have habs1 : |(0 : ℝ) - 1 / 4| = 1 / 4 := by norm_num
      have habs2 : |y - 1 / 4| = y - 1 / 4 := abs_of_pos (by linarith)
      have h0x : 0 ≤ |x - 0| := abs_nonneg _
      rw [habs1, habs2]
      linarith
    · have habs1 : |(1 / 4 : ℝ) - 0| = 1 / 4 := by norm_num
      have habs2 : |x - 1 / 4| = x - 1 / 4 := abs_of_pos (by linarith)
      have h0y : 0 ≤ |y - 0| := abs_nonneg _
      rw [habs1, habs2]
      linarith
    · norm_num
      positivity
  refine ⟨m, T, 1 / 3, isMsMetric_fromMetricSum, isMsComplete_fromMetricSum, hkannan, ?_,
    isMsMetric_fromMetricSum.existsUnique_fixedPt_of_kannanContraction
      isMsComplete_fromMetricSum hkannan⟩
  intro k hk
  rcases le_or_gt k 0 with hk0 | hk0
  · have hb := hk.bound 0 2
    simp only [m, T, SMetric.fromMetricSum_self_eq, Real.dist_eq] at hb
    norm_num at hb
    linarith
  · set y : ℝ := 1 + (1 - k) / (8 * k)
    have h1_lt_y : 1 < y := by
      have hpos : 0 < (1 - k) / (8 * k) := div_pos (by linarith [hk.lt_one]) (by linarith)
      linarith
    have hb := hk.bound 1 y
    have hnot : ¬ y ≤ 1 := not_le.mpr h1_lt_y
    simp only [m, T, le_refl, ↓reduceIte, hnot, SMetric.fromMetricSum_self_eq, Real.dist_eq] at hb
    have habs1 : |(0 : ℝ) - 1 / 4| = 1 / 4 := by norm_num
    have habs2 : |1 - y| = (1 - k) / (8 * k) := by
      have heq : 1 - y = -((1 - k) / (8 * k)) := by simp only [y]; ring
      rw [heq, abs_neg, abs_of_pos (div_pos (by linarith [hk.lt_one]) (by linarith))]
    rw [habs1, habs2] at hb
    have hprod : k * (2 * ((1 - k) / (8 * k))) = (1 - k) / 4 := by
      field_simp [hk0.ne']
      ring
    linarith [hk.nonneg]

end KannanContraction

end Papers.arxiv_1610_02582
