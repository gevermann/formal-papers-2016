module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Mlaiki, N. Souayah, K. Abodayeh, T.
   Abdeljawad, "Contraction Principles in $M_s$-metric Spaces", arXiv:1610.02582 (v1),
   https://arxiv.org/abs/1610.02582. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See the companion README.md.
-/

public import Papers.arxiv_1610_02582.LinearContractions

import Mathlib.Tactic

/-!
# Control-Function Contraction Principle in Complete $M_s$-Metric Spaces (Theorem 3)

This module formalizes Theorem 3 of N. Mlaiki, N. Souayah, K. Abodayeh, and T. Abdeljawad,
*Contraction Principles in $M_s$-metric Spaces*, under standard Lean axioms:

1. **Control functions** (`IsMsControlFun`):
   Functions $\phi : \mathbb{R} \to \mathbb{R}$ mapping $[0, \infty)$ into $[0, \infty)$ that are
   continuous and monotone non-decreasing on $[0, \infty)$ with $\phi^{-1}(\{0\}) \cap [0, \infty)
   = \{0\}$ and $\phi(t) > 0$ for all $t > 0$, together with their monotone descent limit lemma
   (`IsMsControlFun.antitone_and_tendsto_zero_of_le_sub`).
2. **$\phi$-Contractions** (`IsMsPhiContraction`):
   Self-mappings $T : X \to X$ satisfying $m_s(Tx, Ty, Tz) \le m_s(x, y, z) - \phi(m_s(x, y, z))$
   for all $x, y, z \in X$.
3. **Fixed point existence and uniqueness** (Theorem 3):
   Vanishing diagonal self-distance at fixed points
   (`IsMsMetric.fixedPt_self_eq_zero_of_phiContraction`), uniqueness of fixed points
   (`IsMsMetric.eq_of_isFixedPt_of_phiContraction`), and existence and uniqueness of fixed points
   in complete $M_s$-metric spaces (`IsMsMetric.existsUnique_fixedPt_of_phiContraction` and
   `IsMsMetric.existsUnique_fixedPt_and_self_eq_zero_of_phiContraction`).
4. **Separating nonlinear witness** (`exists_nontrivial_msPhiContraction_not_msContraction`):
   On $[0, \infty)$ equipped with the metric-max $M_s$-metric
   $m_s(x, y, z) = \max\{|x - z|, |y - z|\}$, the map $T(x) = x / (1 + x)$ is a
   $\phi$-contraction with $\phi(t) = t^2 / (1 + t)$ that fails the linear $M_s$-contraction
   condition for every $k \in \mathbb{R}$.
-/

public section

namespace Papers.arxiv_1610_02582

open Filter Set PaperLib
open scoped Topology

/-! ### Control Functions and Monotone Descent -/

section ControlFunction

/-- A control function $\phi : \mathbb{R} \to \mathbb{R}$ for $M_s$-contractions:
nonnegative, continuous, and monotone non-decreasing on $[0, \infty)$, vanishing on $[0, \infty)$
only at $0$, and strictly positive on $(0, \infty)$. -/
def IsMsControlFun (φ : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → 0 ≤ φ t) ∧
    ContinuousOn φ (Set.Ici 0) ∧
    MonotoneOn φ (Set.Ici 0) ∧
    (∀ t, 0 ≤ t → (φ t = 0 ↔ t = 0)) ∧
    ∀ t, 0 < t → 0 < φ t

/-- Definitional unfolding of `IsMsControlFun`. -/
lemma isMsControlFun_def (φ : ℝ → ℝ) :
    IsMsControlFun φ =
      ((∀ t, 0 ≤ t → 0 ≤ φ t) ∧
        ContinuousOn φ (Set.Ici 0) ∧
        MonotoneOn φ (Set.Ici 0) ∧
        (∀ t, 0 ≤ t → (φ t = 0 ↔ t = 0)) ∧
        ∀ t, 0 < t → 0 < φ t) := by
  unfold IsMsControlFun; rfl

/-- Unfolding characterization of `IsMsControlFun`. -/
@[simp, grind =]
lemma isMsControlFun_iff {φ : ℝ → ℝ} :
    IsMsControlFun φ ↔
      (∀ t, 0 ≤ t → 0 ≤ φ t) ∧
        ContinuousOn φ (Set.Ici 0) ∧
        MonotoneOn φ (Set.Ici 0) ∧
        (∀ t, 0 ≤ t → (φ t = 0 ↔ t = 0)) ∧
        ∀ t, 0 < t → 0 < φ t := by
  unfold IsMsControlFun; rfl

/-- Nonnegativity of a control function on $[0, \infty)$. -/
lemma IsMsControlFun.nonneg {φ : ℝ → ℝ} (hφ : IsMsControlFun φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ φ t :=
  hφ.1 t ht

/-- Continuity of a control function on $[0, \infty)$. -/
lemma IsMsControlFun.continuousOn {φ : ℝ → ℝ} (hφ : IsMsControlFun φ) :
    ContinuousOn φ (Set.Ici 0) :=
  hφ.2.1

/-- Monotonicity of a control function on $[0, \infty)$. -/
lemma IsMsControlFun.monotoneOn {φ : ℝ → ℝ} (hφ : IsMsControlFun φ) :
    MonotoneOn φ (Set.Ici 0) :=
  hφ.2.2.1

/-- Zero-characterization of a control function on $[0, \infty)$. -/
lemma IsMsControlFun.eq_zero_iff {φ : ℝ → ℝ} (hφ : IsMsControlFun φ) {t : ℝ} (ht : 0 ≤ t) :
    φ t = 0 ↔ t = 0 :=
  hφ.2.2.2.1 t ht

/-- A control function vanishes at $0$. -/
lemma IsMsControlFun.map_zero {φ : ℝ → ℝ} (hφ : IsMsControlFun φ) :
    φ 0 = 0 :=
  (hφ.eq_zero_iff le_rfl).mpr rfl

/-- Strict positivity of a control function on $(0, \infty)$. -/
lemma IsMsControlFun.pos_of_pos {φ : ℝ → ℝ} (hφ : IsMsControlFun φ) {t : ℝ} (ht : 0 < t) :
    0 < φ t :=
  hφ.2.2.2.2 t ht

/-- If $t - \phi(t) \ge 0$, then $\phi(t) \le t$. -/
lemma IsMsControlFun.le_self_of_sub_nonneg {φ : ℝ → ℝ} (_hφ : IsMsControlFun φ) {t : ℝ}
    (_ht : 0 ≤ t) (hsub : 0 ≤ t - φ t) :
    φ t ≤ t :=
  sub_nonneg.mp hsub

/-- Any nonnegative real sequence $(a_n)_{n \in \mathbb{N}}$ satisfying
$a_{n+1} \le a_n - \phi(a_n)$ for a control function $\phi$ is antitone and converges to $0$. -/
theorem IsMsControlFun.antitone_and_tendsto_zero_of_le_sub {φ : ℝ → ℝ} (hφ : IsMsControlFun φ)
    {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hstep : ∀ n, a (n + 1) ≤ a n - φ (a n)) :
    Antitone a ∧ Tendsto a atTop (𝓝 0) := by
  have hant : Antitone a := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have h1 := hstep n
    have h2 := hφ.nonneg (ha0 n)
    linarith
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact ha0 n⟩
  have hlim : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf hant hbdd
  set r : ℝ := ⨅ n, a n
  have hr0 : 0 ≤ r := le_ciInf ha0
  have hφ_cont : ContinuousWithinAt φ (Set.Ici 0) r := hφ.continuousOn r hr0
  have hφ_lim : Tendsto (fun n ↦ φ (a n)) atTop (𝓝 (φ r)) :=
    hφ_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Filter.Eventually.of_forall fun n ↦ ha0 n))
  have hshift : Tendsto (fun n ↦ a (n + 1)) atTop (𝓝 r) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hle : r ≤ r - φ r :=
    le_of_tendsto_of_tendsto' hshift (hlim.sub hφ_lim) hstep
  have hφr0 : φ r = 0 := le_antisymm (by linarith) (hφ.nonneg hr0)
  have hr_eq : r = 0 := (hφ.eq_zero_iff hr0).mp hφr0
  rw [hr_eq] at hlim
  exact ⟨hant, hlim⟩

end ControlFunction

/-! ### $\phi$-Contractions and Linear $M_s$-Contractions -/

section ContractionDefs

variable {X : Type*}

/-- A self-mapping $T : X \to X$ is a $\phi$-contraction on $(X, m_s)$ if $\phi$ is a control
function and $m_s(Tx, Ty, Tz) \le m_s(x, y, z) - \phi(m_s(x, y, z))$ for all $x, y, z \in X$. -/
def IsMsPhiContraction {X : Type*} (m : X → X → X → ℝ) (T : X → X) (φ : ℝ → ℝ) : Prop :=
  IsMsControlFun φ ∧ ∀ x y z : X, m (T x) (T y) (T z) ≤ m x y z - φ (m x y z)

/-- Definitional unfolding of `IsMsPhiContraction`. -/
lemma isMsPhiContraction_def (m : X → X → X → ℝ) (T : X → X) (φ : ℝ → ℝ) :
    IsMsPhiContraction m T φ =
      (IsMsControlFun φ ∧ ∀ x y z : X, m (T x) (T y) (T z) ≤ m x y z - φ (m x y z)) := by
  unfold IsMsPhiContraction; rfl

/-- Unfolding characterization of `IsMsPhiContraction`. -/
@[simp, grind =]
lemma isMsPhiContraction_iff {m : X → X → X → ℝ} {T : X → X} {φ : ℝ → ℝ} :
    IsMsPhiContraction m T φ ↔
      IsMsControlFun φ ∧ ∀ x y z : X, m (T x) (T y) (T z) ≤ m x y z - φ (m x y z) := by
  unfold IsMsPhiContraction; rfl

/-- The control function witness of an `IsMsPhiContraction`. -/
lemma IsMsPhiContraction.controlFun {m : X → X → X → ℝ} {T : X → X} {φ : ℝ → ℝ}
    (h : IsMsPhiContraction m T φ) :
    IsMsControlFun φ :=
  h.1

/-- Pointwise $\phi$-contraction bound $m_s(Tx, Ty, Tz) \le m_s(x, y, z) - \phi(m_s(x, y, z))$. -/
lemma IsMsPhiContraction.bound {m : X → X → X → ℝ} {T : X → X} {φ : ℝ → ℝ}
    (h : IsMsPhiContraction m T φ) (x y z : X) :
    m (T x) (T y) (T z) ≤ m x y z - φ (m x y z) :=
  h.2 x y z

/-- Every $\phi$-contraction on an $M_s$-metric space is nonexpansive:
$m_s(Tx, Ty, Tz) \le m_s(x, y, z)$. -/
lemma IsMsPhiContraction.nonexpansive {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {T : X → X} {φ : ℝ → ℝ} (h : IsMsPhiContraction m T φ) (x y z : X) :
    m (T x) (T y) (T z) ≤ m x y z := by
  have hb := h.bound x y z
  have hnn := h.controlFun.nonneg (hm.nonneg x y z)
  linarith

end ContractionDefs

/-! ### Theorem 3: Fixed Point Existence and Uniqueness for $\phi$-Contractions -/

section TheoremTwoThree

variable {X : Type*}

/-- Any fixed point $u$ of a $\phi$-contraction satisfies $m_s(u, u, u) = 0$. -/
theorem IsMsMetric.fixedPt_self_eq_zero_of_phiContraction {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {T : X → X} {φ : ℝ → ℝ} (hcont : IsMsPhiContraction m T φ)
    {u : X} (hu : Function.IsFixedPt T u) :
    m u u u = 0 := by
  have hb := hcont.bound u u u
  rw [hu.eq] at hb
  have hφ0 : φ (m u u u) = 0 :=
    le_antisymm (by linarith) (hcont.controlFun.nonneg (hm.nonneg u u u))
  exact (hcont.controlFun.eq_zero_iff (hm.nonneg u u u)).mp hφ0

/-- A $\phi$-contraction on an $M_s$-metric space has at most one fixed point. -/
theorem IsMsMetric.eq_of_isFixedPt_of_phiContraction {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {T : X → X} {φ : ℝ → ℝ} (hcont : IsMsPhiContraction m T φ)
    {u v : X} (hu : Function.IsFixedPt T u) (hv : Function.IsFixedPt T v) :
    u = v := by
  have hb := hcont.bound u u v
  rw [hu.eq, hv.eq] at hb
  have hφ0 : φ (m u u v) = 0 :=
    le_antisymm (by linarith) (hcont.controlFun.nonneg (hm.nonneg u u v))
  have huv : m u u v = 0 := (hcont.controlFun.eq_zero_iff (hm.nonneg u u v)).mp hφ0
  have huu : m u u u = 0 := hm.fixedPt_self_eq_zero_of_phiContraction hcont hu
  have hvv : m v v v = 0 := hm.fixedPt_self_eq_zero_of_phiContraction hcont hv
  exact hm.eq_of_self_eq (huu.trans hvv.symm) (hvv.trans huv.symm)

private lemma msOffset_le_self {m : X → X → X → ℝ} (hm : IsMsMetric m) (x y z : X) :
    msOffset m x y z ≤ m x y z := by
  rw [msOffset_apply]
  have hmin := msMin_nonneg m (fun w ↦ hm.nonneg w w w) x y z
  linarith

private lemma self_le_msOffset_add_diag (m : X → X → X → ℝ) (x y : X) :
    m x x y ≤ msOffset m x x y + m x x x := by
  rw [msOffset_apply]
  have hmin := msMin_le_left m x x y
  linarith

private lemma phiContraction_iterate_self_tendsto {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {T : X → X} {φ : ℝ → ℝ} (hcont : IsMsPhiContraction m T φ) (x₀ : X) :
    Tendsto (fun n ↦ m (T^[n] x₀) (T^[n] x₀) (T^[n] x₀)) atTop (𝓝 0) :=
  (hcont.controlFun.antitone_and_tendsto_zero_of_le_sub
    (fun n ↦ hm.nonneg _ _ _)
    (fun n ↦ by
      simpa only [Function.iterate_succ_apply'] using
        hcont.bound (T^[n] x₀) (T^[n] x₀) (T^[n] x₀))).2

private lemma phiContraction_iterate_step_tendsto {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {T : X → X} {φ : ℝ → ℝ} (hcont : IsMsPhiContraction m T φ) (x₀ : X) :
    Tendsto (fun n ↦ m (T^[n + 1] x₀) (T^[n + 1] x₀) (T^[n] x₀)) atTop (𝓝 0) :=
  (hcont.controlFun.antitone_and_tendsto_zero_of_le_sub
    (fun n ↦ hm.nonneg _ _ _)
    (fun n ↦ by
      simpa only [Function.iterate_succ_apply'] using
        hcont.bound (T^[n + 1] x₀) (T^[n + 1] x₀) (T^[n] x₀))).2

private lemma phiContraction_iterate_double_tendsto {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {T : X → X} {φ : ℝ → ℝ} (hcont : IsMsPhiContraction m T φ) (x₀ : X) :
    Tendsto (fun p : ℕ × ℕ ↦ m (T^[p.1] x₀) (T^[p.1] x₀) (T^[p.2] x₀)) atTop (𝓝 0) := by
  let x : ℕ → X := fun n ↦ T^[n] x₀
  have hdiag : Tendsto (fun n ↦ m (x n) (x n) (x n)) atTop (𝓝 0) :=
    phiContraction_iterate_self_tendsto hm hcont x₀
  have hstep : Tendsto (fun n ↦ m (x (n + 1)) (x (n + 1)) (x n)) atTop (𝓝 0) :=
    phiContraction_iterate_step_tendsto hm hcont x₀
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  have hdiag_lt : ∃ N₀ : ℕ, ∀ n ≥ N₀, m (x n) (x n) (x n) < ε := by
    rcases (Metric.tendsto_atTop.mp hdiag) ε hε with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have h1 := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm.nonneg _ _ _)] at h1
    exact h1
  rcases hdiag_lt with ⟨N₀, hN₀⟩
  have hex_pair : ∀ k : ℕ, ∃ nk mk : ℕ,
      k ≤ mk ∧ mk < nk ∧ ε ≤ m (x nk) (x nk) (x mk) ∧ m (x (nk - 1)) (x (nk - 1)) (x mk) < ε := by
    intro k
    rcases hfreq (max k N₀) with ⟨p, hp, hpge⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm.nonneg _ _ _)] at hpge
    have hp1 : max k N₀ ≤ p.1 := hp.1
    have hp2 : max k N₀ ≤ p.2 := hp.2
    have hne : p.1 ≠ p.2 := by
      intro heq
      rw [heq] at hpge
      linarith [hN₀ p.2 (le_trans (le_max_right k N₀) hp2)]
    have hex_above : ∃ mk : ℕ, max k N₀ ≤ mk ∧ ∃ n : ℕ, mk < n ∧ ε ≤ m (x n) (x n) (x mk) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨p.1, hp1, p.2, hlt, ?_⟩
        rwa [hm.symm_self]
      · exact ⟨p.2, hp2, p.1, hgt, hpge⟩
    rcases hex_above with ⟨mk, hmk, hex_n⟩
    classical
    let nk : ℕ := Nat.find hex_n
    have hnk_spec : mk < nk ∧ ε ≤ m (x nk) (x nk) (x mk) := Nat.find_spec hex_n
    have hprev : m (x (nk - 1)) (x (nk - 1)) (x mk) < ε := by
      have hnk_pos : 1 ≤ nk := by omega
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hnk_spec.1) with heq | hlt
      · rw [← heq]
        exact hN₀ mk (le_trans (le_max_right k N₀) hmk)
      · have hmin := Nat.find_min hex_n (Nat.sub_lt hnk_pos zero_lt_one)
        push Not at hmin
        exact hmin hlt
    exact ⟨nk, mk, le_trans (le_max_left k N₀) hmk, hnk_spec.1, hnk_spec.2, hprev⟩
  choose nk mk hmk_ge hmk_lt hge hprev using hex_pair
  have hnk_tendsto : Tendsto nk atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ le_trans hk (le_trans (hmk_ge k) (hmk_lt k).le)⟩
  have hmk_tendsto : Tendsto mk atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ le_trans hk (hmk_ge k)⟩
  have hnk_pred_tendsto : Tendsto (fun k ↦ nk k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦
      ⟨B, fun k hk ↦ le_trans hk (le_trans (hmk_ge k) (Nat.le_sub_one_of_lt (hmk_lt k)))⟩
  have hupper : ∀ k : ℕ,
      m (x (nk k)) (x (nk k)) (x (mk k)) ≤
        2 * m (x (nk k - 1 + 1)) (x (nk k - 1 + 1)) (x (nk k - 1)) +
          ε + m (x (nk k)) (x (nk k)) (x (nk k)) := by
    intro k
    have hnk_eq : nk k - 1 + 1 = nk k := Nat.sub_add_cancel (by have := hmk_lt k; omega)
    have htri := hm.offset_triangle_two (x (nk k)) (x (nk k - 1)) (x (mk k))
    have h1 : msOffset m (x (nk k)) (x (nk k)) (x (nk k - 1)) ≤
        m (x (nk k - 1 + 1)) (x (nk k - 1 + 1)) (x (nk k - 1)) := by
      rw [hnk_eq]
      exact msOffset_le_self hm _ _ _
    have h2 : msOffset m (x (nk k - 1)) (x (nk k - 1)) (x (mk k)) ≤ ε :=
      (msOffset_le_self hm _ _ _).trans (hprev k).le
    have h3 := self_le_msOffset_add_diag m (x (nk k)) (x (mk k))
    linarith
  have hupper_lim :
      Tendsto (fun k ↦ 2 * m (x (nk k - 1 + 1)) (x (nk k - 1 + 1)) (x (nk k - 1)) +
        ε + m (x (nk k)) (x (nk k)) (x (nk k))) atTop (𝓝 ε) := by
    have hs1 : Tendsto (fun k ↦ m (x (nk k - 1 + 1)) (x (nk k - 1 + 1)) (x (nk k - 1)))
        atTop (𝓝 0) := hstep.comp hnk_pred_tendsto
    have hd1 : Tendsto (fun k ↦ m (x (nk k)) (x (nk k)) (x (nk k))) atTop (𝓝 0) :=
      hdiag.comp hnk_tendsto
    simpa using ((hs1.const_mul 2).add tendsto_const_nhds).add hd1
  have ha_lim : Tendsto (fun k ↦ m (x (nk k)) (x (nk k)) (x (mk k))) atTop (𝓝 ε) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_lim hge hupper
  have hφ_lim : Tendsto (fun k ↦ φ (m (x (nk k)) (x (nk k)) (x (mk k)))) atTop (𝓝 (φ ε)) :=
    (hcont.controlFun.continuousOn ε hε.le).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim
        (Filter.Eventually.of_forall fun _ ↦ hm.nonneg _ _ _))
  have hcontra_le : ∀ k : ℕ,
      ε ≤ m (x (nk k)) (x (nk k)) (x (nk k)) +
        2 * m (x (nk k + 1)) (x (nk k + 1)) (x (nk k)) +
        2 * m (x (mk k + 1)) (x (mk k + 1)) (x (mk k)) +
        m (x (nk k)) (x (nk k)) (x (mk k)) -
        φ (m (x (nk k)) (x (nk k)) (x (mk k))) := by
    intro k
    have htri := hm.offset_triangle_four
      (x (nk k)) (x (mk k)) (x (nk k + 1)) (x (mk k + 1))
    have h1 : msOffset m (x (nk k)) (x (nk k)) (x (nk k + 1)) ≤
        m (x (nk k + 1)) (x (nk k + 1)) (x (nk k)) := by
      rw [hm.offset_symm_self]
      exact msOffset_le_self hm _ _ _
    have h2 : msOffset m (x (mk k)) (x (mk k)) (x (mk k + 1)) ≤
        m (x (mk k + 1)) (x (mk k + 1)) (x (mk k)) := by
      rw [hm.offset_symm_self]
      exact msOffset_le_self hm _ _ _
    have h3 : msOffset m (x (nk k + 1)) (x (nk k + 1)) (x (mk k + 1)) ≤
        m (x (nk k)) (x (nk k)) (x (mk k)) - φ (m (x (nk k)) (x (nk k)) (x (mk k))) := by
      refine (msOffset_le_self hm _ _ _).trans ?_
      simpa only [x, Function.iterate_succ_apply'] using
        hcont.bound (T^[nk k] x₀) (T^[nk k] x₀) (T^[mk k] x₀)
    have h4 := self_le_msOffset_add_diag m (x (nk k)) (x (mk k))
    have h5 := hge k
    linarith
  have hrhs_lim :
      Tendsto (fun k ↦ m (x (nk k)) (x (nk k)) (x (nk k)) +
        2 * m (x (nk k + 1)) (x (nk k + 1)) (x (nk k)) +
        2 * m (x (mk k + 1)) (x (mk k + 1)) (x (mk k)) +
        m (x (nk k)) (x (nk k)) (x (mk k)) -
        φ (m (x (nk k)) (x (nk k)) (x (mk k)))) atTop (𝓝 (ε - φ ε)) := by
    have hd1 := hdiag.comp hnk_tendsto
    have hs1 := hstep.comp hnk_tendsto
    have hs2 := hstep.comp hmk_tendsto
    simpa using (((hd1.add (hs1.const_mul 2)).add (hs2.const_mul 2)).add ha_lim).sub hφ_lim
  have hε_le : ε ≤ ε - φ ε :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_lim hcontra_le
  linarith [hcont.controlFun.pos_of_pos hε]

private lemma phiContraction_iterate_isMsCauchySeq {m : X → X → X → ℝ} (hm : IsMsMetric m)
    {T : X → X} {φ : ℝ → ℝ} (hcont : IsMsPhiContraction m T φ) (x₀ : X) :
    IsMsCauchySeq m (fun n ↦ T^[n] x₀) := by
  have hdbl := phiContraction_iterate_double_tendsto hm hcont x₀
  have hdiag := phiContraction_iterate_self_tendsto hm hcont x₀
  refine IsMsCauchySeq.of_tendsto_zero ?_ ?_
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdbl
      (fun p ↦ hm.offset_nonneg _ _ _)
      (fun p ↦ msOffset_le_self hm _ _ _)
  · have hsum : Tendsto
        (fun p : ℕ × ℕ ↦ m (T^[p.1] x₀) (T^[p.1] x₀) (T^[p.1] x₀) +
          m (T^[p.2] x₀) (T^[p.2] x₀) (T^[p.2] x₀)) atTop (𝓝 0) := by
      rw [← Filter.prod_atTop_atTop_eq]
      simpa using (hdiag.comp tendsto_fst).add (hdiag.comp tendsto_snd)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun p ↦ sub_nonneg.mpr (msMin_le_msMax m _ _ _))
      (fun p ↦ ?_)
    have hmin0 : 0 ≤ msMin m (T^[p.1] x₀) (T^[p.1] x₀) (T^[p.2] x₀) :=
      msMin_nonneg m (fun w ↦ hm.nonneg w w w) _ _ _
    have hmax_le : msMax m (T^[p.1] x₀) (T^[p.1] x₀) (T^[p.2] x₀) ≤
        m (T^[p.1] x₀) (T^[p.1] x₀) (T^[p.1] x₀) + m (T^[p.2] x₀) (T^[p.2] x₀) (T^[p.2] x₀) := by
      rw [msMax_self_left]
      exact max_le (le_add_of_nonneg_right (hm.nonneg _ _ _))
        (le_add_of_nonneg_left (hm.nonneg _ _ _))
    linarith

/-- Theorem 3: Every $\phi$-contraction $T$ on a nonempty complete $M_s$-metric space $(X, m_s)$
admits a unique fixed point $u \in X$. -/
theorem IsMsMetric.existsUnique_fixedPt_of_phiContraction [Nonempty X]
    {m : X → X → X → ℝ} (hm : IsMsMetric m) (hcomp : IsMsComplete m)
    {T : X → X} {φ : ℝ → ℝ} (hcont : IsMsPhiContraction m T φ) :
    ∃! u : X, Function.IsFixedPt T u := by
  rcases ‹Nonempty X› with ⟨x₀⟩
  let x : ℕ → X := fun n ↦ T^[n] x₀
  have hcauchy : IsMsCauchySeq m x := phiContraction_iterate_isMsCauchySeq hm hcont x₀
  rw [isMsComplete_iff] at hcomp
  rcases hcomp x hcauchy with ⟨u, hu_conv, hu_osc⟩
  have hdiag : Tendsto (fun n ↦ m (x n) (x n) (x n)) atTop (𝓝 0) :=
    phiContraction_iterate_self_tendsto hm hcont x₀
  have hdiag_u : Tendsto (fun n ↦ m (x n) (x n) (x n)) atTop (𝓝 (m u u u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [Real.norm_eq_abs, ← msMax_sub_msMin_self_left]
    exact hu_osc
  have huuu : m u u u = 0 := tendsto_nhds_unique hdiag_u hdiag
  have hx_u_tendsto : Tendsto (fun n ↦ m (x n) (x n) u) atTop (𝓝 0) := by
    have heq : (fun n ↦ m (x n) (x n) u) = fun n ↦ msOffset m (x n) (x n) u := by
      ext n
      rw [msOffset_apply, msMin_self_left, huuu, min_eq_right (hm.nonneg _ _ _), sub_zero]
    rw [heq]
    exact msConvergesTo_iff.mp hu_conv
  have hTx_Tu : MsConvergesTo m (fun n ↦ T (x n)) (T u) := by
    rw [msConvergesTo_iff]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx_u_tendsto
      (fun n ↦ hm.offset_nonneg _ _ _)
      (fun n ↦ (msOffset_le_self hm _ _ _).trans (hcont.nonexpansive hm (x n) (x n) u))
  have hTx_u : MsConvergesTo m (fun n ↦ T (x n)) u := by
    simpa only [x, Function.iterate_succ_apply'] using hu_conv.shift 1
  have hseq_lim : Tendsto (fun n ↦ msOffset m (T (x n)) (T (x n)) u) atTop
      (𝓝 (msOffset m (T u) (T u) u)) :=
    hm.tendsto_msOffset_of_convergesTo hTx_Tu (msConvergesTo_const m u)
  have hoff_zero : msOffset m (T u) (T u) u = 0 :=
    tendsto_nhds_unique hseq_lim (msConvergesTo_iff.mp hTx_u)
  have hTu_u : m (T u) (T u) u = 0 := by
    rw [msOffset_apply, msMin_self_left, huuu, min_eq_right (hm.nonneg _ _ _),
      sub_zero] at hoff_zero
    exact hoff_zero
  have hTu_Tu : m (T u) (T u) (T u) = 0 := by
    have hle := hcont.nonexpansive hm u u u
    rw [huuu] at hle
    exact le_antisymm hle (hm.nonneg _ _ _)
  have hfix : Function.IsFixedPt T u :=
    hm.eq_of_self_eq (hTu_Tu.trans huuu.symm) (huuu.trans hTu_u.symm)
  exact ⟨u, hfix, fun v hv ↦ hm.eq_of_isFixedPt_of_phiContraction hcont hv hfix⟩

/-- Combined form of Theorem 3: $T$ admits a unique fixed point $u \in X$, and this fixed
point automatically satisfies $m_s(u, u, u) = 0$. -/
theorem IsMsMetric.existsUnique_fixedPt_and_self_eq_zero_of_phiContraction [Nonempty X]
    {m : X → X → X → ℝ} (hm : IsMsMetric m) (hcomp : IsMsComplete m)
    {T : X → X} {φ : ℝ → ℝ} (hcont : IsMsPhiContraction m T φ) :
    ∃! u : X, Function.IsFixedPt T u ∧ m u u u = 0 := by
  rcases hm.existsUnique_fixedPt_of_phiContraction hcomp hcont with ⟨u, hu, huniq⟩
  refine ⟨u, ⟨hu, hm.fixedPt_self_eq_zero_of_phiContraction hcont hu⟩, fun v hv ↦ huniq v hv.1⟩

end TheoremTwoThree

/-! ### Separating Nonlinear Witness -/

section SeparatingWitness

private noncomputable def witnessControl (t : ℝ) : ℝ :=
  t ^ 2 / (1 + t)

private lemma isMsControlFun_witnessControl : IsMsControlFun witnessControl := by
  refine ⟨fun t ht ↦ div_nonneg (sq_nonneg t) (by linarith), ?_, ?_, fun t ht ↦ ?_,
    fun t ht ↦ div_pos (sq_pos_of_pos ht) (by linarith)⟩
  · exact (continuousOn_pow 2).div (continuousOn_const.add continuousOn_id)
      (fun t ht ↦ by have : 0 ≤ t := ht; linarith)
  · intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 ≤ b := hb
    have hden : 0 < (1 + b) * (1 + a) := mul_pos (by linarith [hb0]) (by linarith [ha0])
    rw [witnessControl, witnessControl, ← sub_nonneg, div_sub_div _ _ (by linarith) (by linarith)]
    refine div_nonneg ?_ hden.le
    have hfac : b ^ 2 * (1 + a) - (1 + b) * a ^ 2 = (b - a) * (b + a + a * b) := by ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hab) (by nlinarith)
  · rw [witnessControl, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact sq_eq_zero_iff.mp h
      · linarith
    · rintro rfl
      left
      norm_num

private lemma sub_witnessControl_eq {t : ℝ} (ht : 0 ≤ t) :
    t - witnessControl t = t / (1 + t) := by
  rw [witnessControl]
  have h1 : 1 + t ≠ 0 := by linarith
  field_simp [h1]
  ring

private lemma sub_witnessControl_mono {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t) :
    s - witnessControl s ≤ t - witnessControl t := by
  rw [sub_witnessControl_eq hs, sub_witnessControl_eq ht, ← sub_nonneg,
    div_sub_div _ _ (by linarith) (by linarith)]
  refine div_nonneg ?_ (mul_pos (by linarith) (by linarith)).le
  have hnum : t * (1 + s) - (1 + t) * s = t - s := by ring
  rw [hnum]
  exact sub_nonneg.mpr hst

private noncomputable def witnessMap (x : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨x.1 / (1 + x.1), by
    have hx : 0 ≤ x.1 := x.2
    exact div_nonneg hx (by linarith)⟩

private lemma dist_witnessMap_le (x y : Set.Ici (0 : ℝ)) :
    dist (witnessMap x) (witnessMap y) ≤ dist x y - witnessControl (dist x y) := by
  have hx : 0 ≤ x.1 := x.2
  have hy : 0 ≤ y.1 := y.2
  have h1x : 1 + x.1 ≠ 0 := by linarith
  have h1y : 1 + y.1 ≠ 0 := by linarith
  have hden_pos : 0 < (1 + x.1) * (1 + y.1) := mul_pos (by linarith) (by linarith)
  have hdist_eq : dist (witnessMap x) (witnessMap y) =
      dist x y / ((1 + x.1) * (1 + y.1)) := by
    simp only [Subtype.dist_eq, Real.dist_eq, witnessMap]
    have hdiff : x.1 / (1 + x.1) - y.1 / (1 + y.1) =
        (x.1 - y.1) / ((1 + x.1) * (1 + y.1)) := by
      field_simp [h1x, h1y]
      ring
    rw [hdiff, abs_div, abs_of_pos hden_pos]
  have hsum_ge : 1 + dist x y ≤ (1 + x.1) * (1 + y.1) := by
    simp only [Subtype.dist_eq, Real.dist_eq]
    cases le_total x.1 y.1 with
    | inl hxy =>
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      nlinarith
    | inr hyx =>
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      nlinarith
  rw [hdist_eq, sub_witnessControl_eq dist_nonneg]
  exact div_le_div_of_nonneg_left dist_nonneg (by linarith [dist_nonneg (x := x) (y := y)]) hsum_ge

/-- Nonlinear witness separating Theorem 3 from the linear $M_s$-contraction principle
(Theorem 1): on $X = [0, \infty)$ equipped with the metric-max $M_s$-metric
$m_s(x, y, z) = \max\{|x - z|, |y - z|\}$, the self-map $T(x) = x / (1 + x)$ is a
$\phi$-contraction with control function $\phi(t) = t^2 / (1 + t)$, whereas $T$ fails the
linear $M_s$-contraction inequality $m_s(Tx, Tx, Ty) \le k\,m_s(x, x, y)$ for every
$k \in \mathbb{R}$. -/
theorem exists_nontrivial_msPhiContraction_not_msContraction :
    ∃ (X : Type) (m : X → X → X → ℝ) (T : X → X) (φ : ℝ → ℝ),
      Nontrivial X ∧ IsMsMetric m ∧ IsMsComplete m ∧
        IsMsPhiContraction m T φ ∧ ∀ k : ℝ, ¬ IsMsContraction m T k := by
  let m₀ : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) → ℝ :=
    SMetric.fromMetricMax (dist : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) → ℝ)
  refine ⟨Set.Ici (0 : ℝ), m₀, witnessMap, witnessControl, ?_, isMsMetric_fromMetricMax,
    @isMsComplete_fromMetricMax (Set.Ici (0 : ℝ)) _ isClosed_Ici.completeSpace_coe, ?_, ?_⟩
  · refine ⟨⟨⟨0, le_rfl⟩, ⟨1, zero_le_one⟩, ?_⟩⟩
    intro h
    have : (0 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at this
  · refine ⟨isMsControlFun_witnessControl, fun x y z ↦ ?_⟩
    simp only [m₀, SMetric.fromMetricMax_apply]
    have hxz : dist (witnessMap x) (witnessMap z) ≤
        max (dist x z) (dist y z) - witnessControl (max (dist x z) (dist y z)) :=
      (dist_witnessMap_le x z).trans
        (sub_witnessControl_mono dist_nonneg (le_max_of_le_left dist_nonneg) (le_max_left _ _))
    have hyz : dist (witnessMap y) (witnessMap z) ≤
        max (dist x z) (dist y z) - witnessControl (max (dist x z) (dist y z)) :=
      (dist_witnessMap_le y z).trans
        (sub_witnessControl_mono dist_nonneg (le_max_of_le_left dist_nonneg) (le_max_right _ _))
    exact max_le hxz hyz
  · intro k hk
    rcases isMsContraction_iff.mp hk with ⟨hk0, hk1, hlin⟩
    let t : ℝ := (1 - k) / (2 * (k + 1))
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have hdiv_nn : 0 ≤ t / (1 + t) := div_nonneg ht_pos.le (by linarith)
    let x : Set.Ici (0 : ℝ) := ⟨t, ht_pos.le⟩
    let y : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
    have hxy := hlin x y
    simp only [m₀, SMetric.fromMetricMax_apply, max_self, Subtype.dist_eq, Real.dist_eq,
      witnessMap, x, y, sub_zero, zero_div, abs_of_nonneg ht_pos.le,
      abs_of_nonneg hdiv_nn] at hxy
    have hkt_lt : k * (1 + t) < 1 := by
      have h1 : k * t ≤ (k + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
      have h2 : (k + 1) * t = (1 - k) / 2 := by
        dsimp only [t]
        have hk1' : k + 1 ≠ 0 := by linarith
        field_simp [hk1']
      linarith [h1, h2]
    have hgt : k * t < t / (1 + t) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    linarith

end SeparatingWitness

end Papers.arxiv_1610_02582
