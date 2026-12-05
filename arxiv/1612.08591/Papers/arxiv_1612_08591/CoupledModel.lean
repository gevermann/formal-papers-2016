module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Matabuena and Rosana Rodríguez-López, "A new approach to predict changes in physical
condition: A new extension of the classical Banister model", arXiv:1612.08591v1 (2016-12-24),
https://arxiv.org/abs/1612.08591. Original paper copyright (c) 2016 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1612_08591.OneDelayModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Coupled Banister Performance Model (Eq. (3))

Formalization of Section 2.1 (lines 181–201) of Matabuena and Rodríguez-López
(arXiv:1612.08591v1): the coupled performance functional $p(t) = p(0) + k_1 g(t) - k_2 h(t)$ driven
by two decoupled one-delay Banister differential equations, global well-posedness and integral
representation lifted from `Papers.arxiv_1612_08591.OneDelayModel`, explicit discrete
counterexamples documenting the printed sign and missing-offset discrepancy on lines 195–197,
and the repaired discrete formula matching Eq. (2).

## Main declarations

* Coupled system Eq. (3): `Papers.arxiv_1612_08591.CoupledBanisterSystem`,
  `Papers.arxiv_1612_08591.coupledBanisterSystem_def`,
  `Papers.arxiv_1612_08591.coupledBanisterSystem_iff`,
  `Papers.arxiv_1612_08591.existsUnique_coupledBanisterSystem`,
  `Papers.arxiv_1612_08591.coupledBanisterSystem_eq_global_integral`.
* Discrete coupled model (repaired Eq. (2) form):
  `Papers.arxiv_1612_08591.coupledBanisterDiscrete`,
  `Papers.arxiv_1612_08591.coupledBanisterDiscrete_def`,
  `Papers.arxiv_1612_08591.coupledBanisterDiscrete_of_nonpos`,
  `Papers.arxiv_1612_08591.coupledBanisterDiscrete_eq_sum`.
* Line 195–197 counterexamples:
  `Papers.arxiv_1612_08591.coupledBanister_line195_sign_counterexample`,
  `Papers.arxiv_1612_08591.coupledBanister_line195_offset_counterexample`.
* Intended-domain witness: `Papers.arxiv_1612_08591.exists_nontrivial_coupledBanister_witness`.

## Source correspondence

* Section 2.1 (lines 181–201) of `Banister_AMC.tex` (`arXiv:1612.08591v1`):
  - Eq. (3) and lines 186–194: `Papers.arxiv_1612_08591.CoupledBanisterSystem`,
    `Papers.arxiv_1612_08591.existsUnique_coupledBanisterSystem`,
    `Papers.arxiv_1612_08591.coupledBanisterSystem_eq_global_integral`.
  - Lines 195–198: `Papers.arxiv_1612_08591.coupledBanisterDiscrete_eq_sum` and counterexamples
    `Papers.arxiv_1612_08591.coupledBanister_line195_sign_counterexample`,
    `Papers.arxiv_1612_08591.coupledBanister_line195_offset_counterexample`.

## Formalization notes

* `Banister_AMC.tex`, Section 2.1, lines 195–197: the printed discrete expression omits the initial
  offset `+ p(0)` from Eq. (3) and writes positive exponential arguments
  $\frac{1}{\tau_1}(n - i)$ and $\frac{1}{\tau_3}(n - i)$ instead of the negative exponents
  $-\frac{1}{\tau_1}(n - i)$ and $-\frac{1}{\tau_3}(n - i)$ from Eq. (2) (line 175, cited at
  line 194). Counterexamples under all standing assumptions ($k_1, k_2, \tau_1, \dots,
  \tau_4 > 0$, $w(0) = 0$, $g(-1) = g(0) = h(-1) = h(0) = 0$) are proved in
  `Papers.arxiv_1612_08591.coupledBanister_line195_sign_counterexample` and
  `Papers.arxiv_1612_08591.coupledBanister_line195_offset_counterexample`.
-/

@[expose] public section

open MeasureTheory Real Set

namespace Papers.arxiv_1612_08591

section CoupledODE

/-- Solution predicate for the coupled Banister performance model: $k_1, k_2, \tau_1, \tau_2,
\tau_3, \tau_4 > 0$, $g$ and $h$ solve the one-delay Banister differential equations with time
constants $(\tau_1, \tau_2)$ and $(\tau_3, \tau_4)$ respectively, and
$p(t) = p_0 + k_1 g(t) - k_2 h(t)$ for all $t \ge 0$. -/
def CoupledBanisterSystem (p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ) (w g h p : ℝ → ℝ) : Prop :=
  0 < k₁ ∧ 0 < k₂ ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ 0 < τ₃ ∧ 0 < τ₄ ∧
    IsOneDelayBanisterSol τ₁ τ₂ w g ∧ IsOneDelayBanisterSol τ₃ τ₄ w h ∧
    ∀ t ≥ 0, p t = p₀ + k₁ * g t - k₂ * h t

/-- Definitional unfolding of `Papers.arxiv_1612_08591.CoupledBanisterSystem`. -/
lemma coupledBanisterSystem_def (p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ) (w g h p : ℝ → ℝ) :
    CoupledBanisterSystem p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ w g h p =
      (0 < k₁ ∧ 0 < k₂ ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ 0 < τ₃ ∧ 0 < τ₄ ∧
        IsOneDelayBanisterSol τ₁ τ₂ w g ∧ IsOneDelayBanisterSol τ₃ τ₄ w h ∧
        ∀ t ≥ 0, p t = p₀ + k₁ * g t - k₂ * h t) := rfl

/-- Equivalent characterization of `Papers.arxiv_1612_08591.CoupledBanisterSystem`. -/
@[simp, grind =]
lemma coupledBanisterSystem_iff (p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ) (w g h p : ℝ → ℝ) :
    CoupledBanisterSystem p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ w g h p ↔
      0 < k₁ ∧ 0 < k₂ ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ 0 < τ₃ ∧ 0 < τ₄ ∧
        IsOneDelayBanisterSol τ₁ τ₂ w g ∧ IsOneDelayBanisterSol τ₃ τ₄ w h ∧
        ∀ t ≥ 0, p t = p₀ + k₁ * g t - k₂ * h t := Iff.rfl

/-- Fitness gain component extracted from `Papers.arxiv_1612_08591.CoupledBanisterSystem`. -/
lemma CoupledBanisterSystem.fitness_sol {p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ} {w g h p : ℝ → ℝ}
    (hp : CoupledBanisterSystem p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ w g h p) :
    IsOneDelayBanisterSol τ₁ τ₂ w g := hp.2.2.2.2.2.2.1

/-- Fatigue component extracted from `Papers.arxiv_1612_08591.CoupledBanisterSystem`. -/
lemma CoupledBanisterSystem.fatigue_sol {p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ} {w g h p : ℝ → ℝ}
    (hp : CoupledBanisterSystem p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ w g h p) :
    IsOneDelayBanisterSol τ₃ τ₄ w h := hp.2.2.2.2.2.2.2.1

/-- Performance identity extracted from `Papers.arxiv_1612_08591.CoupledBanisterSystem`. -/
lemma CoupledBanisterSystem.p_eq {p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ} {w g h p : ℝ → ℝ}
    (hp : CoupledBanisterSystem p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ w g h p) {t : ℝ} (ht : 0 ≤ t) :
    p t = p₀ + k₁ * g t - k₂ * h t := hp.2.2.2.2.2.2.2.2 t ht

/-- Continuity on $[0, \infty)$ of the performance curve $p$ in
`Papers.arxiv_1612_08591.CoupledBanisterSystem`. -/
lemma CoupledBanisterSystem.continuousOn_p {p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ} {w g h p : ℝ → ℝ}
    (hp : CoupledBanisterSystem p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ w g h p) : ContinuousOn p (Ici 0) := by
  have hg0 : ContinuousOn g (Ici 0) :=
    hp.fitness_sol.continuousOn.mono (Ici_subset_Ici.mpr (by norm_num))
  have hh0 : ContinuousOn h (Ici 0) :=
    hp.fatigue_sol.continuousOn.mono (Ici_subset_Ici.mpr (by norm_num))
  have hrhs : ContinuousOn (fun t ↦ p₀ + k₁ * g t - k₂ * h t) (Ici 0) :=
    (continuousOn_const.add (continuousOn_const.mul hg0)).sub (continuousOn_const.mul hh0)
  exact hrhs.congr fun t ht ↦ hp.p_eq ht

/-- Value of $p(0)$ when $g(0) = h(0) = 0$. -/
lemma CoupledBanisterSystem.p_zero_eq {p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ} {w g h p : ℝ → ℝ}
    (hp : CoupledBanisterSystem p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ w g h p) (hg0 : g 0 = 0) (hh0 : h 0 = 0) :
    p 0 = p₀ := by
  simpa [hg0, hh0] using hp.p_eq le_rfl

/-- **Global well-posedness for the coupled Banister system**: given positive parameters
$k_1, k_2, \tau_1, \tau_2, \tau_3, \tau_4 > 0$, continuous training load $w$ on $[0, \infty)$, and
continuous initial histories $\varphi_g, \varphi_h$ on $[-1, 0]$, there exist unique continuous
solutions $g, h$ on $[-1, \infty)$ and a unique performance function $p$ on $[0, \infty)$ solving
the coupled system. -/
theorem existsUnique_coupledBanisterSystem (p₀ : ℝ) {k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄)
    {w φg φh : ℝ → ℝ} (hw : ContinuousOn w (Ici 0)) (hφg : ContinuousOn φg (Icc (-1) 0))
    (hφh : ContinuousOn φh (Icc (-1) 0)) :
    ∃ g h p : ℝ → ℝ, EqOn g φg (Icc (-1) 0) ∧ EqOn h φh (Icc (-1) 0) ∧
      CoupledBanisterSystem p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ w g h p ∧
      ∀ g' h' p' : ℝ → ℝ, EqOn g' φg (Icc (-1) 0) → EqOn h' φh (Icc (-1) 0) →
        CoupledBanisterSystem p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ w g' h' p' →
        EqOn g' g (Ici (-1)) ∧ EqOn h' h (Ici (-1)) ∧ EqOn p' p (Ici 0) := by
  obtain ⟨g, hg_init, hg_sol, hg_uniq⟩ :=
    existsUnique_isOneDelayBanisterSol hτ₁.ne' hτ₂.ne' hw hφg
  obtain ⟨h, hh_init, hh_sol, hh_uniq⟩ :=
    existsUnique_isOneDelayBanisterSol hτ₃.ne' hτ₄.ne' hw hφh
  let p : ℝ → ℝ := fun t ↦ p₀ + k₁ * g t - k₂ * h t
  refine ⟨g, h, p, hg_init, hh_init,
    ⟨hk₁, hk₂, hτ₁, hτ₂, hτ₃, hτ₄, hg_sol, hh_sol, fun _ _ ↦ rfl⟩,
    fun g' h' p' hg' hh' hp' ↦ ?_⟩
  have hge := hg_uniq g' hg' hp'.fitness_sol
  have hhe := hh_uniq h' hh' hp'.fatigue_sol
  refine ⟨hge, hhe, fun t ht ↦ ?_⟩
  have htg : t ∈ Ici (-1 : ℝ) := Ici_subset_Ici.mpr (by norm_num) ht
  rw [hp'.p_eq ht, hge htg, hhe htg]

/-- **Integral representation for the coupled Banister system** when $g(0) = h(0) = 0$:
$$p(t) = p_0 + k_1 \int_0^t \left[w(s) - \frac{1}{\tau_2} g(s - 1)\right]
e^{-\frac{1}{\tau_1}(t - s)}\,\mathrm{d}s -
k_2 \int_0^t \left[w(s) - \frac{1}{\tau_4} h(s - 1)\right]
e^{-\frac{1}{\tau_3}(t - s)}\,\mathrm{d}s.$$ -/
theorem coupledBanisterSystem_eq_global_integral {p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ} {w g h p : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hp : CoupledBanisterSystem p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ w g h p)
    (hg0 : g 0 = 0) (hh0 : h 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    p t = (p₀ + k₁ * ∫ s in (0 : ℝ)..t,
        (w s - (1 / τ₂) * g (s - 1)) * Real.exp (-(1 / τ₁) * (t - s))) -
      k₂ * ∫ s in (0 : ℝ)..t,
        (w s - (1 / τ₄) * h (s - 1)) * Real.exp (-(1 / τ₃) * (t - s)) := by
  rw [hp.p_eq ht,
    oneDelayBanister_eq_global_integral_of_zero hw hp.fitness_sol hg0 ht,
    oneDelayBanister_eq_global_integral_of_zero hw hp.fatigue_sol hh0 ht]

end CoupledODE

section CoupledDiscrete

/-- Repaired discrete coupled Banister performance sequence (for positive time constants
$\tau_1, \tau_2, \tau_3, \tau_4 > 0$) with zero initial histories (`g(-1) = g(0) = 0`,
`h(-1) = h(0) = 0`):
$$p(n) = p_0 + k_1 g(n) - k_2 h(n),$$
where $g$ and $h$ are generated by `Papers.arxiv_1612_08591.oneDelayDiscrete`. -/
noncomputable def coupledBanisterDiscrete (p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄)
    (w : ℤ → ℝ) (n : ℤ) : ℝ :=
  p₀ + k₁ * oneDelayDiscrete τ₁ τ₂ hτ₁.ne' hτ₂.ne' w 0 0 n -
    k₂ * oneDelayDiscrete τ₃ τ₄ hτ₃.ne' hτ₄.ne' w 0 0 n

/-- Definitional unfolding of `Papers.arxiv_1612_08591.coupledBanisterDiscrete`. -/
lemma coupledBanisterDiscrete_def (p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄)
    (w : ℤ → ℝ) (n : ℤ) :
    coupledBanisterDiscrete p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w n =
      p₀ + k₁ * oneDelayDiscrete τ₁ τ₂ hτ₁.ne' hτ₂.ne' w 0 0 n -
        k₂ * oneDelayDiscrete τ₃ τ₄ hτ₃.ne' hτ₄.ne' w 0 0 n := rfl

/-- For `n ≤ 0`, the delayed state terms vanish and
`Papers.arxiv_1612_08591.coupledBanisterDiscrete` equals `p₀`. -/
@[simp, grind =]
lemma coupledBanisterDiscrete_of_nonpos (p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄)
    (w : ℤ → ℝ) {n : ℤ} (hn : n ≤ 0) :
    coupledBanisterDiscrete p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w n = p₀ := by
  simp [coupledBanisterDiscrete, oneDelayDiscrete_of_nonpos _ _ _ _ _ hn]

/-- **Repaired discrete coupled convolution formula**: for positive $\tau_1, \tau_2, \tau_3,
\tau_4 > 0$ and $w(0) = 0$, the exact discrete performance sequence is
$$p(n) = p_0 + k_1 \sum_{i = 1}^{n - 1} \left[w(i) - \frac{1}{\tau_2} g(i - 1)\right]
e^{-\frac{1}{\tau_1}(n - i)} -
k_2 \sum_{i = 1}^{n - 1} \left[w(i) - \frac{1}{\tau_4} h(i - 1)\right]
e^{-\frac{1}{\tau_3}(n - i)}$$
for all $n \in \mathbb{N}$. -/
theorem coupledBanisterDiscrete_eq_sum (p₀ k₁ k₂ : ℝ) {τ₁ τ₂ τ₃ τ₄ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄) {w : ℤ → ℝ}
    (hw0 : w 0 = 0) (n : ℕ) :
    coupledBanisterDiscrete p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w n =
      p₀ + k₁ * ∑ i ∈ Finset.Ico (1 : ℤ) n,
          (w i - (1 / τ₂) * oneDelayDiscrete τ₁ τ₂ hτ₁.ne' hτ₂.ne' w 0 0 (i - 1)) *
            Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) -
        k₂ * ∑ i ∈ Finset.Ico (1 : ℤ) n,
          (w i - (1 / τ₄) * oneDelayDiscrete τ₃ τ₄ hτ₃.ne' hτ₄.ne' w 0 0 (i - 1)) *
            Real.exp (-(1 / τ₃) * ((n : ℝ) - i)) := by
  let g := oneDelayDiscrete τ₁ τ₂ hτ₁.ne' hτ₂.ne' w 0 0
  let h := oneDelayDiscrete τ₃ τ₄ hτ₃.ne' hτ₄.ne' w 0 0
  have hg := oneDelayDiscrete_eq_difer hτ₁.ne' hτ₂.ne' (w := w) (g := g) hw0
    (oneDelayDiscrete_neg_one τ₁ τ₂ hτ₁.ne' hτ₂.ne' w 0 0)
    (oneDelayDiscrete_zero τ₁ τ₂ hτ₁.ne' hτ₂.ne' w 0 0)
    (oneDelayDiscrete_eq_step τ₁ τ₂ hτ₁.ne' hτ₂.ne' w 0 0) n
  have hh := oneDelayDiscrete_eq_difer hτ₃.ne' hτ₄.ne' (w := w) (g := h) hw0
    (oneDelayDiscrete_neg_one τ₃ τ₄ hτ₃.ne' hτ₄.ne' w 0 0)
    (oneDelayDiscrete_zero τ₃ τ₄ hτ₃.ne' hτ₄.ne' w 0 0)
    (oneDelayDiscrete_eq_step τ₃ τ₄ hτ₃.ne' hτ₄.ne' w 0 0) n
  rw [coupledBanisterDiscrete, show oneDelayDiscrete τ₁ τ₂ hτ₁.ne' hτ₂.ne' w 0 0 n = g n from rfl,
    show oneDelayDiscrete τ₃ τ₄ hτ₃.ne' hτ₄.ne' w 0 0 n = h n from rfl, hg, hh]

/-- **Sign counterexample to the positive-exponent discrete coupled formula**: even with $p(0) = 0$,
$k_1, k_2, \tau_1, \tau_2, \tau_3, \tau_4 > 0$, $w(0) = 0$, and zero initial histories
$g(-1) = g(0) = h(-1) = h(0) = 0$, the positive-exponent formula disagrees with the exact discrete
solution already at $n = 2$. -/
theorem coupledBanister_line195_sign_counterexample :
    ∃ (p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄)
      (w : ℤ → ℝ),
      p₀ = 0 ∧ 0 < k₁ ∧ 0 < k₂ ∧ w 0 = 0 ∧
      let g := oneDelayDiscrete τ₁ τ₂ hτ₁.ne' hτ₂.ne' w 0 0
      let h := oneDelayDiscrete τ₃ τ₄ hτ₃.ne' hτ₄.ne' w 0 0
      p₀ + k₁ * g 2 - k₂ * h 2 ≠
        k₁ * ∑ i ∈ Finset.Ico (1 : ℤ) 2, (w i - (1 / τ₂) * g (i - 1)) *
            Real.exp ((1 / τ₁) * ((2 : ℝ) - i)) -
          k₂ * ∑ i ∈ Finset.Ico (1 : ℤ) 2, (w i - (1 / τ₄) * h (i - 1)) *
            Real.exp ((1 / τ₃) * ((2 : ℝ) - i)) := by
  let w : ℤ → ℝ := fun i ↦ if i = 1 then 1 else 0
  have h1p : (0 : ℝ) < 1 := zero_lt_one
  have h2p : (0 : ℝ) < 2 := by norm_num
  refine ⟨0, 2, 1, 1, 1, 2, 1, h1p, h1p, h2p, h1p, w, rfl, h2p, h1p, rfl, ?_⟩
  dsimp only
  let g := oneDelayDiscrete 1 1 h1p.ne' h1p.ne' w 0 0
  let h := oneDelayDiscrete 2 1 h2p.ne' h1p.ne' w 0 0
  have hg1 : g 1 = 0 := by
    simpa [g, w, oneDelayDiscreteStep_def] using
      oneDelayDiscrete_eq_step 1 1 h1p.ne' h1p.ne' w 0 0 0
  have hg2 : g 2 = Real.exp (-1) := by
    simpa [g, w, oneDelayDiscreteStep_def, hg1] using
      oneDelayDiscrete_eq_step 1 1 h1p.ne' h1p.ne' w 0 0 1
  have hh1 : h 1 = 0 := by
    simpa [h, w, oneDelayDiscreteStep_def] using
      oneDelayDiscrete_eq_step 2 1 h2p.ne' h1p.ne' w 0 0 0
  have hh2 : h 2 = Real.exp (-(1 / 2)) := by
    simpa [h, w, oneDelayDiscreteStep_def, hh1] using
      oneDelayDiscrete_eq_step 2 1 h2p.ne' h1p.ne' w 0 0 1
  have h12 : Finset.Ico (1 : ℤ) 2 = {1} := by ext j; simp; omega
  have hg0 : g 0 = 0 := oneDelayDiscrete_zero 1 1 h1p.ne' h1p.ne' w 0 0
  have hh0 : h 0 = 0 := oneDelayDiscrete_zero 2 1 h2p.ne' h1p.ne' w 0 0
  change 0 + 2 * g 2 - 1 * h 2 ≠
    2 * ∑ i ∈ Finset.Ico (1 : ℤ) 2, (w i - (1 / 1) * g (i - 1)) *
        Real.exp ((1 / 1) * ((2 : ℝ) - i)) -
      1 * ∑ i ∈ Finset.Ico (1 : ℤ) 2, (w i - (1 / 1) * h (i - 1)) *
        Real.exp ((1 / 2) * ((2 : ℝ) - i))
  rw [h12, hg2, hh2, Finset.sum_singleton, Finset.sum_singleton, zero_add]
  simp only [w, ↓reduceIte, sub_self, hg0, hh0, mul_zero, sub_zero, one_mul, one_div]
  norm_num
  have hlt1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpos_neg : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  have hexp_half : Real.exp (1 / 2 : ℝ) < Real.exp (1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  have hhalf_gt : (1 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexp1 : (2 : ℝ) < Real.exp (1 : ℝ) := by
    have h := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hsq : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  linarith

/-- **Missing-offset counterexample to the discrete coupled formula**: when $p(0) = 1 \neq 0$ and
the athlete starts from rest ($w \equiv 0$, $g(-1) = g(0) = h(-1) = h(0) = 0$), the exact
discrete performance equals $p(n) = p(0) = 1$, whereas omitting $+ p(0)$ yields $0$. -/
theorem coupledBanister_line195_offset_counterexample :
    ∃ (p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄)
      (w : ℤ → ℝ),
      p₀ ≠ 0 ∧ 0 < k₁ ∧ 0 < k₂ ∧ w 0 = 0 ∧
      let g := oneDelayDiscrete τ₁ τ₂ hτ₁.ne' hτ₂.ne' w 0 0
      let h := oneDelayDiscrete τ₃ τ₄ hτ₃.ne' hτ₄.ne' w 0 0
      coupledBanisterDiscrete p₀ k₁ k₂ τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w 1 ≠
        k₁ * ∑ i ∈ Finset.Ico (1 : ℤ) 1, (w i - (1 / τ₂) * g (i - 1)) *
            Real.exp ((1 / τ₁) * ((1 : ℝ) - i)) -
          k₂ * ∑ i ∈ Finset.Ico (1 : ℤ) 1, (w i - (1 / τ₄) * h (i - 1)) *
            Real.exp ((1 / τ₃) * ((1 : ℝ) - i)) := by
  have h1p : (0 : ℝ) < 1 := zero_lt_one
  have h2p : (0 : ℝ) < 2 := by norm_num
  refine ⟨1, 1, 1, 1, 1, 2, 2, h1p, h1p, h2p, h2p, fun _ ↦ 0, one_ne_zero, h1p, h1p, rfl, ?_⟩
  dsimp only
  have h1 : coupledBanisterDiscrete 1 1 1 1 1 2 2 h1p h1p h2p h2p (fun _ ↦ 0) 1 = 1 := by
    have hsum := coupledBanisterDiscrete_eq_sum 1 1 1 h1p h1p h2p h2p (w := fun _ ↦ 0) rfl 1
    simpa using hsum
  simp [h1]

end CoupledDiscrete

section Witnesses

/-- **Intended-domain non-vacuity witness** for the coupled Banister system: with $p_0 = 100$,
$k_1 = 2$, $k_2 = 1$, $\tau_1 = 2$, $\tau_2 = 4$, $\tau_3 = 1$, $\tau_4 = 4$ (all positive),
continuous workload $w(t) = t$ ($w(0) = 0$), and zero initial histories on $[-1, 0]$, there exists a
unique solution $(g, h, p)$ with $p(0) = 100$ and $p(1) \neq p(0)$, and the discrete coupled
sequence takes nontrivial values. -/
theorem exists_nontrivial_coupledBanister_witness :
    ∃ g h p : ℝ → ℝ, EqOn g 0 (Icc (-1) 0) ∧ EqOn h 0 (Icc (-1) 0) ∧
      CoupledBanisterSystem 100 2 1 2 4 1 4 (fun t ↦ t) g h p ∧
      p 0 = 100 ∧ p 1 ≠ 100 ∧
      coupledBanisterDiscrete 100 2 1 2 4 1 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (fun i : ℤ ↦ if i = 1 then 1 else 0) 2 ≠ 100 := by
  have hk1 : (0 : ℝ) < 2 := by norm_num
  have hk2 : (0 : ℝ) < 1 := zero_lt_one
  have hτ₁ : (0 : ℝ) < 2 := by norm_num
  have hτ₂ : (0 : ℝ) < 4 := by norm_num
  have hτ₃ : (0 : ℝ) < 1 := zero_lt_one
  have hτ₄ : (0 : ℝ) < 4 := by norm_num
  obtain ⟨g, h, p, hg_init, hh_init, hp_sys, _⟩ :=
    existsUnique_coupledBanisterSystem 100 hk1 hk2 hτ₁ hτ₂ hτ₃ hτ₄ (w := fun t ↦ t)
      (φg := 0) (φh := 0) continuousOn_id continuousOn_const continuousOn_const
  have hg0 : g 0 = 0 := hg_init ⟨by norm_num, le_rfl⟩
  have hh0 : h 0 = 0 := hh_init ⟨by norm_num, le_rfl⟩
  have hp0 : p 0 = 100 := hp_sys.p_zero_eq hg0 hh0
  have hg1 : g 1 = ∫ s in (0 : ℝ)..1, s * Real.exp (-(1 / 2) * (1 - s)) :=
    (oneDelayBanister_eqOn_unit_interval continuousOn_id hp_sys.fitness_sol hg_init
      ⟨zero_le_one, le_rfl⟩).2
  have hh1 : h 1 = ∫ s in (0 : ℝ)..1, s * Real.exp (-(1 / 1) * (1 - s)) :=
    (oneDelayBanister_eqOn_unit_interval continuousOn_id hp_sys.fatigue_sol hh_init
      ⟨zero_le_one, le_rfl⟩).2
  have hlt : ∫ s in (0 : ℝ)..1, s * Real.exp (-(1 / 1) * (1 - s)) <
      ∫ s in (0 : ℝ)..1, s * Real.exp (-(1 / 2) * (1 - s)) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
      (fun s hs ↦ ?_) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hs.1.le
      nlinarith [hs.2]
    · have hexp : Real.exp (-(1 / 1) * (1 - (1 / 2 : ℝ))) <
          Real.exp (-(1 / 2) * (1 - (1 / 2 : ℝ))) :=
        Real.exp_lt_exp.mpr (by norm_num)
      linarith
  have hpos_h : 0 < ∫ s in (0 : ℝ)..1, s * Real.exp (-(1 / 1) * (1 - s)) := by
    refine intervalIntegral.integral_pos zero_lt_one (Continuous.continuousOn (by fun_prop))
      (fun s hs ↦ mul_nonneg hs.1.le (Real.exp_nonneg _)) ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hp1_ne : p 1 ≠ 100 := by
    have hp1 := hp_sys.p_eq zero_le_one
    rw [hp1, hg1, hh1]
    intro h_eq
    linarith
  let wd : ℤ → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hd_ne : coupledBanisterDiscrete 100 2 1 2 4 1 4 hτ₁ hτ₂ hτ₃ hτ₄ wd 2 ≠ 100 := by
    have hd2 := coupledBanisterDiscrete_eq_sum 100 2 1 hτ₁ hτ₂ hτ₃ hτ₄ (w := wd) rfl 2
    have h12 : Finset.Ico (1 : ℤ) 2 = {1} := by ext j; simp; omega
    have hg0d : oneDelayDiscrete 2 4 hτ₁.ne' hτ₂.ne' wd 0 0 0 = 0 :=
      oneDelayDiscrete_zero 2 4 hτ₁.ne' hτ₂.ne' wd 0 0
    have hh0d : oneDelayDiscrete 1 4 hτ₃.ne' hτ₄.ne' wd 0 0 0 = 0 :=
      oneDelayDiscrete_zero 1 4 hτ₃.ne' hτ₄.ne' wd 0 0
    norm_num only at hd2
    rw [hd2, h12, Finset.sum_singleton, Finset.sum_singleton]
    simp only [wd, ↓reduceIte, sub_self, hg0d, hh0d, mul_zero, sub_zero]
    norm_num
    have hexp : Real.exp (-1 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := Real.exp_lt_exp.mpr (by norm_num)
    have hpos_e : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
    intro heq
    linarith
  exact ⟨g, h, p, hg_init, hh_init, hp_sys, hp0, hp1_ne, hd_ne⟩

end Witnesses

end Papers.arxiv_1612_08591
