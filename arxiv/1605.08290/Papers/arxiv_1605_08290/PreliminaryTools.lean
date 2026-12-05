module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Sun and Lizhi Cheng,
   "A note on alternating minimization algorithms: Bregman frame", arXiv:1605.08290v1
   (Bregman_frames_for_alternating_minimization_algorithm.tex, 2016-05-25),
   https://arxiv.org/abs/1605.08290. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Papers.arxiv_1605_08290.BregmanFrame

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Variational Preliminary Tools (Section 3.1)

Formalizes the preliminary variational-analysis results in Section 3.1 of `arXiv:1605.08290v1`:
Fréchet and limiting subdifferentials (Definition 1 and quotient characterization), repaired graph
closedness of the limiting subdifferential (Proposition 2), Fermat optimality and convex
subdifferential sufficiency (Eq. (10)), strong convexity via limiting subgradients (Proposition 3),
and the exact block-separable critical-point characterization for
$\Phi(y, z) = f(y) + H(y, z) + g(z)$ (Proposition 4).

## Main declarations

- `Papers.arxiv_1605_08290.mem_frechetSubdiff_iff_inner`: inner-product characterization of the
  Fréchet subdifferential (Definition 1).
- `Papers.arxiv_1605_08290.limitingSubdiff_closed_of_tendsto_val`: repaired Proposition 2 with
  explicit value convergence $(J(x_k)) \to J(x)$.
- `Papers.arxiv_1605_08290.zero_mem_limitingSubdiff_of_isMinOn_univ`,
  `Papers.arxiv_1605_08290.isMinOn_univ_iff_zero_mem_limitingSubdiff_of_convex`,
  `Papers.arxiv_1605_08290.mem_limitingSubdiff_iff_forall_inner_le_of_convex`:
  Fermat necessary condition (Eq. (10)) and convex subdifferential characterization.
- `Papers.arxiv_1605_08290.satisfiesSubdiffKLOn_iff_dist`: infimal-distance form of the
  Kurdyka–Łojasiewicz inequality (Definition 2).
- `Papers.arxiv_1605_08290.IsSubdiffStronglyConvex`,
  `Papers.arxiv_1605_08290.subdiff_stronglyConvex_min_bound`: strong convexity and Proposition 3.
- `Papers.arxiv_1605_08290.mem_limitingSubdiff_add_prod_iff`,
  `Papers.arxiv_1605_08290.mem_limitingSubdiff_twoBlock_iff`,
  `Papers.arxiv_1605_08290.zero_mem_limitingSubdiff_twoBlock_iff`:
  exact block-separable subdifferential calculus and Proposition 4.

## Source correspondence

- `Bregman_frames_for_alternating_minimization_algorithm.tex` (`arXiv:1605.08290v1`, Section 3.1):
  - Definition 1 and convexity/closedness remarks (lines 141–151): `mem_frechetSubdiff_iff_inner`,
    `VariationalAnalysis.frechetSubdiff`, `VariationalAnalysis.limitingSubdiff`,
    `VariationalAnalysis.convex_frechetSubdiff`, `VariationalAnalysis.isClosed_frechetSubdiff`,
    `VariationalAnalysis.isClosed_limitingSubdiff`.
  - Convex coincidence and Fermat rule (Eq. (10), lines 152–164):
    `mem_limitingSubdiff_iff_forall_inner_le_of_convex`,
    `zero_mem_limitingSubdiff_of_isMinOn_univ`,
    `isMinOn_univ_iff_zero_mem_limitingSubdiff_of_convex`.
  - Proposition 2 (lines 154–159):
    `limitingSubdiff_closed_of_tendsto_val` (repaired with value convergence).
  - Strong convexity and Proposition 3 (lines 165–173):
    `IsSubdiffStronglyConvex`, `subdiff_stronglyConvex_min_bound`.
  - Proposition 4 (lines 175–181):
    `mem_limitingSubdiff_twoBlock_iff`, `zero_mem_limitingSubdiff_twoBlock_iff`.
  - Definition 2 (lines 183–197): `satisfiesSubdiffKLOn_iff_dist`,
    `VariationalAnalysis.IsSubdiffKLFun`.

## Formalization notes

- Proposition 2 (lines 154–159) omits the value convergence hypothesis $J(x^k) \to J(x)$ (alluded
  to on line 153 with $J(x)$ misprinted as $v$); formalized here with
  `Tendsto (fun k ↦ (J (x k)).toReal) atTop (𝓝 (J x_star).toReal)` and `J x_star ≠ ⊤`, with a
  counterexample in `ErrataCounterexamples.lean`.
- Definition 2 (lines 183–197) omits explicit concavity of the desingularizing function on
  $[0, \eta)$; `VariationalAnalysis.IsSubdiffKLFun` / `TauCeti.IsDesingularizingOn` restores
  concavity on $[0, \eta)$ per the cited Attouch–Bolte–Svaiter (2013) and Bolte–Sabach–Teboulle
  (2014) definitions. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1605_08290

open Filter Optimization Set
open scoped InnerProductSpace Topology

/-! ### Fréchet Subdifferential, Closedness, and Fermat Rule (Definition 1 & Proposition 2) -/

section SubdiffPrelims

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product characterization of `VariationalAnalysis.frechetSubdiff`:
`innerSL ℝ u ∈ frechetSubdiff J x` if and only if `J x` is finite and for all `ε > 0`,
`(J x).toReal + ⟪u, y - x⟫_ℝ - ε * ‖y - x‖ ≤ J y` eventually near `x`. -/
theorem mem_frechetSubdiff_iff_inner {J : E → EReal} {x u : E} :
    innerSL ℝ u ∈ VariationalAnalysis.frechetSubdiff J x ↔
      J x ≠ ⊥ ∧ J x ≠ ⊤ ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x,
        (((J x).toReal + ⟪u, y - x⟫_ℝ - ε * ‖y - x‖ : ℝ) : EReal) ≤ J y := by
  simp only [VariationalAnalysis.mem_frechetSubdiff_iff, innerSL_apply_apply]

/-- Graph closedness of the limiting subdifferential along sequences satisfying `x k → x_star`,
`v k → v_star`, and `(J (x k)).toReal → (J x_star).toReal` with `J x_star` finite. -/
theorem limitingSubdiff_closed_of_tendsto_val {J : E → EReal} {x : ℕ → E} {v : ℕ → E}
    {x_star v_star : E} (hbot : J x_star ≠ ⊥) (htop : J x_star ≠ ⊤)
    (hmem : ∀ k, innerSL ℝ (v k) ∈ VariationalAnalysis.limitingSubdiff J (x k))
    (hx : Tendsto x atTop (𝓝 x_star))
    (hval : Tendsto (fun k ↦ (J (x k)).toReal) atTop (𝓝 (J x_star).toReal))
    (hv : Tendsto v atTop (𝓝 v_star)) :
    innerSL ℝ v_star ∈ VariationalAnalysis.limitingSubdiff J x_star :=
  VariationalAnalysis.mem_limitingSubdiff_of_tendsto hbot htop hmem hx hval
    ((innerSL ℝ (E := E)).continuous.tendsto v_star |>.comp hv)

/-- Fermat necessary condition: every finite global minimizer `x_star` of `J : E → EReal`
satisfies `0 ∈ limitingSubdiff J x_star`. -/
theorem zero_mem_limitingSubdiff_of_isMinOn_univ {J : E → EReal} {x_star : E}
    (hbot : J x_star ≠ ⊥) (htop : J x_star ≠ ⊤) (hmin : IsMinOn J Set.univ x_star) :
    (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff J x_star :=
  VariationalAnalysis.zero_mem_limitingSubdiff_of_isMinOn hbot htop Filter.univ_mem hmin

/-- Convex Fermat equivalence: when `J : E → EReal` has convex epigraph and finite `J x_star`,
`0 ∈ limitingSubdiff J x_star` if and only if `x_star` is a global minimizer of `J`. -/
theorem isMinOn_univ_iff_zero_mem_limitingSubdiff_of_convex {J : E → EReal} {x_star : E}
    (hconv : Convex ℝ {p : E × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hbot : J x_star ≠ ⊥) (htop : J x_star ≠ ⊤) :
    IsMinOn J Set.univ x_star ↔
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff J x_star := by
  refine ⟨zero_mem_limitingSubdiff_of_isMinOn_univ hbot htop, fun h0 x _ ↦ ?_⟩
  rw [VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph hconv,
    TauCeti.mem_subdifferential_iff] at h0
  simpa using h0.2.2 x

/-- Convex limiting-subdifferential characterization: when `J : E → EReal` has convex epigraph
and finite `J x`, `innerSL ℝ v ∈ limitingSubdiff J x` if and only if `J x + ⟪v, y - x⟫_ℝ ≤ J y`
for all `y : E`. -/
theorem mem_limitingSubdiff_iff_forall_inner_le_of_convex {J : E → EReal} {x v : E}
    (hconv : Convex ℝ {p : E × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hbot : J x ≠ ⊥) (htop : J x ≠ ⊤) :
    innerSL ℝ v ∈ VariationalAnalysis.limitingSubdiff J x ↔
      ∀ y : E, J x + (⟪v, y - x⟫_ℝ : EReal) ≤ J y := by
  rw [VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph hconv,
    TauCeti.mem_subdifferential_iff]
  simp only [hbot, htop, ne_eq, not_false_eq_true, VariationalAnalysis.evalPairing_apply,
    innerSL_apply_apply, true_and]

/-- Infimal-distance equivalence for the Kurdyka–Łojasiewicz inequality:
`SatisfiesSubdiffKLOn J U c_star η ψ` holds if and only if `ψ` is desingularizing on `(0, η)` and
`1 ≤ deriv ψ ((J x).toReal - c_star) * Metric.infDist 0 (limitingSubdiff J x)` whenever `x ∈ U`,
`J x` is finite with `(J x).toReal ∈ Set.Ioo c_star (c_star + η)`, and `limitingSubdiff J x` is
nonempty. -/
theorem satisfiesSubdiffKLOn_iff_dist {J : E → EReal} {U : Set E} {c_star η : ℝ} {ψ : ℝ → ℝ} :
    VariationalAnalysis.SatisfiesSubdiffKLOn J U c_star η ψ ↔
      TauCeti.IsDesingularizingOn η ψ ∧
        ∀ x ∈ U, J x ≠ ⊥ → J x ≠ ⊤ → (J x).toReal ∈ Set.Ioo c_star (c_star + η) →
          (VariationalAnalysis.limitingSubdiff J x).Nonempty →
          1 ≤ deriv ψ ((J x).toReal - c_star) *
            Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff J x) := by
  rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff]
  refine and_congr_right fun hdes ↦ ?_
  constructor
  · intro h x hx hbot htop hval hne
    have hc : 0 ≤ deriv ψ ((J x).toReal - c_star) :=
      (hdes.deriv_pos ⟨sub_pos.2 hval.1, sub_lt_iff_lt_add'.2 hval.2⟩).le
    exact (VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le hne hc).1
      (h x hx hbot htop hval)
  · intro h x hx hbot htop hval ξ hξ
    have hc : 0 ≤ deriv ψ ((J x).toReal - c_star) :=
      (hdes.deriv_pos ⟨sub_pos.2 hval.1, sub_lt_iff_lt_add'.2 hval.2⟩).le
    exact (VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le ⟨ξ, hξ⟩ hc).2
      (h x hx hbot htop hval ⟨ξ, hξ⟩) ξ hξ

end SubdiffPrelims

/-! ### Strong Convexity and Proposition 3 -/

section StrongConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subdifferential strong convexity with modulus `ν`: for all `x, y : E` with `J y ≠ ⊥` and any
limiting subgradient `innerSL ℝ v ∈ limitingSubdiff J x`,
`J x + ⟪v, y - x⟫_ℝ + (ν / 2) * ‖y - x‖ ^ 2 ≤ J y`. -/
def IsSubdiffStronglyConvex (J : E → EReal) (ν : ℝ) : Prop :=
  ∀ x y v : E, J y ≠ ⊥ → innerSL ℝ v ∈ VariationalAnalysis.limitingSubdiff J x →
    J x + ((⟪v, y - x⟫_ℝ + ν / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ J y

/-- Definitional unfolding of `IsSubdiffStronglyConvex`. -/
theorem isSubdiffStronglyConvex_def (J : E → EReal) (ν : ℝ) :
    IsSubdiffStronglyConvex J ν =
      ∀ x y v : E, J y ≠ ⊥ → innerSL ℝ v ∈ VariationalAnalysis.limitingSubdiff J x →
        J x + ((⟪v, y - x⟫_ℝ + ν / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ J y := rfl

/-- Simplification equivalence for `IsSubdiffStronglyConvex`. -/
@[simp, grind =]
theorem isSubdiffStronglyConvex_iff {J : E → EReal} {ν : ℝ} :
    IsSubdiffStronglyConvex J ν ↔
      ∀ x y v : E, J y ≠ ⊥ → innerSL ℝ v ∈ VariationalAnalysis.limitingSubdiff J x →
        J x + ((⟪v, y - x⟫_ℝ + ν / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ J y := Iff.rfl

/-- Quadratic growth at a finite global minimizer `x_star` of a `ν`-strongly convex functional
`J` in the subdifferential sense: `J x_star + (ν / 2) * ‖x_star - x‖ ^ 2 ≤ J x` whenever
`J x ≠ ⊥`. -/
theorem subdiff_stronglyConvex_min_bound {J : E → EReal} {ν : ℝ}
    (hJ : IsSubdiffStronglyConvex J ν) {x_star : E} (hbot_star : J x_star ≠ ⊥)
    (htop_star : J x_star ≠ ⊤) (hmin : IsMinOn J Set.univ x_star) (x : E) (hbot_x : J x ≠ ⊥) :
    J x_star + ((ν / 2 * ‖x_star - x‖ ^ 2 : ℝ) : EReal) ≤ J x := by
  have h0 : innerSL ℝ (0 : E) ∈ VariationalAnalysis.limitingSubdiff J x_star := by
    convert zero_mem_limitingSubdiff_of_isMinOn_univ hbot_star htop_star hmin
    ext v; simp
  have hbound := hJ x_star x 0 hbot_x h0
  simpa only [inner_zero_left, zero_add, norm_sub_rev x x_star] using hbound

/-- Real-valued specialization of `subdiff_stronglyConvex_min_bound` on `dom(J)`. -/
theorem subdiff_stronglyConvex_min_bound_toReal {J : E → EReal} {ν : ℝ}
    (hJ : IsSubdiffStronglyConvex J ν) {x_star : E} (hbot_star : J x_star ≠ ⊥)
    (htop_star : J x_star ≠ ⊤) (hmin : IsMinOn J Set.univ x_star) {x : E} (hbot_x : J x ≠ ⊥)
    (htop_x : J x ≠ ⊤) :
    (J x_star).toReal + ν / 2 * ‖x_star - x‖ ^ 2 ≤ (J x).toReal := by
  have h := subdiff_stronglyConvex_min_bound hJ hbot_star htop_star hmin x hbot_x
  rw [← EReal.coe_toReal htop_star hbot_star, ← EReal.coe_toReal htop_x hbot_x,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  exact h

end StrongConvexity

/-! ### Exact Block-Separable Subdifferential Calculus and Proposition 4 -/

section AddLscComponents

private lemma tendsto_add_lsc_components {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] {f : E₁ → EReal} {g : E₂ → EReal}
    {u : ℕ → E₁} {w : ℕ → E₂} {y : E₁} {z : E₂}
    (hf_bot : ∀ a, f a ≠ ⊥) (hg_bot : ∀ b, g b ≠ ⊥)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hfu_top : ∀ n, f (u n) ≠ ⊤) (hgw_top : ∀ n, g (w n) ≠ ⊤)
    (hfy_top : f y ≠ ⊤) (hgz_top : g z ≠ ⊤)
    (hu : Tendsto u atTop (𝓝 y)) (hw : Tendsto w atTop (𝓝 z))
    (hsum : Tendsto (fun n ↦ (f (u n) + g (w n)).toReal) atTop (𝓝 (f y + g z).toReal)) :
    Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 (f y).toReal) ∧
      Tendsto (fun n ↦ (g (w n)).toReal) atTop (𝓝 (g z).toReal) := by
  have htoReal_sum : ∀ n, (f (u n) + g (w n)).toReal = (f (u n)).toReal + (g (w n)).toReal :=
    fun n ↦ by
      conv_lhs => rw [← EReal.coe_toReal (hfu_top n) (hf_bot _),
        ← EReal.coe_toReal (hgw_top n) (hg_bot _), ← EReal.coe_add, EReal.toReal_coe]
  have htoReal_lim : (f y + g z).toReal = (f y).toReal + (g z).toReal := by
    conv_lhs => rw [← EReal.coe_toReal hfy_top (hf_bot y),
      ← EReal.coe_toReal hgz_top (hg_bot z), ← EReal.coe_add, EReal.toReal_coe]
  have hsum_real : Tendsto (fun n ↦ (f (u n)).toReal + (g (w n)).toReal) atTop
      (𝓝 ((f y).toReal + (g z).toReal)) := by
    simpa only [htoReal_sum, htoReal_lim] using hsum
  have hlsc_f : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (f y).toReal - ε < (f (u n)).toReal :=
    fun ε hε ↦ by
      have hlt : (((f y).toReal - ε : ℝ) : EReal) < f y := by
        conv_rhs => rw [← EReal.coe_toReal hfy_top (hf_bot y)]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [hu.eventually (hf_lsc y _ hlt)] with n hn
      exact EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_toReal (hfu_top n) (hf_bot _)])
  have hlsc_g : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (g z).toReal - ε < (g (w n)).toReal :=
    fun ε hε ↦ by
      have hlt : (((g z).toReal - ε : ℝ) : EReal) < g z := by
        conv_rhs => rw [← EReal.coe_toReal hgz_top (hg_bot z)]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [hw.eventually (hg_lsc z _ hlt)] with n hn
      exact EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_toReal (hgw_top n) (hg_bot _)])
  have hlim_f : Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 (f y).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := hlsc_f ε hε
    have h2 := hlsc_g (ε / 2) (half_pos hε)
    have h3 : ∀ᶠ n in atTop,
        dist ((f (u n)).toReal + (g (w n)).toReal) ((f y).toReal + (g z).toReal) < ε / 2 :=
      eventually_atTop.2 ((Metric.tendsto_atTop.1 hsum_real) (ε / 2) (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (h2.and h3))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hf_low, hg_low, hsum_dist⟩ := hN n hn
    rw [Real.dist_eq, abs_lt] at hsum_dist ⊢
    exact ⟨by linarith, by linarith⟩
  have hlim_g : Tendsto (fun n ↦ (g (w n)).toReal) atTop (𝓝 (g z).toReal) := by
    have hsub := hsum_real.sub hlim_f
    simpa using hsub
  exact ⟨hlim_f, hlim_g⟩

end AddLscComponents

section SeparableProdCalculus

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private lemma frechetSubdiff_add_prod_proj {f : E₁ → EReal} {g : E₂ → EReal}
    {u : E₁} {w : E₂} {η : (E₁ × E₂) →L[ℝ] ℝ}
    (hf_bot : ∀ a, f a ≠ ⊥) (hg_bot : ∀ b, g b ≠ ⊥)
    (hη : η ∈ VariationalAnalysis.frechetSubdiff (fun p : E₁ × E₂ ↦ f p.1 + g p.2) (u, w)) :
    η.comp (ContinuousLinearMap.inl ℝ E₁ E₂) ∈ VariationalAnalysis.frechetSubdiff f u ∧
      η.comp (ContinuousLinearMap.inr ℝ E₁ E₂) ∈ VariationalAnalysis.frechetSubdiff g w := by
  have hsum_top : f u + g w ≠ ⊤ := hη.2.1
  have hfu_top : f u ≠ ⊤ := fun ht ↦ hsum_top (by rw [ht, EReal.top_add_of_ne_bot (hg_bot w)])
  have hgw_top : g w ≠ ⊤ := fun ht ↦ hsum_top (by rw [ht, EReal.add_top_of_ne_bot (hf_bot u)])
  have htoReal : (f u + g w).toReal = (f u).toReal + (g w).toReal := by
    conv_lhs => rw [← EReal.coe_toReal hfu_top (hf_bot u), ← EReal.coe_toReal hgw_top (hg_bot w),
      ← EReal.coe_add, EReal.toReal_coe]
  refine ⟨⟨hf_bot u, hfu_top, fun ε hε ↦ ?_⟩, ⟨hg_bot w, hgw_top, fun ε hε ↦ ?_⟩⟩
  · have hcont : ContinuousAt (fun a : E₁ ↦ (a, w)) u :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hη.2.2 ε hε)] with a ha
    have hsub : (a, w) - (u, w) = ContinuousLinearMap.inl ℝ E₁ E₂ (a - u) := by ext <;> simp
    have hnorm : ‖(a, w) - (u, w)‖ = ‖a - u‖ := by rw [Prod.norm_def]; simp
    rw [hnorm, hsub, htoReal] at ha
    rcases eq_or_ne (f a) ⊤ with hfa | hfa
    · rw [hfa]; exact le_top
    · rw [← EReal.coe_toReal hfa (hf_bot a), ← EReal.coe_toReal hgw_top (hg_bot w),
        EReal.toReal_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at ha
      rw [← EReal.coe_toReal hfa (hf_bot a), EReal.coe_le_coe_iff]
      change (f u).toReal + η (ContinuousLinearMap.inl ℝ E₁ E₂ (a - u)) - ε * ‖a - u‖ ≤
        (f a).toReal
      linarith
  · have hcont : ContinuousAt (fun b : E₂ ↦ (u, b)) w :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.eventually (hη.2.2 ε hε)] with b hb
    have hsub : (u, b) - (u, w) = ContinuousLinearMap.inr ℝ E₁ E₂ (b - w) := by ext <;> simp
    have hnorm : ‖(u, b) - (u, w)‖ = ‖b - w‖ := by rw [Prod.norm_def]; simp
    rw [hnorm, hsub, htoReal] at hb
    rcases eq_or_ne (g b) ⊤ with hgb | hgb
    · rw [hgb]; exact le_top
    · rw [← EReal.coe_toReal hfu_top (hf_bot u), EReal.toReal_coe,
        ← EReal.coe_toReal hgb (hg_bot b), ← EReal.coe_add, EReal.coe_le_coe_iff] at hb
      rw [← EReal.coe_toReal hgb (hg_bot b), EReal.coe_le_coe_iff]
      change (g w).toReal + η (ContinuousLinearMap.inr ℝ E₁ E₂ (b - w)) - ε * ‖b - w‖ ≤
        (g b).toReal
      linarith

/-- Exact product characterization of `VariationalAnalysis.limitingSubdiff` for a separable sum
`(y, z) ↦ f y + g z` of proper lower semicontinuous functionals. -/
theorem mem_limitingSubdiff_add_prod_iff {f : E₁ → EReal} {g : E₂ → EReal} {y : E₁} {z : E₂}
    {ζ : (E₁ × E₂) →L[ℝ] ℝ} (hf_bot : ∀ a, f a ≠ ⊥) (hg_bot : ∀ b, g b ≠ ⊥)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g) :
    ζ ∈ VariationalAnalysis.limitingSubdiff (fun p : E₁ × E₂ ↦ f p.1 + g p.2) (y, z) ↔
      ζ.comp (ContinuousLinearMap.inl ℝ E₁ E₂) ∈ VariationalAnalysis.limitingSubdiff f y ∧
        ζ.comp (ContinuousLinearMap.inr ℝ E₁ E₂) ∈ VariationalAnalysis.limitingSubdiff g z := by
  constructor
  · rintro ⟨_, hsum_top, p, η, hmem, hp, hval, hη⟩
    have hfy_top : f y ≠ ⊤ := fun ht ↦
      hsum_top (by dsimp only; rw [ht, EReal.top_add_of_ne_bot (hg_bot z)])
    have hgz_top : g z ≠ ⊤ := fun ht ↦
      hsum_top (by dsimp only; rw [ht, EReal.add_top_of_ne_bot (hf_bot y)])
    have hpu_top : ∀ n, f (p n).1 ≠ ⊤ := fun n ht ↦
      (hmem n).2.1 (by dsimp only; rw [ht, EReal.top_add_of_ne_bot (hg_bot _)])
    have hpw_top : ∀ n, g (p n).2 ≠ ⊤ := fun n ht ↦
      (hmem n).2.1 (by dsimp only; rw [ht, EReal.add_top_of_ne_bot (hf_bot _)])
    have ⟨hval_f, hval_g⟩ := tendsto_add_lsc_components hf_bot hg_bot hf_lsc hg_lsc
      hpu_top hpw_top hfy_top hgz_top
      ((continuous_fst.tendsto (y, z)).comp hp) ((continuous_snd.tendsto (y, z)).comp hp) hval
    have hc₁ : Continuous (fun ω : (E₁ × E₂) →L[ℝ] ℝ ↦
        ω.comp (ContinuousLinearMap.inl ℝ E₁ E₂)) :=
      ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip
        (ContinuousLinearMap.inl ℝ E₁ E₂)).continuous
    have hc₂ : Continuous (fun ω : (E₁ × E₂) →L[ℝ] ℝ ↦
        ω.comp (ContinuousLinearMap.inr ℝ E₁ E₂)) :=
      ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip
        (ContinuousLinearMap.inr ℝ E₁ E₂)).continuous
    exact ⟨⟨hf_bot y, hfy_top, fun n ↦ (p n).1,
        fun n ↦ (η n).comp (ContinuousLinearMap.inl ℝ E₁ E₂),
        fun n ↦ (frechetSubdiff_add_prod_proj hf_bot hg_bot (hmem n)).1,
        (continuous_fst.tendsto (y, z)).comp hp, hval_f, (hc₁.tendsto ζ).comp hη⟩,
      ⟨hg_bot z, hgz_top, fun n ↦ (p n).2,
        fun n ↦ (η n).comp (ContinuousLinearMap.inr ℝ E₁ E₂),
        fun n ↦ (frechetSubdiff_add_prod_proj hf_bot hg_bot (hmem n)).2,
        (continuous_snd.tendsto (y, z)).comp hp, hval_g, (hc₂.tendsto ζ).comp hη⟩⟩
  · rintro ⟨h₁, h₂⟩
    have hprod := VariationalAnalysis.mem_limitingSubdiff_add_prod h₁ h₂
    have heq : (ζ.comp (ContinuousLinearMap.inl ℝ E₁ E₂)).comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
        (ζ.comp (ContinuousLinearMap.inr ℝ E₁ E₂)).comp (ContinuousLinearMap.snd ℝ E₁ E₂) = ζ := by
      apply ContinuousLinearMap.ext
      intro ⟨a, b⟩
      change ζ (a, 0) + ζ (0, b) = ζ (a, b)
      rw [← ζ.map_add, Prod.mk_add_mk, add_zero, zero_add]
    rwa [heq] at hprod

end SeparableProdCalculus

section CriticalPointCalculus

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Exact limiting-subdifferential characterization of `twoBlockCompositeObj f H g` at `(y, z)`
when `H` is `C¹` at `(y, z)` with partial gradients `g₁ (y, z)` and `g₂ (y, z)` and `f, g` are
proper lower semicontinuous. -/
theorem mem_limitingSubdiff_twoBlock_iff {f : E₁ → EReal} {H : E₁ × E₂ → ℝ} {g : E₂ → EReal}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {y : E₁} {z : E₂} {v₁ : E₁} {v₂ : E₂}
    (hf_bot : ∀ a, f a ≠ ⊥) (hg_bot : ∀ b, g b ≠ ⊥)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hH_c1 : ContDiffAt ℝ 1 H (y, z))
    (hH_grad : HasFDerivAt H
      ((innerSL ℝ (g₁ (y, z))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (y, z))).comp (.snd ℝ E₁ E₂)) (y, z)) :
    ((innerSL ℝ v₁).comp (.fst ℝ E₁ E₂) + (innerSL ℝ v₂).comp (.snd ℝ E₁ E₂)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂) ∈
        VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g) (WithLp.toLp 2 (y, z)) ↔
      innerSL ℝ (v₁ - g₁ (y, z)) ∈ VariationalAnalysis.limitingSubdiff f y ∧
        innerSL ℝ (v₂ - g₂ (y, z)) ∈ VariationalAnalysis.limitingSubdiff g z := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have hobj_eq : twoBlockCompositeObj f H g =
      (fun p : E₁ × E₂ ↦ (f p.1 + g p.2) + (H p : EReal)) ∘ e := by
    ext p
    simp only [Function.comp_apply, twoBlockCompositeObj_def, e]
    change f p.fst + (H (p.fst, p.snd) : EReal) + g p.snd =
      (f p.fst + g p.snd) + (H (p.fst, p.snd) : EReal)
    ac_rfl
  rw [hobj_eq, VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e]
  change _ ∈ VariationalAnalysis.limitingSubdiff
    (fun p : E₁ × E₂ ↦ (f p.1 + g p.2) + (H p : EReal)) (y, z) ↔ _
  rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hH_c1,
    hH_grad.fderiv, mem_limitingSubdiff_add_prod_iff hf_bot hg_bot hf_lsc hg_lsc]
  have hfst : (((innerSL ℝ v₁).comp (.fst ℝ E₁ E₂) + (innerSL ℝ v₂).comp (.snd ℝ E₁ E₂)) -
      ((innerSL ℝ (g₁ (y, z))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (y, z))).comp (.snd ℝ E₁ E₂))).comp
      (ContinuousLinearMap.inl ℝ E₁ E₂) = innerSL ℝ (v₁ - g₁ (y, z)) := by
    ext a
    simp
  have hsnd : (((innerSL ℝ v₁).comp (.fst ℝ E₁ E₂) + (innerSL ℝ v₂).comp (.snd ℝ E₁ E₂)) -
      ((innerSL ℝ (g₁ (y, z))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (y, z))).comp (.snd ℝ E₁ E₂))).comp
      (ContinuousLinearMap.inr ℝ E₁ E₂) = innerSL ℝ (v₂ - g₂ (y, z)) := by
    ext b
    simp
  rw [hfst, hsnd]

/-- Limiting critical-point characterization for $\Phi(y, z) = f(y) + H(y, z) + g(z)$ when `H` is
`C¹` at `(y_star, z_star)` and `f, g` are proper lower semicontinuous: `0 ∈ ∂Φ(y_star, z_star)` if
and only if `-g₁ (y_star, z_star) ∈ ∂f(y_star)` and `-g₂ (y_star, z_star) ∈ ∂g(z_star)`. -/
theorem zero_mem_limitingSubdiff_twoBlock_iff {f : E₁ → EReal} {H : E₁ × E₂ → ℝ} {g : E₂ → EReal}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {y_star : E₁} {z_star : E₂}
    (hf_bot : ∀ a, f a ≠ ⊥) (hg_bot : ∀ b, g b ≠ ⊥)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hH_c1 : ContDiffAt ℝ 1 H (y_star, z_star))
    (hH_grad : HasFDerivAt H
      ((innerSL ℝ (g₁ (y_star, z_star))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (y_star, z_star))).comp (.snd ℝ E₁ E₂)) (y_star, z_star)) :
    (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
          (WithLp.toLp 2 (y_star, z_star)) ↔
      innerSL ℝ (-g₁ (y_star, z_star)) ∈ VariationalAnalysis.limitingSubdiff f y_star ∧
        innerSL ℝ (-g₂ (y_star, z_star)) ∈ VariationalAnalysis.limitingSubdiff g z_star := by
  have h0 := mem_limitingSubdiff_twoBlock_iff (v₁ := 0) (v₂ := 0) hf_bot hg_bot hf_lsc hg_lsc
    hH_c1 hH_grad
  have hclm : ((innerSL ℝ (0 : E₁)).comp (.fst ℝ E₁ E₂) +
      (innerSL ℝ (0 : E₂)).comp (.snd ℝ E₁ E₂)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂) = 0 := by
    ext p; simp
  rw [hclm, zero_sub, zero_sub] at h0
  exact h0

end CriticalPointCalculus

end Papers.arxiv_1605_08290
