module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupali Pandey, Sahadeo Padhye, "Extended
   Generalized Flett's Mean Value Theorem", arXiv:1604.07248 (v1),
   https://arxiv.org/abs/1604.07248. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1604_07248.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact

/-!
# Flett's Mean Value Theorems I and II

Formalization of Section 2 of `arXiv:1604.07248v1` (*Extended Generalised Flett's Mean Value
Theorem* by Rupali Pandey and Sahadeo Padhye), covering Flett's Mean Value Theorem-I (integral
mean value theorem on an open interval), Flett's Mean Value Theorem-II, and the cubic curve
tangent example.

## Main declarations

- `Papers.arxiv_1604_07248.flett_mvt_one`: Flett's Mean Value Theorem-I (`main.tex:165-173`).
- `Papers.arxiv_1604_07248.flett_mvt_two`: Flett's Mean Value Theorem-II (`main.tex:175-178`).
- `Papers.arxiv_1604_07248.flett_example_cubic`: tangent problem for $y = x^3$ on $[-2, 2]$
  (`main.tex:182-198`).

## Source correspondence

- Theorem 2.1 (`main.tex:165-173`): Flett's Mean Value Theorem-I (`flett_mvt_one`).
- Theorem 2.2 (`main.tex:175-178`): Flett's Mean Value Theorem-II (`flett_mvt_two`).
- Example 2.3 (`main.tex:182-198`): Cubic curve example (`flett_example_cubic`).

## Formalization notes

Minor typographical slips in `main.tex:176` ($C[A,b]$ for $C[a,b]$) and `main.tex:184,198`
($X = [-2, 2]$ and $T = [-1, 1]$ for the curve points $(-2, -8)$ and $(1, 1)$) are resolved
without affecting the mathematical statements.
-/

namespace Papers.arxiv_1604_07248

open Set Filter intervalIntegral
open scoped Topology

private lemma integral_pos_of_nonneg_of_pos {h : ℝ → ℝ} {a b x₀ : ℝ} (hab : a < b)
    (hhc : ContinuousOn h (Icc a b)) (hnonneg : ∀ x ∈ Icc a b, 0 ≤ h x)
    (hx₀_mem : x₀ ∈ Icc a b) (hx₀_pos : 0 < h x₀) :
    0 < ∫ t in a..b, h t := by
  have hev : ∀ᶠ x in 𝓝[Icc a b] x₀, h x₀ / 2 < h x :=
    (hhc x₀ hx₀_mem).eventually (Ioi_mem_nhds (half_lt_self hx₀_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let u := max a (x₀ - δ / 2)
  let v := min b (x₀ + δ / 2)
  have hu_ge_a : a ≤ u := le_max_left _ _
  have hv_le_b : v ≤ b := min_le_left _ _
  have hu_lt_v : u < v := by
    refine max_lt (lt_min hab (by linarith [hx₀_mem.1])) ?_
    refine lt_min ?_ (by linarith)
    linarith [hx₀_mem.2]
  have hint_h : IntervalIntegrable h MeasureTheory.volume a b :=
    hhc.intervalIntegrable_of_Icc hab.le
  have hint_au : IntervalIntegrable h MeasureTheory.volume a u :=
    hint_h.mono_set (by
      rw [uIcc_of_le hu_ge_a, uIcc_of_le hab.le]
      exact Icc_subset_Icc_right (le_trans hu_lt_v.le hv_le_b))
  have hint_uv : IntervalIntegrable h MeasureTheory.volume u v :=
    hint_h.mono_set (by
      rw [uIcc_of_le hu_lt_v.le, uIcc_of_le hab.le]
      exact Icc_subset_Icc hu_ge_a hv_le_b)
  have hint_ub : IntervalIntegrable h MeasureTheory.volume u b :=
    hint_h.mono_set (by
      rw [uIcc_of_le (le_trans hu_lt_v.le hv_le_b), uIcc_of_le hab.le]
      exact Icc_subset_Icc_left hu_ge_a)
  have hint_vb : IntervalIntegrable h MeasureTheory.volume v b :=
    hint_h.mono_set (by
      rw [uIcc_of_le hv_le_b, uIcc_of_le hab.le]
      exact Icc_subset_Icc_left (le_trans hu_ge_a hu_lt_v.le))
  have hsplit1 : ∫ t in a..b, h t = (∫ t in a..u, h t) + ∫ t in u..b, h t :=
    (integral_add_adjacent_intervals hint_au hint_ub).symm
  have hsplit2 : ∫ t in u..b, h t = (∫ t in u..v, h t) + ∫ t in v..b, h t :=
    (integral_add_adjacent_intervals hint_uv hint_vb).symm
  have h1_nonneg : 0 ≤ ∫ t in a..u, h t := by
    have h0 : ∫ _t in a..u, (0 : ℝ) ≤ ∫ t in a..u, h t :=
      integral_mono_on hu_ge_a intervalIntegrable_const hint_au fun x hx ↦
        hnonneg x ⟨hx.1, le_trans hx.2 (le_trans hu_lt_v.le hv_le_b)⟩
    simpa using h0
  have h3_nonneg : 0 ≤ ∫ t in v..b, h t := by
    have h0 : ∫ _t in v..b, (0 : ℝ) ≤ ∫ t in v..b, h t :=
      integral_mono_on hv_le_b intervalIntegrable_const hint_vb fun x hx ↦
        hnonneg x ⟨le_trans hu_ge_a (le_trans hu_lt_v.le hx.1), hx.2⟩
    simpa using h0
  have h2_pos : 0 < ∫ t in u..v, h t := by
    have hlow : ∀ x ∈ Icc u v, h x₀ / 2 ≤ h x := by
      intro x hx
      have hx_in : x ∈ Icc a b := ⟨le_trans hu_ge_a hx.1, le_trans hx.2 hv_le_b⟩
      have hx_dist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have hlo : x₀ - δ / 2 ≤ x := le_trans (le_max_right _ _) hx.1
        have hhi : x ≤ x₀ + δ / 2 := le_trans hx.2 (min_le_right _ _)
        constructor <;> linarith
      exact (hδ hx_dist hx_in).le
    have hmono : ∫ _t in u..v, h x₀ / 2 ≤ ∫ t in u..v, h t :=
      integral_mono_on hu_lt_v.le intervalIntegrable_const hint_uv hlow
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hmul_pos : 0 < (v - u) * (h x₀ / 2) :=
      mul_pos (sub_pos.mpr hu_lt_v) (half_pos hx₀_pos)
    linarith
  linarith

private lemma strict_bounds_of_integral_eq {g : ℝ → ℝ} {a b x_min x_max : ℝ} (hab : a < b)
    (hgc : ContinuousOn g (Icc a b))
    (hx_min : x_min ∈ Icc a b) (hx_max : x_max ∈ Icc a b)
    (hmin : ∀ x ∈ Icc a b, g x_min ≤ g x) (hmax : ∀ x ∈ Icc a b, g x ≤ g x_max)
    (hmn : g x_min < g x_max) :
    g x_min < (1 / (b - a)) * ∫ t in a..b, g t ∧
      (1 / (b - a)) * ∫ t in a..b, g t < g x_max := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint_g : IntervalIntegrable g MeasureTheory.volume a b :=
    hgc.intervalIntegrable_of_Icc hab.le
  have hle_m : g x_min ≤ (1 / (b - a)) * ∫ t in a..b, g t := by
    have h1 : ∫ _t in a..b, g x_min ≤ ∫ t in a..b, g t :=
      integral_mono_on hab.le intervalIntegrable_const hint_g hmin
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hba]
    linarith
  have hle_M : (1 / (b - a)) * ∫ t in a..b, g t ≤ g x_max := by
    have h1 : ∫ t in a..b, g t ≤ ∫ _t in a..b, g x_max :=
      integral_mono_on hab.le hint_g intervalIntegrable_const hmax
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hba]
    linarith
  refine ⟨lt_of_le_of_ne hle_m ?_, lt_of_le_of_ne hle_M ?_⟩
  · intro heq
    have hcont_sub : ContinuousOn (fun x ↦ g x - g x_min) (Icc a b) :=
      hgc.sub continuousOn_const
    have hpos := integral_pos_of_nonneg_of_pos hab hcont_sub
      (fun x hx ↦ sub_nonneg.mpr (hmin x hx)) hx_max (sub_pos.mpr hmn)
    rw [integral_sub hint_g intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul] at hpos
    rw [one_div, inv_mul_eq_div, eq_div_iff hba.ne'] at heq
    linarith
  · intro heq
    have hcont_sub : ContinuousOn (fun x ↦ g x_max - g x) (Icc a b) :=
      continuousOn_const.sub hgc
    have hpos := integral_pos_of_nonneg_of_pos hab hcont_sub
      (fun x hx ↦ sub_nonneg.mpr (hmax x hx)) hx_min (sub_pos.mpr hmn)
    rw [integral_sub intervalIntegrable_const hint_g, intervalIntegral.integral_const,
      smul_eq_mul] at hpos
    rw [one_div, inv_mul_eq_div, div_eq_iff hba.ne'] at heq
    linarith

private noncomputable def flettAux (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if x = a then deriv f a else (f x - f a) / (x - a)

private lemma flettAux_apply_of_ne {f : ℝ → ℝ} {a x : ℝ} (hxa : x ≠ a) :
    flettAux f a x = (f x - f a) / (x - a) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hxa

private lemma flettAux_apply_self (f : ℝ → ℝ) (a : ℝ) :
    flettAux f a a = deriv f a :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma continuousOn_flettAux {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hda : DifferentiableAt ℝ f a) :
    ContinuousOn (flettAux f a) (Icc a b) := by
  intro x hx
  by_cases hxa : x = a
  · subst hxa
    have hlim : Tendsto (slope f x) (𝓝[≠] x) (𝓝 (deriv f x)) :=
      hasDerivAt_iff_tendsto_slope.mp hda.hasDerivAt
    have hlim' : Tendsto (flettAux f x) (𝓝[≠] x) (𝓝 (flettAux f x x)) := by
      rw [flettAux_apply_self]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x)
      rw [slope_def_field, flettAux_apply_of_ne hy]
    change Tendsto (flettAux f x) (𝓝[Icc x b] x) (𝓝 (flettAux f x x))
    rw [← insert_sdiff_self_of_mem hx, nhdsWithin_insert, tendsto_sup]
    exact ⟨tendsto_pure_nhds _ _, hlim'.mono_left (nhdsWithin_mono _ fun _ hy ↦ hy.2)⟩
  · have hx_gt : a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
    have hquot : ContinuousWithinAt (fun y ↦ (f y - f a) / (y - a)) (Icc a b) x :=
      ((hfc x hx).sub continuousWithinAt_const).div
        (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hxa)
    refine hquot.congr_of_eventuallyEq ?_ (flettAux_apply_of_ne hxa)
    have hev : Ioi a ∈ 𝓝 x := Ioi_mem_nhds hx_gt
    filter_upwards [nhdsWithin_le_nhds hev] with y (hy : a < y)
    exact flettAux_apply_of_ne hy.ne'

private lemma hasDerivAt_flettAux {f : ℝ → ℝ} {a x : ℝ} (hxa : a < x)
    (hdx : DifferentiableAt ℝ f x) :
    HasDerivAt (flettAux f a) ((deriv f x - flettAux f a x) / (x - a)) x := by
  have hsub : x - a ≠ 0 := sub_ne_zero.mpr hxa.ne'
  have h1 : HasDerivAt (fun y ↦ f y - f a) (deriv f x) x := hdx.hasDerivAt.sub_const (f a)
  have h2 : HasDerivAt (fun y ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
  have hdiv := h1.div h2 hsub
  have heq_val :
      (deriv f x * (x - a) - (f x - f a) * 1) / (x - a) ^ 2 =
        (deriv f x - flettAux f a x) / (x - a) := by
    rw [flettAux_apply_of_ne hxa.ne']
    field_simp
  rw [heq_val] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hxa] with y (hy : a < y)
  exact flettAux_apply_of_ne hy.ne'

public section

/-- **Flett's Mean Value Theorem-I** (`main.tex:165-173`, citing Flett 1958): if $g$ is continuous
on $[a, b]$ with $a < b$, then there exists $\eta \in (a, b)$ such that
$$g(\eta) = \frac{1}{b - a} \int_a^b g(t)\,dt.$$ -/
theorem flett_mvt_one {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) :
    ∃ η ∈ Ioo a b, g η = (1 / (b - a)) * ∫ t in a..b, g t := by
  obtain ⟨x_min, hx_min, hmin_prop⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hgc
  obtain ⟨x_max, hx_max, hmax_prop⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hgc
  have hmin : ∀ x ∈ Icc a b, g x_min ≤ g x := fun x hx ↦ hmin_prop hx
  have hmax : ∀ x ∈ Icc a b, g x ≤ g x_max := fun x hx ↦ hmax_prop hx
  have hm_le_M : g x_min ≤ g x_max := hmin x_max hx_max
  rcases eq_or_lt_of_le hm_le_M with heq | hlt
  · let η := (a + b) / 2
    have hη_mem : η ∈ Ioo a b := ⟨by dsimp [η]; linarith, by dsimp [η]; linarith⟩
    have hconst : ∀ x ∈ Icc a b, g x = g x_min := fun x hx ↦
      le_antisymm (heq ▸ hmax x hx) (hmin x hx)
    have hint_eq : ∫ t in a..b, g t = ∫ _t in a..b, g x_min :=
      integral_congr fun x hx ↦ hconst x (by rwa [uIcc_of_le hab.le] at hx)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_eq
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    refine ⟨η, hη_mem, ?_⟩
    rw [hconst η (Ioo_subset_Icc_self hη_mem), hint_eq]
    field_simp
  · obtain ⟨hlow, hhigh⟩ := strict_bounds_of_integral_eq hab hgc hx_min hx_max hmin hmax hlt
    rcases le_total x_min x_max with hord | hord
    · have hsub : Icc x_min x_max ⊆ Icc a b := Icc_subset_Icc hx_min.1 hx_max.2
      obtain ⟨η, hη_mem, hη_eq⟩ :=
        intermediate_value_Icc hord (hgc.mono hsub) ⟨hlow.le, hhigh.le⟩
      have hne_min : η ≠ x_min := by
        rintro rfl
        linarith
      have hne_max : η ≠ x_max := by
        rintro rfl
        linarith
      have ha_lt : a < η := lt_of_le_of_lt hx_min.1 (lt_of_le_of_ne hη_mem.1 (Ne.symm hne_min))
      have hlt_b : η < b := lt_of_lt_of_le (lt_of_le_of_ne hη_mem.2 hne_max) hx_max.2
      exact ⟨η, ⟨ha_lt, hlt_b⟩, hη_eq⟩
    · have hsub : Icc x_max x_min ⊆ Icc a b := Icc_subset_Icc hx_max.1 hx_min.2
      obtain ⟨η, hη_mem, hη_eq⟩ :=
        intermediate_value_Icc' hord (hgc.mono hsub) ⟨hlow.le, hhigh.le⟩
      have hne_min : η ≠ x_min := by
        rintro rfl
        linarith
      have hne_max : η ≠ x_max := by
        rintro rfl
        linarith
      have ha_lt : a < η := lt_of_le_of_lt hx_max.1 (lt_of_le_of_ne hη_mem.1 (Ne.symm hne_max))
      have hlt_b : η < b := lt_of_lt_of_le (lt_of_le_of_ne hη_mem.2 hne_min) hx_min.2
      exact ⟨η, ⟨ha_lt, hlt_b⟩, hη_eq⟩

/-- **Flett's Mean Value Theorem-II** (`main.tex:175-178`, citing Flett 1958): if $f$ is continuous
on $[a, b]$ and differentiable on $(a, b)$ ($a < b$), differentiable at $a$ and $b$, and satisfies
$f'(a) = f'(b)$, then there exists $\eta \in (a, b)$ such that
$$f'(\eta) = {}_a^\eta K(f) = \frac{f(\eta) - f(a)}{\eta - a}.$$ -/
theorem flett_mvt_two {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hda : DifferentiableAt ℝ f a) (hdb : DifferentiableAt ℝ f b)
    (hderiv_eq : deriv f a = deriv f b) :
    ∃ η ∈ Ioo a b, deriv f η = slopeQuotient f 0 a η := by
  let h := flettAux f a
  have hhc : ContinuousOn h (Icc a b) := continuousOn_flettAux hab hfc hda
  have hhdb_has : HasDerivAt h ((deriv f b - h b) / (b - a)) b := hasDerivAt_flettAux hab hdb
  have hhdb : DifferentiableAt ℝ h b := hhdb_has.differentiableAt
  have hderiv_hb : deriv h b = -(h b - h a) / (b - a) := by
    rw [hhdb_has.deriv]
    dsimp [h]
    rw [flettAux_apply_self, hderiv_eq]
    ring
  have hsign : h b = h a ∨ (h b - h a) * deriv h b < 0 := by
    by_cases heq : h b = h a
    · exact Or.inl heq
    · right
      rw [hderiv_hb]
      have hsq : 0 < (h b - h a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr heq)
      have hba : 0 < b - a := sub_pos.mpr hab
      have hval : (h b - h a) * (-(h b - h a) / (b - a)) = -((h b - h a) ^ 2 / (b - a)) := by
        ring
      rw [hval]
      linarith [div_pos hsq hba]
  obtain ⟨η, hη_mem, hη_zero⟩ := exists_deriv_eq_zero_of_boundary_sign hab hhc hhdb hsign
  have hdη_f : DifferentiableAt ℝ f η := hfd.differentiableAt (Ioo_mem_nhds hη_mem.1 hη_mem.2)
  have hdη_h : HasDerivAt h ((deriv f η - h η) / (η - a)) η := hasDerivAt_flettAux hη_mem.1 hdη_f
  have hquot_zero : (deriv f η - h η) / (η - a) = 0 := by
    rw [← hdη_h.deriv]
    exact hη_zero
  have hη_sub_ne : η - a ≠ 0 := (sub_pos.mpr hη_mem.1).ne'
  have hderiv_eq_h : deriv f η = h η :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp hquot_zero).resolve_right hη_sub_ne)
  refine ⟨η, hη_mem, ?_⟩
  rw [hderiv_eq_h, slopeQuotient_zero]
  exact flettAux_apply_of_ne hη_mem.1.ne'

/-- **Cubic tangent example** (`main.tex:182-198`, citing Hutník–Molnárová 2015): for
$f(x) = x^3$ on $[-2, 2]$, $f'(-2) = 12 = f'(2)$, Flett's Mean Value Theorem-II applies, and
$\eta = 1 \in (-2, 2)$ is the unique interior point satisfying $f'(\eta) = {}_{-2}^\eta K(f)$,
yielding the point $(1, 1)$ on $y = x^3$. -/
theorem flett_example_cubic :
    let f : ℝ → ℝ := fun x ↦ x ^ 3
    deriv f (-2) = deriv f 2 ∧
      (∀ η ∈ Ioo (-2 : ℝ) 2, deriv f η = slopeQuotient f 0 (-2) η ↔ η = 1) ∧
      f 1 = 1 := by
  intro f
  have hderiv : ∀ x : ℝ, deriv f x = 3 * x ^ 2 := by
    intro x
    have h1 : HasDerivAt f (3 * x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x)
    exact h1.deriv
  refine ⟨?_, ?_, by norm_num [f]⟩
  · rw [hderiv (-2), hderiv 2]
    norm_num
  · intro η hη
    rw [hderiv η, slopeQuotient_zero]
    have hne : η + 2 ≠ 0 := by linarith [hη.1]
    have hsub : η - (-2 : ℝ) = η + 2 := by ring
    rw [hsub]
    have hf_sub : f η - f (-2) = (η + 2) * (η ^ 2 - 2 * η + 4) := by
      dsimp [f]
      ring
    rw [hf_sub, mul_div_cancel_left₀ _ hne]
    constructor
    · intro heq
      have hfac : (η + 2) * (η - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith [hη.1]
      · exact sub_eq_zero.mp h2
    · rintro rfl
      norm_num

end

end Papers.arxiv_1604_07248
