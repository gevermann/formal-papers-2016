module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupali Pandey, Sahadeo Padhye, "Extended
   Generalized Flett's Mean Value Theorem", arXiv:1604.07248 (v1),
   https://arxiv.org/abs/1604.07248. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Difference Quotients and Boundary-Derivative Rolle Lemma

Core notation and calculus helpers for `arXiv:1604.07248v1` (*Extended Generalised Flett's Mean
Value Theorem* by Rupali Pandey and Sahadeo Padhye).

## Main declarations

- `Papers.arxiv_1604_07248.diffQuotient`: the $n$-th derivative difference quotient
  ${}_a^b K(f^n, g^n) = (f^{(n)}(b) - f^{(n)}(a)) / (g^{(n)}(b) - g^{(n)}(a))$.
- `Papers.arxiv_1604_07248.slopeQuotient`: the $n$-th derivative slope quotient
  ${}_a^b K(f^n) = (f^{(n)}(b) - f^{(n)}(a)) / (b - a)$.
- `Papers.arxiv_1604_07248.lagrange_mvt`: Lagrange's Mean Value Theorem on $[a, b]$.
- `Papers.arxiv_1604_07248.exists_deriv_eq_zero_of_boundary_sign`: Flett-type boundary-derivative
  Rolle principle for continuous functions on $[a, b]$ differentiable at $b$.

## Source correspondence

- Section 1 (`main.tex:120-125`): Lagrange's Mean Value Theorem (`lagrange_mvt`).
- Section 2 (`main.tex:145-160`): Notations ${}_a^b K(f^n, g^n)$ (`diffQuotient`) and
  ${}_a^b K(f^n)$ (`slopeQuotient`), and Lagrange's theorem in slope notation
  (`lagrange_mvt_notation`).
-/

namespace Papers.arxiv_1604_07248

open Set Filter
open scoped Topology

public section

/-- The $n$-th derivative difference quotient ${}_a^b K(f^n, g^n) =
\frac{f^{(n)}(b) - f^{(n)}(a)}{g^{(n)}(b) - g^{(n)}(a)}$ (`main.tex:154`). -/
@[expose] noncomputable def diffQuotient (f g : ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  (iteratedDeriv n f b - iteratedDeriv n f a) / (iteratedDeriv n g b - iteratedDeriv n g a)

/-- The $n$-th derivative slope quotient ${}_a^b K(f^n) =
\frac{f^{(n)}(b) - f^{(n)}(a)}{b - a}$ (`main.tex:154-155`). -/
@[expose] noncomputable def slopeQuotient (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  (iteratedDeriv n f b - iteratedDeriv n f a) / (b - a)

@[simp]
lemma diffQuotient_apply (f g : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    diffQuotient f g n a b =
      (iteratedDeriv n f b - iteratedDeriv n f a) / (iteratedDeriv n g b - iteratedDeriv n g a) :=
  rfl

@[simp]
lemma slopeQuotient_apply (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    slopeQuotient f n a b = (iteratedDeriv n f b - iteratedDeriv n f a) / (b - a) :=
  rfl

lemma diffQuotient_zero (f g : ℝ → ℝ) (a b : ℝ) :
    diffQuotient f g 0 a b = (f b - f a) / (g b - g a) := by
  simp

lemma slopeQuotient_zero (f : ℝ → ℝ) (a b : ℝ) :
    slopeQuotient f 0 a b = (f b - f a) / (b - a) := by
  simp

lemma slopeQuotient_div_slopeQuotient (f g : ℝ → ℝ) (n : ℕ) {a b : ℝ} (hab : a ≠ b) :
    slopeQuotient f n a b / slopeQuotient g n a b = diffQuotient f g n a b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [slopeQuotient_apply, diffQuotient_apply]
  rw [div_div_div_cancel_right₀ hba]

/-- **Lagrange's Mean Value Theorem** (`main.tex:120-125`): if $a < b$, $f$ is continuous on
$[a, b]$, and $f$ is differentiable on $(a, b)$, then there exists $c \in (a, b)$ with
$f'(c) = (f(b) - f(a)) / (b - a)$. -/
theorem lagrange_mvt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) :=
  exists_deriv_eq_slope f hab hfc hfd

/-- Lagrange's Mean Value Theorem written with the paper's slope notation ${}_a^b K(f)$
(`main.tex:157-159`). -/
theorem lagrange_mvt_notation {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ η ∈ Ioo a b, deriv f η = slopeQuotient f 0 a b := by
  simpa [slopeQuotient_zero] using lagrange_mvt hab hfc hfd

/-- If $h : \mathbb{R} \to \mathbb{R}$ is differentiable at $b$ with $\mathrm{deriv}\,h\,b < 0$
and $a < b$, then there exists $x_1 \in (a, b)$ such that $h(b) < h(x_1)$. -/
theorem exists_point_gt_of_deriv_neg {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hdb : DifferentiableAt ℝ h b) (hneg : deriv h b < 0) :
    ∃ x₁ ∈ Ioo a b, h b < h x₁ := by
  have hlim : Tendsto (slope h b) (𝓝[≠] b) (𝓝 (deriv h b)) :=
    hasDerivAt_iff_tendsto_slope.mp hdb.hasDerivAt
  have hev : ∀ᶠ x in 𝓝[≠] b, slope h b x < 0 :=
    hlim.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  set x₁ := b - min ((b - a) / 2) (δ / 2)
  have hmin_pos : 0 < min ((b - a) / 2) (δ / 2) :=
    lt_min (half_pos (sub_pos.mpr hab)) (half_pos hδ_pos)
  have hx₁_lt_b : x₁ < b := sub_lt_self b hmin_pos
  have ha_lt_x₁ : a < x₁ := by
    have h1 : min ((b - a) / 2) (δ / 2) ≤ (b - a) / 2 := min_le_left _ _
    linarith
  have hx₁_dist : dist x₁ b < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx₁_lt_b), neg_sub]
    have h2 : min ((b - a) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    linarith
  have hquot : (h x₁ - h b) / (x₁ - b) < 0 := by
    simpa [slope_def_field] using hδ hx₁_dist hx₁_lt_b.ne
  have hx₁_sub_neg : x₁ - b < 0 := sub_neg.mpr hx₁_lt_b
  have hnum_pos : 0 < h x₁ - h b := by
    by_contra hle
    push Not at hle
    have hge : 0 ≤ (h x₁ - h b) / (x₁ - b) := div_nonneg_of_nonpos hle hx₁_sub_neg.le
    linarith
  exact ⟨x₁, ⟨ha_lt_x₁, hx₁_lt_b⟩, sub_pos.mp hnum_pos⟩

/-- If $h : \mathbb{R} \to \mathbb{R}$ is differentiable at $b$ with $0 < \mathrm{deriv}\,h\,b$
and $a < b$, then there exists $x_1 \in (a, b)$ such that $h(x_1) < h(b)$. -/
theorem exists_point_lt_of_deriv_pos {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hdb : DifferentiableAt ℝ h b) (hpos : 0 < deriv h b) :
    ∃ x₁ ∈ Ioo a b, h x₁ < h b := by
  have hneg : deriv (fun x ↦ -h x) b < 0 := by
    change deriv (-h) b < 0
    rw [deriv.neg]
    linarith
  obtain ⟨x₁, hx₁, hlt⟩ := exists_point_gt_of_deriv_neg hab hdb.neg hneg
  exact ⟨x₁, hx₁, neg_lt_neg_iff.mp hlt⟩

/-- **Flett-type boundary-derivative Rolle principle**: if $h$ is continuous on $[a, b]$ ($a < b$),
differentiable at $b$, and either $h(b) = h(a)$ or $(h(b) - h(a)) \cdot \mathrm{deriv}\,h\,b < 0$,
then there exists $\xi \in (a, b)$ with $\mathrm{deriv}\,h\,\xi = 0$. -/
theorem exists_deriv_eq_zero_of_boundary_sign {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hhc : ContinuousOn h (Icc a b)) (hdb : DifferentiableAt ℝ h b)
    (hsign : h b = h a ∨ (h b - h a) * deriv h b < 0) :
    ∃ ξ ∈ Ioo a b, deriv h ξ = 0 := by
  rcases hsign with heq | hneg
  · exact exists_deriv_eq_zero hab hhc heq.symm
  · rcases lt_trichotomy (h b) (h a) with hlt | heq | hgt
    · have hderiv_pos : 0 < deriv h b := by
        by_contra hle
        push Not at hle
        have hnonneg : 0 ≤ (h b - h a) * deriv h b :=
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) hle
        linarith
      obtain ⟨x₁, ⟨ha_x₁, hx₁_b⟩, hx₁_lt⟩ := exists_point_lt_of_deriv_pos hab hdb hderiv_pos
      have hsub : Icc a x₁ ⊆ Icc a b := Icc_subset_Icc_right hx₁_b.le
      have hmem : h b ∈ Icc (h x₁) (h a) := ⟨hx₁_lt.le, hlt.le⟩
      obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc' ha_x₁.le (hhc.mono hsub) hmem
      have hx₂_lt_b : x₂ < b := lt_of_le_of_lt hx₂_mem.2 hx₁_b
      have ha_lt_x₂ : a < x₂ := by
        refine lt_of_le_of_ne hx₂_mem.1 ?_
        rintro rfl
        linarith
      obtain ⟨ξ, hξ_mem, hξ_deriv⟩ :=
        exists_deriv_eq_zero hx₂_lt_b (hhc.mono (Icc_subset_Icc_left ha_lt_x₂.le)) hx₂_eq
      exact ⟨ξ, ⟨lt_trans ha_lt_x₂ hξ_mem.1, hξ_mem.2⟩, hξ_deriv⟩
    · exact exists_deriv_eq_zero hab hhc heq.symm
    · have hderiv_neg : deriv h b < 0 := by
        by_contra hle
        push Not at hle
        have hnonneg : 0 ≤ (h b - h a) * deriv h b := mul_nonneg (sub_nonneg.mpr hgt.le) hle
        linarith
      obtain ⟨x₁, ⟨ha_x₁, hx₁_b⟩, hx₁_gt⟩ := exists_point_gt_of_deriv_neg hab hdb hderiv_neg
      have hsub : Icc a x₁ ⊆ Icc a b := Icc_subset_Icc_right hx₁_b.le
      have hmem : h b ∈ Icc (h a) (h x₁) := ⟨hgt.le, hx₁_gt.le⟩
      obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc ha_x₁.le (hhc.mono hsub) hmem
      have hx₂_lt_b : x₂ < b := lt_of_le_of_lt hx₂_mem.2 hx₁_b
      have ha_lt_x₂ : a < x₂ := by
        refine lt_of_le_of_ne hx₂_mem.1 ?_
        rintro rfl
        linarith
      obtain ⟨ξ, hξ_mem, hξ_deriv⟩ :=
        exists_deriv_eq_zero hx₂_lt_b (hhc.mono (Icc_subset_Icc_left ha_lt_x₂.le)) hx₂_eq
      exact ⟨ξ, ⟨lt_trans ha_lt_x₂ hξ_mem.1, hξ_mem.2⟩, hξ_deriv⟩

end

end Papers.arxiv_1604_07248
