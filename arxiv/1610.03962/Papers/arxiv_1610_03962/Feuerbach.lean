module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Hofbauer, "A simple proof of
   Feuerbach's theorem", arXiv:1610.03962 (v1), https://arxiv.org/abs/1610.03962v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.NinePointCircle
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Papers.arxiv_1610_03962.TriangleCenters
public import Papers.arxiv_1610_03962.TriangleGeometry

import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Euler's Theorem, Feuerbach's Theorem, and the Circumcenter–Orthocenter Distance Formula

This module completes the formalization of Franz Hofbauer's paper *A simple proof of Feuerbach's
Theorem* (`arXiv:1610.03962v1`), proving:

1. **Euler's Theorem** (Theorem 1): $\lvert OI \rvert^2 = R^2 - 2Rr$, together with the
   inequality $2r \le R$ and equality characterization $2r = R \iff \triangle ABC$ is equilateral.
2. **Feuerbach's Theorem for the Incircle** (Theorem 2):
   $\lvert IN \rvert = \frac{1}{2}R - r$, implying internal tangency
   `t.insphere.IsIntTangent t.ninePointCircle` (and strict circle distinctness for
   nonequilateral triangles).
3. **Feuerbach's Theorem for the Excircles** (Theorem 3 and Abstract):
   $\lvert I_c N \rvert = \frac{1}{2}R + r_c$ and $\lvert I_i N \rvert = \frac{1}{2}R + r_i$ for
   all $i \in \mathrm{Fin}\,3$, implying external tangency
   `t.ninePointCircle.IsExtTangent (t.exsphere {i})` for all three excircles.
4. **Orthocenter Distance Theorem** (Theorem 4): $\lvert OH \rvert^2 = 9R^2 - (a^2 + b^2 + c^2)$.
5. **Non-vacuity Instantiation**: explicit verification on the $(3, 4, 5)$ right triangle in
   $\mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_1610_03962.euler_dist_circumcenter_incenter_sq`,
  `two_mul_inradius_le_circumradius`, `two_mul_inradius_eq_circumradius_iff_equilateral`:
  Euler's distance formula $\lvert OI \rvert^2 = R^2 - 2Rr$ and sharpness at equilateral triangles.
* `Papers.arxiv_1610_03962.feuerbach_dist_incenter_ninePointCircle`,
  `insphere_isIntTangent_ninePointCircle`,
  `insphere_isIntTangent_and_ne_ninePointCircle_of_not_equilateral`:
  Feuerbach's distance $\lvert IN \rvert = \frac{1}{2}R - r$ and internal tangency of the incircle
  to the nine-point circle.
* `Papers.arxiv_1610_03962.feuerbach_dist_excenterC_ninePointCircle`,
  `feuerbach_dist_excenter_ninePointCircle`, `ninePointCircle_isExtTangent_exsphereC`,
  `ninePointCircle_isExtTangent_exsphere`:
  Feuerbach's distance $\lvert I_i N \rvert = \frac{1}{2}R + r_i$ and external tangency of the
  nine-point circle to all three excircles.
* `Papers.arxiv_1610_03962.feuerbach_theorem`: complete statement of Feuerbach's theorem for
  nonequilateral triangles.
* `Papers.arxiv_1610_03962.dist_circumcenter_orthocenter_sq`:
  $\lvert OH \rvert^2 = 9R^2 - (a^2 + b^2 + c^2)$.

## Source correspondence

* Theorem 1 (`main.tex`, lines 143–148):
  `euler_dist_circumcenter_incenter_sq`, `two_mul_inradius_le_circumradius`,
  `two_mul_inradius_eq_circumradius_iff_equilateral`.
* Theorem 2 (`main.tex`, lines 151–163):
  `feuerbach_dist_incenter_ninePointCircle_sq`, `feuerbach_dist_incenter_ninePointCircle`.
* Theorem 3 (`main.tex`, lines 166–178):
  `feuerbach_dist_excenterC_ninePointCircle_sq`, `feuerbach_dist_excenterC_ninePointCircle`,
  `feuerbach_dist_excenter_ninePointCircle`.
* Tangency conclusions (`main.tex`, lines 75–77, 180–182):
  `insphere_isIntTangent_ninePointCircle`,
  `insphere_isIntTangent_and_ne_ninePointCircle_of_not_equilateral`,
  `ninePointCircle_isExtTangent_exsphereC`, `ninePointCircle_isExtTangent_exsphere`,
  `feuerbach_theorem`.
* Theorem 4 (`main.tex`, lines 186–191):
  `dist_circumcenter_orthocenter_sq`.
-/

@[expose] public section

open Affine EuclideanGeometry

namespace Papers.arxiv_1610_03962

section MainTheorems

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Euler's theorem** (Theorem 1): $\lvert OI \rvert^2 = R^2 - 2Rr$. -/
theorem euler_dist_circumcenter_incenter_sq (t : Triangle ℝ P) :
    dist t.circumcenter t.incenter ^ 2 =
      t.circumradius ^ 2 - 2 * t.circumradius * t.inradius := by
  have hs : semiperimeter t ≠ 0 := (semiperimeter_pos t).ne'
  have hsum : sideA t + sideB t + sideC t = 2 * semiperimeter t := by
    rw [semiperimeter_def]
    ring
  rw [dist_comm, dist_eq_norm_vsub, incenter_vsub_circumcenter, incenterVec_def,
    norm_linear_comb_sq]
  have hd :
      sideA t / (2 * semiperimeter t) + sideB t / (2 * semiperimeter t) +
        sideC t / (2 * semiperimeter t) = 1 := by
    field_simp
    linarith
  have hcross :
      sideA t ^ 2 * (sideB t / (2 * semiperimeter t)) * (sideC t / (2 * semiperimeter t)) +
        sideB t ^ 2 * (sideA t / (2 * semiperimeter t)) * (sideC t / (2 * semiperimeter t)) +
        sideC t ^ 2 * (sideA t / (2 * semiperimeter t)) * (sideB t / (2 * semiperimeter t)) =
      2 * (t.inradius * t.circumradius) := by
    rw [inradius_mul_circumradius]
    calc
      sideA t ^ 2 * (sideB t / (2 * semiperimeter t)) * (sideC t / (2 * semiperimeter t)) +
          sideB t ^ 2 * (sideA t / (2 * semiperimeter t)) * (sideC t / (2 * semiperimeter t)) +
          sideC t ^ 2 * (sideA t / (2 * semiperimeter t)) * (sideB t / (2 * semiperimeter t)) =
          sideA t * sideB t * sideC t * (sideA t + sideB t + sideC t) /
            (4 * semiperimeter t ^ 2) := by
        ring
      _ = sideA t * sideB t * sideC t * (2 * semiperimeter t) / (4 * semiperimeter t ^ 2) := by
        rw [hsum]
      _ = 2 * (sideA t * sideB t * sideC t / (4 * semiperimeter t)) := by
        field_simp
  rw [hd, hcross]
  ring

/-- Corollary of Euler's theorem: $2r \le R$, i.e., $r \le \frac{1}{2} R$. -/
theorem two_mul_inradius_le_circumradius (t : Triangle ℝ P) :
    2 * t.inradius ≤ t.circumradius := by
  have heul := euler_dist_circumcenter_incenter_sq t
  have hsq : 0 ≤ dist t.circumcenter t.incenter ^ 2 := sq_nonneg _
  have hR : 0 < t.circumradius := t.circumradius_pos
  have hprod : 0 ≤ t.circumradius * (t.circumradius - 2 * t.inradius) := by
    linarith
  have hsub : 0 ≤ t.circumradius - 2 * t.inradius :=
    nonneg_of_mul_nonneg_right hprod hR
  linarith

/-- Sharpness of Euler's inequality: $2r = R$ if and only if triangle $t$ is equilateral. -/
theorem two_mul_inradius_eq_circumradius_iff_equilateral (t : Triangle ℝ P) :
    2 * t.inradius = t.circumradius ↔ t.Equilateral := by
  have hR : 0 < t.circumradius := t.circumradius_pos
  have hv : 0 < t.volume := t.volume_pos
  have hs : 0 < semiperimeter t := semiperimeter_pos t
  have hx : 0 < semiperimeter t - sideA t := semiperimeter_sub_sideA_pos t
  have hy : 0 < semiperimeter t - sideB t := semiperimeter_sub_sideB_pos t
  have hz : 0 < semiperimeter t - sideC t := semiperimeter_sub_sideC_pos t
  have ha_eq : sideA t = (semiperimeter t - sideB t) + (semiperimeter t - sideC t) := by
    rw [semiperimeter_def]; ring
  have hb_eq : sideB t = (semiperimeter t - sideA t) + (semiperimeter t - sideC t) := by
    rw [semiperimeter_def]; ring
  have hc_eq : sideC t = (semiperimeter t - sideA t) + (semiperimeter t - sideB t) := by
    rw [semiperimeter_def]; ring
  have h8 :
      8 * t.volume ^ 2 =
        8 * semiperimeter t * (semiperimeter t - sideA t) * (semiperimeter t - sideB t) *
          (semiperimeter t - sideC t) := by
    rw [heron_volume_sq]; ring
  have h_iff_sides : 2 * t.inradius = t.circumradius ↔ sideA t = sideB t ∧ sideB t = sideC t := by
    rw [inradius_eq_volume_div_semiperimeter, circumradius_eq_mul_sides_div_four_volume]
    constructor
    · intro h
      have hcross : 8 * t.volume ^ 2 = semiperimeter t * (sideA t * sideB t * sideC t) := by
        have h1 : 2 * (t.volume / semiperimeter t) * (4 * t.volume) =
            sideA t * sideB t * sideC t := by
          rw [h, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hv.ne')]
        have h2 : 8 * t.volume ^ 2 =
            semiperimeter t * (2 * (t.volume / semiperimeter t) * (4 * t.volume)) := by
          field_simp [hs.ne']
          ring
        rw [h1] at h2
        exact h2
      have hsos :
          semiperimeter t *
            ((semiperimeter t - sideA t) * (sideB t - sideC t) ^ 2 +
              (semiperimeter t - sideB t) * (sideA t - sideC t) ^ 2 +
              (semiperimeter t - sideC t) * (sideA t - sideB t) ^ 2) = 0 := by
        have hid :
            (semiperimeter t - sideA t) * (sideB t - sideC t) ^ 2 +
              (semiperimeter t - sideB t) * (sideA t - sideC t) ^ 2 +
              (semiperimeter t - sideC t) * (sideA t - sideB t) ^ 2 =
            sideA t * sideB t * sideC t -
              8 * (semiperimeter t - sideA t) * (semiperimeter t - sideB t) *
                (semiperimeter t - sideC t) := by
          rw [ha_eq, hb_eq, hc_eq]
          ring
        calc
          semiperimeter t *
              ((semiperimeter t - sideA t) * (sideB t - sideC t) ^ 2 +
                (semiperimeter t - sideB t) * (sideA t - sideC t) ^ 2 +
                (semiperimeter t - sideC t) * (sideA t - sideB t) ^ 2) =
              semiperimeter t * (sideA t * sideB t * sideC t) -
                8 * semiperimeter t * (semiperimeter t - sideA t) * (semiperimeter t - sideB t) *
                  (semiperimeter t - sideC t) := by
            rw [hid]; ring
          _ = 0 := by linarith
      have hsum_zero :
          (semiperimeter t - sideA t) * (sideB t - sideC t) ^ 2 +
            (semiperimeter t - sideB t) * (sideA t - sideC t) ^ 2 +
            (semiperimeter t - sideC t) * (sideA t - sideB t) ^ 2 = 0 :=
        (mul_eq_zero.mp hsos).resolve_left hs.ne'
      have ht1 : 0 ≤ (semiperimeter t - sideA t) * (sideB t - sideC t) ^ 2 := by positivity
      have ht2 : 0 ≤ (semiperimeter t - sideB t) * (sideA t - sideC t) ^ 2 := by positivity
      have ht3 : 0 ≤ (semiperimeter t - sideC t) * (sideA t - sideB t) ^ 2 := by positivity
      have hz1 : (semiperimeter t - sideA t) * (sideB t - sideC t) ^ 2 = 0 := by linarith
      have hz3 : (semiperimeter t - sideC t) * (sideA t - sideB t) ^ 2 = 0 := by linarith
      have hbc : sideB t = sideC t := sub_eq_zero.mp
        (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left hx.ne'))
      have hab : sideA t = sideB t := sub_eq_zero.mp
        (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left hz.ne'))
      exact ⟨hab, hbc⟩
    · rintro ⟨hab, hbc⟩
      have ha' : sideA t = sideC t := hab.trans hbc
      have hzc : semiperimeter t - sideC t = 2⁻¹ * sideC t := by
        rw [semiperimeter_def, hab, hbc]; ring
      have hcross : 8 * t.volume ^ 2 = semiperimeter t * (sideA t * sideB t * sideC t) := by
        have h1 :
            sideA t * sideB t * sideC t =
              8 * (semiperimeter t - sideA t) * (semiperimeter t - sideB t) *
                (semiperimeter t - sideC t) := by
          rw [ha', hbc, hzc]
          ring
        rw [h8, h1]
        ring
      field_simp [hs.ne', hv.ne']
      linarith
  rw [h_iff_sides, Simplex.Equilateral]
  constructor
  · rintro ⟨hab, hbc⟩
    refine ⟨sideA t, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · change dist (t.points 0) (t.points 1) = sideA t
      rw [← sideC_def, hab, hbc]
    · change dist (t.points 0) (t.points 2) = sideA t
      rw [← sideB_def, hab, hbc]
    · change dist (t.points 1) (t.points 0) = sideA t
      rw [dist_comm, ← sideC_def, hab, hbc]
    · change dist (t.points 1) (t.points 2) = sideA t
      rw [← sideA_def]
    · change dist (t.points 2) (t.points 0) = sideA t
      rw [dist_comm, ← sideB_def, hab, hbc]
    · change dist (t.points 2) (t.points 1) = sideA t
      rw [dist_comm, ← sideA_def]
  · rintro ⟨r, hr⟩
    refine ⟨?_, ?_⟩
    · rw [sideA_def, sideB_def, hr 1 2 (by decide), hr 0 2 (by decide)]
    · rw [sideB_def, sideC_def, hr 0 2 (by decide), hr 0 1 (by decide)]

/-- Squared distance identity $\lvert IN \rvert^2 = (\frac{1}{2} R - r)^2$ in Hofbauer's proof of
Feuerbach's theorem (Theorem 2). -/
theorem feuerbach_dist_incenter_ninePointCircle_sq (t : Triangle ℝ P) :
    dist t.incenter t.ninePointCircle.center ^ 2 =
      (2⁻¹ * t.circumradius - t.inradius) ^ 2 := by
  have hs : semiperimeter t ≠ 0 := (semiperimeter_pos t).ne'
  have hv : t.volume ≠ 0 := t.volume_pos.ne'
  have hsum : sideA t + sideB t + sideC t = 2 * semiperimeter t := by
    rw [semiperimeter_def]; ring
  rw [dist_eq_norm_vsub,
    ← vsub_sub_vsub_cancel_right t.incenter t.ninePointCircle.center t.circumcenter,
    incenter_vsub_circumcenter, ninePointCircle_center_vsub_circumcenter, incenterVec_def,
    ninePointVec_def]
  have hvec :
      ((sideA t / (2 * semiperimeter t)) • vecA t +
          (sideB t / (2 * semiperimeter t)) • vecB t +
          (sideC t / (2 * semiperimeter t)) • vecC t) -
        ((2 : ℝ)⁻¹ • vecA t + (2 : ℝ)⁻¹ • vecB t + (2 : ℝ)⁻¹ • vecC t) =
      (-((semiperimeter t - sideA t) / (2 * semiperimeter t))) • vecA t +
        (-((semiperimeter t - sideB t) / (2 * semiperimeter t))) • vecB t +
        (-((semiperimeter t - sideC t) / (2 * semiperimeter t))) • vecC t := by
    have h2s : 2 * semiperimeter t ≠ 0 := mul_ne_zero (by norm_num) hs
    have ha : sideA t / (2 * semiperimeter t) - 2⁻¹ =
        -((semiperimeter t - sideA t) / (2 * semiperimeter t)) := by
      apply mul_right_cancel₀ h2s
      rw [sub_mul, div_mul_cancel₀ _ h2s, neg_mul, div_mul_cancel₀ _ h2s]
      rw [semiperimeter_def]; ring
    have hb : sideB t / (2 * semiperimeter t) - 2⁻¹ =
        -((semiperimeter t - sideB t) / (2 * semiperimeter t)) := by
      apply mul_right_cancel₀ h2s
      rw [sub_mul, div_mul_cancel₀ _ h2s, neg_mul, div_mul_cancel₀ _ h2s]
      rw [semiperimeter_def]; ring
    have hc : sideC t / (2 * semiperimeter t) - 2⁻¹ =
        -((semiperimeter t - sideC t) / (2 * semiperimeter t)) := by
      apply mul_right_cancel₀ h2s
      rw [sub_mul, div_mul_cancel₀ _ h2s, neg_mul, div_mul_cancel₀ _ h2s]
      rw [semiperimeter_def]; ring
    rw [← ha, ← hb, ← hc]
    module
  rw [hvec, norm_linear_comb_sq]
  have hd :
      -((semiperimeter t - sideA t) / (2 * semiperimeter t)) +
        -((semiperimeter t - sideB t) / (2 * semiperimeter t)) +
        -((semiperimeter t - sideC t) / (2 * semiperimeter t)) = -(2⁻¹ : ℝ) := by
    have h2s : 2 * semiperimeter t ≠ 0 := mul_ne_zero (by norm_num) hs
    apply mul_right_cancel₀ h2s
    rw [add_mul, add_mul, neg_mul, neg_mul, neg_mul,
      div_mul_cancel₀ _ h2s, div_mul_cancel₀ _ h2s, div_mul_cancel₀ _ h2s]
    rw [semiperimeter_def]; ring
  have hcross :
      sideA t ^ 2 * (-((semiperimeter t - sideB t) / (2 * semiperimeter t))) *
          (-((semiperimeter t - sideC t) / (2 * semiperimeter t))) +
        sideB t ^ 2 * (-((semiperimeter t - sideA t) / (2 * semiperimeter t))) *
          (-((semiperimeter t - sideC t) / (2 * semiperimeter t))) +
        sideC t ^ 2 * (-((semiperimeter t - sideA t) / (2 * semiperimeter t))) *
          (-((semiperimeter t - sideB t) / (2 * semiperimeter t))) =
      -(t.inradius ^ 2) + t.inradius * t.circumradius := by
    have h16 := sixteen_mul_volume_sq t
    rw [inradius_mul_circumradius, inradius_eq_volume_div_semiperimeter]
    have hnum :
        sideA t ^ 2 * (semiperimeter t - sideB t) * (semiperimeter t - sideC t) +
          sideB t ^ 2 * (semiperimeter t - sideA t) * (semiperimeter t - sideC t) +
          sideC t ^ 2 * (semiperimeter t - sideA t) * (semiperimeter t - sideB t) =
        -(4 * t.volume ^ 2) + sideA t * sideB t * sideC t * semiperimeter t := by
      have hid :
          4 * (sideA t ^ 2 * (semiperimeter t - sideB t) * (semiperimeter t - sideC t) +
            sideB t ^ 2 * (semiperimeter t - sideA t) * (semiperimeter t - sideC t) +
            sideC t ^ 2 * (semiperimeter t - sideA t) * (semiperimeter t - sideB t)) =
          -(2 * sideA t ^ 2 * sideB t ^ 2 + 2 * sideA t ^ 2 * sideC t ^ 2 +
              2 * sideB t ^ 2 * sideC t ^ 2 - sideA t ^ 4 - sideB t ^ 4 - sideC t ^ 4) +
            4 * sideA t * sideB t * sideC t * semiperimeter t := by
        rw [semiperimeter_def]; ring
      linarith
    calc
      sideA t ^ 2 * (-((semiperimeter t - sideB t) / (2 * semiperimeter t))) *
            (-((semiperimeter t - sideC t) / (2 * semiperimeter t))) +
          sideB t ^ 2 * (-((semiperimeter t - sideA t) / (2 * semiperimeter t))) *
            (-((semiperimeter t - sideC t) / (2 * semiperimeter t))) +
          sideC t ^ 2 * (-((semiperimeter t - sideA t) / (2 * semiperimeter t))) *
            (-((semiperimeter t - sideB t) / (2 * semiperimeter t))) =
          (sideA t ^ 2 * (semiperimeter t - sideB t) * (semiperimeter t - sideC t) +
            sideB t ^ 2 * (semiperimeter t - sideA t) * (semiperimeter t - sideC t) +
            sideC t ^ 2 * (semiperimeter t - sideA t) * (semiperimeter t - sideB t)) /
            (4 * semiperimeter t ^ 2) := by
        ring
      _ = (-(4 * t.volume ^ 2) + sideA t * sideB t * sideC t * semiperimeter t) /
            (4 * semiperimeter t ^ 2) := by
        rw [hnum]
      _ = -((t.volume / semiperimeter t) ^ 2) +
            sideA t * sideB t * sideC t / (4 * semiperimeter t) := by
        field_simp
  rw [hd, hcross]
  ring

/-- **Feuerbach's theorem** (Theorem 2, incircle distance):
$\lvert IN \rvert = \frac{1}{2} R - r$. -/
theorem feuerbach_dist_incenter_ninePointCircle (t : Triangle ℝ P) :
    dist t.incenter t.ninePointCircle.center = 2⁻¹ * t.circumradius - t.inradius := by
  have hsq := feuerbach_dist_incenter_ninePointCircle_sq t
  have hnonneg : 0 ≤ 2⁻¹ * t.circumradius - t.inradius := by
    linarith [two_mul_inradius_le_circumradius t]
  nlinarith [dist_nonneg (x := t.incenter) (y := t.ninePointCircle.center)]

/-- Internal tangency of the incircle to the nine-point circle for every triangle $t$. -/
theorem insphere_isIntTangent_ninePointCircle (t : Triangle ℝ P) :
    t.insphere.IsIntTangent t.ninePointCircle := by
  have : Nontrivial V := ⟨⟨vecA t, 0, fun h ↦ by
    have h0 := norm_vecA t
    rw [h, norm_zero] at h0
    exact t.circumradius_pos.ne h0⟩⟩
  rw [Sphere.isIntTangent_iff_dist_center]
  refine ⟨?_, ?_, ?_⟩
  · simpa [Simplex.ninePointCircle_radius, div_eq_inv_mul, mul_comm] using
      feuerbach_dist_incenter_ninePointCircle t
  · exact t.inradius_pos.le
  · rw [Simplex.ninePointCircle_radius]
    positivity [t.circumradius_pos]

/-- Strict internal tangency for nonequilateral triangles: the incircle is internally tangent to
the nine-point circle and the two circles are distinct. -/
theorem insphere_isIntTangent_and_ne_ninePointCircle_of_not_equilateral (t : Triangle ℝ P)
    (hne : ¬t.Equilateral) :
    t.insphere.IsIntTangent t.ninePointCircle ∧ t.insphere ≠ t.ninePointCircle ∧
      0 < dist t.incenter t.ninePointCircle.center := by
  refine ⟨insphere_isIntTangent_ninePointCircle t, ?_, ?_⟩
  · intro heq
    have hr : t.insphere.radius = t.ninePointCircle.radius := congrArg Sphere.radius heq
    rw [Simplex.insphere_radius, Simplex.ninePointCircle_radius] at hr
    apply hne
    rw [← two_mul_inradius_eq_circumradius_iff_equilateral]
    linarith
  · rw [feuerbach_dist_incenter_ninePointCircle]
    have hle := two_mul_inradius_le_circumradius t
    have hne' : 2 * t.inradius ≠ t.circumradius :=
      mt (two_mul_inradius_eq_circumradius_iff_equilateral t).mp hne
    have hlt : 2 * t.inradius < t.circumradius := lt_of_le_of_ne hle hne'
    have h2 : 2 * (2⁻¹ * t.circumradius - t.inradius) = t.circumradius - 2 * t.inradius := by
      ring
    linarith

/-- Squared distance identity $\lvert I_c N \rvert^2 = (\frac{1}{2} R + r_c)^2$ in Hofbauer's proof
of Feuerbach's theorem (Theorem 3). -/
theorem feuerbach_dist_excenterC_ninePointCircle_sq (t : Triangle ℝ P) :
    dist (t.excenter {2}) t.ninePointCircle.center ^ 2 =
      (2⁻¹ * t.circumradius + t.exradius {2}) ^ 2 := by
  have hsc : semiperimeter t - sideC t ≠ 0 := (semiperimeter_sub_sideC_pos t).ne'
  have hv : t.volume ≠ 0 := t.volume_pos.ne'
  rw [dist_eq_norm_vsub,
    ← vsub_sub_vsub_cancel_right (t.excenter {2}) t.ninePointCircle.center t.circumcenter,
    excenterC_vsub_circumcenter, ninePointCircle_center_vsub_circumcenter, excenterCVec_def,
    ninePointVec_def]
  have hvec :
      ((sideA t / (2 * (semiperimeter t - sideC t))) • vecA t +
          (sideB t / (2 * (semiperimeter t - sideC t))) • vecB t -
          (sideC t / (2 * (semiperimeter t - sideC t))) • vecC t) -
        ((2 : ℝ)⁻¹ • vecA t + (2 : ℝ)⁻¹ • vecB t + (2 : ℝ)⁻¹ • vecC t) =
      ((semiperimeter t - sideB t) / (2 * (semiperimeter t - sideC t))) • vecA t +
        ((semiperimeter t - sideA t) / (2 * (semiperimeter t - sideC t))) • vecB t +
        (-(semiperimeter t / (2 * (semiperimeter t - sideC t)))) • vecC t := by
    have h2sc : 2 * (semiperimeter t - sideC t) ≠ 0 := mul_ne_zero (by norm_num) hsc
    have ha : sideA t / (2 * (semiperimeter t - sideC t)) - 2⁻¹ =
        (semiperimeter t - sideB t) / (2 * (semiperimeter t - sideC t)) := by
      apply mul_right_cancel₀ h2sc
      rw [sub_mul, div_mul_cancel₀ _ h2sc, div_mul_cancel₀ _ h2sc]
      rw [semiperimeter_def]; ring
    have hb : sideB t / (2 * (semiperimeter t - sideC t)) - 2⁻¹ =
        (semiperimeter t - sideA t) / (2 * (semiperimeter t - sideC t)) := by
      apply mul_right_cancel₀ h2sc
      rw [sub_mul, div_mul_cancel₀ _ h2sc, div_mul_cancel₀ _ h2sc]
      rw [semiperimeter_def]; ring
    have hc : -(sideC t / (2 * (semiperimeter t - sideC t))) - 2⁻¹ =
        -(semiperimeter t / (2 * (semiperimeter t - sideC t))) := by
      apply mul_right_cancel₀ h2sc
      rw [sub_mul, neg_mul, div_mul_cancel₀ _ h2sc, neg_mul, div_mul_cancel₀ _ h2sc]
      rw [semiperimeter_def]; ring
    rw [← ha, ← hb, ← hc]
    module
  rw [hvec, norm_linear_comb_sq]
  have hd :
      (semiperimeter t - sideB t) / (2 * (semiperimeter t - sideC t)) +
        (semiperimeter t - sideA t) / (2 * (semiperimeter t - sideC t)) +
        -(semiperimeter t / (2 * (semiperimeter t - sideC t))) = -(2⁻¹ : ℝ) := by
    have h2sc : 2 * (semiperimeter t - sideC t) ≠ 0 := mul_ne_zero (by norm_num) hsc
    apply mul_right_cancel₀ h2sc
    rw [add_mul, add_mul, neg_mul,
      div_mul_cancel₀ _ h2sc, div_mul_cancel₀ _ h2sc, div_mul_cancel₀ _ h2sc]
    rw [semiperimeter_def]; ring
  have hcross :
      sideA t ^ 2 * ((semiperimeter t - sideA t) / (2 * (semiperimeter t - sideC t))) *
          (-(semiperimeter t / (2 * (semiperimeter t - sideC t)))) +
        sideB t ^ 2 * ((semiperimeter t - sideB t) / (2 * (semiperimeter t - sideC t))) *
          (-(semiperimeter t / (2 * (semiperimeter t - sideC t)))) +
        sideC t ^ 2 * ((semiperimeter t - sideB t) / (2 * (semiperimeter t - sideC t))) *
          ((semiperimeter t - sideA t) / (2 * (semiperimeter t - sideC t))) =
      -(t.exradius {2} ^ 2) - t.exradius {2} * t.circumradius := by
    have h16 := sixteen_mul_volume_sq t
    rw [exradius_singleton_two_mul_circumradius, exradius_singleton_two_eq]
    have hnum :
        -(sideA t ^ 2 * (semiperimeter t - sideA t) * semiperimeter t) -
          sideB t ^ 2 * (semiperimeter t - sideB t) * semiperimeter t +
          sideC t ^ 2 * (semiperimeter t - sideB t) * (semiperimeter t - sideA t) =
        -(4 * t.volume ^ 2) - sideA t * sideB t * sideC t * (semiperimeter t - sideC t) := by
      have hid :
          4 * (-(sideA t ^ 2 * (semiperimeter t - sideA t) * semiperimeter t) -
            sideB t ^ 2 * (semiperimeter t - sideB t) * semiperimeter t +
            sideC t ^ 2 * (semiperimeter t - sideB t) * (semiperimeter t - sideA t)) =
          -(2 * sideA t ^ 2 * sideB t ^ 2 + 2 * sideA t ^ 2 * sideC t ^ 2 +
              2 * sideB t ^ 2 * sideC t ^ 2 - sideA t ^ 4 - sideB t ^ 4 - sideC t ^ 4) -
            4 * sideA t * sideB t * sideC t * (semiperimeter t - sideC t) := by
        rw [semiperimeter_def]; ring
      linarith
    have h4sc2 : 4 * (semiperimeter t - sideC t) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hsc)
    apply mul_right_cancel₀ h4sc2
    have h_lhs :
        (sideA t ^ 2 * ((semiperimeter t - sideA t) / (2 * (semiperimeter t - sideC t))) *
            (-(semiperimeter t / (2 * (semiperimeter t - sideC t)))) +
          sideB t ^ 2 * ((semiperimeter t - sideB t) / (2 * (semiperimeter t - sideC t))) *
            (-(semiperimeter t / (2 * (semiperimeter t - sideC t)))) +
          sideC t ^ 2 * ((semiperimeter t - sideB t) / (2 * (semiperimeter t - sideC t))) *
            ((semiperimeter t - sideA t) / (2 * (semiperimeter t - sideC t)))) *
          (4 * (semiperimeter t - sideC t) ^ 2) =
        -(sideA t ^ 2 * (semiperimeter t - sideA t) * semiperimeter t) -
          sideB t ^ 2 * (semiperimeter t - sideB t) * semiperimeter t +
          sideC t ^ 2 * (semiperimeter t - sideB t) * (semiperimeter t - sideA t) := by
      field_simp [hsc]
      ring
    have h_rhs :
        (-((t.volume / (semiperimeter t - sideC t)) ^ 2) -
          sideA t * sideB t * sideC t / (4 * (semiperimeter t - sideC t))) *
          (4 * (semiperimeter t - sideC t) ^ 2) =
        -(4 * t.volume ^ 2) - sideA t * sideB t * sideC t * (semiperimeter t - sideC t) := by
      field_simp [hsc]
    rw [h_lhs, h_rhs, hnum]
  rw [hd, hcross]
  ring

/-- **Feuerbach's theorem** (Theorem 3, excircle opposite $C$ distance):
$\lvert I_c N \rvert = \frac{1}{2} R + r_c$. -/
theorem feuerbach_dist_excenterC_ninePointCircle (t : Triangle ℝ P) :
    dist (t.excenter {2}) t.ninePointCircle.center = 2⁻¹ * t.circumradius + t.exradius {2} := by
  have hsq := feuerbach_dist_excenterC_ninePointCircle_sq t
  have hpos : 0 ≤ 2⁻¹ * t.circumradius + t.exradius {2} := by
    positivity [t.circumradius_pos, t.exradius_singleton_pos 2]
  nlinarith [dist_nonneg (x := t.excenter {2}) (y := t.ninePointCircle.center)]

/-- External tangency of the nine-point circle to the excircle opposite $C$. -/
theorem ninePointCircle_isExtTangent_exsphereC (t : Triangle ℝ P) :
    t.ninePointCircle.IsExtTangent (t.exsphere {2}) := by
  rw [Sphere.isExtTangent_iff_dist_center]
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_comm]
    simpa [Simplex.ninePointCircle_radius, div_eq_inv_mul, mul_comm] using
      feuerbach_dist_excenterC_ninePointCircle t
  · rw [Simplex.ninePointCircle_radius]
    positivity [t.circumradius_pos]
  · exact (t.exradius_singleton_pos 2).le

/-- **Feuerbach's theorem (All three excircles distance)**:
$\lvert I_i N \rvert = \frac{1}{2} R + r_i$ for every vertex index $i \in \mathrm{Fin}\,3$. -/
theorem feuerbach_dist_excenter_ninePointCircle (t : Triangle ℝ P) (i : Fin 3) :
    dist (t.excenter {i}) t.ninePointCircle.center = 2⁻¹ * t.circumradius + t.exradius {i} := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap i 2
  let t' : Triangle ℝ P := t.reindex e
  have hmap : ({2} : Finset (Fin 3)).map e.symm = {i} := by
    ext j
    simp [e]
  have h := feuerbach_dist_excenterC_ninePointCircle t'
  rw [t.excenter_reindex e {2}, hmap, t.ninePointCircle_reindex e,
    t.exradius_reindex e {2}, hmap, t.circumradius_reindex e] at h
  exact h

/-- External tangency of the nine-point circle to all three excircles of triangle $t$. -/
theorem ninePointCircle_isExtTangent_exsphere (t : Triangle ℝ P) (i : Fin 3) :
    t.ninePointCircle.IsExtTangent (t.exsphere {i}) := by
  rw [Sphere.isExtTangent_iff_dist_center]
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_comm]
    simpa [Simplex.ninePointCircle_radius, div_eq_inv_mul, mul_comm] using
      feuerbach_dist_excenter_ninePointCircle t i
  · rw [Simplex.ninePointCircle_radius]
    positivity [t.circumradius_pos]
  · exact (t.exradius_singleton_pos i).le

/-- **Feuerbach's theorem**: the nine-point circle of any nonequilateral triangle is strictly
internally tangent to its incircle and externally tangent to each of its three excircles. -/
theorem feuerbach_theorem (t : Triangle ℝ P) (hne : ¬t.Equilateral) :
    t.insphere.IsIntTangent t.ninePointCircle ∧ t.insphere ≠ t.ninePointCircle ∧
      ∀ i : Fin 3, t.ninePointCircle.IsExtTangent (t.exsphere {i}) := by
  obtain ⟨hint, hne_sphere, _⟩ :=
    insphere_isIntTangent_and_ne_ninePointCircle_of_not_equilateral t hne
  exact ⟨hint, hne_sphere, fun i ↦ ninePointCircle_isExtTangent_exsphere t i⟩

/-- **Orthocenter distance theorem** (Theorem 4):
$\lvert OH \rvert^2 = 9R^2 - (a^2 + b^2 + c^2)$. -/
theorem dist_circumcenter_orthocenter_sq (t : Triangle ℝ P) :
    dist t.circumcenter t.orthocenter ^ 2 =
      9 * t.circumradius ^ 2 - (sideA t ^ 2 + sideB t ^ 2 + sideC t ^ 2) := by
  rw [dist_comm, dist_eq_norm_vsub, orthocenter_vsub_circumcenter_eq]
  have h1 : vecA t + vecB t + vecC t =
      (1 : ℝ) • vecA t + (1 : ℝ) • vecB t + (1 : ℝ) • vecC t := by
    simp
  rw [h1, norm_linear_comb_sq]
  ring

end MainTheorems

section NonVacuity

/-- Vertex configuration $(0, 0)$, $(4, 0)$, $(0, 3)$ in $\mathbb{R}^2$ forming a $(3, 4, 5)$
right triangle. -/
noncomputable def rightTriangle345Points : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[4, 0]
  | 2 => !₂[0, 3]

/-- Affine independence of the $(3, 4, 5)$ right-triangle vertices in $\mathbb{R}^2$. -/
theorem affineIndependent_rightTriangle345Points :
    AffineIndependent ℝ rightTriangle345Points := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x <;> simp at hx ⊢
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hg0 : g ⟨1, by decide⟩ = 0 := by
    have h0 := congrArg (fun v ↦ v 0) hg
    simp only [Fin.isValue, ne_eq, rightTriangle345Points, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, vsub_eq_sub, WithLp.ofLp_sub, Pi.sub_apply,
      Matrix.cons_val_zero, sub_zero, smul_eq_mul, mul_zero, add_zero, WithLp.ofLp_zero,
      Pi.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, or_false] at h0
    exact h0
  have hg1 : g ⟨2, by decide⟩ = 0 := by
    have h1 := congrArg (fun v ↦ v 1) hg
    simp only [Fin.isValue, ne_eq, rightTriangle345Points, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, vsub_eq_sub, WithLp.ofLp_sub, Pi.sub_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, smul_eq_mul, mul_zero, sub_zero,
      zero_add, WithLp.ofLp_zero, Pi.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, or_false] at h1
    exact h1
  intro i
  obtain ⟨x, hx⟩ := i
  fin_cases x
  · exact absurd rfl hx
  · exact hg0
  · exact hg1

/-- Concrete nondegenerate $(3, 4, 5)$ right triangle in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rightTriangle345 : Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := rightTriangle345Points
  independent := affineIndependent_rightTriangle345Points

/-- The $(3, 4, 5)$ right triangle has side lengths $a = 5$, $b = 3$, $c = 4$. -/
theorem rightTriangle345_sides :
    sideA rightTriangle345 = 5 ∧ sideB rightTriangle345 = 3 ∧ sideC rightTriangle345 = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sideA_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hsq :
        dist ((rightTriangle345.points 1).ofLp 0) ((rightTriangle345.points 2).ofLp 0) ^ 2 +
          dist ((rightTriangle345.points 1).ofLp 1) ((rightTriangle345.points 2).ofLp 1) ^ 2 =
        5 ^ 2 := by
      simp [rightTriangle345, rightTriangle345Points]
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  · rw [sideB_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hsq :
        dist ((rightTriangle345.points 0).ofLp 0) ((rightTriangle345.points 2).ofLp 0) ^ 2 +
          dist ((rightTriangle345.points 0).ofLp 1) ((rightTriangle345.points 2).ofLp 1) ^ 2 =
        3 ^ 2 := by
      simp [rightTriangle345, rightTriangle345Points]
    rw [hsq, Real.sqrt_sq (by norm_num)]
  · rw [sideC_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hsq :
        dist ((rightTriangle345.points 0).ofLp 0) ((rightTriangle345.points 1).ofLp 0) ^ 2 +
          dist ((rightTriangle345.points 0).ofLp 1) ((rightTriangle345.points 1).ofLp 1) ^ 2 =
        4 ^ 2 := by
      simp [rightTriangle345, rightTriangle345Points]
    rw [hsq, Real.sqrt_sq (by norm_num)]

/-- The $(3, 4, 5)$ right triangle is not equilateral. -/
theorem not_equilateral_rightTriangle345 : ¬rightTriangle345.Equilateral := by
  rintro ⟨r, hr⟩
  obtain ⟨ha, hb, _⟩ := rightTriangle345_sides
  rw [sideA_def, hr 1 2 (by decide)] at ha
  rw [sideB_def, hr 0 2 (by decide)] at hb
  linarith

/-- Intended-domain non-vacuity check: Feuerbach's theorem holds strictly for the concrete
$(3, 4, 5)$ right triangle in $\mathbb{R}^2$. -/
theorem feuerbach_rightTriangle345 :
    rightTriangle345.insphere.IsIntTangent rightTriangle345.ninePointCircle ∧
      rightTriangle345.insphere ≠ rightTriangle345.ninePointCircle ∧
      ∀ i : Fin 3, rightTriangle345.ninePointCircle.IsExtTangent (rightTriangle345.exsphere {i}) :=
  feuerbach_theorem rightTriangle345 not_equilateral_rightTriangle345

end NonVacuity

end Papers.arxiv_1610_03962
