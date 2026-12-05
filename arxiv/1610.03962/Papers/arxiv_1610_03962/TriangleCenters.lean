module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Hofbauer, "A simple proof of
   Feuerbach's theorem", arXiv:1610.03962 (v1), https://arxiv.org/abs/1610.03962v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.NinePointCircle
public import Papers.arxiv_1610_03962.TriangleGeometry

import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Circumcenter Vector Representations of the Nine-Point Center, Orthocenter, Incenter, and Excenter

This module formalizes Franz Hofbauer's explicit circumcenter-based vector representations for
the nine-point center $N$, orthocenter $H$, incenter $I$, and excenter $I_c$ opposite $C$
(`arXiv:1610.03962v1`), verifies his side-midpoint equidistance and internal/external angle-bisector
intersection equations, and identifies these vectors with Mathlib's canonical `ninePointCircle`,
`orthocenter`, `incenter`, and `excenter` definitions.

## Main declarations

* `Papers.arxiv_1610_03962.ninePointVec`,
  `ninePointVec_vadd_circumcenter_eq_ninePointCircle_center`,
  `ninePointCircle_center_vsub_circumcenter`: vector $\mathbf{n} = \frac{1}{2}(\mathbf{u} +
  \mathbf{v} + \mathbf{w})$ and its identification with $N -_{\mathrm{v}} O$.
* `Papers.arxiv_1610_03962.orthocenter_vsub_circumcenter_eq`,
  `midpoint_circumcenter_orthocenter_eq_ninePointCircle_center`: Sylvester's identity
  $H -_{\mathrm{v}} O = \mathbf{u} + \mathbf{v} + \mathbf{w}$ and $N = \mathrm{midpoint}(O, H)$.
* `Papers.arxiv_1610_03962.incenterVec`, `internalBisectorA_eq_incenterVec`,
  `internalBisectorB_eq_incenterVec`, `incenter_vsub_circumcenter`: vector
  $\mathbf{m} = \frac{a}{2s}\mathbf{u} + \frac{b}{2s}\mathbf{v} + \frac{c}{2s}\mathbf{w}$,
  angle-bisector intersection verification, and identification with $I -_{\mathrm{v}} O$.
* `Papers.arxiv_1610_03962.excenterCVec`, `externalBisectorA_eq_excenterCVec`,
  `externalBisectorB_eq_excenterCVec`, `excenterC_vsub_circumcenter`: vector
  $\mathbf{m}_c = \frac{a}{2(s-c)}\mathbf{u} + \frac{b}{2(s-c)}\mathbf{v} -
  \frac{c}{2(s-c)}\mathbf{w}$, external angle-bisector verification, and identification with
  $I_c -_{\mathrm{v}} O$.

## Source correspondence

* Nine-point center and orthocenter (`main.tex`, lines 95–99, 188):
  `ninePointVec`, `norm_ninePointVec_sub_midpointAB`, `norm_ninePointVec_sub_midpointAC`,
  `norm_ninePointVec_sub_midpointBC`, `ninePointVec_vadd_circumcenter_eq_ninePointCircle_center`,
  `ninePointCircle_center_vsub_circumcenter`, `orthocenter_vsub_circumcenter_eq`,
  `midpoint_circumcenter_orthocenter_eq_ninePointCircle_center`.
* Incenter angle-bisector construction (`main.tex`, lines 101–107):
  `incenterVec`, `internalBisectorA_eq_incenterVec`, `internalBisectorB_eq_incenterVec`,
  `incenterVec_vadd_circumcenter_eq_incenter`, `incenter_vsub_circumcenter`.
* Excenter angle-bisector construction (`main.tex`, lines 109–115):
  `excenterCVec`, `externalBisectorA_eq_excenterCVec`, `externalBisectorB_eq_excenterCVec`,
  `excenterCVec_vadd_circumcenter_eq_excenter`, `excenterC_vsub_circumcenter`.
-/

@[expose] public section

open Affine EuclideanGeometry

namespace Papers.arxiv_1610_03962

section NinePointAndOrthocenter

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Hofbauer's nine-point center vector
$\mathbf{n} = \frac{1}{2}\mathbf{u} + \frac{1}{2}\mathbf{v} + \frac{1}{2}\mathbf{w}$. -/
noncomputable def ninePointVec (t : Triangle ℝ P) : V :=
  (2 : ℝ)⁻¹ • vecA t + (2 : ℝ)⁻¹ • vecB t + (2 : ℝ)⁻¹ • vecC t

/-- Definitional unfolding of `ninePointVec`. -/
theorem ninePointVec_def (t : Triangle ℝ P) :
    ninePointVec t = (2 : ℝ)⁻¹ • vecA t + (2 : ℝ)⁻¹ • vecB t + (2 : ℝ)⁻¹ • vecC t := rfl

/-- Distance from $\mathbf{n}$ to the midpoint $\frac{1}{2}\mathbf{u} + \frac{1}{2}\mathbf{v}$
of side $AB$ equals $\frac{1}{2} R$. -/
theorem norm_ninePointVec_sub_midpointAB (t : Triangle ℝ P) :
    ‖ninePointVec t - ((2 : ℝ)⁻¹ • vecA t + (2 : ℝ)⁻¹ • vecB t)‖ = 2⁻¹ * t.circumradius := by
  rw [ninePointVec_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_vecC]

/-- Distance from $\mathbf{n}$ to the midpoint $\frac{1}{2}\mathbf{u} + \frac{1}{2}\mathbf{w}$
of side $AC$ equals $\frac{1}{2} R$. -/
theorem norm_ninePointVec_sub_midpointAC (t : Triangle ℝ P) :
    ‖ninePointVec t - ((2 : ℝ)⁻¹ • vecA t + (2 : ℝ)⁻¹ • vecC t)‖ = 2⁻¹ * t.circumradius := by
  have hsub : ninePointVec t - ((2 : ℝ)⁻¹ • vecA t + (2 : ℝ)⁻¹ • vecC t) = (2 : ℝ)⁻¹ • vecB t := by
    rw [ninePointVec_def]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), norm_vecB]

/-- Distance from $\mathbf{n}$ to the midpoint $\frac{1}{2}\mathbf{v} + \frac{1}{2}\mathbf{w}$
of side $BC$ equals $\frac{1}{2} R$. -/
theorem norm_ninePointVec_sub_midpointBC (t : Triangle ℝ P) :
    ‖ninePointVec t - ((2 : ℝ)⁻¹ • vecB t + (2 : ℝ)⁻¹ • vecC t)‖ = 2⁻¹ * t.circumradius := by
  have hsub : ninePointVec t - ((2 : ℝ)⁻¹ • vecB t + (2 : ℝ)⁻¹ • vecC t) = (2 : ℝ)⁻¹ • vecA t := by
    rw [ninePointVec_def]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), norm_vecA]

/-- Identification of Hofbauer's vector $\mathbf{n}$ with $N -_{\mathrm{v}} O$, where
$N = t.\mathrm{ninePointCircle.center}$ and $O = t.\mathrm{circumcenter}$. -/
theorem ninePointCircle_center_vsub_circumcenter (t : Triangle ℝ P) :
    t.ninePointCircle.center -ᵥ t.circumcenter = ninePointVec t := by
  have hw := Finset.sum_centroidWeights_eq_one_of_nonempty ℝ
    (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
  rw [Simplex.ninePointCircle_center, vadd_vsub]
  dsimp only [Simplex.centroid, Finset.centroid]
  rw [← (Finset.univ : Finset (Fin 3)).sum_smul_vsub_const_eq_affineCombination_vsub
      _ t.points t.circumcenter hw,
    Fin.sum_univ_three]
  simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin]
  rw [ninePointVec_def, vecA_def, vecB_def, vecC_def]
  norm_num [smul_add, smul_smul]

/-- Translating $O$ by $\mathbf{n}$ yields the nine-point center $N$. -/
theorem ninePointVec_vadd_circumcenter_eq_ninePointCircle_center (t : Triangle ℝ P) :
    ninePointVec t +ᵥ t.circumcenter = t.ninePointCircle.center := by
  rw [← ninePointCircle_center_vsub_circumcenter, vsub_vadd]

/-- Sylvester's identity $H -_{\mathrm{v}} O = \mathbf{u} + \mathbf{v} + \mathbf{w}$ for the
orthocenter $H = t.\mathrm{orthocenter}$. -/
theorem orthocenter_vsub_circumcenter_eq (t : Triangle ℝ P) :
    t.orthocenter -ᵥ t.circumcenter = vecA t + vecB t + vecC t := by
  rw [t.orthocenter_vsub_circumcenter_eq_sum_vsub, Fin.sum_univ_three, vecA_def, vecB_def,
    vecC_def, add_assoc]

/-- The nine-point center $N$ is the midpoint between $O$ and $H$. -/
theorem midpoint_circumcenter_orthocenter_eq_ninePointCircle_center (t : Triangle ℝ P) :
    midpoint ℝ t.circumcenter t.orthocenter = t.ninePointCircle.center := by
  apply vsub_left_cancel (p := t.circumcenter)
  rw [midpoint_vsub_left, orthocenter_vsub_circumcenter_eq,
    ninePointCircle_center_vsub_circumcenter, ninePointVec_def]
  norm_num [smul_add]

end NinePointAndOrthocenter

section IncenterAndExcenter

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Hofbauer's incenter vector
$\mathbf{m} = \frac{a}{2s}\mathbf{u} + \frac{b}{2s}\mathbf{v} + \frac{c}{2s}\mathbf{w}$. -/
noncomputable def incenterVec (t : Triangle ℝ P) : V :=
  (sideA t / (2 * semiperimeter t)) • vecA t +
    (sideB t / (2 * semiperimeter t)) • vecB t +
    (sideC t / (2 * semiperimeter t)) • vecC t

/-- Definitional unfolding of `incenterVec`. -/
theorem incenterVec_def (t : Triangle ℝ P) :
    incenterVec t =
      (sideA t / (2 * semiperimeter t)) • vecA t +
        (sideB t / (2 * semiperimeter t)) • vecB t +
        (sideC t / (2 * semiperimeter t)) • vecC t := rfl

/-- Evaluation of the internal angle bisector through $A$ at $\lambda = \frac{bc}{2s}$ gives
$\mathbf{m}$. -/
theorem internalBisectorA_eq_incenterVec (t : Triangle ℝ P) :
    vecA t + (sideB t * sideC t / (2 * semiperimeter t)) •
      ((sideC t)⁻¹ • (vecB t - vecA t) + (sideB t)⁻¹ • (vecC t - vecA t)) = incenterVec t := by
  have ha : 0 < sideA t := sideA_pos t
  have hb : 0 < sideB t := sideB_pos t
  have hc : 0 < sideC t := sideC_pos t
  have hs : semiperimeter t ≠ 0 := (semiperimeter_pos t).ne'
  have hsum_ne : sideB t + sideA t + sideC t ≠ 0 := by linarith
  rw [incenterVec_def, smul_add, smul_smul, smul_smul, smul_sub, smul_sub]
  have h1 : sideB t * sideC t / (2 * semiperimeter t) * (sideC t)⁻¹ =
      sideB t / (2 * semiperimeter t) := by
    field_simp [hc.ne']
  have h2 : sideB t * sideC t / (2 * semiperimeter t) * (sideB t)⁻¹ =
      sideC t / (2 * semiperimeter t) := by
    field_simp [hb.ne']
  rw [h1, h2]
  have hu :
      (1 : ℝ) - sideB t / (2 * semiperimeter t) - sideC t / (2 * semiperimeter t) =
        sideA t / (2 * semiperimeter t) := by
    rw [semiperimeter_def]
    field_simp
    ring
  calc
    vecA t + ((sideB t / (2 * semiperimeter t)) • vecB t -
        (sideB t / (2 * semiperimeter t)) • vecA t +
        ((sideC t / (2 * semiperimeter t)) • vecC t -
          (sideC t / (2 * semiperimeter t)) • vecA t)) =
        ((1 : ℝ) - sideB t / (2 * semiperimeter t) - sideC t / (2 * semiperimeter t)) • vecA t +
          (sideB t / (2 * semiperimeter t)) • vecB t +
          (sideC t / (2 * semiperimeter t)) • vecC t := by
      module
    _ = _ := by rw [hu]

/-- Evaluation of the internal angle bisector through $B$ at $\mu = \frac{ac}{2s}$ gives
$\mathbf{m}$. -/
theorem internalBisectorB_eq_incenterVec (t : Triangle ℝ P) :
    vecB t + (sideA t * sideC t / (2 * semiperimeter t)) •
      ((sideC t)⁻¹ • (vecA t - vecB t) + (sideA t)⁻¹ • (vecC t - vecB t)) = incenterVec t := by
  have ha : 0 < sideA t := sideA_pos t
  have hb : 0 < sideB t := sideB_pos t
  have hc : 0 < sideC t := sideC_pos t
  have hs : semiperimeter t ≠ 0 := (semiperimeter_pos t).ne'
  have hsum_ne : sideA t + sideB t + sideC t ≠ 0 := by linarith
  rw [incenterVec_def, smul_add, smul_smul, smul_smul, smul_sub, smul_sub]
  have h1 : sideA t * sideC t / (2 * semiperimeter t) * (sideC t)⁻¹ =
      sideA t / (2 * semiperimeter t) := by
    field_simp [hc.ne']
  have h2 : sideA t * sideC t / (2 * semiperimeter t) * (sideA t)⁻¹ =
      sideC t / (2 * semiperimeter t) := by
    field_simp [ha.ne']
  rw [h1, h2]
  have hv :
      (1 : ℝ) - sideA t / (2 * semiperimeter t) - sideC t / (2 * semiperimeter t) =
        sideB t / (2 * semiperimeter t) := by
    rw [semiperimeter_def]
    field_simp
    ring
  calc
    vecB t + ((sideA t / (2 * semiperimeter t)) • vecA t -
        (sideA t / (2 * semiperimeter t)) • vecB t +
        ((sideC t / (2 * semiperimeter t)) • vecC t -
          (sideC t / (2 * semiperimeter t)) • vecB t)) =
        (sideA t / (2 * semiperimeter t)) • vecA t +
          ((1 : ℝ) - sideA t / (2 * semiperimeter t) - sideC t / (2 * semiperimeter t)) • vecB t +
          (sideC t / (2 * semiperimeter t)) • vecC t := by
      module
    _ = _ := by rw [hv]

/-- Identification of Hofbauer's vector $\mathbf{m}$ with $I -_{\mathrm{v}} O$, where
$I = t.\mathrm{incenter}$. -/
theorem incenter_vsub_circumcenter (t : Triangle ℝ P) :
    t.incenter -ᵥ t.circumcenter = incenterVec t := by
  have hw := t.excenterExists_empty.sum_excenterWeights_eq_one
  rw [t.incenter_eq_affineCombination,
    ← (Finset.univ : Finset (Fin 3)).sum_smul_vsub_const_eq_affineCombination_vsub
      _ t.points t.circumcenter hw,
    Fin.sum_univ_three]
  have htot :
      ∑ i : Fin 3, t.excenterWeightsUnnorm ∅ i = semiperimeter t / t.volume := by
    rw [Fin.sum_univ_three]
    simp only [Simplex.excenterWeightsUnnorm_empty_apply, inv_height_zero_eq, inv_height_one_eq,
      inv_height_two_eq]
    rw [semiperimeter_def]
    ring
  have hv : t.volume ≠ 0 := t.volume_pos.ne'
  have hs : semiperimeter t ≠ 0 := (semiperimeter_pos t).ne'
  have hw0 : t.excenterWeights ∅ 0 = sideA t / (2 * semiperimeter t) := by
    rw [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, htot,
      Simplex.excenterWeightsUnnorm_empty_apply, inv_height_zero_eq]
    field_simp
  have hw1 : t.excenterWeights ∅ 1 = sideB t / (2 * semiperimeter t) := by
    rw [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, htot,
      Simplex.excenterWeightsUnnorm_empty_apply, inv_height_one_eq]
    field_simp
  have hw2 : t.excenterWeights ∅ 2 = sideC t / (2 * semiperimeter t) := by
    rw [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, htot,
      Simplex.excenterWeightsUnnorm_empty_apply, inv_height_two_eq]
    field_simp
  rw [hw0, hw1, hw2, incenterVec_def, vecA_def, vecB_def, vecC_def, add_assoc]

/-- Translating $O$ by $\mathbf{m}$ yields the incenter $I$. -/
theorem incenterVec_vadd_circumcenter_eq_incenter (t : Triangle ℝ P) :
    incenterVec t +ᵥ t.circumcenter = t.incenter := by
  rw [← incenter_vsub_circumcenter, vsub_vadd]

/-- Hofbauer's excenter vector opposite $C$:
$\mathbf{m}_c = \frac{a}{2(s - c)}\mathbf{u} + \frac{b}{2(s - c)}\mathbf{v} -
\frac{c}{2(s - c)}\mathbf{w}$. -/
noncomputable def excenterCVec (t : Triangle ℝ P) : V :=
  (sideA t / (2 * (semiperimeter t - sideC t))) • vecA t +
    (sideB t / (2 * (semiperimeter t - sideC t))) • vecB t -
    (sideC t / (2 * (semiperimeter t - sideC t))) • vecC t

/-- Definitional unfolding of `excenterCVec`. -/
theorem excenterCVec_def (t : Triangle ℝ P) :
    excenterCVec t =
      (sideA t / (2 * (semiperimeter t - sideC t))) • vecA t +
        (sideB t / (2 * (semiperimeter t - sideC t))) • vecB t -
        (sideC t / (2 * (semiperimeter t - sideC t))) • vecC t := rfl

/-- Evaluation of the external angle bisector through $A$ at $\lambda = \frac{bc}{2(s - c)}$ gives
$\mathbf{m}_c$. -/
theorem externalBisectorA_eq_excenterCVec (t : Triangle ℝ P) :
    vecA t + (sideB t * sideC t / (2 * (semiperimeter t - sideC t))) •
      ((sideC t)⁻¹ • (vecB t - vecA t) - (sideB t)⁻¹ • (vecC t - vecA t)) = excenterCVec t := by
  have hb : sideB t ≠ 0 := (sideB_pos t).ne'
  have hc : sideC t ≠ 0 := (sideC_pos t).ne'
  have hsc : semiperimeter t - sideC t ≠ 0 := (semiperimeter_sub_sideC_pos t).ne'
  have hsum_ne : sideB t + sideA t - sideC t ≠ 0 := by
    linarith [sideC_lt_sideA_add_sideB t]
  have hsum_ne' : sideA t + sideB t - sideC t ≠ 0 := by
    linarith [sideC_lt_sideA_add_sideB t]
  rw [excenterCVec_def, smul_sub, smul_smul, smul_smul, smul_sub, smul_sub]
  have h1 : sideB t * sideC t / (2 * (semiperimeter t - sideC t)) * (sideC t)⁻¹ =
      sideB t / (2 * (semiperimeter t - sideC t)) := by
    field_simp
  have h2 : sideB t * sideC t / (2 * (semiperimeter t - sideC t)) * (sideB t)⁻¹ =
      sideC t / (2 * (semiperimeter t - sideC t)) := by
    field_simp
  rw [h1, h2]
  have hu :
      (1 : ℝ) - sideB t / (2 * (semiperimeter t - sideC t)) +
        sideC t / (2 * (semiperimeter t - sideC t)) =
        sideA t / (2 * (semiperimeter t - sideC t)) := by
    have h2s : 2 * (semiperimeter t - sideC t) = sideB t + sideA t - sideC t := by
      rw [semiperimeter_def]; ring
    have hsum_ne : sideB t + sideA t - sideC t ≠ 0 := by
      linarith [sideC_lt_sideA_add_sideB t]
    rw [h2s]
    apply mul_right_cancel₀ hsum_ne
    calc
      ((1 : ℝ) - sideB t / (sideB t + sideA t - sideC t) +
          sideC t / (sideB t + sideA t - sideC t)) * (sideB t + sideA t - sideC t) =
          (sideB t + sideA t - sideC t) -
            sideB t / (sideB t + sideA t - sideC t) * (sideB t + sideA t - sideC t) +
            sideC t / (sideB t + sideA t - sideC t) * (sideB t + sideA t - sideC t) := by
        ring
      _ = (sideB t + sideA t - sideC t) - sideB t + sideC t := by
        rw [div_mul_cancel₀ _ hsum_ne, div_mul_cancel₀ _ hsum_ne]
      _ = sideA t := by ring
      _ = sideA t / (sideB t + sideA t - sideC t) * (sideB t + sideA t - sideC t) := by
        rw [div_mul_cancel₀ _ hsum_ne]
  calc
    vecA t + ((sideB t / (2 * (semiperimeter t - sideC t))) • vecB t -
        (sideB t / (2 * (semiperimeter t - sideC t))) • vecA t -
        ((sideC t / (2 * (semiperimeter t - sideC t))) • vecC t -
          (sideC t / (2 * (semiperimeter t - sideC t))) • vecA t)) =
        ((1 : ℝ) - sideB t / (2 * (semiperimeter t - sideC t)) +
          sideC t / (2 * (semiperimeter t - sideC t))) • vecA t +
          (sideB t / (2 * (semiperimeter t - sideC t))) • vecB t -
          (sideC t / (2 * (semiperimeter t - sideC t))) • vecC t := by
      module
    _ = _ := by rw [hu]

/-- Evaluation of the external angle bisector through $B$ at $\mu = \frac{ac}{2(s - c)}$ gives
$\mathbf{m}_c$. -/
theorem externalBisectorB_eq_excenterCVec (t : Triangle ℝ P) :
    vecB t + (sideA t * sideC t / (2 * (semiperimeter t - sideC t))) •
      ((sideC t)⁻¹ • (vecA t - vecB t) - (sideA t)⁻¹ • (vecC t - vecB t)) = excenterCVec t := by
  have ha : sideA t ≠ 0 := (sideA_pos t).ne'
  have hc : sideC t ≠ 0 := (sideC_pos t).ne'
  have hsc : semiperimeter t - sideC t ≠ 0 := (semiperimeter_sub_sideC_pos t).ne'
  rw [excenterCVec_def, smul_sub, smul_smul, smul_smul, smul_sub, smul_sub]
  have h1 : sideA t * sideC t / (2 * (semiperimeter t - sideC t)) * (sideC t)⁻¹ =
      sideA t / (2 * (semiperimeter t - sideC t)) := by
    field_simp
  have h2 : sideA t * sideC t / (2 * (semiperimeter t - sideC t)) * (sideA t)⁻¹ =
      sideC t / (2 * (semiperimeter t - sideC t)) := by
    field_simp
  rw [h1, h2]
  have hv :
      (1 : ℝ) - sideA t / (2 * (semiperimeter t - sideC t)) +
        sideC t / (2 * (semiperimeter t - sideC t)) =
        sideB t / (2 * (semiperimeter t - sideC t)) := by
    have h2s : 2 * (semiperimeter t - sideC t) = sideA t + sideB t - sideC t := by
      rw [semiperimeter_def]; ring
    have hsum_ne : sideA t + sideB t - sideC t ≠ 0 := by
      linarith [sideC_lt_sideA_add_sideB t]
    rw [h2s]
    apply mul_right_cancel₀ hsum_ne
    calc
      ((1 : ℝ) - sideA t / (sideA t + sideB t - sideC t) +
          sideC t / (sideA t + sideB t - sideC t)) * (sideA t + sideB t - sideC t) =
          (sideA t + sideB t - sideC t) -
            sideA t / (sideA t + sideB t - sideC t) * (sideA t + sideB t - sideC t) +
            sideC t / (sideA t + sideB t - sideC t) * (sideA t + sideB t - sideC t) := by
        ring
      _ = (sideA t + sideB t - sideC t) - sideA t + sideC t := by
        rw [div_mul_cancel₀ _ hsum_ne, div_mul_cancel₀ _ hsum_ne]
      _ = sideB t := by ring
      _ = sideB t / (sideA t + sideB t - sideC t) * (sideA t + sideB t - sideC t) := by
        rw [div_mul_cancel₀ _ hsum_ne]
  calc
    vecB t + ((sideA t / (2 * (semiperimeter t - sideC t))) • vecA t -
        (sideA t / (2 * (semiperimeter t - sideC t))) • vecB t -
        ((sideC t / (2 * (semiperimeter t - sideC t))) • vecC t -
          (sideC t / (2 * (semiperimeter t - sideC t))) • vecB t)) =
        (sideA t / (2 * (semiperimeter t - sideC t))) • vecA t +
          ((1 : ℝ) - sideA t / (2 * (semiperimeter t - sideC t)) +
            sideC t / (2 * (semiperimeter t - sideC t))) • vecB t -
          (sideC t / (2 * (semiperimeter t - sideC t))) • vecC t := by
      module
    _ = _ := by rw [hv]

/-- Identification of Hofbauer's vector $\mathbf{m}_c$ with $I_c -_{\mathrm{v}} O$, where
$I_c = t.\mathrm{excenter}\,\{2\}$. -/
theorem excenterC_vsub_circumcenter (t : Triangle ℝ P) :
    t.excenter {2} -ᵥ t.circumcenter = excenterCVec t := by
  have hw := (t.excenterExists_singleton 2).sum_excenterWeights_eq_one
  rw [t.excenter_eq_affineCombination,
    ← (Finset.univ : Finset (Fin 3)).sum_smul_vsub_const_eq_affineCombination_vsub
      _ t.points t.circumcenter hw,
    Fin.sum_univ_three]
  have h0 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h2 : (2 : Fin 3) ∈ ({2} : Finset (Fin 3)) := by decide
  have htot :
      ∑ i : Fin 3, t.excenterWeightsUnnorm {2} i = (semiperimeter t - sideC t) / t.volume := by
    rw [Fin.sum_univ_three]
    simp only [Simplex.excenterWeightsUnnorm, h0, h1, h2, ↓reduceIte, one_mul, neg_mul,
      inv_height_zero_eq, inv_height_one_eq, inv_height_two_eq]
    rw [semiperimeter_def]
    ring
  have hv : t.volume ≠ 0 := t.volume_pos.ne'
  have hsc : semiperimeter t - sideC t ≠ 0 := (semiperimeter_sub_sideC_pos t).ne'
  have hw0 : t.excenterWeights {2} 0 = sideA t / (2 * (semiperimeter t - sideC t)) := by
    rw [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, htot,
      Simplex.excenterWeightsUnnorm]
    simp only [h0, ↓reduceIte, one_mul, inv_height_zero_eq]
    field_simp
  have hw1 : t.excenterWeights {2} 1 = sideB t / (2 * (semiperimeter t - sideC t)) := by
    rw [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, htot,
      Simplex.excenterWeightsUnnorm]
    simp only [h1, ↓reduceIte, one_mul, inv_height_one_eq]
    field_simp
  have hw2 : t.excenterWeights {2} 2 = -(sideC t / (2 * (semiperimeter t - sideC t))) := by
    rw [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, htot,
      Simplex.excenterWeightsUnnorm]
    simp only [h2, ↓reduceIte, neg_mul, one_mul, inv_height_two_eq]
    field_simp
  rw [hw0, hw1, hw2, excenterCVec_def, vecA_def, vecB_def, vecC_def, neg_smul, ← sub_eq_add_neg,
    add_sub_assoc]

/-- Translating $O$ by $\mathbf{m}_c$ yields the excenter $I_c = t.\mathrm{excenter}\,\{2\}$. -/
theorem excenterCVec_vadd_circumcenter_eq_excenter (t : Triangle ℝ P) :
    excenterCVec t +ᵥ t.circumcenter = t.excenter {2} := by
  rw [← excenterC_vsub_circumcenter, vsub_vadd]

end IncenterAndExcenter

end Papers.arxiv_1610_03962
