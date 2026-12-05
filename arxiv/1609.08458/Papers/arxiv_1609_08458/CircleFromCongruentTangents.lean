module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Chandan Kumar Mondal, "A
   note on the isoperimetric inequality in the plane", arXiv:1609.08458 (v1),
   https://arxiv.org/abs/1609.08458. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1609_08458.TangentTriangle
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Circle Characterization from Congruent Isosceles Tangent Triangles

This module formalizes the concluding geometric deduction of Section 2 (`Proof of Theorem 2.1`,
line 139) of Absos Ali Shaikh and Chandan Kumar Mondal, *"A note on the isoperimetric inequality
in the plane"* (`arXiv:1609.08458v1`):

> *"Hence all the tangent triangles having equal base are congruent and since all the tangent
> triangles are isosceles, so `γ` must be a circle."*

Specifically, we prove:

1. **Constant turning angle along equal chords**: If two consecutive isosceles tangent
   triangles `△_r AB` and `△_r BC` of equal base length `r > 0` at a smooth boundary point `B`
   are congruent, then their common base angle `α` determines the chord turning angle
   `∠ A B C = π - 2 α` uniquely in terms of `r`.
2. **Common circumcircle for consecutive equal chords**: Any sequence `P₀, P₁, …, Pₙ` of
   consecutively convex equal-length chords (`dist P_k P_{k+1} = r > 0`) with constant turning
   angle `∠ P_{k-1} P_k P_{k+1} = θ ∈ (0, π)` lies on a single circle `Metric.sphere O R` of
   positive radius `R`.
3. **Dense equal-chord circle rigidity**: A subset `C ⊆ EuclideanSpace ℝ (Fin 2)` that is
   approximated arbitrarily finely by equal-chord chains with congruent isosceles tangent
   triangles is contained in a single circle `Metric.sphere O R` (`0 < R`).

## Main declarations

* `Papers.arxiv_1609_08458.rot90`
* `Papers.arxiv_1609_08458.chordAngle_eq_of_congruent_isosceles_tangentTriangles`
* `Papers.arxiv_1609_08458.eq_dist_equalChordCircumcenter`
* `Papers.arxiv_1609_08458.dist_fourth_eq_equalChordCircumcenter`
* `Papers.arxiv_1609_08458.exists_sphere_equal_chord_chain`
* `Papers.arxiv_1609_08458.subset_sphere_of_dense_equal_chord_chains`

## Source correspondence

* `isoperimetric_new_proof.tex`, Section 2 (`Proof of theorem`,
  line 139).
-/

public section

open scoped Real EuclideanGeometry

namespace Papers.arxiv_1609_08458

/-! ### 1. Quarter-Turn Rotation and Constant Chord Turning Angle -/

/-- Counterclockwise rotation by `π / 2` in `EuclideanSpace ℝ (Fin 2)`: `(x, y) ↦ (-y, x)`. -/
@[expose] def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v.ofLp 1, v.ofLp 0]

/-- First coordinate of `rot90 v`. -/
@[simp, grind =]
theorem rot90_ofLp_zero (v : EuclideanSpace ℝ (Fin 2)) : (rot90 v).ofLp 0 = -v.ofLp 1 :=
  rfl

/-- Second coordinate of `rot90 v`. -/
@[simp, grind =]
theorem rot90_ofLp_one (v : EuclideanSpace ℝ (Fin 2)) : (rot90 v).ofLp 1 = v.ofLp 0 :=
  rfl

/-- `rot90` is orthogonal to the input vector: `inner ℝ v (rot90 v) = 0`. -/
theorem inner_self_rot90 (v : EuclideanSpace ℝ (Fin 2)) : inner ℝ v (rot90 v) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [rot90_ofLp_zero, rot90_ofLp_one, RCLike.inner_apply, conj_trivial]
  ring

/-- `rot90` preserves squared norm: `‖rot90 v‖ ^ 2 = ‖v‖ ^ 2`. -/
theorem norm_sq_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [rot90_ofLp_zero, rot90_ofLp_one, Real.norm_eq_abs, sq_abs]
  ring

/-- `inner ℝ (rot90 u) v = planeDet u v`. -/
theorem inner_rot90_left (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rot90 u) v = planeDet u v := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, planeDet_apply]
  simp only [rot90_ofLp_zero, rot90_ofLp_one, RCLike.inner_apply, conj_trivial]
  ring

private theorem norm_smul_add_smul_rot90_sq (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖a • u + b • rot90 u‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, norm_sq_rot90, real_inner_smul_left,
    real_inner_smul_right, inner_self_rot90]
  ring

private theorem inner_sub_eq_zero_of_eq_dist
    {O₁ O₂ A B : EuclideanSpace ℝ (Fin 2)}
    (hO₁ : dist O₁ B = dist O₁ A) (hO₂ : dist O₂ B = dist O₂ A) :
    inner ℝ (O₁ - O₂) (B - A) = 0 := by
  have h1 : ‖O₁ - B‖ ^ 2 = ‖O₁ - A‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, hO₁]
  have h2 : ‖O₂ - B‖ ^ 2 = ‖O₂ - A‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, hO₂]
  have hB : ‖O₂ - B‖ ^ 2 =
      ‖O₁ - B‖ ^ 2 - 2 * inner ℝ (O₁ - B) (O₁ - O₂) + ‖O₁ - O₂‖ ^ 2 := by
    have hd : O₂ - B = (O₁ - B) - (O₁ - O₂) := by abel
    rw [hd, norm_sub_sq_real]
  have hA : ‖O₂ - A‖ ^ 2 =
      ‖O₁ - A‖ ^ 2 - 2 * inner ℝ (O₁ - A) (O₁ - O₂) + ‖O₁ - O₂‖ ^ 2 := by
    have hd : O₂ - A = (O₁ - A) - (O₁ - O₂) := by abel
    rw [hd, norm_sub_sq_real]
  have hdiff : inner ℝ (O₁ - O₂) (B - A) =
      inner ℝ (O₁ - A) (O₁ - O₂) - inner ℝ (O₁ - B) (O₁ - O₂) := by
    rw [real_inner_comm (O₁ - O₂) (O₁ - A), real_inner_comm (O₁ - O₂) (O₁ - B),
      ← inner_sub_right]
    congr 1; abel
  linarith

private theorem center_unique_of_eq_dist
    {O₁ O₂ P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planeDet (P₁ - P₀) (P₂ - P₁) ≠ 0)
    (hO₁1 : dist O₁ P₁ = dist O₁ P₀) (hO₁2 : dist O₁ P₂ = dist O₁ P₀)
    (hO₂1 : dist O₂ P₁ = dist O₂ P₀) (hO₂2 : dist O₂ P₂ = dist O₂ P₀) :
    O₁ = O₂ := by
  have hsub₁ : inner ℝ (O₁ - O₂) (P₁ - P₀) = 0 :=
    inner_sub_eq_zero_of_eq_dist hO₁1 hO₂1
  have hsub₂ : inner ℝ (O₁ - O₂) (P₂ - P₁) = 0 :=
    inner_sub_eq_zero_of_eq_dist (hO₁2.trans hO₁1.symm) (hO₂2.trans hO₂1.symm)
  have h1 :
      (O₁ - O₂).ofLp 0 * (P₁ - P₀).ofLp 0 +
        (O₁ - O₂).ofLp 1 * (P₁ - P₀).ofLp 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, mul_comm]
      using hsub₁
  have h2 :
      (O₁ - O₂).ofLp 0 * (P₂ - P₁).ofLp 0 +
        (O₁ - O₂).ofLp 1 * (P₂ - P₁).ofLp 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, mul_comm]
      using hsub₂
  have hdet_coord :
      (P₁ - P₀).ofLp 0 * (P₂ - P₁).ofLp 1 -
        (P₁ - P₀).ofLp 1 * (P₂ - P₁).ofLp 0 ≠ 0 := by
    simpa [planeDet_apply] using hdet
  have hzero : O₁ - O₂ = 0 := by
    ext i
    fin_cases i
    · have hcomb :
          (O₁ - O₂).ofLp 0 *
            ((P₁ - P₀).ofLp 0 * (P₂ - P₁).ofLp 1 -
              (P₁ - P₀).ofLp 1 * (P₂ - P₁).ofLp 0) = 0 := by
        linear_combination (P₂ - P₁).ofLp 1 * h1 - (P₁ - P₀).ofLp 1 * h2
      exact (mul_eq_zero.mp hcomb).resolve_right hdet_coord
    · have hcomb :
          (O₁ - O₂).ofLp 1 *
            ((P₁ - P₀).ofLp 0 * (P₂ - P₁).ofLp 1 -
              (P₁ - P₀).ofLp 1 * (P₂ - P₁).ofLp 0) = 0 := by
        linear_combination (P₁ - P₀).ofLp 0 * h2 - (P₂ - P₁).ofLp 0 * h1
      exact (mul_eq_zero.mp hcomb).resolve_right hdet_coord
  exact sub_eq_zero.mp hzero

/-- Straight-angle decomposition at a smooth point `B` between two consecutive tangent triangles
`T₁ = △_r AB` and `T₂ = △_r BC`: if both `T₁` and `T₂` are isosceles and congruent, then the
chord turning angle `∠ A B C` equals `π - 2 * T₁.leftBaseAngle`. -/
theorem chordAngle_eq_of_congruent_isosceles_tangentTriangles
    {T₁ T₂ : TangentTriangle}
    (h₁ : T₁.IsIsosceles) (h₂ : T₂.IsIsosceles)
    (hcong : T₁.Congruent T₂)
    (hsmooth :
      ∠ T₁.apexE T₁.baseB T₁.baseA +
        ∠ T₁.baseA T₁.baseB T₂.baseB +
        ∠ T₂.apexE T₂.baseA T₂.baseB = π) :
    ∠ T₁.baseA T₁.baseB T₂.baseB = π - 2 * T₁.leftBaseAngle := by
  have hbase : T₁.baseLength = T₂.baseLength := hcong.1
  have hang_eq : T₁.leftBaseAngle = T₂.leftBaseAngle :=
    (h₁.congruent_iff_leftBaseAngle_eq h₂ hbase).mp hcong
  have h1_eq : ∠ T₁.apexE T₁.baseB T₁.baseA = T₁.leftBaseAngle :=
    h₁.baseAngles_eq.symm
  have h2_eq : ∠ T₂.apexE T₂.baseA T₂.baseB = T₁.leftBaseAngle :=
    hang_eq.symm
  rw [h1_eq, h2_eq] at hsmooth
  linarith

/-! ### 2. Common Circumcircle for Equal-Chord Chains with Equal Turning Angles -/

/-- The explicit circumcenter of `△ P₀ P₁ P₂` for two consecutive equal-length chords
`u₀ = P₁ - P₀` and `u₁ = P₂ - P₁` with `0 < planeDet u₀ u₁`. -/
@[expose] noncomputable def equalChordCircumcenter
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let u₀ := P₁ - P₀
  let u₁ := P₂ - P₁
  midpoint ℝ P₀ P₁ +
    ((‖u₀‖ ^ 2 + inner ℝ u₀ u₁) / (2 * planeDet u₀ u₁)) • rot90 u₀

/-- Unfolding lemma for `equalChordCircumcenter`. -/
theorem equalChordCircumcenter_eq
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    equalChordCircumcenter P₀ P₁ P₂ =
      midpoint ℝ P₀ P₁ +
        ((‖P₁ - P₀‖ ^ 2 + inner ℝ (P₁ - P₀) (P₂ - P₁)) /
          (2 * planeDet (P₁ - P₀) (P₂ - P₁))) • rot90 (P₁ - P₀) :=
  rfl

/-- For two consecutive equal-length chords `P₀ P₁` and `P₁ P₂` (`‖P₁ - P₀‖ = ‖P₂ - P₁‖ > 0`)
with `0 < planeDet (P₁ - P₀) (P₂ - P₁)`, the points `P₀, P₁, P₂` all lie on the circle centered
at `equalChordCircumcenter P₀ P₁ P₂` of positive radius
`dist (equalChordCircumcenter P₀ P₁ P₂) P₀`. -/
theorem eq_dist_equalChordCircumcenter
    {P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hlen : dist P₀ P₁ = dist P₁ P₂)
    (hdet : 0 < planeDet (P₁ - P₀) (P₂ - P₁)) :
    0 < dist (equalChordCircumcenter P₀ P₁ P₂) P₀ ∧
      dist (equalChordCircumcenter P₀ P₁ P₂) P₁ = dist (equalChordCircumcenter P₀ P₁ P₂) P₀ ∧
      dist (equalChordCircumcenter P₀ P₁ P₂) P₂ = dist (equalChordCircumcenter P₀ P₁ P₂) P₀ := by
  obtain ⟨O, hO⟩ : ∃ O, O = equalChordCircumcenter P₀ P₁ P₂ := ⟨_, rfl⟩
  rw [← hO]
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = P₁ - P₀ := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, u₁ = P₂ - P₁ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (‖u₀‖ ^ 2 + inner ℝ u₀ u₁) / (2 * planeDet u₀ u₁) := ⟨_, rfl⟩
  have hdet' : 0 < planeDet u₀ u₁ := by rwa [hu₀, hu₁]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [h0, planeDet_apply] at hdet'
    simp at hdet'
  have hnorm_eq : ‖u₁‖ = ‖u₀‖ := by
    rw [hu₀, hu₁]
    simpa [dist_eq_norm, norm_sub_rev] using hlen.symm
  have hO_form : O = midpoint ℝ P₀ P₁ + k • rot90 u₀ := by
    rw [hO, equalChordCircumcenter_eq, ← hu₀, ← hu₁, ← hk]
  have hOP₀ : O - P₀ = (1 / 2 : ℝ) • u₀ + k • rot90 u₀ := by
    rw [hO_form, midpoint_eq_smul_add, smul_add, hu₀]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    ring
  have hOP₁ : O - P₁ = -(1 / 2 : ℝ) • u₀ + k • rot90 u₀ := by
    rw [hO_form, midpoint_eq_smul_add, smul_add, hu₀]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    ring
  have hOP₂ : O - P₂ = (O - P₁) - u₁ := by
    rw [hu₁]
    abel
  have hsq₀ : ‖O - P₀‖ ^ 2 = ((1 / 2 : ℝ) ^ 2 + k ^ 2) * ‖u₀‖ ^ 2 := by
    rw [hOP₀, norm_smul_add_smul_rot90_sq]
  have hsq₁ : ‖O - P₁‖ ^ 2 = (-(1 / 2 : ℝ)) ^ 2 * ‖u₀‖ ^ 2 + k ^ 2 * ‖u₀‖ ^ 2 := by
    rw [hOP₁, norm_smul_add_smul_rot90_sq]
    ring
  have hin_OP₁_u₁ : inner ℝ (O - P₁) u₁ = (1 / 2 : ℝ) * ‖u₀‖ ^ 2 := by
    rw [hOP₁, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_rot90_left, hk]
    have hdet_ne : 2 * planeDet u₀ u₁ ≠ 0 := by linarith
    field_simp [hdet_ne]
    ring
  have hsq₂ : ‖O - P₂‖ ^ 2 = ‖O - P₁‖ ^ 2 := by
    rw [hOP₂, norm_sub_sq_real, hin_OP₁_u₁, hnorm_eq]
    ring
  have hd₁ : dist O P₁ = dist O P₀ := by
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (O - P₁), norm_nonneg (O - P₀)]
  have hd₂ : dist O P₂ = dist O P₀ := by
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (O - P₂), norm_nonneg (O - P₁), norm_nonneg (O - P₀)]
  have hpos : 0 < dist O P₀ := by
    rw [dist_eq_norm]
    have hsq_pos : 0 < ‖O - P₀‖ ^ 2 := by
      rw [hsq₀]
      have hu_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
      nlinarith [sq_nonneg k]
    nlinarith [norm_nonneg (O - P₀)]
  exact ⟨hpos, hd₁, hd₂⟩

/-- **Four-point equal-chord circle lemma**: if four consecutive points `P₀, P₁, P₂, P₃` have
equal chord lengths `dist P₀ P₁ = dist P₁ P₂ = dist P₂ P₃` and equal convex turning angles
`∠ P₀ P₁ P₂ = ∠ P₁ P₂ P₃` (`0 < planeDet (P₁ - P₀) (P₂ - P₁)` and
`0 < planeDet (P₂ - P₁) (P₃ - P₂)`), then `P₃` lies on the exact same circle
`Metric.sphere O R` (`O = equalChordCircumcenter P₀ P₁ P₂`, `R = dist O P₀`) as `P₀, P₁, P₂`. -/
theorem dist_fourth_eq_equalChordCircumcenter
    {P₀ P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)}
    (hlen₁ : dist P₀ P₁ = dist P₁ P₂)
    (hlen₂ : dist P₁ P₂ = dist P₂ P₃)
    (hdet₁ : 0 < planeDet (P₁ - P₀) (P₂ - P₁))
    (hdet₂ : 0 < planeDet (P₂ - P₁) (P₃ - P₂))
    (hang : ∠ P₀ P₁ P₂ = ∠ P₁ P₂ P₃) :
    dist (equalChordCircumcenter P₀ P₁ P₂) P₃ = dist (equalChordCircumcenter P₀ P₁ P₂) P₀ := by
  obtain ⟨O, hO⟩ : ∃ O, O = equalChordCircumcenter P₀ P₁ P₂ := ⟨_, rfl⟩
  rw [← hO]
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = P₁ - P₀ := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, u₁ = P₂ - P₁ := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ u₂, u₂ = P₃ - P₂ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (‖u₀‖ ^ 2 + inner ℝ u₀ u₁) / (2 * planeDet u₀ u₁) := ⟨_, rfl⟩
  obtain ⟨_, hd₁, hd₂⟩ := eq_dist_equalChordCircumcenter hlen₁ hdet₁
  rw [← hO] at hd₁ hd₂
  have hdet₁' : 0 < planeDet u₀ u₁ := by rwa [hu₀, hu₁]
  have hdet₂' : 0 < planeDet u₁ u₂ := by rwa [hu₁, hu₂]
  have hnorm₁ : ‖u₁‖ = ‖u₀‖ := by
    rw [hu₀, hu₁]
    simpa [dist_eq_norm, norm_sub_rev] using hlen₁.symm
  have hnorm₂ : ‖u₂‖ = ‖u₀‖ := by
    have h2 : ‖u₂‖ = ‖u₁‖ := by
      rw [hu₁, hu₂]
      simpa [dist_eq_norm, norm_sub_rev] using hlen₂.symm
    exact h2.trans hnorm₁
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0; rw [h0, planeDet_apply] at hdet₁'; simp at hdet₁'
  have hu₀_sq_ne : ‖u₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₀_ne)
  have hdet₁_ne : planeDet u₀ u₁ ≠ 0 := hdet₁'.ne'
  have hang_vec : InnerProductGeometry.angle u₀ u₁ = InnerProductGeometry.angle u₁ u₂ := by
    have h1 : ∠ P₀ P₁ P₂ = InnerProductGeometry.angle (-u₀) u₁ := by
      change InnerProductGeometry.angle (P₀ - P₁) (P₂ - P₁) = _
      rw [hu₀, hu₁]
      congr 1; abel
    have h2 : ∠ P₁ P₂ P₃ = InnerProductGeometry.angle (-u₁) u₂ := by
      change InnerProductGeometry.angle (P₁ - P₂) (P₃ - P₂) = _
      rw [hu₁, hu₂]
      congr 1; abel
    rw [h1, h2, InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_neg_left] at hang
    linarith
  have hin_eq : inner ℝ u₁ u₂ = inner ℝ u₀ u₁ := by
    have hc1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm u₀ u₁
    have hc2 := InnerProductGeometry.cos_angle_mul_norm_mul_norm u₁ u₂
    rw [hnorm₁] at hc1
    rw [← hang_vec, hnorm₁, hnorm₂] at hc2
    linarith
  have hdet_eq : planeDet u₁ u₂ = planeDet u₀ u₁ := by
    have hs1 := planeDet_sq_eq_sin_angle_sq u₀ u₁
    have hs2 := planeDet_sq_eq_sin_angle_sq u₁ u₂
    rw [hnorm₁] at hs1
    rw [← hang_vec, hnorm₁, hnorm₂] at hs2
    have hsq : planeDet u₁ u₂ ^ 2 = planeDet u₀ u₁ ^ 2 := by linarith
    nlinarith [hdet₁', hdet₂']
  have hin_u₀_u₂ :
      inner ℝ u₀ u₂ = (inner ℝ u₀ u₁ ^ 2 - planeDet u₀ u₁ ^ 2) / ‖u₀‖ ^ 2 := by
    have hrel := planeDet_mul_add_inner_mul u₀ u₂ u₁
    rw [planeDet_swap u₁ u₂, hdet_eq, real_inner_comm u₁ u₂, hin_eq, hnorm₁] at hrel
    apply mul_left_cancel₀ hu₀_sq_ne
    rw [← hrel]
    field_simp [hu₀_sq_ne]
    ring
  have hdet_u₀_u₂ :
      planeDet u₀ u₂ = (2 * planeDet u₀ u₁ * inner ℝ u₀ u₁) / ‖u₀‖ ^ 2 := by
    have hrel := planeDet_mul_inner_sub_inner_mul_planeDet u₀ u₂ u₁
    rw [planeDet_swap u₁ u₂, hdet_eq, real_inner_comm u₁ u₂, hin_eq, hnorm₁] at hrel
    apply mul_left_cancel₀ hu₀_sq_ne
    rw [← hrel]
    field_simp [hu₀_sq_ne]
    ring
  have hO_form : O = midpoint ℝ P₀ P₁ + k • rot90 u₀ := by
    rw [hO, equalChordCircumcenter_eq, ← hu₀, ← hu₁, ← hk]
  have hOP₂ : O - P₂ = -(1 / 2 : ℝ) • u₀ + k • rot90 u₀ - u₁ := by
    rw [hO_form, midpoint_eq_smul_add, smul_add, hu₀, hu₁]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    ring
  have hin_OP₂_u₂ : inner ℝ (O - P₂) u₂ = (1 / 2 : ℝ) * ‖u₀‖ ^ 2 := by
    rw [hOP₂, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_rot90_left, hin_u₀_u₂, hdet_u₀_u₂, hin_eq]
    have hlag := planeDet_sq_add_inner_sq u₀ u₁
    rw [hnorm₁] at hlag
    rw [hk]
    have hdenom : 2 * planeDet u₀ u₁ * ‖u₀‖ ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hdenom
    have halg :
        2 * planeDet u₀ u₁ * ‖u₀‖ ^ 2 *
          (-(1 / 2) * ((inner ℝ u₀ u₁ ^ 2 - planeDet u₀ u₁ ^ 2) / ‖u₀‖ ^ 2) +
            (‖u₀‖ ^ 2 + inner ℝ u₀ u₁) / (2 * planeDet u₀ u₁) *
              (2 * planeDet u₀ u₁ * inner ℝ u₀ u₁ / ‖u₀‖ ^ 2) -
            inner ℝ u₀ u₁) =
        planeDet u₀ u₁ * (planeDet u₀ u₁ ^ 2 + inner ℝ u₀ u₁ ^ 2) := by
      field_simp [hu₀_sq_ne, hdet₁_ne]
      ring
    rw [halg, hlag]
    ring
  have hOP₃ : O - P₃ = (O - P₂) - u₂ := by
    rw [hu₂]
    abel
  have hsq₃ : ‖O - P₃‖ ^ 2 = ‖O - P₂‖ ^ 2 := by
    rw [hOP₃, norm_sub_sq_real, hin_OP₂_u₂, hnorm₂]
    ring
  have hd₃₂ : dist O P₃ = dist O P₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (O - P₃), norm_nonneg (O - P₂)]
  exact hd₃₂.trans hd₂

private theorem dist_next_of_prev_three
    {P : ℕ → EuclideanSpace ℝ (Fin 2)} {O₀ : EuclideanSpace ℝ (Fin 2)} {m : ℕ}
    (hlen₁ : dist (P m) (P (m + 1)) = dist (P (m + 1)) (P (m + 2)))
    (hlen₂ : dist (P (m + 1)) (P (m + 2)) = dist (P (m + 2)) (P (m + 3)))
    (hdet₁ : 0 < planeDet (P (m + 1) - P m) (P (m + 2) - P (m + 1)))
    (hdet₂ : 0 < planeDet (P (m + 2) - P (m + 1)) (P (m + 3) - P (m + 2)))
    (hang : ∠ (P m) (P (m + 1)) (P (m + 2)) = ∠ (P (m + 1)) (P (m + 2)) (P (m + 3)))
    (hm0 : dist O₀ (P m) = dist O₀ (P 0))
    (hm1 : dist O₀ (P (m + 1)) = dist O₀ (P 0))
    (hm2 : dist O₀ (P (m + 2)) = dist O₀ (P 0)) :
    dist O₀ (P (m + 3)) = dist O₀ (P 0) := by
  obtain ⟨Om, hOm⟩ : ∃ Om, Om = equalChordCircumcenter (P m) (P (m + 1)) (P (m + 2)) := ⟨_, rfl⟩
  have hfourth := dist_fourth_eq_equalChordCircumcenter hlen₁ hlen₂ hdet₁ hdet₂ hang
  rw [← hOm] at hfourth
  obtain ⟨_, hm1', hm2'⟩ := eq_dist_equalChordCircumcenter hlen₁ hdet₁
  rw [← hOm] at hm1' hm2'
  have hO_eq : Om = O₀ :=
    center_unique_of_eq_dist hdet₁.ne' hm1' hm2' (hm1.trans hm0.symm) (hm2.trans hm0.symm)
  rw [← hO_eq, hfourth, hO_eq]
  exact hm0

private theorem triple_dist_eq
    (P : ℕ → EuclideanSpace ℝ (Fin 2)) (O₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (hlen : ∀ k < n, dist (P k) (P (k + 1)) = dist (P 0) (P 1))
    (hdet : ∀ k, k + 2 ≤ n → 0 < planeDet (P (k + 1) - P k) (P (k + 2) - P (k + 1)))
    (hang : ∀ k, k + 2 ≤ n → ∠ (P k) (P (k + 1)) (P (k + 2)) = ∠ (P 0) (P 1) (P 2))
    (hb1 : dist O₀ (P 1) = dist O₀ (P 0))
    (hb2 : dist O₀ (P 2) = dist O₀ (P 0))
    (k : ℕ) :
    k ≤ n →
      dist O₀ (P k) = dist O₀ (P 0) ∧
      (k + 1 ≤ n → dist O₀ (P (k + 1)) = dist O₀ (P 0)) ∧
      (k + 2 ≤ n → dist O₀ (P (k + 2)) = dist O₀ (P 0)) := by
  induction k with
  | zero =>
    intro _
    exact ⟨rfl, fun _ ↦ hb1, fun _ ↦ hb2⟩
  | succ m ih =>
    intro hm1
    obtain ⟨hm0, hm1', hm2'⟩ := ih (by omega)
    refine ⟨hm1' hm1, fun hm2 ↦ hm2' hm2, fun hm3 ↦ ?_⟩
    exact dist_next_of_prev_three
      ((hlen m (by omega)).trans (hlen (m + 1) (by omega)).symm)
      ((hlen (m + 1) (by omega)).trans (hlen (m + 2) (by omega)).symm)
      (hdet m (by omega)) (hdet (m + 1) (by omega))
      ((hang m (by omega)).trans (hang (m + 1) (by omega)).symm)
      hm0 (hm1' hm1) (hm2' (by omega))

/-- **Inductive equal-chord chain circle theorem**: for any `n ≥ 2` and any chain of points
`P : ℕ → EuclideanSpace ℝ (Fin 2)` with equal consecutive chord lengths
`dist (P k) (P (k + 1)) = r`, convex positive orientation
`0 < planeDet (P (k + 1) - P k) (P (k + 2) - P (k + 1))`, and constant turning angle
`∠ (P k) (P (k + 1)) (P (k + 2)) = θ`, every vertex `P k` (`k ≤ n`) lies on the single circle
`Metric.sphere O R` (`O = equalChordCircumcenter (P 0) (P 1) (P 2)`). -/
theorem exists_sphere_equal_chord_chain
    (P : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (hn : 2 ≤ n)
    (hlen : ∀ k < n, dist (P k) (P (k + 1)) = dist (P 0) (P 1))
    (hdet : ∀ k, k + 2 ≤ n → 0 < planeDet (P (k + 1) - P k) (P (k + 2) - P (k + 1)))
    (hang : ∀ k, k + 2 ≤ n → ∠ (P k) (P (k + 1)) (P (k + 2)) = ∠ (P 0) (P 1) (P 2)) :
    ∃ (O : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
      0 < R ∧ ∀ k ≤ n, dist (P k) O = R := by
  obtain ⟨O₀, hO₀⟩ : ∃ O₀, O₀ = equalChordCircumcenter (P 0) (P 1) (P 2) := ⟨_, rfl⟩
  have hbase := eq_dist_equalChordCircumcenter (hlen 1 (by omega)).symm (hdet 0 hn)
  rw [← hO₀] at hbase
  refine ⟨O₀, dist O₀ (P 0), hbase.1, fun k hk ↦ ?_⟩
  rw [dist_comm]
  exact (triple_dist_eq P O₀ n hlen hdet hang hbase.2.1 hbase.2.2 k hk).1

/-! ### 3. Circle Rigidity from Dense Equal-Chord Congruent Tangent Triangles -/

/-- If a closed curve trace `C ⊆ EuclideanSpace ℝ (Fin 2)` has a sequence of inscribed equal-chord
chains whose vertices become dense in `C` and each chain has congruent isosceles tangent triangles
at consecutive vertices (hence constant turning angles), then `C` is contained in a single circle
`Metric.sphere O R` (`0 < R`). -/
theorem subset_sphere_of_dense_equal_chord_chains
    {C : Set (EuclideanSpace ℝ (Fin 2))}
    (P : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
    (N : ℕ → ℕ)
    (hN : ∀ m, 2 ≤ N m)
    (hanchor : ∀ m, P m 0 = P 0 0 ∧ P m 1 = P 0 1 ∧ P m 2 = P 0 2)
    (hlen : ∀ m k, k < N m → dist (P m k) (P m (k + 1)) = dist (P 0 0) (P 0 1))
    (hdet : ∀ m k, k + 2 ≤ N m →
      0 < planeDet (P m (k + 1) - P m k) (P m (k + 2) - P m (k + 1)))
    (hang : ∀ m k, k + 2 ≤ N m →
      ∠ (P m k) (P m (k + 1)) (P m (k + 2)) = ∠ (P 0 0) (P 0 1) (P 0 2))
    (hdense : ∀ x ∈ C, ∀ ε > 0, ∃ m k, k ≤ N m ∧ dist x (P m k) < ε) :
    ∃ (O : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R ∧ C ⊆ Metric.sphere O R := by
  obtain ⟨O, hO⟩ : ∃ O, O = equalChordCircumcenter (P 0 0) (P 0 1) (P 0 2) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = dist O (P 0 0) := ⟨_, rfl⟩
  have hbase0 := eq_dist_equalChordCircumcenter
    (hlen 0 1 (by have := hN 0; omega)).symm (hdet 0 0 (hN 0))
  rw [← hO] at hbase0
  have hR_pos : 0 < R := by rw [hR]; exact hbase0.1
  refine ⟨O, R, hR_pos, fun x hxC ↦ ?_⟩
  rw [Metric.mem_sphere]
  have hclose : ∀ ε > 0, |dist x O - R| < ε := by
    intro ε hε
    obtain ⟨m, k, hk, hxk⟩ := hdense x hxC ε hε
    have hm_anchor := hanchor m
    have hNm := hN m
    have hlen_m : ∀ j < N m, dist (P m j) (P m (j + 1)) = dist (P m 0) (P m 1) := fun j hj ↦ by
      rw [hm_anchor.1, hm_anchor.2.1]
      exact hlen m j hj
    have hang_m : ∀ j, j + 2 ≤ N m →
        ∠ (P m j) (P m (j + 1)) (P m (j + 2)) = ∠ (P m 0) (P m 1) (P m 2) := fun j hj ↦ by
      rw [hm_anchor.1, hm_anchor.2.1, hm_anchor.2.2]
      exact hang m j hj
    obtain ⟨Om, Rm, _, hchain⟩ := exists_sphere_equal_chord_chain (P m) (N m) hNm
      hlen_m (hdet m) hang_m
    have hOm_eq : Om = O := by
      have hPk0 : dist Om (P m 0) = Rm := by rw [dist_comm]; exact hchain 0 (by omega)
      have hPk1 : dist Om (P m 1) = Rm := by rw [dist_comm]; exact hchain 1 (by omega)
      have hPk2 : dist Om (P m 2) = Rm := by rw [dist_comm]; exact hchain 2 (by omega)
      have hO0 : dist O (P m 0) = R := by rw [hm_anchor.1, ← hR]
      have hO1 : dist O (P m 1) = R := by rw [hm_anchor.2.1, hbase0.2.1, ← hR]
      have hO2 : dist O (P m 2) = R := by rw [hm_anchor.2.2, hbase0.2.2, ← hR]
      exact center_unique_of_eq_dist (hdet m 0 hNm).ne'
        (hPk1.trans hPk0.symm) (hPk2.trans hPk0.symm)
        (hO1.trans hO0.symm) (hO2.trans hO0.symm)
    have hRm_eq : Rm = R := by
      have hp0 : dist (P m 0) Om = Rm := hchain 0 (by omega)
      rw [← hp0, dist_comm, hOm_eq, hm_anchor.1, hR]
    have hPk : dist (P m k) O = R := by
      have hp := hchain k hk
      rwa [hOm_eq, hRm_eq] at hp
    rw [abs_lt]
    constructor
    · have htri : R ≤ dist (P m k) x + dist x O := by
        rw [← hPk]
        exact dist_triangle (P m k) x O
      rw [dist_comm (P m k) x] at htri
      linarith
    · have htri : dist x O ≤ dist x (P m k) + R := by
        rw [← hPk]
        exact dist_triangle x (P m k) O
      linarith
  have heq : dist x O = R := by
    by_contra hne
    have hpos : 0 < |dist x O - R| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [hclose |dist x O - R| hpos]
  exact heq

end Papers.arxiv_1609_08458
