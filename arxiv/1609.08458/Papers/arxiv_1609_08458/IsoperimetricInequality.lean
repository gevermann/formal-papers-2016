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
public import Papers.arxiv_1609_08458.ReflectionContradiction
public import Papers.arxiv_1609_08458.CircleFromCongruentTangents
public import TauCeti.Analysis.Fourier.IsoperimetricTrace
public import TauCeti.Analysis.Green.Examples.CurveArea.Jordan

/-!
# Planar Isoperimetric Inequality (`Theorem 2.1`) and Extremal Circle Rigidity

This module completes the formalization of Absos Ali Shaikh and Chandan Kumar Mondal,
*"A note on the isoperimetric inequality in the plane"* (`arXiv:1609.08458v1`, Section 2,
`Theorem 2.1`, lines 61–65 and 85–140):

1. **Shaikh–Mondal extremal circle rigidity (`shaikh_mondal_extremal_circle`)**: Combines the
   perpendicular-bisector reflection non-convexity contradiction
   (`AdjacentTangentTriangles.not_isConvexCorner_reflectedJunction`) with dense equal-chord circle
   rigidity (`subset_sphere_of_dense_equal_chord_chains`) to prove that whenever every reflected
   junction preserves boundary convexity along dense equal-chord chains with isosceles tangent
   triangles, all consecutive equal-base tangent triangles are congruent and the curve lies on a
   circle `Metric.sphere O R` (`0 < R`).
2. **Unconditional planar isoperimetric inequality (`Theorem 2.1`)**: Proves `4 * π * A ≤ L ^ 2`
   and the equality characterization
   `L ^ 2 = 4 * π * A ↔ ∃ O R, 0 < R ∧ γ '' Icc a b = sphere O R`
   both in `ℂ` (`isoperimetric_inequality_complex`, `isoperimetric_equality_iff_sphere_complex`)
   and in `EuclideanSpace ℝ (Fin 2)` (`isoperimetric_inequality`,
   `isoperimetric_equality_iff_sphere`) via the canonical isometric identification
   `planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`.
3. **Non-vacuity witnesses**: Exhibits strict ellipse inequality
   (`ellipse_strict_isoperimetric_inequality`) and an explicit non-congruent
   `AdjacentTangentTriangles` configuration triggering reflection non-convexity.

## Main declarations

* `Papers.arxiv_1609_08458.shaikh_mondal_extremal_circle`
* `Papers.arxiv_1609_08458.isoperimetric_inequality_complex`
* `Papers.arxiv_1609_08458.isoperimetric_equality_iff_sphere_complex`
* `Papers.arxiv_1609_08458.planeToComplex`
* `Papers.arxiv_1609_08458.isoperimetric_inequality`
* `Papers.arxiv_1609_08458.isoperimetric_equality_iff_sphere`

## Source correspondence

* `isoperimetric_new_proof.tex`, Section 2 (`Theorem 2.1`,
  lines 61–65; `Proof of theorem`, lines 85–140).
* See `Papers/arxiv-1609.08458/README.md` (`## Formalization Notes`) for vertex-label notation
  (`σ(B) = B` / `∠ F'BC'`) in lines 90 and 111–112.
-/

public section

open scoped Real EuclideanGeometry

namespace Papers.arxiv_1609_08458

/-! ### 1. Shaikh–Mondal Conditional Extremal Circle Rigidity -/

/-- If two adjacent isosceles tangent triangles `△_r AB` and `△_r BC` along a convex curve smooth
at `C` preserve convexity under perpendicular-bisector reflection of `AC` (so `∠ E A B ≤ ∠ F B C`)
and also satisfy the opposite base-angle bound `∠ F B C ≤ ∠ E A B`, then `△_r AB` and `△_r BC`
are congruent (`Proof of Theorem 2.1`, lines 88–139). -/
theorem shaikh_mondal_adjacent_congruent_of_convex_reflection
    (cfg : AdjacentTangentTriangles)
    (hconv : cfg.reflectedJunctionCorner.IsConvexCorner)
    (hge : ∠ cfg.apexF cfg.ptB cfg.ptC ≤ ∠ cfg.apexE cfg.ptA cfg.ptB) :
    cfg.triAB.Congruent cfg.triBC := by
  have hnotgt : ¬ (∠ cfg.apexF cfg.ptB cfg.ptC < ∠ cfg.apexE cfg.ptA cfg.ptB) :=
    fun hgt ↦ cfg.not_isConvexCorner_reflectedJunction hgt hconv
  have h1 : cfg.triAB.IsIsosceles := by
    rw [TangentTriangle.isIsosceles_iff]
    exact cfg.isosceles_AB
  have h2 : cfg.triBC.IsIsosceles := by
    rw [TangentTriangle.isIsosceles_iff]
    exact cfg.isosceles_BC.symm
  have hbase : cfg.triAB.baseLength = cfg.triBC.baseLength := by
    rw [TangentTriangle.baseLength_def, TangentTriangle.baseLength_def]
    exact cfg.equal_base
  rw [h1.congruent_iff_leftBaseAngle_eq h2 hbase]
  rw [TangentTriangle.leftBaseAngle_def, TangentTriangle.leftBaseAngle_def]
  simp only [AdjacentTangentTriangles.triAB_apexE, AdjacentTangentTriangles.triAB_baseA,
    AdjacentTangentTriangles.triAB_baseB, AdjacentTangentTriangles.triBC_apexE,
    AdjacentTangentTriangles.triBC_baseA, AdjacentTangentTriangles.triBC_baseB]
  exact le_antisymm (not_lt.mp hnotgt) hge

private theorem monotone_nat_le_of_step {f : ℕ → ℝ} {M : ℕ}
    (hstep : ∀ k < M, f k ≤ f (k + 1)) :
    ∀ k ≤ M, f 0 ≤ f k ∧ f k ≤ f M := by
  have h0 : ∀ k ≤ M, f 0 ≤ f k := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ j ih => exact (ih (by omega)).trans (hstep j (by omega))
  have hM : ∀ d ≤ M, f (M - d) ≤ f M := by
    intro d hd
    induction d with
    | zero => simp
    | succ j ih =>
      have hlt : M - (j + 1) < M := by omega
      have hsucc : M - (j + 1) + 1 = M - j := by omega
      calc f (M - (j + 1)) ≤ f (M - (j + 1) + 1) := hstep _ hlt
        _ = f (M - j) := by rw [hsucc]
        _ ≤ f M := ih (by omega)
  intro k hk
  refine ⟨h0 k hk, ?_⟩
  have hsub : M - (M - k) = k := by omega
  simpa [hsub] using hM (M - k) (by omega)

/-- **Shaikh–Mondal extremal circle rigidity (`Proof of Theorem 2.1`, lines 85–139)**:
Suppose a closed curve trace `C ⊆ EuclideanSpace ℝ (Fin 2)` admits dense equal-chord chains
`P m 0, …, P m (N m)` (`2 ≤ N m`) anchored at `P 0 0, P 0 1, P 0 2`, where each consecutive triple
`(P m k, P m (k + 1), P m (k + 2))` carries an `AdjacentTangentTriangles` configuration `cfg m k`
such that:
1. `P m (k + 1)` is smooth
   (`∠ E_k P_{k+1} P_k + ∠ P_k P_{k+1} P_{k+2} + ∠ F_k P_{k+1} P_{k+2} = π`),
2. adjacent configurations link along the chain (`(cfg m (k + 1)).triAB = (cfg m k).triBC`),
3. every perpendicular-bisector reflection preserves convexity
   (`(cfg m k).reflectedJunctionCorner.IsConvexCorner`),
4. closing the loop bounds the final right-hand base angle by the initial left-hand base angle.

Then all consecutive equal-base tangent triangles are congruent and `C` lies on a single circle
`Metric.sphere O R` (`0 < R`). -/
theorem shaikh_mondal_extremal_circle
    {C : Set (EuclideanSpace ℝ (Fin 2))}
    (P : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
    (N : ℕ → ℕ)
    (hN : ∀ m, 2 ≤ N m)
    (hanchor : ∀ m, P m 0 = P 0 0 ∧ P m 1 = P 0 1 ∧ P m 2 = P 0 2)
    (hlen : ∀ m k, k < N m → dist (P m k) (P m (k + 1)) = dist (P 0 0) (P 0 1))
    (cfg : ∀ m k, k + 2 ≤ N m → AdjacentTangentTriangles)
    (hverts : ∀ m k (hk : k + 2 ≤ N m),
      (cfg m k hk).ptA = P m k ∧
      (cfg m k hk).ptB = P m (k + 1) ∧
      (cfg m k hk).ptC = P m (k + 2))
    (hlink : ∀ m k (hk : k + 3 ≤ N m),
      (cfg m (k + 1) (by omega)).ptA = (cfg m k (by omega)).ptB ∧
      (cfg m (k + 1) (by omega)).ptB = (cfg m k (by omega)).ptC ∧
      (cfg m (k + 1) (by omega)).apexE = (cfg m k (by omega)).apexF)
    (hsmoothB : ∀ m k (hk : k + 2 ≤ N m),
      ∠ (cfg m k hk).apexE (cfg m k hk).ptB (cfg m k hk).ptA +
        ∠ (cfg m k hk).ptA (cfg m k hk).ptB (cfg m k hk).ptC +
        ∠ (cfg m k hk).apexF (cfg m k hk).ptB (cfg m k hk).ptC = π)
    (hconv : ∀ m k (hk : k + 2 ≤ N m),
      (cfg m k hk).reflectedJunctionCorner.IsConvexCorner)
    (hloop : ∀ m,
      ∠ (cfg m (N m - 2) (by have := hN m; omega)).apexF
          (cfg m (N m - 2) (by have := hN m; omega)).ptB
          (cfg m (N m - 2) (by have := hN m; omega)).ptC ≤
        ∠ (cfg m 0 (hN m)).apexE (cfg m 0 (hN m)).ptA (cfg m 0 (hN m)).ptB)
    (hdense : ∀ x ∈ C, ∀ ε > 0, ∃ m k, k ≤ N m ∧ dist x (P m k) < ε) :
    (∀ m k (hk : k + 2 ≤ N m), (cfg m k hk).triAB.Congruent (cfg m k hk).triBC) ∧
      ∃ (O : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R ∧ C ⊆ Metric.sphere O R := by
  have hbase_eq : ∀ m k (hk : k + 2 ≤ N m),
      ∠ (cfg m k hk).apexE (cfg m k hk).ptA (cfg m k hk).ptB =
        ∠ (cfg m k hk).apexF (cfg m k hk).ptB (cfg m k hk).ptC ∧
      ∠ (cfg m k hk).apexE (cfg m k hk).ptA (cfg m k hk).ptB =
        ∠ (cfg m 0 (hN m)).apexE (cfg m 0 (hN m)).ptA (cfg m 0 (hN m)).ptB := by
    intro m
    have hNm := hN m
    let α : ℕ → ℝ := fun j ↦
      if hj : j + 2 ≤ N m then
        ∠ (cfg m j hj).apexE (cfg m j hj).ptA (cfg m j hj).ptB
      else
        ∠ (cfg m (N m - 2) (by omega)).apexF
          (cfg m (N m - 2) (by omega)).ptB
          (cfg m (N m - 2) (by omega)).ptC
    have hstep : ∀ j < N m - 1, α j ≤ α (j + 1) := by
      intro j hj
      have hj2 : j + 2 ≤ N m := by omega
      have hnotgt :
          ∠ (cfg m j hj2).apexE (cfg m j hj2).ptA (cfg m j hj2).ptB ≤
            ∠ (cfg m j hj2).apexF (cfg m j hj2).ptB (cfg m j hj2).ptC :=
        not_lt.mp fun hgt ↦ (cfg m j hj2).not_isConvexCorner_reflectedJunction hgt (hconv m j hj2)
      have hαj : α j = ∠ (cfg m j hj2).apexE (cfg m j hj2).ptA (cfg m j hj2).ptB := by
        dsimp only [α]
        exact dite_eq_left hj2
      by_cases hj3 : j + 3 ≤ N m
      · have hαj1 : α (j + 1) =
            ∠ (cfg m (j + 1) hj3).apexE (cfg m (j + 1) hj3).ptA (cfg m (j + 1) hj3).ptB := by
          dsimp only [α]
          exact dite_eq_left hj3
        obtain ⟨hA, hB, hE⟩ := hlink m j hj3
        rw [hαj, hαj1, hE, hA, hB]
        exact hnotgt
      · have hjeq : j = N m - 2 := by omega
        have hαj1 : α (j + 1) =
            ∠ (cfg m (N m - 2) (by omega)).apexF
              (cfg m (N m - 2) (by omega)).ptB
              (cfg m (N m - 2) (by omega)).ptC := by
          dsimp only [α]
          exact dite_eq_right (by omega)
        subst hjeq
        rw [hαj, hαj1]
        exact hnotgt
    have hmono := monotone_nat_le_of_step hstep
    have hα0 : α 0 = ∠ (cfg m 0 hNm).apexE (cfg m 0 hNm).ptA (cfg m 0 hNm).ptB := by
      dsimp only [α]
      exact dite_eq_left hNm
    have hαM : α (N m - 1) =
        ∠ (cfg m (N m - 2) (by omega)).apexF
          (cfg m (N m - 2) (by omega)).ptB
          (cfg m (N m - 2) (by omega)).ptC := by
      dsimp only [α]
      exact dite_eq_right (by omega)
    have hα_const : ∀ j ≤ N m - 1, α j = α 0 := by
      intro j hj
      obtain ⟨hge, hle⟩ := hmono j hj
      have hwrap : α (N m - 1) ≤ α 0 := by
        rw [hαM, hα0]
        exact hloop m
      linarith
    intro k hk
    have hk_le : k ≤ N m - 1 := by omega
    have hk1_le : k + 1 ≤ N m - 1 := by omega
    have hαk : α k = ∠ (cfg m k hk).apexE (cfg m k hk).ptA (cfg m k hk).ptB := by
      dsimp only [α]
      exact dite_eq_left hk
    have hαk1_eq : α (k + 1) =
        ∠ (cfg m k hk).apexF (cfg m k hk).ptB (cfg m k hk).ptC := by
      by_cases hk3 : k + 3 ≤ N m
      · dsimp only [α]
        rw [dite_eq_left hk3]
        obtain ⟨hA, hB, hE⟩ := hlink m k hk3
        rw [hE, hA, hB]
      · have hkeq : k = N m - 2 := by omega
        dsimp only [α]
        rw [dite_eq_right (by omega)]
        subst hkeq
        rfl
    have heq1 : ∠ (cfg m k hk).apexE (cfg m k hk).ptA (cfg m k hk).ptB =
        ∠ (cfg m k hk).apexF (cfg m k hk).ptB (cfg m k hk).ptC := by
      rw [← hαk, ← hαk1_eq, hα_const k hk_le, hα_const (k + 1) hk1_le]
    have heq2 : ∠ (cfg m k hk).apexE (cfg m k hk).ptA (cfg m k hk).ptB =
        ∠ (cfg m 0 hNm).apexE (cfg m 0 hNm).ptA (cfg m 0 hNm).ptB := by
      rw [← hαk, ← hα0, hα_const k hk_le]
    exact ⟨heq1, heq2⟩
  have hcong : ∀ m k (hk : k + 2 ≤ N m), (cfg m k hk).triAB.Congruent (cfg m k hk).triBC :=
    fun m k hk ↦
      shaikh_mondal_adjacent_congruent_of_convex_reflection
        (cfg m k hk) (hconv m k hk) (hbase_eq m k hk).1.ge
  refine ⟨hcong, ?_⟩
  have hdet : ∀ m k, k + 2 ≤ N m →
      0 < planeDet (P m (k + 1) - P m k) (P m (k + 2) - P m (k + 1)) := by
    intro m k hk
    obtain ⟨hA, hB, hC⟩ := hverts m k hk
    have hsec := (cfg m k hk).sector_at_A.2.1
    rw [hA, hB, hC] at hsec
    have hsub : P m (k + 2) - P m k =
        (P m (k + 1) - P m k) + (P m (k + 2) - P m (k + 1)) := by abel
    rw [hsub, planeDet_add_right, planeDet_self, zero_add] at hsec
    exact hsec
  have hang : ∀ m k, k + 2 ≤ N m →
      ∠ (P m k) (P m (k + 1)) (P m (k + 2)) = ∠ (P 0 0) (P 0 1) (P 0 2) := by
    intro m k hk
    have hNm := hN m
    have hturn_k : ∠ (P m k) (P m (k + 1)) (P m (k + 2)) =
        π - 2 * ∠ (cfg m k hk).apexE (cfg m k hk).ptA (cfg m k hk).ptB := by
      obtain ⟨hA, hB, hC⟩ := hverts m k hk
      have h1 : (cfg m k hk).triAB.IsIsosceles := by
        rw [TangentTriangle.isIsosceles_iff]; exact (cfg m k hk).isosceles_AB
      have h2 : (cfg m k hk).triBC.IsIsosceles := by
        rw [TangentTriangle.isIsosceles_iff]; exact (cfg m k hk).isosceles_BC.symm
      have hsm : ∠ (cfg m k hk).triAB.apexE (cfg m k hk).triAB.baseB (cfg m k hk).triAB.baseA +
          ∠ (cfg m k hk).triAB.baseA (cfg m k hk).triAB.baseB (cfg m k hk).triBC.baseB +
          ∠ (cfg m k hk).triBC.apexE (cfg m k hk).triBC.baseA (cfg m k hk).triBC.baseB = π := by
        simp only [AdjacentTangentTriangles.triAB_apexE, AdjacentTangentTriangles.triAB_baseA,
          AdjacentTangentTriangles.triAB_baseB, AdjacentTangentTriangles.triBC_apexE,
          AdjacentTangentTriangles.triBC_baseA, AdjacentTangentTriangles.triBC_baseB]
        exact hsmoothB m k hk
      have hch := chordAngle_eq_of_congruent_isosceles_tangentTriangles
        h1 h2 (hcong m k hk) hsm
      simp only [AdjacentTangentTriangles.triAB_apexE, AdjacentTangentTriangles.triAB_baseA,
        AdjacentTangentTriangles.triAB_baseB, AdjacentTangentTriangles.triBC_baseB,
        TangentTriangle.leftBaseAngle_def] at hch
      rw [hA, hB, hC] at hch
      rw [hA, hB]
      exact hch
    have hturn_0 : ∠ (P m 0) (P m 1) (P m 2) =
        π - 2 * ∠ (cfg m 0 hNm).apexE (cfg m 0 hNm).ptA (cfg m 0 hNm).ptB := by
      obtain ⟨hA, hB, hC⟩ := hverts m 0 hNm
      have h1 : (cfg m 0 hNm).triAB.IsIsosceles := by
        rw [TangentTriangle.isIsosceles_iff]; exact (cfg m 0 hNm).isosceles_AB
      have h2 : (cfg m 0 hNm).triBC.IsIsosceles := by
        rw [TangentTriangle.isIsosceles_iff]; exact (cfg m 0 hNm).isosceles_BC.symm
      have hsm :
          ∠ (cfg m 0 hNm).triAB.apexE (cfg m 0 hNm).triAB.baseB (cfg m 0 hNm).triAB.baseA +
            ∠ (cfg m 0 hNm).triAB.baseA (cfg m 0 hNm).triAB.baseB (cfg m 0 hNm).triBC.baseB +
            ∠ (cfg m 0 hNm).triBC.apexE (cfg m 0 hNm).triBC.baseA (cfg m 0 hNm).triBC.baseB =
          π := by
        simp only [AdjacentTangentTriangles.triAB_apexE, AdjacentTangentTriangles.triAB_baseA,
          AdjacentTangentTriangles.triAB_baseB, AdjacentTangentTriangles.triBC_apexE,
          AdjacentTangentTriangles.triBC_baseA, AdjacentTangentTriangles.triBC_baseB]
        exact hsmoothB m 0 hNm
      have hch := chordAngle_eq_of_congruent_isosceles_tangentTriangles
        h1 h2 (hcong m 0 hNm) hsm
      simp only [AdjacentTangentTriangles.triAB_apexE, AdjacentTangentTriangles.triAB_baseA,
        AdjacentTangentTriangles.triAB_baseB, AdjacentTangentTriangles.triBC_baseB,
        TangentTriangle.leftBaseAngle_def] at hch
      rw [hA, hB, hC] at hch
      rw [hA, hB]
      simpa only [zero_add] using hch
    rw [hturn_k, (hbase_eq m k hk).2, ← hturn_0, (hanchor m).1, (hanchor m).2.1, (hanchor m).2.2]
  exact subset_sphere_of_dense_equal_chord_chains P N hN hanchor hlen hdet hang hdense

/-! ### 2. Unconditional Planar Isoperimetric Inequality (`Theorem 2.1`) -/

/-- **Planar Isoperimetric Inequality (`Theorem 2.1`, inequality part, in `ℂ`)**:
For any continuous rectifiable simple closed curve `γ : ℝ → ℂ` on `[a, b]` (`a < b`) of length
`L = (eVariationOn γ (Set.Icc a b)).toReal` enclosing the planar region
`R = TauCeti.filledHull (γ '' Set.Icc a b) \ (γ '' Set.Icc a b)` of Lebesgue area
`A = MeasureTheory.volume.real R`, we have `4 * π * A ≤ L ^ 2`. -/
theorem isoperimetric_inequality_complex
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : BoundedVariationOn γ (Set.Icc a b))
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hclosed : γ a = γ b)
    (hinj : Set.InjOn γ (Set.Ico a b)) :
    4 * π *
        MeasureTheory.volume.real
          (TauCeti.filledHull (γ '' Set.Icc a b) \ (γ '' Set.Icc a b)) ≤
      (eVariationOn γ (Set.Icc a b)).toReal ^ 2 := by
  rw [← hγ.abs_rectifiableSignedArea_eq_volume_real hab hcont hclosed hinj]
  exact TauCeti.four_pi_mul_abs_rectifiableSignedArea_le hcont hclosed

/-- **Planar Isoperimetric Equality Characterization (`Theorem 2.1`, equality part, in `ℂ`)**:
Under the hypotheses of `isoperimetric_inequality_complex`, equality `L ^ 2 = 4 * π * A` holds if
and only if the trace `γ '' Set.Icc a b` is a circle `Metric.sphere c r` of positive radius `r`. -/
theorem isoperimetric_equality_iff_sphere_complex
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : BoundedVariationOn γ (Set.Icc a b))
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hclosed : γ a = γ b)
    (hinj : Set.InjOn γ (Set.Ico a b)) :
    (eVariationOn γ (Set.Icc a b)).toReal ^ 2 =
        4 * π *
          MeasureTheory.volume.real
            (TauCeti.filledHull (γ '' Set.Icc a b) \ (γ '' Set.Icc a b)) ↔
      ∃ (c : ℂ) (r : ℝ), 0 < r ∧ γ '' Set.Icc a b = Metric.sphere c r := by
  rw [← hγ.abs_rectifiableSignedArea_eq_volume_real hab hcont hclosed hinj]
  exact
    hγ.eVariationOn_toReal_sq_eq_four_pi_mul_abs_rectifiableSignedArea_iff_exists_image_eq_sphere
      hcont hclosed hinj hab

/-- When equality holds in `isoperimetric_inequality_complex`, the enclosed open planar region
`TauCeti.filledHull (γ '' Set.Icc a b) \ (γ '' Set.Icc a b)` is an open disk `Metric.ball c r`
of positive radius `r`. -/
theorem isoperimetric_inside_eq_ball_of_eq_complex
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : BoundedVariationOn γ (Set.Icc a b))
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hclosed : γ a = γ b)
    (hinj : Set.InjOn γ (Set.Ico a b))
    (heq : (eVariationOn γ (Set.Icc a b)).toReal ^ 2 =
      4 * π *
        MeasureTheory.volume.real
          (TauCeti.filledHull (γ '' Set.Icc a b) \ (γ '' Set.Icc a b))) :
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧
      TauCeti.filledHull (γ '' Set.Icc a b) \ (γ '' Set.Icc a b) = Metric.ball c r := by
  rw [← hγ.abs_rectifiableSignedArea_eq_volume_real hab hcont hclosed hinj] at heq
  have hm : (a + b) / 2 ∈ Set.Ico a b := ⟨by linarith, by linarith⟩
  have hnonconst : ¬ (γ '' Set.Icc a b).Subsingleton := by
    intro hsub
    have h := hinj ⟨le_rfl, hab⟩ hm
      (hsub (Set.mem_image_of_mem γ (Set.left_mem_Icc.2 hab.le))
        (Set.mem_image_of_mem γ (Set.Ico_subset_Icc_self hm)))
    linarith
  exact hγ.exists_filledHull_sdiff_eq_ball_of_isoperimetric_eq hcont hclosed hnonconst heq

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`
via `(x₀, x₁) ↦ x₀ + x₁ * I`. -/
@[expose] def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun v := ⟨v.ofLp 0, v.ofLp 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' u v := by
    apply Complex.ext <;> simp
  map_smul' c v := by
    apply Complex.ext <;> simp
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv z := by
    apply Complex.ext <;> rfl
  norm_map' v := by
    change ‖(⟨v.ofLp 0, v.ofLp 1⟩ : ℂ)‖ = ‖v‖
    have h1 : ‖(⟨v.ofLp 0, v.ofLp 1⟩ : ℂ)‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h2 : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sq]
    have _hsq : ‖(⟨v.ofLp 0, v.ofLp 1⟩ : ℂ)‖ ^ 2 = ‖v‖ ^ 2 := h1.trans h2.symm
    nlinarith [norm_nonneg (⟨v.ofLp 0, v.ofLp 1⟩ : ℂ), norm_nonneg v]

private theorem planeToComplex_eVariationOn (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : Set ℝ) :
    eVariationOn (planeToComplex ∘ γ) s = eVariationOn γ s := by
  simp only [eVariationOn, Function.comp_apply, planeToComplex.isometry.edist_eq]

private theorem planeToComplex_boundedVariationOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s : Set ℝ} (hγ : BoundedVariationOn γ s) :
    BoundedVariationOn (planeToComplex ∘ γ) s := by
  rw [BoundedVariationOn, planeToComplex_eVariationOn]
  exact hγ

private theorem planeToComplex_connectedComponentIn (K : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    connectedComponentIn (planeToComplex '' K)ᶜ (planeToComplex x) =
      planeToComplex '' connectedComponentIn Kᶜ x := by
  apply Set.Subset.antisymm
  · intro z hz
    have hx_compl : planeToComplex x ∈ (planeToComplex '' K)ᶜ := by
      by_contra hx_not
      rw [connectedComponentIn_eq_empty hx_not] at hz
      exact hz
    have hpre : IsPreconnected (planeToComplex.symm ''
        connectedComponentIn (planeToComplex '' K)ᶜ (planeToComplex x)) :=
      isPreconnected_connectedComponentIn.image planeToComplex.symm
        planeToComplex.symm.continuous.continuousOn
    have hmem : x ∈ planeToComplex.symm ''
        connectedComponentIn (planeToComplex '' K)ᶜ (planeToComplex x) :=
      ⟨planeToComplex x, mem_connectedComponentIn hx_compl, planeToComplex.symm_apply_apply x⟩
    have hsub : planeToComplex.symm ''
        connectedComponentIn (planeToComplex '' K)ᶜ (planeToComplex x) ⊆ Kᶜ := by
      rintro _ ⟨w, hw, rfl⟩ hmemK
      have hw' : w ∈ (planeToComplex '' K)ᶜ :=
        connectedComponentIn_subset _ _ hw
      exact hw' ⟨planeToComplex.symm w, hmemK, planeToComplex.apply_symm_apply w⟩
    refine ⟨planeToComplex.symm z, hpre.subset_connectedComponentIn hmem hsub ⟨z, hz, rfl⟩,
      planeToComplex.apply_symm_apply z⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hx_compl : x ∈ Kᶜ := by
      by_contra hx_not
      rw [connectedComponentIn_eq_empty hx_not] at hy
      exact hy
    have hpre : IsPreconnected (planeToComplex '' connectedComponentIn Kᶜ x) :=
      isPreconnected_connectedComponentIn.image planeToComplex
        planeToComplex.continuous.continuousOn
    have hmem : planeToComplex x ∈ planeToComplex '' connectedComponentIn Kᶜ x :=
      ⟨x, mem_connectedComponentIn hx_compl, rfl⟩
    have hsub : planeToComplex '' connectedComponentIn Kᶜ x ⊆ (planeToComplex '' K)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩ ⟨u, huK, huw⟩
      have hwu : w = u := planeToComplex.injective huw.symm
      exact connectedComponentIn_subset Kᶜ x hw (hwu ▸ huK)
    exact hpre.subset_connectedComponentIn hmem hsub ⟨y, hy, rfl⟩

private theorem planeToComplex_isBounded_image (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Bornology.IsBounded (planeToComplex '' S) ↔ Bornology.IsBounded S := by
  refine ⟨fun hb ↦ ?_, fun hb ↦ planeToComplex.lipschitzWith.isBounded_image hb⟩
  have hpre : planeToComplex.symm '' (planeToComplex '' S) = S := by
    ext x
    simp
  rw [← hpre]
  exact planeToComplex.symm.lipschitzWith.isBounded_image hb

private theorem planeToComplex_filledHull (K : Set (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.filledHull (planeToComplex '' K) = planeToComplex '' TauCeti.filledHull K := by
  ext z
  obtain ⟨x, rfl⟩ := planeToComplex.surjective z
  simp only [TauCeti.mem_filledHull_iff, planeToComplex_connectedComponentIn,
    planeToComplex_isBounded_image, planeToComplex.injective.mem_set_image]

private theorem planeToComplex_image_sphere (O : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    planeToComplex '' Metric.sphere O R = Metric.sphere (planeToComplex O) R := by
  ext z
  obtain ⟨x, rfl⟩ := planeToComplex.surjective z
  simp [← map_sub, planeToComplex.norm_map]

private theorem planeToComplex_volume_real (S : Set (EuclideanSpace ℝ (Fin 2))) :
    MeasureTheory.volume.real (planeToComplex '' S) = MeasureTheory.volume.real S := by
  have hmp : MeasureTheory.MeasurePreserving planeToComplex.toAffineIsometryEquiv.symm :=
    planeToComplex.toAffineIsometryEquiv.symm.measurePreserving
  have himg : planeToComplex '' S = planeToComplex.toAffineIsometryEquiv.symm ⁻¹' S :=
    congrFun (Set.image_eq_preimage_of_inverse
      (fun x ↦ planeToComplex.symm_apply_apply x)
      (fun x ↦ planeToComplex.apply_symm_apply x)) S
  rw [MeasureTheory.Measure.real, MeasureTheory.Measure.real, himg,
    hmp.measure_preimage_emb
      planeToComplex.toAffineIsometryEquiv.symm.toHomeomorph.measurableEmbedding S]

/-- **Planar Isoperimetric Inequality (`Theorem 2.1`, inequality part, in
`EuclideanSpace ℝ (Fin 2)`)**:
For any continuous rectifiable simple closed curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)` on `[a, b]`
(`a < b`) of length `L = (eVariationOn γ (Set.Icc a b)).toReal` enclosing the planar region
`R = TauCeti.filledHull (γ '' Set.Icc a b) \ (γ '' Set.Icc a b)` of Lebesgue area
`A = MeasureTheory.volume.real R`, we have `4 * π * A ≤ L ^ 2`. -/
theorem isoperimetric_inequality
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hγ : BoundedVariationOn γ (Set.Icc a b))
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hclosed : γ a = γ b)
    (hinj : Set.InjOn γ (Set.Ico a b)) :
    4 * π *
        MeasureTheory.volume.real
          (TauCeti.filledHull (γ '' Set.Icc a b) \ (γ '' Set.Icc a b)) ≤
      (eVariationOn γ (Set.Icc a b)).toReal ^ 2 := by
  have himg_eq : (planeToComplex ∘ γ) '' Set.Icc a b = planeToComplex '' (γ '' Set.Icc a b) :=
    Set.image_comp planeToComplex γ (Set.Icc a b)
  have hsdiff :
      TauCeti.filledHull ((planeToComplex ∘ γ) '' Set.Icc a b) \
          ((planeToComplex ∘ γ) '' Set.Icc a b) =
        planeToComplex ''
          (TauCeti.filledHull (γ '' Set.Icc a b) \ (γ '' Set.Icc a b)) := by
    rw [himg_eq, planeToComplex_filledHull,
      Set.image_sdiff planeToComplex.injective]
  have h := isoperimetric_inequality_complex hab
    (planeToComplex_boundedVariationOn hγ)
    (planeToComplex.continuous.comp_continuousOn hcont)
    (congrArg planeToComplex hclosed)
    (planeToComplex.injective.injOn.comp hinj (Set.mapsTo_image γ _))
  rwa [hsdiff, planeToComplex_volume_real, planeToComplex_eVariationOn] at h

/-- **Planar Isoperimetric Equality Characterization (`Theorem 2.1`, equality part, in
`EuclideanSpace ℝ (Fin 2)`)**:
Under the hypotheses of `isoperimetric_inequality`, equality `L ^ 2 = 4 * π * A` holds if and
only if the trace `γ '' Set.Icc a b` is a circle `Metric.sphere O R` of positive radius `R`. -/
theorem isoperimetric_equality_iff_sphere
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hγ : BoundedVariationOn γ (Set.Icc a b))
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hclosed : γ a = γ b)
    (hinj : Set.InjOn γ (Set.Ico a b)) :
    (eVariationOn γ (Set.Icc a b)).toReal ^ 2 =
        4 * π *
          MeasureTheory.volume.real
            (TauCeti.filledHull (γ '' Set.Icc a b) \ (γ '' Set.Icc a b)) ↔
      ∃ (O : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
        0 < R ∧ γ '' Set.Icc a b = Metric.sphere O R := by
  have himg_eq : (planeToComplex ∘ γ) '' Set.Icc a b = planeToComplex '' (γ '' Set.Icc a b) :=
    Set.image_comp planeToComplex γ (Set.Icc a b)
  have hsdiff :
      TauCeti.filledHull ((planeToComplex ∘ γ) '' Set.Icc a b) \
          ((planeToComplex ∘ γ) '' Set.Icc a b) =
        planeToComplex ''
          (TauCeti.filledHull (γ '' Set.Icc a b) \ (γ '' Set.Icc a b)) := by
    rw [himg_eq, planeToComplex_filledHull,
      Set.image_sdiff planeToComplex.injective]
  have h := isoperimetric_equality_iff_sphere_complex hab
    (planeToComplex_boundedVariationOn hγ)
    (planeToComplex.continuous.comp_continuousOn hcont)
    (congrArg planeToComplex hclosed)
    (planeToComplex.injective.injOn.comp hinj (Set.mapsTo_image γ _))
  rw [hsdiff, planeToComplex_volume_real, planeToComplex_eVariationOn, himg_eq] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨c, r, hr, hsph⟩
    refine ⟨planeToComplex.symm c, r, hr, ?_⟩
    have hpre : planeToComplex '' (γ '' Set.Icc a b) =
        planeToComplex '' Metric.sphere (planeToComplex.symm c) r := by
      rw [hsph, planeToComplex_image_sphere, planeToComplex.apply_symm_apply]
    exact planeToComplex.injective.image_injective hpre
  · rintro ⟨O, R, hR, hsph⟩
    exact ⟨planeToComplex O, R, hR, by rw [hsph, planeToComplex_image_sphere]⟩

/-! ### 3. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for strict inequality (`4 * π * A < L ^ 2`): the `2 × 1` ellipse
`t ↦ (2 cos t, sin t)` on `[0, 2π]` strictly satisfies `isoperimetric_inequality`. -/
theorem ellipse_strict_isoperimetric_inequality :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![2 * Real.cos t, Real.sin t]
    4 * π *
        MeasureTheory.volume.real
          (TauCeti.filledHull (γ '' Set.Icc 0 (2 * π)) \ (γ '' Set.Icc 0 (2 * π))) <
      (eVariationOn γ (Set.Icc 0 (2 * π))).toReal ^ 2 := by
  intro γ
  have hab : (0 : ℝ) < 2 * π := by positivity
  have hlip : LipschitzWith 3 γ := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [dist_eq_norm, Real.dist_eq]
    have hc : |Real.cos s - Real.cos t| ≤ |s - t| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul s t
    have hs : |Real.sin s - Real.sin t| ≤ |s - t| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul s t
    have hcsq : (Real.cos s - Real.cos t) ^ 2 ≤ (s - t) ^ 2 := by
      nlinarith [abs_nonneg (Real.cos s - Real.cos t), abs_nonneg (s - t),
        sq_abs (Real.cos s - Real.cos t), sq_abs (s - t)]
    have hssq : (Real.sin s - Real.sin t) ^ 2 ≤ (s - t) ^ 2 := by
      nlinarith [abs_nonneg (Real.sin s - Real.sin t), abs_nonneg (s - t),
        sq_abs (Real.sin s - Real.sin t), sq_abs (s - t)]
    have hsq : ‖γ s - γ t‖ ^ 2 ≤ (3 * |s - t|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [γ, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      have h1 : (2 * Real.cos s - 2 * Real.cos t) ^ 2 = 4 * (Real.cos s - Real.cos t) ^ 2 := by ring
      have h2 : (3 * |s - t|) ^ 2 = 9 * (s - t) ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [h1, h2]
      nlinarith
    have hnonneg : (0 : ℝ) ≤ (3 : NNReal) * |s - t| := by positivity
    have hsq' : ‖γ s - γ t‖ ^ 2 ≤ ((3 : NNReal) * |s - t|) ^ 2 := by simpa using hsq
    nlinarith [norm_nonneg (γ s - γ t), hnonneg, hsq']
  have hid : BoundedVariationOn (id : ℝ → ℝ) (Set.Icc 0 (2 * π)) :=
    monotoneOn_id.boundedVariationOn (C := 2 * π) fun x hx ↦ by
      dsimp only [id_eq]
      rw [abs_of_nonneg hx.1]
      exact hx.2
  have hbv : BoundedVariationOn γ (Set.Icc 0 (2 * π)) := hlip.comp_boundedVariationOn hid
  have hcont : ContinuousOn γ (Set.Icc 0 (2 * π)) := hlip.continuous.continuousOn
  have hclosed : γ 0 = γ (2 * π) := by
    ext i
    fin_cases i <;> simp [γ]
  have hinj : Set.InjOn γ (Set.Ico 0 (2 * π)) := by
    intro s hs t ht hst
    have hcos : Real.cos s = Real.cos t := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hst
      dsimp [γ] at h0
      linarith
    have hsin : Real.sin s = Real.sin t :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hst
    have hcirc : Complex.exp (↑s * Complex.I) = Complex.exp (↑t * Complex.I) := by
      apply Complex.ext
      · simp [Complex.exp_mul_I, ← Complex.ofReal_cos, hcos]
      · simp [Complex.exp_mul_I, ← Complex.ofReal_sin, hsin]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hcirc
    have hdiff : s - t = n * (2 * π) := by
      have h2 : (↑(s - t) : ℂ) * Complex.I = (↑(n * (2 * π)) : ℂ) * Complex.I := by
        push_cast
        linear_combination hn
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
    have hlt1 : -(2 * π) < s - t := by linarith [hs.1, ht.2]
    have hlt2 : s - t < 2 * π := by linarith [hs.2, ht.1]
    have hn1 : (-1 : ℤ) < n := by
      by_contra hle
      push Not at hle
      have : (n : ℝ) ≤ -1 := by exact_mod_cast hle
      nlinarith [Real.pi_pos]
    have hn2 : n < (1 : ℤ) := by
      by_contra hge
      push Not at hge
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
      nlinarith [Real.pi_pos]
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [Int.cast_zero, zero_mul] at hdiff
    linarith
  refine lt_of_le_of_ne (isoperimetric_inequality hab hbv hcont hclosed hinj) fun heq ↦ ?_
  obtain ⟨O, R, _, himg⟩ :=
    (isoperimetric_equality_iff_sphere hab hbv hcont hclosed hinj).mp heq.symm
  have hsq : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π),
      (2 * Real.cos t - O.ofLp 0) ^ 2 + (Real.sin t - O.ofLp 1) ^ 2 = R ^ 2 := fun t ht ↦ by
    have hd : dist (γ t) O = R := Metric.mem_sphere.mp (himg ▸ Set.mem_image_of_mem γ ht)
    rw [dist_eq_norm] at hd
    have h2 : ‖γ t - O‖ ^ 2 = R ^ 2 := by rw [hd]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [γ, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using h2
  have eq0 := hsq 0 ⟨le_rfl, by positivity⟩
  have eqpi := hsq π ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have eqpi2 := hsq (π / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
  have eq3pi2 := hsq (3 * π / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.cos_add_pi, Real.sin_add_pi] at eq3pi2
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at eq0 eqpi eqpi2 eq3pi2
  nlinarith

/-- Non-vacuity witness for reflection non-convexity: an explicit `AdjacentTangentTriangles`
configuration with `∠ F B C < ∠ E A B` (`A = (-1, 0)`, `B = (0, -1)`, `C = (1, 0)`,
`E = (-2, -2)`, `F = (1, -1)`, `D = (1, 1)`) whose reflected boundary corner at `A' = C` fails
convexity (`¬ cfg.reflectedJunctionCorner.IsConvexCorner`). -/
@[expose] noncomputable def noncongruentAdjacentWitness : AdjacentTangentTriangles where
  ptA := WithLp.toLp 2 ![-1, 0]
  ptB := WithLp.toLp 2 ![0, -1]
  ptC := WithLp.toLp 2 ![1, 0]
  apexE := WithLp.toLp 2 ![-2, -2]
  apexF := WithLp.toLp 2 ![1, -1]
  leftTanD := WithLp.toLp 2 ![1, 1]
  ptA_ne_ptB := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num at h0
  ptA_ne_ptC := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num at h0
  equal_base := by
    rw [dist_eq_norm, dist_eq_norm]
    have h1 :
        ‖(WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![0, -1]‖ ^ 2 =
          ‖(WithLp.toLp 2 ![0, -1] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![1, 0]‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg ((WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![0, -1]),
      norm_nonneg ((WithLp.toLp 2 ![0, -1] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![1, 0])]
  isosceles_AB := by
    rw [dist_eq_norm, dist_eq_norm]
    have h1 :
        ‖(WithLp.toLp 2 ![-2, -2] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![-1, 0]‖ ^ 2 =
          ‖(WithLp.toLp 2 ![-2, -2] : EuclideanSpace ℝ (Fin 2)) -
            WithLp.toLp 2 ![0, -1]‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg ((WithLp.toLp 2 ![-2, -2] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![-1, 0]),
      norm_nonneg ((WithLp.toLp 2 ![-2, -2] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![0, -1])]
  isosceles_BC := by
    rw [dist_eq_norm, dist_eq_norm]
    have h1 :
        ‖(WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![1, 0]‖ ^ 2 =
          ‖(WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![0, -1]‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg ((WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![1, 0]),
      norm_nonneg ((WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![0, -1])]
  sector_at_A := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [planeDet_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  sector_at_C := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [planeDet_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  smooth_at_C := by
    refine ⟨1, zero_lt_one, ?_⟩
    ext i
    fin_cases i <;>
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num

/-- Verification that `noncongruentAdjacentWitness` strictly satisfies `∠ F B C < ∠ E A B` and
hence triggers `not_isConvexCorner_reflectedJunction`. -/
theorem noncongruentAdjacentWitness_not_convex :
    ∠ noncongruentAdjacentWitness.apexF noncongruentAdjacentWitness.ptB
        noncongruentAdjacentWitness.ptC <
      ∠ noncongruentAdjacentWitness.apexE noncongruentAdjacentWitness.ptA
        noncongruentAdjacentWitness.ptB ∧
    ¬ noncongruentAdjacentWitness.reflectedJunctionCorner.IsConvexCorner := by
  have hlt :
      ∠ noncongruentAdjacentWitness.apexF noncongruentAdjacentWitness.ptB
          noncongruentAdjacentWitness.ptC <
        ∠ noncongruentAdjacentWitness.apexE noncongruentAdjacentWitness.ptA
          noncongruentAdjacentWitness.ptB := by
    apply (Real.strictAntiOn_cos.lt_iff_gt
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩).mp
    change Real.cos (InnerProductGeometry.angle
        (noncongruentAdjacentWitness.apexE - noncongruentAdjacentWitness.ptA)
        (noncongruentAdjacentWitness.ptB - noncongruentAdjacentWitness.ptA)) <
      Real.cos (InnerProductGeometry.angle
        (noncongruentAdjacentWitness.apexF - noncongruentAdjacentWitness.ptB)
        (noncongruentAdjacentWitness.ptC - noncongruentAdjacentWitness.ptB))
    rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
    have hin1 : inner ℝ
        (noncongruentAdjacentWitness.apexE - noncongruentAdjacentWitness.ptA)
        (noncongruentAdjacentWitness.ptB - noncongruentAdjacentWitness.ptA) = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      dsimp only [noncongruentAdjacentWitness]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      norm_num
    have hin2 : inner ℝ
        (noncongruentAdjacentWitness.apexF - noncongruentAdjacentWitness.ptB)
        (noncongruentAdjacentWitness.ptC - noncongruentAdjacentWitness.ptB) = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      dsimp only [noncongruentAdjacentWitness]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      norm_num
    have hn1 : ‖noncongruentAdjacentWitness.apexE - noncongruentAdjacentWitness.ptA‖ =
        Real.sqrt 5 := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      congr 1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      dsimp only [noncongruentAdjacentWitness]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    have hn2 : ‖noncongruentAdjacentWitness.ptB - noncongruentAdjacentWitness.ptA‖ =
        Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      congr 1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      dsimp only [noncongruentAdjacentWitness]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    have hn3 : ‖noncongruentAdjacentWitness.apexF - noncongruentAdjacentWitness.ptB‖ = 1 := by
      rw [← Real.sqrt_one, ← Real.sqrt_sq (norm_nonneg _)]
      congr 1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      dsimp only [noncongruentAdjacentWitness]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    have hn4 : ‖noncongruentAdjacentWitness.ptC - noncongruentAdjacentWitness.ptB‖ =
        Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      congr 1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      dsimp only [noncongruentAdjacentWitness]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hin1, hin2, hn1, hn2, hn3, hn4, one_mul]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff₀ (mul_pos hs5 hs2) hs2]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  exact ⟨hlt, noncongruentAdjacentWitness.not_isConvexCorner_reflectedJunction hlt⟩

end Papers.arxiv_1609_08458
