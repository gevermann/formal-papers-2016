module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1603_03068.FinitaryCosetProgression

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Finitary John-Type Coset Progression Rank and Basepoint Reduction

This module proves the finitary geometry-of-numbers rank-reduction and basepoint-reduction theorems
behind Section 3 (`lines 536–550`) of Terence Tao and Van Vu, *Sum-avoiding sets in groups*
(`arXiv:1603.03068`), formalizing `[tv-john]` Corollary 1.19 via Minkowski's second theorem on
adapted hyperplane lattices:

1. `exists_john_rank_reduction`: if a symmetric progression of rank `r + 1` satisfies a non-trivial
   relation `∑ i, m i • v i ∈ H` with `|m i| ≤ M * N i`, then any dilated symmetric box
   `symBoxProg v (K_box * N)` is contained in a rank-`r` coset progression `H' + symBoxProg u L`
   above `H` with bounded formal-volume ratio.
2. `exists_oneIdxProg_rank_reduction`: rank reduction for improper 1-indexed
   coset progressions `H + oneIdxProg a v N`.
3. `exists_oneIdxProg_basepoint_reduction`: basepoint reduction
   expressing the new basepoint `a'` as `∑ j, c j • u j` with `|c j| ≤ N' j`.

## Main declarations

* `Papers.arxiv_1603_03068.exists_john_rank_reduction`
* `Papers.arxiv_1603_03068.exists_oneIdxProg_rank_reduction`
* `Papers.arxiv_1603_03068.exists_oneIdxProg_basepoint_reduction`

## Source correspondence

* `taovu2016.tex` (`arXiv:1603.03068`), Section 3 (`lines
  536–550`), including `\label{never}`, and `\label{nvr}`.

-/

public section

namespace Papers.arxiv_1603_03068

open scoped Pointwise RealInnerProductSpace

universe u

/-! ### Finite Subgroup Extension and Unimodular Integer Relation Helpers -/

section Helpers

private lemma carrier_subset_adjoinOneFinAddSubgroup {G : Type u} [AddCommGroup G]
    (K : FinAddSubgroup G) (x : G) (m : ℕ) (hm : 1 ≤ m) (hmx : m • x ∈ K) :
    K.carrier ⊆ (UltraAddSubgroup.adjoinOneFinAddSubgroup K x m hm hmx).carrier := by
  classical
  intro y hy
  change y ∈ ((Finset.range m).image fun c : ℕ ↦ c • x) + K.carrier
  exact Finset.mem_add.mpr ⟨0 • x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩,
    y, hy, by simp⟩

private lemma mem_adjoinOneFinAddSubgroup_self {G : Type u} [AddCommGroup G]
    (K : FinAddSubgroup G) (x : G) (m : ℕ) (hm : 1 ≤ m) (hmx : m • x ∈ K) :
    x ∈ UltraAddSubgroup.adjoinOneFinAddSubgroup K x m hm hmx := by
  classical
  change x ∈ ((Finset.range m).image fun c : ℕ ↦ c • x) + K.carrier
  rcases Nat.eq_or_lt_of_le hm with rfl | hgt
  · exact Finset.mem_add.mpr ⟨0 • x,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr Nat.zero_lt_one, rfl⟩, 1 • x, hmx, by simp⟩
  · exact Finset.mem_add.mpr ⟨1 • x, Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hgt, rfl⟩,
      0, K.zero_mem', by simp⟩

private lemma card_adjoinOneFinAddSubgroup_le' {G : Type u} [AddCommGroup G]
    (K : FinAddSubgroup G) (x : G) (m : ℕ) (hm : 1 ≤ m) (hmx : m • x ∈ K) :
    (UltraAddSubgroup.adjoinOneFinAddSubgroup K x m hm hmx).carrier.card ≤
      m * K.carrier.card := by
  classical
  change (((Finset.range m).image fun c : ℕ ↦ c • x) + K.carrier).card ≤ m * K.carrier.card
  exact Finset.card_add_le.trans
    ((Nat.mul_le_mul_right _ Finset.card_image_le).trans_eq (by rw [Finset.card_range]))

private lemma add_subset_add_of_subset_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {H H' : FinAddSubgroup G} {S T : Finset G} (hHH' : H.carrier ⊆ H'.carrier)
    (hS : S ⊆ H'.carrier + T) : H.carrier + S ⊆ H'.carrier + T := by
  intro z hz
  rcases Finset.mem_add.mp hz with ⟨h, hh, s, hs, rfl⟩
  rcases Finset.mem_add.mp (hS hs) with ⟨h', hh', t, ht, rfl⟩
  rw [← add_assoc]; exact Finset.add_mem_add (H'.add_mem' (hHH' hh) hh') ht

private def vecGcd : ∀ {k : ℕ}, (Fin k → ℤ) → ℕ
  | 0, _ => 0
  | _ + 1, f => Nat.gcd (f 0).natAbs (vecGcd (f ∘ Fin.succ))

private lemma vecGcd_dvd {k : ℕ} (f : Fin k → ℤ) (i : Fin k) : (vecGcd f : ℤ) ∣ f i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ _ ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
        (Int.natAbs_dvd.mpr dvd_rfl)
    · exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
        (ih (f ∘ Fin.succ) j)

private lemma vecGcd_pos_of_ne_zero {k : ℕ} {f : Fin k → ℤ} (hf : f ≠ 0) : 1 ≤ vecGcd f := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  by_contra! h0
  have h0' : vecGcd f = 0 := by omega
  exact hi (zero_dvd_iff.mp (by simpa [h0'] using vecGcd_dvd f i))

private lemma exists_dot_eq_vecGcd {k : ℕ} (f : Fin k → ℤ) :
    ∃ w : Fin k → ℤ, ∑ i : Fin k, w i * f i = (vecGcd f : ℤ) := by
  induction k with
  | zero => exact ⟨Fin.elim0, rfl⟩
  | succ k ih =>
    obtain ⟨w', hw'⟩ := ih (f ∘ Fin.succ)
    let g' : ℕ := vecGcd (f ∘ Fin.succ)
    have hbz := Int.gcd_eq_gcd_ab (f 0) (g' : ℤ)
    have hgcd_eq : Int.gcd (f 0) (g' : ℤ) = vecGcd f := by simp [vecGcd, g', Int.gcd]
    refine ⟨Fin.cons (Int.gcdA (f 0) (g' : ℤ)) (fun j ↦ Int.gcdB (f 0) (g' : ℤ) * w' j), ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, mul_assoc]
    rw [← Finset.mul_sum]
    change Int.gcdA (f 0) (g' : ℤ) * f 0 +
      Int.gcdB (f 0) (g' : ℤ) * (∑ j : Fin k, w' j * (f ∘ Fin.succ) j) = (vecGcd f : ℤ)
    rw [hw', ← hgcd_eq, hbz]; ring

end Helpers

/-! ### Minkowski Second Theorem and Adapted Hyperplane Lattice Basis -/

section HyperplaneLattice

private noncomputable def unitBallConvexBody (r : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin r)) where
  carrier := Metric.closedBall 0 1
  convex' := convex_closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  nonempty' := Metric.nonempty_closedBall.mpr zero_le_one

private lemma unitBallVol_pos (r : ℕ) :
    0 < (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin r))).real
      (unitBallConvexBody r : Set (EuclideanSpace ℝ (Fin r))) := by
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_pos
    (Metric.measure_closedBall_pos MeasureTheory.volume 0 zero_lt_one).ne'
    (isCompact_closedBall 0 1).measure_ne_top

private noncomputable def johnC₁ (r : ℕ) : ℝ :=
  ((r.factorial : ℝ) * 2 ^ r) /
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin r))).real
      (unitBallConvexBody r : Set (EuclideanSpace ℝ (Fin r)))

private lemma johnC₁_nonneg (r : ℕ) : 0 ≤ johnC₁ r :=
  (div_pos (by positivity) (unitBallVol_pos r)).le

private lemma exists_zbasis_prod_norm_le_covolume (r : ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ b : Module.Basis (Fin r) ℤ Λ,
      ∏ j : Fin r, ‖(b j : EuclideanSpace ℝ (Fin r))‖ ≤
        johnC₁ r * ZLattice.covolume Λ MeasureTheory.volume := by
  let K₀ := unitBallConvexBody r
  have hK₀_coe : (K₀ : Set (EuclideanSpace ℝ (Fin r))) = Metric.closedBall 0 1 := rfl
  have hK₀_int : (0 : EuclideanSpace ℝ (Fin r)) ∈ interior (K₀ : Set _) := by
    rw [hK₀_coe, mem_interior_iff_mem_nhds]; exact Metric.closedBall_mem_nhds 0 zero_lt_one
  have hK₀_symm : ∀ x ∈ K₀, -x ∈ K₀ := fun x hx ↦
    Metric.mem_closedBall.mpr (by simpa using Metric.mem_closedBall.mp hx)
  obtain ⟨b₀, hb₀⟩ := ZLattice.exists_basis_prod_gauge_le_prod_successiveMin Λ hK₀_int hK₀_symm
  have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume Λ
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin r))) hK₀_symm
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  let e_fin : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))) ≃ Fin r := finCongr hfr
  refine ⟨b₀.reindex e_fin, ?_⟩
  have hprod_norm : ∏ j : Fin r, ‖(b₀.reindex e_fin j : EuclideanSpace ℝ (Fin r))‖ =
      ∏ i, gauge (K₀ : Set _) (b₀ i : EuclideanSpace ℝ (Fin r)) := by
    rw [← e_fin.prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp [Module.Basis.reindex_apply, hK₀_coe, gauge_closedBall zero_le_one]
  rw [hprod_norm]
  have hdiv_le : (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))).factorial /
      (2 : ℝ) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) - 1) ≤ (r.factorial : ℝ) := by
    rw [hfr]; exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
  have hsucc_nonneg : 0 ≤ ∏ i, ZLattice.successiveMin Λ K₀ i :=
    Finset.prod_nonneg fun i _ ↦ ZLattice.successiveMin_nonneg Λ K₀ i
  have hVpos := unitBallVol_pos r
  have hsucc_le : ∏ i, ZLattice.successiveMin Λ K₀ i ≤
      ((2 : ℝ) ^ r * ZLattice.covolume Λ MeasureTheory.volume) /
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin r))).real
          (K₀ : Set _) := by
    rw [le_div_iff₀ hVpos]
    conv at hmink => rhs; rw [hfr]
    exact hmink
  exact (hb₀.trans (mul_le_mul_of_nonneg_right hdiv_le hsucc_nonneg)).trans
    ((mul_le_mul_of_nonneg_left hsucc_le (Nat.cast_nonneg _)).trans_eq (by dsimp [johnC₁]; ring))

private noncomputable def scaleVec {n : ℕ} (N : Fin n → ℕ) (ξ : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ (N i : ℝ) * (ξ i : ℝ))

private noncomputable def dualRelVec {n : ℕ} (N : Fin n → ℕ) (m' : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ (m' i : ℝ) / (N i : ℝ))

private lemma ofLp_sum_eq {n : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (∑ j ∈ s, f j).ofLp k = ∑ j ∈ s, (f j).ofLp k := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    change (f a).ofLp k + (∑ j ∈ s, f j).ofLp k = _
    rw [ih]

private lemma inner_scaleVec_dualRelVec {n : ℕ} {N : Fin n → ℕ}
    (hN : ∀ i : Fin n, 1 ≤ N i) (ξ m' : Fin n → ℤ) :
    ⟪scaleVec N ξ, dualRelVec N m'⟫ = ((∑ i : Fin n, ξ i * m' i : ℤ) : ℝ) := by
  have hN_ne : ∀ i : Fin n, (N i : ℝ) ≠ 0 := fun i ↦ (Nat.cast_pos.mpr (hN i)).ne'
  rw [PiLp.inner_apply]; push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [scaleVec, dualRelVec, RCLike.inner_apply, conj_trivial]
  field_simp [hN_ne i]

private lemma hyperplane_covolume_eq {r : ℕ}
    {N : Fin (r + 1) → ℕ} (hN : ∀ i : Fin (r + 1), 1 ≤ N i)
    {m' w₀ : Fin (r + 1) → ℤ} (hw₀ : ∑ i : Fin (r + 1), w₀ i * m' i = 1)
    (e_iso : (ℝ ∙ dualRelVec N m')ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis (Fin r) ℤ Λ)
    {ξ : Fin r → Fin (r + 1) → ℤ}
    (hy_eq : ∀ j : Fin r,
      (e_iso.symm (b j : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin (r + 1))) =
        scaleVec N (ξ j))
    (hZdet_sq : ((Matrix.of (Fin.cons w₀ ξ)).det : ℝ) ^ 2 = 1) :
    ZLattice.covolume Λ MeasureTheory.volume =
      ‖dualRelVec N m'‖ * ∏ i : Fin (r + 1), (N i : ℝ) := by
  let E := EuclideanSpace ℝ (Fin (r + 1))
  let z₀ : E := dualRelVec N m'
  have hN_pos : ∀ i : Fin (r + 1), (0 : ℝ) < (N i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hN i)
  have hz₀_ne : z₀ ≠ 0 := fun hz0 ↦ by
    have h0 := inner_scaleVec_dualRelVec hN w₀ m'
    rw [show dualRelVec N m' = z₀ from rfl, hz0, inner_zero_right, hw₀] at h0
    norm_num at h0
  have hz₀_norm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  let y : Fin r → E := fun j ↦ (e_iso.symm (b j : EuclideanSpace ℝ (Fin r)) : E)
  let Y : Fin (r + 1) → E := Fin.cons z₀ y
  have hgram_b : Matrix.gram ℝ (fun j : Fin r ↦ (b j : EuclideanSpace ℝ (Fin r))) =
      Matrix.gram ℝ y := by
    ext j k; simp only [Matrix.gram_apply, y]
    exact (e_iso.symm.inner_map_map (b j : EuclideanSpace ℝ (Fin r))
      (b k : EuclideanSpace ℝ (Fin r))).symm
  have hcov_sq := ZLattice.covolume_sq_eq_det_gram Λ b
  rw [hgram_b] at hcov_sq
  have hgramY_det : (Matrix.gram ℝ Y).det = ‖z₀‖ ^ 2 * (Matrix.gram ℝ y).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin r, (-1 : ℝ) ^ (j.succ : ℕ) * Matrix.gram ℝ Y 0 j.succ *
        ((Matrix.gram ℝ Y).submatrix Fin.succ j.succ.succAbove).det = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have horth : Matrix.gram ℝ Y 0 j.succ = 0 := by
          simp only [Matrix.gram_apply, Y, Fin.cons_zero, Fin.cons_succ]
          exact real_inner_comm (y j) z₀ ▸ Submodule.mem_orthogonal_singleton_iff_inner_left.mp
            (e_iso.symm (b j : EuclideanSpace ℝ (Fin r))).2
        rw [horth, mul_zero, zero_mul]
    rw [hrest, add_zero]
    have hsub : (Matrix.gram ℝ Y).submatrix Fin.succ (Fin.succAbove 0) = Matrix.gram ℝ y := by
      ext j k; simp [Matrix.gram_apply, Y]
    rw [hsub]; simp [Matrix.gram_apply, Y]
  let A_mat : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun p i ↦ (Y p).ofLp i
  have hgramY_AAt : Matrix.gram ℝ Y = A_mat * A_mat.transpose := by
    ext p q
    rw [Matrix.gram_apply, Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [A_mat, Matrix.of_apply, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hw₀_proj_mem : scaleVec N w₀ - (1 / ‖z₀‖ ^ 2) • z₀ ∈ (ℝ ∙ z₀)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, inner_scaleVec_dualRelVec hN w₀ m', hw₀, real_inner_self_eq_norm_sq]
    have hne : ‖z₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 hz₀_norm_pos.ne'
    push_cast; field_simp [hne]; ring
  let u_proj : EuclideanSpace ℝ (Fin r) :=
    e_iso ⟨scaleVec N w₀ - (1 / ‖z₀‖ ^ 2) • z₀, hw₀_proj_mem⟩
  let b_R : Module.Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) := b.ofZLatticeBasis ℝ Λ
  let c_row : Fin r → ℝ := fun j ↦ b_R.repr u_proj j
  have hw₀_decomp : scaleVec N w₀ = (1 / ‖z₀‖ ^ 2) • z₀ + ∑ j : Fin r, c_row j • y j := by
    have hval := congrArg (fun x ↦ (e_iso.symm x : E)) (b_R.sum_repr u_proj).symm
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
    exact sub_eq_iff_eq_add'.mp (by simpa [u_proj, y, c_row, b_R] using hval)
  let U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun p q ↦
    Fin.cases (Fin.cases (1 / ‖z₀‖ ^ 2) c_row q)
      (fun j ↦ Fin.cases 0 (fun k ↦ if j = k then 1 else 0) q) p
  have hU_det : U.det = 1 / ‖z₀‖ ^ 2 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero fun j _ ↦ by simp [U], add_zero]
    have hsub1 : U.submatrix (Fin.succAbove 0) Fin.succ = 1 := by
      ext j k; simp [U, Matrix.one_apply]
    rw [hsub1]; simp [U]
  let Z_int : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := Matrix.of (Fin.cons w₀ ξ)
  let Z_real : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Z_int.map (Int.castRingHom ℝ)
  let D_N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.diagonal fun i ↦ (N i : ℝ)
  have hUA : U * A_mat = Z_real * D_N := by
    ext p i; refine Fin.cases ?_ (fun j ↦ ?_) p
    · rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_diagonal]
      simp only [U, A_mat, Y, Z_real, Z_int, Matrix.of_apply, Matrix.map_apply,
        eq_intCast, Fin.cases_zero, Fin.cons_zero, Fin.cases_succ, Fin.cons_succ]
      have hi := congrFun (congrArg WithLp.ofLp hw₀_decomp) i
      change (scaleVec N w₀).ofLp i = (1 / ‖z₀‖ ^ 2) * z₀.ofLp i +
        (∑ j : Fin r, c_row j • y j).ofLp i at hi
      rw [ofLp_sum_eq] at hi
      have hi' : (N i : ℝ) * (w₀ i : ℝ) = (1 / ‖z₀‖ ^ 2) * z₀.ofLp i +
          ∑ j : Fin r, c_row j * (y j).ofLp i := hi
      linarith
    · rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_diagonal]
      simp only [U, A_mat, Y, Z_real, Z_int, Matrix.of_apply, Matrix.map_apply,
        eq_intCast, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add, Fin.cons_succ,
        ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simpa [scaleVec, mul_comm, y] using
        congrFun (congrArg WithLp.ofLp (hy_eq j)) i
  have hZreal_det : Z_real.det = (Z_int.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det Z_int).symm
  have hUA_det : (1 / ‖z₀‖ ^ 2) * A_mat.det =
      (Z_int.det : ℝ) * ∏ i : Fin (r + 1), (N i : ℝ) := by
    have h := congrArg Matrix.det hUA
    rwa [Matrix.det_mul, Matrix.det_mul, hU_det, hZreal_det, Matrix.det_diagonal] at h
  have hAdet_sq : A_mat.det ^ 2 = ‖z₀‖ ^ 2 * ZLattice.covolume Λ MeasureTheory.volume ^ 2 := by
    calc A_mat.det ^ 2
        = A_mat.det * A_mat.transpose.det := by rw [sq, Matrix.det_transpose]
      _ = (A_mat * A_mat.transpose).det := (Matrix.det_mul A_mat A_mat.transpose).symm
      _ = ‖z₀‖ ^ 2 * ZLattice.covolume Λ MeasureTheory.volume ^ 2 := by
          rw [← hgramY_AAt, hgramY_det, ← hcov_sq]
  have hcov_eq_sq :
      ZLattice.covolume Λ MeasureTheory.volume ^ 2 = (‖z₀‖ * ∏ i : Fin (r + 1), (N i : ℝ)) ^ 2 := by
    have hsq := congrArg (· ^ 2) hUA_det
    rw [mul_pow, mul_pow, hZdet_sq, one_mul, hAdet_sq] at hsq
    have hne : ‖z₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 hz₀_norm_pos.ne'
    field_simp [hne] at hsq; nlinarith
  have hcov_nonneg := (ZLattice.covolume_pos Λ
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin r)))).le
  have hrhs_nonneg : 0 ≤ ‖z₀‖ * ∏ i : Fin (r + 1), (N i : ℝ) :=
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ (hN_pos i).le)
  nlinarith

private lemma exists_hyperplane_lattice_basis {r : ℕ}
    {N : Fin (r + 1) → ℕ} (hN : ∀ i : Fin (r + 1), 1 ≤ N i)
    {m' w₀ : Fin (r + 1) → ℤ} (hw₀ : ∑ i : Fin (r + 1), w₀ i * m' i = 1) :
    ∃ (ξ : Fin r → Fin (r + 1) → ℤ) (W_tail : Fin (r + 1) → Fin r → ℤ),
      (∀ i k : Fin (r + 1),
        m' i * w₀ k + ∑ j : Fin r, W_tail i j * ξ j k = if i = k then 1 else 0) ∧
      (∀ j : Fin r, 1 ≤ ‖scaleVec N (ξ j)‖) ∧
      ∏ j : Fin r, ‖scaleVec N (ξ j)‖ ≤
        johnC₁ r * (‖dualRelVec N m'‖ * ∏ i : Fin (r + 1), (N i : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin (r + 1))
  have hN_pos : ∀ i : Fin (r + 1), (0 : ℝ) < (N i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hN i)
  have hN_ne : ∀ i : Fin (r + 1), (N i : ℝ) ≠ 0 := fun i ↦ (hN_pos i).ne'
  let z₀ : E := dualRelVec N m'
  have hz₀_ne : z₀ ≠ 0 := fun hz0 ↦ by
    have h0 := inner_scaleVec_dualRelVec hN w₀ m'
    rw [show dualRelVec N m' = z₀ from rfl, hz0, inner_zero_right, hw₀] at h0
    norm_num at h0
  let V : Submodule ℝ E := (ℝ ∙ z₀)ᗮ
  have hfinrankV : Module.finrank ℝ V = r := by
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ z₀)
    rw [finrank_span_singleton hz₀_ne, finrank_euclideanSpace_fin] at h2
    dsimp [V] at h2 ⊢; omega
  let e_iso : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hfinrankV)).repr
  have hmem_V_iff :
      ∀ ξ : Fin (r + 1) → ℤ, scaleVec N ξ ∈ V ↔ ∑ i : Fin (r + 1), ξ i * m' i = 0 := fun ξ ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_scaleVec_dualRelVec hN ξ m']
    exact_mod_cast Iff.rfl
  let L_V : Submodule ℤ V :=
    { carrier := {v_sub : V | ∃ ξ : Fin (r + 1) → ℤ, (v_sub : E) = scaleVec N ξ}
      zero_mem' := ⟨0, by ext i; simp [scaleVec]⟩
      add_mem' := by
        rintro _ _ ⟨ξ₁, h₁⟩ ⟨ξ₂, h₂⟩
        refine ⟨ξ₁ + ξ₂, ?_⟩
        rw [Submodule.coe_add, h₁, h₂]; ext i
        change (scaleVec N ξ₁).ofLp i + (scaleVec N ξ₂).ofLp i = (scaleVec N (ξ₁ + ξ₂)).ofLp i
        simp [scaleVec, mul_add]
      smul_mem' := by
        rintro c x_sub ⟨ξ, hξ⟩
        refine ⟨c • ξ, ?_⟩
        have hx_smul : ((c • x_sub : V) : E) = (c : ℝ) • (x_sub : E) := by
          rw [← Int.cast_smul_eq_zsmul ℝ c x_sub, Submodule.coe_smul]
        rw [hx_smul, hξ]; ext i
        change (c : ℝ) * (scaleVec N ξ).ofLp i = (scaleVec N (c • ξ)).ofLp i
        simp [scaleVec]; ring }
  let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r)) :=
    L_V.map (e_iso.toLinearEquiv.toLinearMap.restrictScalars ℤ)
  have : DiscreteTopology Λ := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    refine Metric.isOpen_singleton_iff.mpr ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    have hnorm : ‖((y - x : Λ) : EuclideanSpace ℝ (Fin r))‖ < 1 / 2 := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hy
    rcases (y - x).2 with ⟨v_sub, ⟨ξ, hξ⟩, hv_eq⟩
    have hnormE : ‖scaleVec N ξ‖ < 1 / 2 := by
      have h1 : ‖(v_sub : E)‖ = ‖((y - x : Λ) : EuclideanSpace ℝ (Fin r))‖ := by
        rw [← hv_eq]; exact (e_iso.norm_map v_sub).symm
      rwa [← hξ, h1]
    have hξ0 : ξ = 0 := by
      ext i; simp only [Pi.zero_apply]
      have hi' : |(N i : ℝ) * (ξ i : ℝ)| < 1 / 2 :=
        lt_of_le_of_lt (by simpa [scaleVec] using PiLp.norm_apply_le (scaleVec N ξ) i) hnormE
      rw [abs_mul, abs_of_pos (hN_pos i)] at hi'
      have h1 : (1 : ℝ) ≤ (N i : ℝ) := by exact_mod_cast hN i
      have h2 : |(ξ i : ℝ)| < 1 := by nlinarith [abs_nonneg (ξ i : ℝ)]
      have h3 : (ξ i).natAbs < 1 := by
        exact_mod_cast (by simpa [← Int.cast_abs] using h2 : ((ξ i).natAbs : ℝ) < 1)
      omega
    have hv0 : v_sub = 0 := Subtype.ext (by ext i; simp [hξ, hξ0, scaleVec])
    have hyx0 : y - x = 0 := Subtype.ext (by
      change ((y - x : Λ) : EuclideanSpace ℝ (Fin r)) = 0
      rw [← hv_eq, hv0, map_zero])
    exact sub_eq_zero.mp hyx0
  let η : Fin (r + 1) → (Fin (r + 1) → ℤ) := fun i k ↦ (if i = k then 1 else 0) - m' i * w₀ k
  have hη_ker : ∀ i : Fin (r + 1), ∑ k : Fin (r + 1), η i k * m' k = 0 := fun i ↦ by
    simp only [η, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]
    rw [← Finset.mul_sum, hw₀, mul_one, sub_self]
  let v_η : Fin (r + 1) → V := fun i ↦ ⟨scaleVec N (η i), (hmem_V_iff (η i)).mpr (hη_ker i)⟩
  let lam_η : Fin (r + 1) → Λ := fun i ↦ ⟨e_iso (v_η i), ⟨v_η i, ⟨η i, rfl⟩, rfl⟩⟩
  have : IsZLattice ℝ Λ := by
    constructor; rw [eq_top_iff]; intro x _
    let u_v : V := e_iso.symm x
    let c_coord : Fin (r + 1) → ℝ := fun i ↦ (u_v : E).ofLp i / (N i : ℝ)
    have hc_orth : ∑ i : Fin (r + 1), c_coord i * (m' i : ℝ) = 0 := by
      have h0 : ⟪(u_v : E), z₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp u_v.2
      rw [PiLp.inner_apply] at h0
      simp only [RCLike.inner_apply, conj_trivial] at h0
      rw [← h0]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c_coord, z₀, dualRelVec]; ring
    have huv_eq : u_v = ∑ i : Fin (r + 1), c_coord i • v_η i := by
      apply Subtype.ext; ext k
      rw [Submodule.coe_sum, ofLp_sum_eq (Finset.univ : Finset (Fin (r + 1)))]
      have h1 : ∑ i : Fin (r + 1), ((c_coord i • v_η i : V) : E).ofLp k =
          (N k : ℝ) * c_coord k -
            ((N k : ℝ) * (w₀ k : ℝ)) * ∑ i : Fin (r + 1), c_coord i * (m' i : ℝ) := by
        have hterm : ∀ i : Fin (r + 1), ((c_coord i • v_η i : V) : E).ofLp k =
            (if i = k then (N k : ℝ) * c_coord i else 0) -
              ((N k : ℝ) * (w₀ k : ℝ)) * (c_coord i * (m' i : ℝ)) := fun i ↦ by
          rw [Submodule.coe_smul]
          change c_coord i * (scaleVec N (η i)).ofLp k = _
          simp only [scaleVec, η]; push_cast; split_ifs <;> ring
        simp_rw [hterm]
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          ← Finset.mul_sum]
      rw [h1, hc_orth, mul_zero, sub_zero]
      dsimp [c_coord]; exact (mul_div_cancel₀ _ (hN_ne k)).symm
    have hx_eq : x = ∑ i : Fin (r + 1), c_coord i • (lam_η i : EuclideanSpace ℝ (Fin r)) := by
      calc x = e_iso u_v := (e_iso.apply_symm_apply x).symm
        _ = e_iso (∑ i : Fin (r + 1), c_coord i • v_η i) := by rw [huv_eq]
        _ = ∑ i : Fin (r + 1), c_coord i • (lam_η i : EuclideanSpace ℝ (Fin r)) := by
            rw [map_sum]; simp [lam_η]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (lam_η i).2)
  obtain ⟨b, hb_prod⟩ := exists_zbasis_prod_norm_le_covolume r Λ
  have hb_ξ : ∀ j : Fin r, ∃ ξ : Fin (r + 1) → ℤ,
      (e_iso.symm (b j : EuclideanSpace ℝ (Fin r)) : E) = scaleVec N ξ := fun j ↦ by
    rcases (b j).2 with ⟨v_sub, ⟨ξ, hξ⟩, hv_eq⟩
    change e_iso v_sub = (b j : EuclideanSpace ℝ (Fin r)) at hv_eq
    exact ⟨ξ, by rw [← hv_eq, e_iso.symm_apply_apply, hξ]⟩
  choose ξ hy_eq using hb_ξ
  let Z_int : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := Matrix.of (Fin.cons w₀ ξ)
  let W_tail : Fin (r + 1) → Fin r → ℤ := fun i j ↦ b.repr (lam_η i) j
  let W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := Matrix.of fun i p ↦ Fin.cases (m' i) (W_tail i) p
  have hWZ_entry : ∀ i k : Fin (r + 1),
      m' i * w₀ k + ∑ j : Fin r, W_tail i j * ξ j k = if i = k then 1 else 0 := by
    intro i k
    have hrepr : lam_η i = ∑ j : Fin r, (W_tail i j) • b j := (b.sum_repr (lam_η i)).symm
    have hE_eq : scaleVec N (η i) = ∑ j : Fin r, ((W_tail i j : ℝ) • scaleVec N (ξ j)) := by
      have hval := congrArg (fun z : Λ ↦ (e_iso.symm (z : EuclideanSpace ℝ (Fin r)) : E)) hrepr
      simp only [SetLike.val_smul, Submodule.coe_sum, map_sum, map_zsmul] at hval
      simpa [lam_η, v_η, hy_eq, Int.cast_smul_eq_zsmul] using hval
    have hk_real := congrFun (congrArg WithLp.ofLp hE_eq) k
    rw [ofLp_sum_eq] at hk_real
    have hk_div : (η i k : ℝ) = ∑ j : Fin r, (W_tail i j : ℝ) * (ξ j k : ℝ) := by
      refine mul_left_cancel₀ (hN_ne k) ?_
      have hlhs : (N k : ℝ) * (η i k : ℝ) = (scaleVec N (η i)).ofLp k := by simp [scaleVec]
      rw [hlhs, hk_real, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((W_tail i j : ℝ) * (scaleVec N (ξ j)).ofLp k) = _
      simp [scaleVec]; ring
    have hk_int : η i k = ∑ j : Fin r, W_tail i j * ξ j k := by exact_mod_cast hk_div
    dsimp [η] at hk_int; linarith
  have hWZ : W * Z_int = 1 := by
    ext i k
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [W, Z_int, Matrix.of_apply, Fin.cases_zero, Fin.cons_zero, Fin.cases_succ,
      Fin.cons_succ, Matrix.one_apply]
    exact hWZ_entry i k
  have hZdet_sq : (Z_int.det : ℝ) ^ 2 = 1 := by
    have hdet1 : W.det * Z_int.det = 1 := by rw [← Matrix.det_mul, hWZ, Matrix.det_one]
    have hsq_int : Z_int.det ^ 2 = 1 := by
      have h1 : W.det ^ 2 * Z_int.det ^ 2 = 1 := by
        linear_combination (W.det * Z_int.det + 1) * hdet1
      have hposZ : 0 < Z_int.det ^ 2 :=
        sq_pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hdet1; exact zero_ne_one hdet1
      have hposW : 0 < W.det ^ 2 :=
        sq_pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hdet1; exact zero_ne_one hdet1
      have hgeZ : 1 ≤ Z_int.det ^ 2 := by omega
      have hgeW : 1 ≤ W.det ^ 2 := by omega
      nlinarith
    exact_mod_cast hsq_int
  have hnorm_eq : ∀ j : Fin r, ‖scaleVec N (ξ j)‖ = ‖(b j : EuclideanSpace ℝ (Fin r))‖ := fun j ↦ by
    rw [← hy_eq j, Submodule.norm_coe, e_iso.symm.norm_map]
  have hscale_ge1 : ∀ j : Fin r, 1 ≤ ‖scaleVec N (ξ j)‖ := fun j ↦ by
    have hbj_ne : (b j : EuclideanSpace ℝ (Fin r)) ≠ 0 := Subtype.coe_ne_coe.mpr (b.ne_zero j)
    have hξ_ne : ξ j ≠ 0 := fun h0 ↦ hbj_ne (by
      have hy0 : e_iso.symm (b j : EuclideanSpace ℝ (Fin r)) = 0 :=
        Subtype.ext (by ext i; simp [hy_eq j, h0, scaleVec])
      simpa using congrArg e_iso hy0)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ_ne
    have hi₀_abs : (1 : ℝ) ≤ |(ξ j i₀ : ℝ)| := by
      have h1 : (1 : ℝ) ≤ ((ξ j i₀).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hi₀
      simpa using h1
    have hN1 : (1 : ℝ) ≤ (N i₀ : ℝ) := by exact_mod_cast hN i₀
    calc (1 : ℝ) ≤ (N i₀ : ℝ) * |(ξ j i₀ : ℝ)| := by nlinarith
      _ = ‖(scaleVec N (ξ j)).ofLp i₀‖ := by
          rw [← abs_of_pos (hN_pos i₀), ← abs_mul]
          simp [scaleVec]
      _ ≤ ‖scaleVec N (ξ j)‖ := PiLp.norm_apply_le (scaleVec N (ξ j)) i₀
  have hcovol := hyperplane_covolume_eq hN hw₀ e_iso Λ b hy_eq hZdet_sq
  refine ⟨ξ, W_tail, hWZ_entry, hscale_ge1, ?_⟩
  simpa [hnorm_eq, hcovol] using hb_prod

end HyperplaneLattice

/-! ### Finitary John-Type Rank and Basepoint Reduction Theorems -/

section JohnRankReduction

/-- **Finitary John-Type Rank Reduction Theorem** (`[tv-john]` Corollary 1.19,
`taovu2016.tex:536–550`): if a symmetric progression of rank `r + 1` satisfies a non-trivial
integer relation `∑ i, m i • v i ∈ H` with `|m i| ≤ M * N i`, then any dilated symmetric box
`symBoxProg v (K_box * N)` is contained in a coset progression `H' + symBoxProg u L` of rank `r`
above `H` whose total volume `|H'| ∏_j (2 L_j + 1)` is bounded by `C_john(r, K_box, M) |H| ∏_i N_i`.
-/
theorem exists_john_rank_reduction.{u_g} (r K_box M : ℕ) (hK : 1 ≤ K_box) (hM : 1 ≤ M) :
    ∃ C_john : ℕ, 1 ≤ C_john ∧
      ∀ {G : Type u_g} [AddCommGroup G] [DecidableEq G]
        (H : FinAddSubgroup G) (v : Fin (r + 1) → G) (N : Fin (r + 1) → ℕ)
        (m : Fin (r + 1) → ℤ),
        (∀ i : Fin (r + 1), 1 ≤ N i) →
        m ≠ 0 →
        (∀ i : Fin (r + 1), (m i).natAbs ≤ M * N i) →
        ∑ i : Fin (r + 1), m i • v i ∈ H →
        ∃ (H' : FinAddSubgroup G) (u : Fin r → G) (L : Fin r → ℕ),
          H.carrier ⊆ H'.carrier ∧
          (∀ j : Fin r, 1 ≤ L j) ∧
          symBoxProg v (fun i ↦ K_box * N i) ⊆ H'.carrier + symBoxProg u L ∧
          H.carrier + symBoxProg v (fun i ↦ K_box * N i) ⊆ H'.carrier + symBoxProg u L ∧
          H'.carrier.card * (∏ j : Fin r, (2 * L j + 1)) ≤
            C_john * (H.carrier.card * ∏ i : Fin (r + 1), N i) := by
  let n : ℕ := r + 1
  let P_pow : ℝ := (2 * (K_box : ℝ) * Real.sqrt (n : ℝ) + 3) ^ r
  let C_real : ℝ := P_pow * johnC₁ r * (Real.sqrt (n : ℝ) * (M : ℝ))
  let C_john : ℕ := max M (Nat.ceil C_real + 1)
  refine ⟨C_john, hM.trans (le_max_left _ _), ?_⟩
  intro G _ _ H v N m hN hm0 hm_bd hmH
  let d : ℕ := vecGcd m
  have hd : 1 ≤ d := vecGcd_pos_of_ne_zero hm0
  let m' : Fin n → ℤ := fun i ↦ m i / (d : ℤ)
  have hm_eq : ∀ i : Fin n, (d : ℤ) * m' i = m i := fun i ↦ Int.mul_ediv_cancel' (vecGcd_dvd m i)
  obtain ⟨w₀, hw₀_d⟩ := exists_dot_eq_vecGcd m
  have hw₀ : ∑ i : Fin n, w₀ i * m' i = 1 := by
    have hmul : (d : ℤ) * ∑ i : Fin n, w₀ i * m' i = (d : ℤ) * 1 := by
      rw [Finset.mul_sum]
      conv_rhs => rw [mul_one, ← hw₀_d]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_left_comm, hm_eq i]
    exact mul_left_cancel₀ (by positivity : (d : ℤ) ≠ 0) hmul
  let x₀ : G := ∑ i : Fin n, m' i • v i
  have hdx₀ : d • x₀ ∈ H := by
    have heq : d • x₀ = ∑ i : Fin n, m i • v i := by
      rw [← natCast_zsmul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, hm_eq i]
    rwa [heq]
  let H' : FinAddSubgroup G := UltraAddSubgroup.adjoinOneFinAddSubgroup H x₀ d hd hdx₀
  have hHH' : H.carrier ⊆ H'.carrier := carrier_subset_adjoinOneFinAddSubgroup H x₀ d hd hdx₀
  have hx₀H' : x₀ ∈ H' := mem_adjoinOneFinAddSubgroup_self H x₀ d hd hdx₀
  have hH'_card : H'.carrier.card ≤ d * H.carrier.card :=
    card_adjoinOneFinAddSubgroup_le' H x₀ d hd hdx₀
  rcases Nat.eq_zero_or_pos r with rfl | _hr_pos
  · have hw₀0 : w₀ 0 * m' 0 = 1 := by simpa [n] using hw₀
    have hsub : symBoxProg v (fun i ↦ K_box * N i) ⊆
        H'.carrier + symBoxProg Fin.elim0 Fin.elim0 := by
      intro y hy
      rcases mem_symBoxProg_iff.mp hy with ⟨n_vec, _, rfl⟩
      rw [symBoxProg_zero_rank, Fin.sum_univ_one]
      refine Finset.mem_add.mpr ⟨(n_vec 0 * w₀ 0) • x₀, zsmul_mem hx₀H' _, 0, by simp, ?_⟩
      dsimp [x₀]; rw [add_zero, Fin.sum_univ_one, smul_smul, mul_assoc, hw₀0, mul_one]
    refine ⟨H', Fin.elim0, Fin.elim0, hHH', fun j ↦ Fin.elim0 j, hsub,
      add_subset_add_of_subset_add hHH' hsub, ?_⟩
    rw [show (∏ j : Fin 0, (2 * Fin.elim0 j + 1)) = 1 by rfl, mul_one,
      show (∏ i : Fin (0 + 1), N i) = N 0 from Fin.prod_univ_one N]
    have hd_eq : d = (m 0).natAbs := by simp [d, vecGcd]
    have hMC : M ≤ C_john := le_max_left _ _
    calc H'.carrier.card ≤ (m 0).natAbs * H.carrier.card := hd_eq ▸ hH'_card
      _ ≤ (M * N 0) * H.carrier.card := Nat.mul_le_mul_right _ (hm_bd 0)
      _ = M * (H.carrier.card * N 0) := by ring
      _ ≤ C_john * (H.carrier.card * N 0) := Nat.mul_le_mul_right _ hMC
  · have hN_pos : ∀ i : Fin n, (0 : ℝ) < (N i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hN i)
    have hN_ne : ∀ i : Fin n, (N i : ℝ) ≠ 0 := fun i ↦ (hN_pos i).ne'
    obtain ⟨ξ, W_tail, hWZ_entry, hscale_ge1, hprod_scale⟩ :=
      exists_hyperplane_lattice_basis hN hw₀
    let u : Fin r → G := fun j ↦ ∑ i : Fin n, W_tail i j • v i
    let L : Fin r → ℕ := fun j ↦
      max 1 (Nat.floor ((K_box : ℝ) * Real.sqrt (n : ℝ) * ‖scaleVec N (ξ j)‖))
    have hsub : symBoxProg v (fun i ↦ K_box * N i) ⊆ H'.carrier + symBoxProg u L := by
      intro g_elem hg_elem
      rcases mem_symBoxProg_iff_natAbs.mp hg_elem with ⟨n_vec, hn_vec, rfl⟩
      have hn_decomp : ∀ i : Fin n,
          n_vec i = (∑ k : Fin n, w₀ k * n_vec k) * m' i +
            ∑ j : Fin r, (∑ k : Fin n, ξ j k * n_vec k) * W_tail i j := fun i ↦ by
        calc n_vec i
            = ∑ k : Fin n, (if i = k then (1 : ℤ) else 0) * n_vec k := by simp
          _ = ∑ k : Fin n, (m' i * w₀ k + ∑ j : Fin r, W_tail i j * ξ j k) * n_vec k :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hWZ_entry i k]
          _ = (∑ k : Fin n, w₀ k * n_vec k) * m' i +
                ∑ j : Fin r, (∑ k : Fin n, ξ j k * n_vec k) * W_tail i j := by
              simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
              congr 1
              · exact Finset.sum_congr rfl fun _ _ ↦ by ring
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hg_sum : ∑ i : Fin n, n_vec i • v i =
          (∑ k : Fin n, w₀ k * n_vec k) • x₀ +
            ∑ j : Fin r, (∑ k : Fin n, ξ j k * n_vec k) • u j := by
        calc ∑ i : Fin n, n_vec i • v i
            = ∑ i : Fin n, (((∑ k : Fin n, w₀ k * n_vec k) * m' i) • v i +
                ∑ j : Fin r, ((∑ k : Fin n, ξ j k * n_vec k) * W_tail i j) • v i) :=
              Finset.sum_congr rfl fun i _ ↦ by
                conv_lhs => rw [hn_decomp i]
                rw [add_zsmul, Finset.sum_smul]
          _ = _ := by
              rw [Finset.sum_add_distrib]; congr 1
              · simp only [x₀, Finset.smul_sum, mul_zsmul]
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ by simp only [u, Finset.smul_sum, mul_zsmul]
      rw [hg_sum]
      refine Finset.add_mem_add (zsmul_mem hx₀H' _)
        (mem_symBoxProg_iff_natAbs.mpr ⟨fun j ↦ ∑ k : Fin n, ξ j k * n_vec k, fun j ↦ ?_, rfl⟩)
      let q_vec : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun k : Fin n ↦ (n_vec k : ℝ) / (N k : ℝ))
      have hq_norm : ‖q_vec‖ ≤ (K_box : ℝ) * Real.sqrt (n : ℝ) := by
        have hq_sq : ‖q_vec‖ ^ 2 ≤ ((K_box : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          refine (Finset.sum_le_sum (g := fun _ ↦ (K_box : ℝ) ^ 2) fun k _ ↦ ?_).trans_eq
            (by simp [mul_comm])
          have hk : |(n_vec k : ℝ)| ≤ (K_box : ℝ) * (N k : ℝ) := by
            have h1 : ((n_vec k).natAbs : ℝ) ≤ ((K_box * N k : ℕ) : ℝ) := by
              exact_mod_cast hn_vec k
            simpa [← Int.cast_abs] using h1
          have hk_div : |(n_vec k : ℝ) / (N k : ℝ)| ≤ (K_box : ℝ) := by
            rw [abs_div, abs_of_pos (hN_pos k), div_le_iff₀ (hN_pos k)]; exact hk
          change ‖(n_vec k : ℝ) / (N k : ℝ)‖ ^ 2 ≤ (K_box : ℝ) ^ 2
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hk_div 2
        have hrhs_nn : 0 ≤ (K_box : ℝ) * Real.sqrt (n : ℝ) := by positivity
        nlinarith [norm_nonneg q_vec]
      have hdot_eq :
          ((∑ k : Fin n, ξ j k * n_vec k : ℤ) : ℝ) = ⟪scaleVec N (ξ j), q_vec⟫ := by
        rw [PiLp.inner_apply]; push_cast
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [scaleVec, q_vec, RCLike.inner_apply, conj_trivial]
        field_simp [hN_ne k]
      have habs_le : (((∑ k : Fin n, ξ j k * n_vec k).natAbs : ℕ) : ℝ) ≤
          (K_box : ℝ) * Real.sqrt (n : ℝ) * ‖scaleVec N (ξ j)‖ := by
        calc (((∑ k : Fin n, ξ j k * n_vec k).natAbs : ℕ) : ℝ)
            = |⟪scaleVec N (ξ j), q_vec⟫| := by rw [← hdot_eq]; simp
          _ ≤ ‖scaleVec N (ξ j)‖ * ‖q_vec‖ := abs_real_inner_le_norm _ _
          _ ≤ (K_box : ℝ) * Real.sqrt (n : ℝ) * ‖scaleVec N (ξ j)‖ := by
              have := mul_le_mul_of_nonneg_left hq_norm (norm_nonneg (scaleVec N (ξ j)))
              linarith
      exact (Nat.le_floor habs_le).trans (le_max_right _ _)
    refine ⟨H', u, L, hHH', fun _ ↦ le_max_left _ _, hsub,
      add_subset_add_of_subset_add hHH' hsub, ?_⟩
    have hfactor_L : ∀ j : Fin r, (2 * (L j : ℝ) + 1) ≤
        (2 * (K_box : ℝ) * Real.sqrt (n : ℝ) + 3) * ‖scaleVec N (ξ j)‖ := fun j ↦ by
      set t_j : ℝ := (K_box : ℝ) * Real.sqrt (n : ℝ) * ‖scaleVec N (ξ j)‖
      have hfl_le : (Nat.floor t_j : ℝ) ≤ t_j := Nat.floor_le (by positivity)
      have hLj_le : (L j : ℝ) ≤ 1 + t_j := by
        dsimp [L]; rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) (by linarith)
      have hb1 := hscale_ge1 j
      dsimp [t_j] at hLj_le; nlinarith
    have hprod_L : ∏ j : Fin r, (2 * (L j : ℝ) + 1) ≤
        P_pow * ∏ j : Fin r, ‖scaleVec N (ξ j)‖ := by
      calc ∏ j : Fin r, (2 * (L j : ℝ) + 1)
          ≤ ∏ j : Fin r, ((2 * (K_box : ℝ) * Real.sqrt (n : ℝ) + 3) *
              ‖scaleVec N (ξ j)‖) := by
            gcongr with j
            exact hfactor_L j
        _ = P_pow * ∏ j : Fin r, ‖scaleVec N (ξ j)‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    let z₀ : EuclideanSpace ℝ (Fin n) := dualRelVec N m'
    have hdz₀ : (d : ℝ) * ‖z₀‖ ≤ Real.sqrt (n : ℝ) * (M : ℝ) := by
      rw [← Real.norm_of_nonneg (Nat.cast_nonneg d), ← norm_smul]
      have hsq : ‖(d : ℝ) • z₀‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * (M : ℝ)) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        refine (Finset.sum_le_sum (g := fun _ ↦ (M : ℝ) ^ 2) fun i _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        have hmi : (d : ℝ) * (m' i : ℝ) = (m i : ℝ) := by exact_mod_cast hm_eq i
        have hcoord : ((d : ℝ) • z₀).ofLp i = (m i : ℝ) / (N i : ℝ) := by
          change (d : ℝ) * ((m' i : ℝ) / (N i : ℝ)) = (m i : ℝ) / (N i : ℝ)
          rw [mul_div_assoc', hmi]
        rw [hcoord, Real.norm_eq_abs]
        have hmb : |(m i : ℝ)| ≤ (M : ℝ) * (N i : ℝ) := by
          have h1 : ((m i).natAbs : ℝ) ≤ ((M * N i : ℕ) : ℝ) := by exact_mod_cast hm_bd i
          simpa using h1
        have hm_div : |(m i : ℝ) / (N i : ℝ)| ≤ (M : ℝ) := by
          rw [abs_div, abs_of_pos (hN_pos i), div_le_iff₀ (hN_pos i)]; exact hmb
        exact pow_le_pow_left₀ (abs_nonneg _) hm_div 2
      have hrhs_nn : 0 ≤ Real.sqrt (n : ℝ) * (M : ℝ) := by positivity
      nlinarith [norm_nonneg ((d : ℝ) • z₀)]
    have hC1_nn : 0 ≤ johnC₁ r := johnC₁_nonneg r
    have hP_nn : 0 ≤ P_pow := by positivity
    have hV_nn : 0 ≤ (H.carrier.card : ℝ) * ∏ i : Fin n, (N i : ℝ) := by positivity
    have hH'_cardR : (H'.carrier.card : ℝ) ≤ (d : ℝ) * (H.carrier.card : ℝ) := by
      exact_mod_cast hH'_card
    have hCreal_le : C_real ≤ (C_john : ℝ) := by
      have h1 : C_real ≤ (Nat.ceil C_real : ℝ) := Nat.le_ceil C_real
      have h2 : ((Nat.ceil C_real + 1 : ℕ) : ℝ) ≤ (C_john : ℝ) := by
        exact_mod_cast le_max_right M (Nat.ceil C_real + 1)
      push_cast at h2; linarith
    have hstep1 : ∏ j : Fin r, (2 * (L j : ℝ) + 1) ≤
        P_pow * (johnC₁ r * (‖z₀‖ * ∏ i : Fin n, (N i : ℝ))) :=
      hprod_L.trans (mul_le_mul_of_nonneg_left hprod_scale hP_nn)
    have hstep2 : (H'.carrier.card : ℝ) * ∏ j : Fin r, (2 * (L j : ℝ) + 1) ≤
        ((d : ℝ) * (H.carrier.card : ℝ)) *
          (P_pow * (johnC₁ r * (‖z₀‖ * ∏ i : Fin n, (N i : ℝ)))) :=
      mul_le_mul hH'_cardR hstep1 (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    have hstep3 : ((d : ℝ) * (H.carrier.card : ℝ)) *
          (P_pow * (johnC₁ r * (‖z₀‖ * ∏ i : Fin n, (N i : ℝ)))) =
        (P_pow * johnC₁ r * ((d : ℝ) * ‖z₀‖)) *
          ((H.carrier.card : ℝ) * ∏ i : Fin n, (N i : ℝ)) := by ring
    have hcoeff_le : P_pow * johnC₁ r * ((d : ℝ) * ‖z₀‖) ≤ C_real :=
      mul_le_mul_of_nonneg_left hdz₀ (mul_nonneg hP_nn hC1_nn)
    have hfinal_real : ((H'.carrier.card * ∏ j : Fin r, (2 * L j + 1) : ℕ) : ℝ) ≤
        ((C_john * (H.carrier.card * ∏ i : Fin n, N i) : ℕ) : ℝ) := by
      push_cast
      exact (hstep2.trans_eq hstep3).trans
        (mul_le_mul_of_nonneg_right (hcoeff_le.trans hCreal_le) hV_nn)
    exact Nat.cast_le.mp hfinal_real

/-- **1-Indexed Improper Coset Progression Rank Reduction** (`taovu2016.tex:536–540`): if `H +
oneIdxProg a v N` of rank `r + 1` has a non-trivial relation
`∑ i, m i • v i ∈ H` with `|m i| ≤ M * N i`, then it is contained in a rank-`r` 1-indexed coset
progression `H' + oneIdxProg a' u N'` of bounded volume ratio. -/
theorem exists_oneIdxProg_rank_reduction.{u_g} (r M : ℕ) (hM : 1 ≤ M) :
    ∃ C_john : ℕ, 1 ≤ C_john ∧
      ∀ {G : Type u_g} [AddCommGroup G] [DecidableEq G]
        (H : FinAddSubgroup G) (a : G) (v : Fin (r + 1) → G) (N : Fin (r + 1) → ℕ)
        (m : Fin (r + 1) → ℤ),
        (∀ i : Fin (r + 1), 1 ≤ N i) →
        m ≠ 0 →
        (∀ i : Fin (r + 1), (m i).natAbs ≤ M * N i) →
        ∑ i : Fin (r + 1), m i • v i ∈ H →
        ∃ (H' : FinAddSubgroup G) (a' : G) (u : Fin r → G) (N' : Fin r → ℕ),
          H.carrier ⊆ H'.carrier ∧
          (∀ j : Fin r, 1 ≤ N' j) ∧
          H.carrier + oneIdxProg a v N ⊆ H'.carrier + oneIdxProg a' u N' ∧
          H'.carrier.card * (∏ j : Fin r, N' j) ≤
            C_john * (H.carrier.card * ∏ i : Fin (r + 1), N i) := by
  obtain ⟨C_john, hC_john, hjohn⟩ := exists_john_rank_reduction.{u_g} r 1 M le_rfl hM
  refine ⟨C_john, hC_john, fun {G} _ _ H a v N m hN hm0 hm_bd hmH ↦ ?_⟩
  obtain ⟨H', u, L, hHH', _, _, hcoset_sub, hvol⟩ := hjohn H v N m hN hm0 hm_bd hmH
  simp only [one_mul] at hcoset_sub
  refine ⟨H', a - ∑ j : Fin r, ((L j : ℤ) + 1) • u j, u, fun j ↦ 2 * L j + 1,
    hHH', fun _ ↦ by dsimp only; omega, ?_, hvol⟩
  rw [← vadd_add_symBoxProg_eq_add_oneIdxProg]
  intro y hy
  rcases Finset.mem_add.mp hy with ⟨h, hh, p, hp, rfl⟩
  rcases mem_oneIdxProg_iff.mp hp with ⟨n_vec, hn_vec, rfl⟩
  have hp0 : ∑ i, n_vec i • v i ∈ oneIdxProg 0 v N :=
    mem_oneIdxProg_iff.mpr ⟨n_vec, hn_vec, by simp⟩
  have hmem := hcoset_sub (Finset.add_mem_add hh (oneIdxProg_zero_subset_symBoxProg v N hp0))
  exact Finset.mem_vadd_finset.mpr ⟨h + ∑ i, n_vec i • v i, hmem, by simp only [vadd_eq_add]; abel⟩

/-- **1-Indexed Coset Progression Basepoint Reduction** (`taovu2016.tex:542–550`, `\label{nanv}`
to `\label{nvr}`): if `H + oneIdxProg a v N` of rank `r` satisfies a relation
`m₀ • a + ∑ i, m i • v i ∈ H` with `1 ≤ m₀.natAbs ≤ M₀` and `|m i| ≤ M * N i`, then it is
contained in a rank-`r` 1-indexed coset progression `H' + oneIdxProg a' u N'` of bounded volume
ratio whose basepoint `a' = ∑ j, c j • u j` satisfies `|c j| ≤ N' j` for every `j`. -/
theorem exists_oneIdxProg_basepoint_reduction.{u_g} (r M₀ M : ℕ) (hM₀ : 1 ≤ M₀) (_hM : 1 ≤ M) :
    ∃ C_john : ℕ, 1 ≤ C_john ∧
      ∀ {G : Type u_g} [AddCommGroup G] [DecidableEq G]
        (H : FinAddSubgroup G) (a : G) (v : Fin r → G) (N : Fin r → ℕ)
        (m₀ : ℤ) (m : Fin r → ℤ),
        (∀ i : Fin r, 1 ≤ N i) →
        m₀ ≠ 0 →
        m₀.natAbs ≤ M₀ →
        (∀ i : Fin r, (m i).natAbs ≤ M * N i) →
        m₀ • a + ∑ i : Fin r, m i • v i ∈ H →
        ∃ (H' : FinAddSubgroup G) (a' : G) (u : Fin r → G) (N' : Fin r → ℕ) (c : Fin r → ℤ),
          H.carrier ⊆ H'.carrier ∧
          (∀ j : Fin r, 1 ≤ N' j) ∧
          a' = ∑ j : Fin r, c j • u j ∧
          (∀ j : Fin r, (c j).natAbs ≤ N' j) ∧
          H.carrier + oneIdxProg a v N ⊆ H'.carrier + oneIdxProg a' u N' ∧
          H'.carrier.card * (∏ j : Fin r, N' j) ≤
            C_john * (H.carrier.card * ∏ i : Fin r, N i) := by
  let M' : ℕ := max M₀ M
  obtain ⟨C_john, hC_john, hjohn⟩ :=
    exists_john_rank_reduction.{u_g} r 1 M' le_rfl (hM₀.trans (le_max_left _ _))
  refine ⟨C_john, hC_john, fun {G} _ _ H a v N m₀ m hN hm₀0 hm₀_bd hm_bd hrel ↦ ?_⟩
  let v_ext : Fin (r + 1) → G := Fin.cons a v
  let N_ext : Fin (r + 1) → ℕ := Fin.cons 1 N
  let m_ext : Fin (r + 1) → ℤ := Fin.cons m₀ m
  have hN_ext : ∀ i : Fin (r + 1), 1 ≤ N_ext i := Fin.cases le_rfl hN
  have hm_ext0 : m_ext ≠ 0 := fun h0 ↦ hm₀0 (by simpa [m_ext] using congrFun h0 0)
  have hm_ext_bd : ∀ i : Fin (r + 1), (m_ext i).natAbs ≤ M' * N_ext i :=
    Fin.cases
      (by simp only [m_ext, N_ext, Fin.cons_zero, mul_one]; exact hm₀_bd.trans (le_max_left _ _))
      fun i ↦ (hm_bd i).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hm_ext_H : ∑ i : Fin (r + 1), m_ext i • v_ext i ∈ H := by
    simpa [m_ext, v_ext, Fin.sum_univ_succ] using hrel
  obtain ⟨H', u, L, hHH', _, _, hcoset_sub, hvol⟩ :=
    hjohn H v_ext N_ext m_ext hN_ext hm_ext0 hm_ext_bd hm_ext_H
  simp only [one_mul] at hcoset_sub
  let N' : Fin r → ℕ := fun j ↦ 2 * L j + 1
  let c : Fin r → ℤ := fun j ↦ -((L j : ℤ) + 1)
  let a' : G := -∑ j : Fin r, ((L j : ℤ) + 1) • u j
  have ha'_eq : a' = ∑ j : Fin r, c j • u j := by
    dsimp [a', c]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (neg_zsmul _ _).symm
  refine ⟨H', a', u, N', c, hHH', fun _ ↦ by dsimp [N']; omega, ha'_eq,
    fun j ↦ by dsimp [c, N']; omega, ?_, by simpa [N_ext, Fin.prod_univ_succ] using hvol⟩
  rw [← symBoxProg_eq_oneIdxProg u L]
  refine Finset.Subset.trans ?_ hcoset_sub
  intro y hy
  rcases Finset.mem_add.mp hy with ⟨h, hh, p, hp, rfl⟩
  rcases mem_oneIdxProg_iff.mp hp with ⟨n_vec, hn_vec, rfl⟩
  refine Finset.add_mem_add hh (mem_symBoxProg_iff_natAbs.mpr ⟨Fin.cons 1 n_vec, ?_, ?_⟩)
  · refine Fin.cases (by simp [N_ext]) fun i ↦ ?_
    simp only [Fin.cons_succ, N_ext]; have := hn_vec i; omega
  · simp [v_ext, Fin.sum_univ_succ]

end JohnRankReduction

end Papers.arxiv_1603_03068
