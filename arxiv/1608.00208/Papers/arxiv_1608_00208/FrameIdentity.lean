module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1608_00208.BesselAndProjection

import PaperLib.Analysis.Fourier.LatticeFourier.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Algebra.Module.ZLattice.Scaling

/-!
# Periodized Bessel Bounds and the Scale-`J` Frame Identity

Formalization of the uniform periodized Bessel bound for `scalingG` over `(2π) ℤ^d` and Lemma
`\label{lem:identitylj}` from Section 9 of Xingde Dai, *Equations For Parseval's Frame Wavelets In
$L^2(\mathbb{R}^d)$ With Compact Supports* (`arXiv:1608.00208v1`).

## Main declarations

* `Papers.arxiv_1608_00208.twoPiLattice`, `Papers.arxiv_1608_00208.shiftedPiCube`,
  `Papers.arxiv_1608_00208.volume_shiftedPiCube`,
  `Papers.arxiv_1608_00208.volume_real_shiftedPiCube`:
  the scaled lattice `(2π) ℤ^d` and shifted fundamental domain `u + [-π, π)^d`.
* `Papers.arxiv_1608_00208.summable_norm_scalingG_shift_sq`,
  `Papers.arxiv_1608_00208.tsum_norm_scalingG_shift_sq_le`:
  uniform periodized Bessel bound `∑' m, ‖g(u + 2π m)‖² ≤ (2B_φ + 1)^d ‖φ‖² / (2π)^d`.
* `Papers.arxiv_1608_00208.integrable_frameIdentity_norm_tsum`,
  `Papers.arxiv_1608_00208.LJ_eq_integral_tsum_scalingG`,
  `Papers.arxiv_1608_00208.LJ_eq_integral_tsum_fourierPhi`:
  the scale-`J` frame identity (`\label{lem:identitylj}`), proved under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`):
* Section 9, Lemma `\label{lem:identitylj}` (lines 1633–1640) and its supporting periodized Bessel
  estimate on `g = \widehat{\varphi}`.

## Formalization notes

None on the statements formalized here.
-/

public section
noncomputable section

open Filter Function InnerProductSpace MeasureTheory PaperLib.MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_1608_00208

/-! ### 1. The `(2π) ℤ^d` Lattice, Shifted Period Cube, and Dual Characters -/

section LatticeAndCube

private abbrev stdIntLattice (d : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))

/-- The scaled integer lattice `(2π) ℤ^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
@[expose] def twoPiLattice (d : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  (2 * Real.pi) • Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))

/-- Definitional equation for `twoPiLattice`. -/
theorem twoPiLattice_def (d : ℕ) :
    twoPiLattice d =
      (2 * Real.pi) • Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)) := rfl

private lemma intVec_eq_sum_basisFun {d : ℕ} (m : Fin d → ℤ) :
    intVec m = ∑ i : Fin d, (m i : ℤ) • EuclideanSpace.basisFun (Fin d) ℝ i := by
  ext j; simp [intVec_apply, EuclideanSpace.basisFun_apply, Pi.single_apply, zsmul_eq_mul]

private lemma mem_stdIntLattice_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ stdIntLattice d ↔ ∃ m : Fin d → ℤ, x = intVec m := by
  refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by
        ext j; simp [intVec_apply, EuclideanSpace.basisFun_apply, Pi.single_apply]⟩
    | zero => exact ⟨0, intVec_zero.symm⟩
    | add _ _ _ _ hx hy =>
      rcases hx, hy with ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩; exact ⟨m + n, (intVec_add m n).symm⟩
    | smul c _ _ hx =>
      rcases hx with ⟨m, rfl⟩
      exact ⟨c • m, by rw [← Int.cast_smul_eq_zsmul ℝ c (intVec m), intVec_zsmul]⟩
  · rw [hm, intVec_eq_sum_basisFun]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Membership in `twoPiLattice d` is characterized by `(2 * π) • intVec m`. -/
theorem mem_twoPiLattice_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ twoPiLattice d ↔ ∃ m : Fin d → ℤ, x = (2 * Real.pi) • intVec m := by
  rw [twoPiLattice_def, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨_, hy, hx⟩ ↦ let ⟨m, hm⟩ := mem_stdIntLattice_iff.mp hy; ⟨m, hx ▸ hm ▸ rfl⟩,
    fun ⟨m, hm⟩ ↦ ⟨intVec m, mem_stdIntLattice_iff.mpr ⟨m, rfl⟩, hm.symm⟩⟩

private lemma discreteTopology_twoPiLattice (d : ℕ) : DiscreteTopology (twoPiLattice d) := by
  have : NeZero (2 * Real.pi) := ⟨by positivity⟩
  rw [twoPiLattice_def]; infer_instance

private lemma isZLattice_twoPiLattice (d : ℕ) :
    let _ := discreteTopology_twoPiLattice d
    IsZLattice ℝ (twoPiLattice d) := by
  intro _; have : NeZero (2 * Real.pi) := ⟨by positivity⟩
  exact (inferInstance : IsZLattice ℝ ((2 * Real.pi) • stdIntLattice d))

private lemma vaddInvariant_twoPiLattice (d : ℕ) :
    VAddInvariantMeasure (twoPiLattice d) (EuclideanSpace ℝ (Fin d)) volume :=
  (inferInstance : VAddInvariantMeasure (twoPiLattice d).toAddSubgroup _ volume)

/-- Shifted period cube `u + [-π, π)^d = {v | ∀ i, v i - u i ∈ [-π, π)}`. -/
@[expose] def shiftedPiCube (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ i : Fin d, v i - u i ∈ Set.Ico (-Real.pi) Real.pi}

/-- Definitional equation for `shiftedPiCube`. -/
theorem shiftedPiCube_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    shiftedPiCube d u = {v | ∀ i : Fin d, v i - u i ∈ Set.Ico (-Real.pi) Real.pi} := rfl

/-- Membership characterization for `shiftedPiCube`. -/
@[simp, grind =]
theorem mem_shiftedPiCube_iff {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)} :
    v ∈ shiftedPiCube d u ↔ ∀ i : Fin d, -Real.pi ≤ v i - u i ∧ v i - u i < Real.pi := by
  simp [shiftedPiCube_def, Set.mem_Ico]

/-- At the origin, `shiftedPiCube d 0 = piCube d`. -/
@[simp]
theorem shiftedPiCube_zero (d : ℕ) : shiftedPiCube d 0 = piCube d := by ext v; simp

/-- `shiftedPiCube d u` is the additive translate `u +ᵥ piCube d`. -/
theorem shiftedPiCube_eq_vadd_piCube (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    shiftedPiCube d u = u +ᵥ piCube d := by
  ext v
  simp only [mem_shiftedPiCube_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub, mem_piCube_iff]
  exact forall_congr' fun _ ↦ Iff.rfl

/-- Measurability of `shiftedPiCube d u`. -/
theorem measurableSet_shiftedPiCube (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (shiftedPiCube d u) := by
  rw [show shiftedPiCube d u = (fun v ↦ v - u) ⁻¹' piCube d by ext v; simp]
  exact (measurableSet_piCube d).preimage (continuous_id.sub continuous_const).measurable

/-- Lebesgue measure of `shiftedPiCube d u` equals `(2π)^d`. -/
@[simp]
theorem volume_shiftedPiCube (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (shiftedPiCube d u) =
      ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  rw [shiftedPiCube_eq_vadd_piCube, measure_vadd, volume_piCube]

/-- Real Lebesgue measure of `shiftedPiCube d u` equals `(2π)^d`. -/
@[simp]
theorem volume_real_shiftedPiCube (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (shiftedPiCube d u) =
      (2 * Real.pi) ^ d := by
  rw [Measure.real_def, volume_shiftedPiCube, ENNReal.toReal_ofReal (by positivity)]

/-- Any open ball of radius `r ≤ π` centered at `u` is contained in `shiftedPiCube d u`. -/
theorem ball_subset_shiftedPiCube {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : r ≤ Real.pi) :
    Metric.ball u r ⊆ shiftedPiCube d u := fun v hv ↦ by
  rw [Metric.mem_ball, dist_eq_norm] at hv
  refine mem_shiftedPiCube_iff.mpr fun i ↦ ?_
  have hi : |v i - u i| < Real.pi := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (v - u) i).trans_lt (hv.trans_le hr)
  exact ⟨by linarith [(abs_lt.mp hi).1], (abs_lt.mp hi).2⟩

private theorem isAddFundamentalDomain_shiftedPiCube (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    IsAddFundamentalDomain (twoPiLattice d) (shiftedPiCube d u) volume := by
  refine IsAddFundamentalDomain.mk' (measurableSet_shiftedPiCube d u).nullMeasurableSet fun x ↦ ?_
  have hpi : 0 < 2 * Real.pi := by positivity
  let k₀ : Fin d → ℤ := fun i ↦ -⌊(x i - u i + Real.pi) / (2 * Real.pi)⌋
  refine ⟨⟨(2 * Real.pi) • intVec k₀, mem_twoPiLattice_iff.mpr ⟨k₀, rfl⟩⟩, ?_, ?_⟩
  · change ((2 * Real.pi) • intVec k₀ +ᵥ x) ∈ shiftedPiCube d u
    refine mem_shiftedPiCube_iff.mpr fun i ↦ ?_
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply, k₀,
      Int.cast_neg, mul_neg]
    set q := (x i - u i + Real.pi) / (2 * Real.pi)
    have hq : (2 * Real.pi) * q = x i - u i + Real.pi := by dsimp only [q]; field_simp [hpi.ne']
    have h1 := mul_le_mul_of_nonneg_left (Int.floor_le q) hpi.le
    have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one q) hpi
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨g, hg⟩ hgx
    obtain ⟨k, rfl⟩ := mem_twoPiLattice_iff.mp hg
    change ((2 * Real.pi) • intVec k +ᵥ x) ∈ shiftedPiCube d u at hgx
    rw [mem_shiftedPiCube_iff] at hgx
    refine Subtype.ext (congrArg (fun m ↦ (2 * Real.pi) • intVec m) (funext fun i ↦ ?_))
    obtain ⟨h1, h2⟩ := hgx i
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply] at h1 h2
    have hfl : ⌊(x i - u i + Real.pi) / (2 * Real.pi)⌋ = -k i := by
      rw [Int.floor_eq_iff, Int.cast_neg]
      exact ⟨(le_div_iff₀ hpi).mpr (by linarith), (div_lt_iff₀ hpi).mpr (by linarith)⟩
    dsimp only [k₀]; rw [hfl, neg_neg]

private lemma mem_dual_twoPiLattice_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ ZLattice.dual (twoPiLattice d) ↔ ∃ m : Fin d → ℤ, y = (2 * Real.pi)⁻¹ • intVec m := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [twoPiLattice_def, ZLattice.dual_smul _ hpi, ZLattice.dual_span_orthonormalBasis,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨_, hz, hy⟩ ↦ let ⟨m, hm⟩ := mem_stdIntLattice_iff.mp hz; ⟨m, hy ▸ hm ▸ rfl⟩,
    fun ⟨m, hm⟩ ↦ ⟨intVec m, mem_stdIntLattice_iff.mpr ⟨m, rfl⟩, hm.symm⟩⟩

private def twoPiLatticeEquiv (d : ℕ) : (Fin d → ℤ) ≃ twoPiLattice d where
  toFun m := ⟨(2 * Real.pi) • intVec m, mem_twoPiLattice_iff.mpr ⟨m, rfl⟩⟩
  invFun g := (mem_twoPiLattice_iff.mp g.2).choose
  left_inv m := intVec_injective (smul_right_injective _ (by positivity : (2 * Real.pi) ≠ 0)
    (mem_twoPiLattice_iff.mp (mem_twoPiLattice_iff.mpr ⟨m, rfl⟩)).choose_spec.symm)
  right_inv g := Subtype.ext (mem_twoPiLattice_iff.mp g.2).choose_spec.symm

@[simp]
private lemma coe_twoPiLatticeEquiv {d : ℕ} (m : Fin d → ℤ) :
    ((twoPiLatticeEquiv d m : twoPiLattice d) : EuclideanSpace ℝ (Fin d)) =
      (2 * Real.pi) • intVec m := rfl

private lemma vadd_twoPiLatticeEquiv {d : ℕ} (m : Fin d → ℤ) (u : EuclideanSpace ℝ (Fin d)) :
    (twoPiLatticeEquiv d m) +ᵥ u = u + (2 * Real.pi) • intVec m := by
  change ((twoPiLatticeEquiv d m : twoPiLattice d) : EuclideanSpace ℝ (Fin d)) + u = _
  rw [coe_twoPiLatticeEquiv, add_comm]

private def dualTwoPiEquiv (d : ℕ) : (Fin d → ℤ) ≃ ZLattice.dual (twoPiLattice d) where
  toFun m := ⟨(2 * Real.pi)⁻¹ • intVec m, mem_dual_twoPiLattice_iff.mpr ⟨m, rfl⟩⟩
  invFun κ := (mem_dual_twoPiLattice_iff.mp κ.2).choose
  left_inv m := intVec_injective (smul_right_injective _ (by positivity : (2 * Real.pi)⁻¹ ≠ 0)
    (mem_dual_twoPiLattice_iff.mp (mem_dual_twoPiLattice_iff.mpr ⟨m, rfl⟩)).choose_spec.symm)
  right_inv κ := Subtype.ext (mem_dual_twoPiLattice_iff.mp κ.2).choose_spec.symm

private lemma fourierChar_neg_inner_dualTwoPiEquiv (d : ℕ) (m : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Real.fourierChar (-⟪((dualTwoPiEquiv d m : ZLattice.dual (twoPiLattice d)) :
        EuclideanSpace ℝ (Fin d)), x⟫_ℝ) : ℂ) =
      Complex.exp (-Complex.I * (⟪intVec m, x⟫_ℝ : ℂ)) := by
  change (Real.fourierChar (-⟪(2 * Real.pi)⁻¹ • intVec m, x⟫_ℝ) : ℂ) = _
  rw [Real.fourierChar_apply, real_inner_smul_left]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
  congr 1; push_cast; field_simp [hpi]

private lemma exp_neg_I_inner_add_twoPi {d : ℕ} (l m : Fin d → ℤ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (-Complex.I * (⟪intVec l, v + (2 * Real.pi) • intVec m⟫_ℝ : ℂ)) =
      Complex.exp (-Complex.I * (⟪intVec l, v⟫_ℝ : ℂ)) := by
  rw [inner_add_right, real_inner_smul_right, inner_intVec_intVec]
  have harg : -Complex.I * ((⟪intVec l, v⟫_ℝ + 2 * Real.pi * ((l ⬝ᵥ m : ℤ) : ℝ) : ℝ) : ℂ) =
      -Complex.I * (⟪intVec l, v⟫_ℝ : ℂ) +
        ((-(l ⬝ᵥ m : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end LatticeAndCube

/-! ### 2. Uniform Periodized Bessel Bound on `scalingG` -/

section PeriodizedBessel

variable {d : ℕ}

private lemma norm_exp_neg_I_inner {l : Fin d → ℤ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (-Complex.I * (⟪intVec l, z⟫_ℝ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (⟪intVec l, z⟫_ℝ : ℂ) = (-⟪intVec l, z⟫_ℝ : ℝ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma sum_norm_scalingG_shift_sq_ball_ineq {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (u : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin d → ℤ)) {r : ℝ} (hrpi : r ≤ Real.pi) :
    (2 * Real.pi) ^ d *
        ∫ v in Metric.ball u r,
          (∑ m ∈ S, ‖scalingG A h (v + (2 * Real.pi) • intVec m)‖ ^ 2) ^ 2 ≤
      (((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
          ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2) *
        ∫ v in Metric.ball u r,
          ∑ m ∈ S, ‖scalingG A h (v + (2 * Real.pi) • intVec m)‖ ^ 2 := by
  classical
  have : DiscreteTopology (twoPiLattice d) := discreteTopology_twoPiLattice d
  have : IsZLattice ℝ (twoPiLattice d) := isZLattice_twoPiLattice d
  let B : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ (fun v ↦ v + (2 * Real.pi) • intVec m) '' Metric.ball u r
  have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦ by
    rw [show B m = (fun x ↦ x - (2 * Real.pi) • intVec m) ⁻¹' Metric.ball u r by
      ext x; simp only [B, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ (add_sub_cancel_right v _).symm ▸ hv,
        fun hx ↦ ⟨x - (2 * Real.pi) • intVec m, hx, sub_add_cancel _ _⟩⟩]
    exact measurableSet_ball.preimage (continuous_id.sub continuous_const).measurable
  have hB_disj : Pairwise (Disjoint on B) := fun m₁ m₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hv₂x⟩
    have hv₁c := mem_shiftedPiCube_iff.mp (ball_subset_shiftedPiCube u hrpi hv₁)
    have hv₂c := mem_shiftedPiCube_iff.mp (ball_subset_shiftedPiCube u hrpi hv₂)
    apply hne; ext i
    have hco : v₁ i + 2 * Real.pi * (m₁ i : ℝ) = v₂ i + 2 * Real.pi * (m₂ i : ℝ) := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply] using
        congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hv₂x.symm
    obtain ⟨h1a, h1b⟩ := hv₁c i; obtain ⟨h2a, h2b⟩ := hv₂c i
    have hpi : 0 < 2 * Real.pi := by positivity
    have hlt : |2 * Real.pi * ((m₁ i : ℝ) - (m₂ i : ℝ))| < 2 * Real.pi := by
      rw [show 2 * Real.pi * ((m₁ i : ℝ) - (m₂ i : ℝ)) = (v₂ i - u i) - (v₁ i - u i) by linarith]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hpi] at hlt
    have hi1 : |m₁ i - m₂ i| < (1 : ℤ) := by
      exact_mod_cast (by nlinarith [abs_nonneg ((m₁ i : ℝ) - (m₂ i : ℝ))] :
        |(m₁ i : ℝ) - (m₂ i : ℝ)| < 1)
    obtain ⟨_, _⟩ := abs_lt.mp hi1; omega
  let g := scalingG A h
  have hg_mem : MemLp g 2 volume := memLp_scalingG hAexp hAdet hpart hlaw
  let F_hat : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑ m ∈ S, (B m).indicator g x
  have hF_mem : MemLp F_hat 2 volume :=
    memLp_finsetSum S fun m _ ↦ hg_mem.indicator (hB_meas m).nullMeasurableSet
  let f : L2Space d := (fourierL2 d).symm (hF_mem.toLp F_hat)
  have hf_hat_ae : (⇑(fourierL2 d f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] F_hat := by
    rw [show fourierL2 d f = hF_mem.toLp F_hat from (fourierL2 d).apply_symm_apply _]
    exact hF_mem.coeFn_toLp
  have hF_single : ∀ {x} {m₀} (_ : m₀ ∈ S) (_ : x ∈ B m₀), F_hat x = g x :=
    fun hm₀S hxB₀ ↦ by
      dsimp only [F_hat]
      rw [Finset.sum_eq_single _ (fun m _ hmne ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (hB_disj hmne.symm) hxB₀) g) (fun hnot ↦ absurd hm₀S hnot),
        Set.indicator_of_mem hxB₀]
  let H : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v ↦ ∑ m ∈ S, ‖g (v + (2 * Real.pi) • intVec m)‖ ^ 2
  have hH_cont : Continuous H :=
    continuous_finsetSum S fun m _ ↦
      ((continuous_scalingG hAexp hlaw).comp (continuous_id.add continuous_const)).norm.pow 2
  have hF_norm_sq : ‖f‖ ^ 2 = ∫ v in Metric.ball u r, H v := by
    rw [show ‖f‖ ^ 2 = RCLike.re ⟪fourierL2 d f, fourierL2 d f⟫_ℂ by
      rw [LinearIsometryEquiv.inner_map_map, inner_self_eq_norm_sq (𝕜 := ℂ) f],
      L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    have hae_norm : (fun x ↦ RCLike.re ⟪(fourierL2 d f) x, (fourierL2 d f) x⟫_ℂ) =ᵐ[volume]
        fun x ↦ ∑ m ∈ S, (B m).indicator (fun z ↦ ‖g z‖ ^ 2) x := by
      filter_upwards [hf_hat_ae] with x hx
      rw [hx, inner_self_eq_norm_sq (𝕜 := ℂ) (F_hat x)]
      by_cases hex : ∃ m ∈ S, x ∈ B m
      · obtain ⟨m₀, hm₀S, hxB₀⟩ := hex
        rw [hF_single hm₀S hxB₀, Finset.sum_eq_single m₀ (fun m _ hmne ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (hB_disj hmne.symm) hxB₀) _) (fun hnot ↦ absurd hm₀S hnot),
          Set.indicator_of_mem hxB₀]
      · push Not at hex
        rw [show F_hat x = 0 from Finset.sum_eq_zero fun m hm ↦ Set.indicator_of_notMem
          (hex m hm) g, norm_zero, sq, mul_zero]
        exact (Finset.sum_eq_zero fun m hm ↦ Set.indicator_of_notMem (hex m hm) _).symm
    have hterm_eq : ∀ m ∈ S, ∫ x, (B m).indicator (fun z ↦ ‖g z‖ ^ 2) x =
        ∫ v in Metric.ball u r, ‖g (v + (2 * Real.pi) • intVec m)‖ ^ 2 := fun m _ ↦ by
      rw [integral_indicator (hB_meas m)]
      exact (measurePreserving_add_right volume ((2 * Real.pi) • intVec m)).setIntegral_image_emb
        (measurableEmbedding_addRight _) (fun z ↦ ‖g z‖ ^ 2) (Metric.ball u r)
    rw [integral_congr_ae hae_norm,
      integral_finsetSum S fun m _ ↦ hg_mem.norm.integrable_sq.indicator (hB_meas m),
      Finset.sum_congr rfl hterm_eq]
    have hint_m : ∀ m ∈ S,
        IntegrableOn (fun v ↦ ‖g (v + (2 * Real.pi) • intVec m)‖ ^ 2)
          (Metric.ball u r) volume := fun m _ ↦
      ((((continuous_scalingG hAexp hlaw).comp
        (continuous_id.add continuous_const)).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall u r)).mono_set Metric.ball_subset_closedBall
    exact (integral_finsetSum S hint_m).symm
  let P_S : EuclideanSpace ℝ (Fin d) → ℂ := (Metric.ball u r).indicator fun v ↦ (H v : ℂ)
  have hP_coeff : ∀ l : Fin d → ℤ,
      ⟪f, translateL2 (intVec l) (scalingPhi hAexp hAdet hpart hlaw)⟫_ℂ =
        ((2 * Real.pi) ^ d : ℂ) *
          fourierCoeffFD (twoPiLattice d) (shiftedPiCube d u) P_S (dualTwoPiEquiv d l) :=
    fun l ↦ by
      rw [← (fourierL2 d).inner_map_map, fourierL2_translateL2, L2.inner_def]
      have hae_int : (fun x ↦ ⟪(fourierL2 d f) x,
            (modulateNegL2 (intVec l) (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw))) x⟫_ℂ)
          =ᵐ[volume] fun x ↦ ∑ m ∈ S, (B m).indicator (fun z ↦
            Complex.exp (-Complex.I * (⟪intVec l, z⟫_ℝ : ℂ)) * ((‖g z‖ ^ 2 : ℝ) : ℂ)) x := by
        filter_upwards [hf_hat_ae,
          coeFn_modulateNegL2 (intVec l) (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)),
          coeFn_fourierL2_scalingPhi hAexp hAdet hpart hlaw] with x hxF hxM hxG
        rw [hxF, hxM, hxG, RCLike.inner_apply,
          show (-(⟪x, intVec l⟫_ℝ : ℂ) * Complex.I) = -Complex.I * (⟪intVec l, x⟫_ℝ : ℂ) by
            rw [real_inner_comm]; ring]
        by_cases hex : ∃ m ∈ S, x ∈ B m
        · obtain ⟨m₀, hm₀S, hxB₀⟩ := hex
          rw [hF_single hm₀S hxB₀, Finset.sum_eq_single m₀ (fun m _ hmne ↦ Set.indicator_of_notMem
            (Set.disjoint_left.mp (hB_disj hmne.symm) hxB₀) _) (fun hnot ↦ absurd hm₀S hnot),
            Set.indicator_of_mem hxB₀, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow]
        · push Not at hex
          rw [show F_hat x = 0 from Finset.sum_eq_zero fun m hm ↦ Set.indicator_of_notMem
            (hex m hm) g, map_zero, mul_zero]
          exact (Finset.sum_eq_zero fun m hm ↦ Set.indicator_of_notMem (hex m hm) _).symm
      have hint_term : ∀ m ∈ S, Integrable (fun x ↦ (B m).indicator (fun z ↦
          Complex.exp (-Complex.I * (⟪intVec l, z⟫_ℝ : ℂ)) *
            ((‖g z‖ ^ 2 : ℝ) : ℂ)) x) volume := fun m _ ↦ by
        refine Integrable.indicator ?_ (hB_meas m)
        have hgn : Integrable (fun z ↦ ((‖g z‖ ^ 2 : ℝ) : ℂ)) volume :=
          hg_mem.norm.integrable_sq.ofReal
        exact hgn.norm.mono'
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul hgn.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z ↦ by rw [norm_mul, norm_exp_neg_I_inner, one_mul])
      have hfold : ∀ m ∈ S, ∫ x, (B m).indicator (fun z ↦
            Complex.exp (-Complex.I * (⟪intVec l, z⟫_ℝ : ℂ)) * ((‖g z‖ ^ 2 : ℝ) : ℂ)) x =
          ∫ v in Metric.ball u r,
            Complex.exp (-Complex.I * (⟪intVec l, v⟫_ℝ : ℂ)) *
              ((‖g (v + (2 * Real.pi) • intVec m)‖ ^ 2 : ℝ) : ℂ) := fun m _ ↦ by
        rw [integral_indicator (hB_meas m),
          (measurePreserving_add_right volume ((2 * Real.pi) • intVec m)).setIntegral_image_emb
            (measurableEmbedding_addRight _) _ (Metric.ball u r)]
        exact setIntegral_congr_fun measurableSet_ball fun v _ ↦ by rw [exp_neg_I_inner_add_twoPi]
      rw [integral_congr_ae hae_int, integral_finsetSum S hint_term, Finset.sum_congr rfl hfold]
      have hint_cm : ∀ m ∈ S, IntegrableOn (fun v : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-Complex.I * (⟪intVec l, v⟫_ℝ : ℂ)) *
            ((‖g (v + (2 * Real.pi) • intVec m)‖ ^ 2 : ℝ) : ℂ))
          (Metric.ball u r) volume := fun m _ ↦ by
        have hc : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
            Complex.exp (-Complex.I * (⟪intVec l, v⟫_ℝ : ℂ)) *
              ((‖g (v + (2 * Real.pi) • intVec m)‖ ^ 2 : ℝ) : ℂ)) :=
          (Continuous.cexp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)))).mul
            (Complex.continuous_ofReal.comp (((continuous_scalingG hAexp hlaw).comp
              (continuous_id.add continuous_const)).norm.pow 2))
        exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall u r)).mono_set
          Metric.ball_subset_closedBall
      rw [← integral_finsetSum S hint_cm]
      have hball_eq : ∫ v in Metric.ball u r, ∑ m ∈ S,
            Complex.exp (-Complex.I * (⟪intVec l, v⟫_ℝ : ℂ)) *
              ((‖g (v + (2 * Real.pi) • intVec m)‖ ^ 2 : ℝ) : ℂ) =
          ∫ v in shiftedPiCube d u,
            (Real.fourierChar (-⟪((dualTwoPiEquiv d l : ZLattice.dual (twoPiLattice d)) :
              EuclideanSpace ℝ (Fin d)), v⟫_ℝ) : ℂ) * P_S v := by
        rw [show (fun v ↦ ∑ m ∈ S, Complex.exp (-Complex.I * (⟪intVec l, v⟫_ℝ : ℂ)) *
              ((‖g (v + (2 * Real.pi) • intVec m)‖ ^ 2 : ℝ) : ℂ)) =
            fun v ↦ Complex.exp (-Complex.I * (⟪intVec l, v⟫_ℝ : ℂ)) * (H v : ℂ) by
          ext v; rw [← Finset.mul_sum]; congr 1; simp [H]]
        symm
        calc ∫ v in shiftedPiCube d u,
              (Real.fourierChar (-⟪((dualTwoPiEquiv d l : ZLattice.dual (twoPiLattice d)) :
                EuclideanSpace ℝ (Fin d)), v⟫_ℝ) : ℂ) * P_S v
            = ∫ v in shiftedPiCube d u,
                (Metric.ball u r).indicator
                  (fun v ↦ Complex.exp (-Complex.I * (⟪intVec l, v⟫_ℝ : ℂ)) * (H v : ℂ)) v :=
              setIntegral_congr_fun (measurableSet_shiftedPiCube d u) fun v _ ↦ by
                rw [fourierChar_neg_inner_dualTwoPiEquiv]
                by_cases hv : v ∈ Metric.ball u r <;> simp [P_S, hv]
          _ = ∫ v in shiftedPiCube d u ∩ Metric.ball u r,
                Complex.exp (-Complex.I * (⟪intVec l, v⟫_ℝ : ℂ)) * (H v : ℂ) :=
              setIntegral_indicator measurableSet_ball
          _ = ∫ v in Metric.ball u r,
                Complex.exp (-Complex.I * (⟪intVec l, v⟫_ℝ : ℂ)) * (H v : ℂ) := by
              rw [Set.inter_eq_self_of_subset_right (ball_subset_shiftedPiCube u hrpi)]
      rw [hball_eq, fourierCoeffFD_def, integral_fundamentalDomainMeasure, Complex.real_smul,
        volume_real_shiftedPiCube]
      have hpow_ne : ((2 * Real.pi) ^ d : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (2 * Real.pi) ^ d ≠ 0)
      push_cast; field_simp [hpow_ne]
  have hP_memLp : MemLp P_S 2 (fundamentalDomainMeasure (shiftedPiCube d u)) := by
    have hP_meas : AEStronglyMeasurable P_S (fundamentalDomainMeasure (shiftedPiCube d u)) :=
      ((Complex.continuous_ofReal.comp hH_cont).measurable.indicator
        measurableSet_ball).aestronglyMeasurable
    obtain ⟨M, hM⟩ := (isCompact_closedBall u r).exists_bound_of_continuousOn hH_cont.continuousOn
    have : IsProbabilityMeasure (fundamentalDomainMeasure (shiftedPiCube d u)) :=
      isProbabilityMeasure_fundamentalDomainMeasure (isAddFundamentalDomain_shiftedPiCube d u)
    refine MemLp.of_bound hP_meas (max M 0) (Filter.Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ Metric.ball u r
    · simp only [P_S, Set.indicator_of_mem hv, Complex.norm_real]
      exact (hM v (Metric.ball_subset_closedBall hv)).trans (le_max_left M 0)
    · simp only [P_S, Set.indicator_of_notMem hv, norm_zero, le_max_iff]; exact Or.inr le_rfl
  have hL0_eq : L0 hAexp hAdet hpart hlaw f =
      (2 * Real.pi) ^ d * ∫ v in Metric.ball u r, H v ^ 2 := by
    rw [L0_def]
    simp_rw [hP_coeff, norm_mul,
      show ‖((2 * Real.pi) ^ d : ℂ)‖ = (2 * Real.pi) ^ d by
        rw [show ((2 * Real.pi) ^ d : ℂ) = (((2 * Real.pi) ^ d : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)],
      mul_pow, tsum_mul_left,
      (dualTwoPiEquiv d).tsum_eq (fun κ : ZLattice.dual (twoPiLattice d) ↦
        ‖fourierCoeffFD (twoPiLattice d) (shiftedPiCube d u) P_S κ‖ ^ 2),
      tsum_norm_fourierCoeffFD_sq_eq (twoPiLattice d) (isAddFundamentalDomain_shiftedPiCube d u)
        hP_memLp,
      integral_fundamentalDomainMeasure, smul_eq_mul, volume_real_shiftedPiCube,
      show ∫ v in shiftedPiCube d u, ‖P_S v‖ ^ 2 = ∫ v in Metric.ball u r, H v ^ 2 by
        rw [show (fun v ↦ ‖P_S v‖ ^ 2) = (Metric.ball u r).indicator (fun v ↦ H v ^ 2) by
            ext v; by_cases hv : v ∈ Metric.ball u r <;> simp [P_S, hv],
          setIntegral_indicator measurableSet_ball,
          Set.inter_eq_self_of_subset_right (ball_subset_shiftedPiCube u hrpi)]]
    have hpow_ne : (2 * Real.pi) ^ d ≠ 0 := by positivity
    field_simp [hpow_ne]; ring
  have hLJ0 := LJ_le hAexp hAdet hpart hlaw 0 f
  rwa [LJ_zero, hL0_eq, hF_norm_sq] at hLJ0

private lemma sum_norm_scalingG_shift_sq_le {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (u : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin d → ℤ)) :
    ∑ m ∈ S, ‖scalingG A h (u + (2 * Real.pi) • intVec m)‖ ^ 2 ≤
      (((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
          ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2) / (2 * Real.pi) ^ d := by
  let C_φ : ℝ := ((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
    ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2
  have hpow_pos : 0 < (2 * Real.pi) ^ d := by positivity
  by_contra hgt; rw [not_le] at hgt
  let H : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v ↦ ∑ m ∈ S, ‖scalingG A h (v + (2 * Real.pi) • intVec m)‖ ^ 2
  have hH_cont : Continuous H :=
    continuous_finsetSum S fun m _ ↦
      ((continuous_scalingG hAexp hlaw).comp (continuous_id.add continuous_const)).norm.pow 2
  have hgt_H : C_φ / (2 * Real.pi) ^ d < H u := hgt
  let ε : ℝ := (H u - C_φ / (2 * Real.pi) ^ d) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.continuousAt_iff.mp hH_cont.continuousAt ε hε
  let r : ℝ := min ρ Real.pi
  have hr0 : 0 < r := lt_min hρ0 Real.pi_pos
  have hrpi : r ≤ Real.pi := min_le_right ρ Real.pi
  have hineq := sum_norm_scalingG_shift_sq_ball_ineq hAexp hAdet hpart hlaw u S hrpi
  change (2 * Real.pi) ^ d * ∫ v in Metric.ball u r, H v ^ 2 ≤
    C_φ * ∫ v in Metric.ball u r, H v at hineq
  have hlow : ∀ v ∈ Metric.ball u r, (2 * Real.pi) ^ d * ε ^ 2 ≤
      (2 * Real.pi) ^ d * H v ^ 2 - C_φ * H v := fun v hv ↦ by
    have hdist : dist (H v) (H u) < ε := hρ ((Metric.mem_ball.mp hv).trans_le (min_le_left ρ _))
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    have hHv_ge : C_φ / (2 * Real.pi) ^ d + ε < H v := by dsimp only [ε] at hdist ⊢; linarith
    have hC_nn : 0 ≤ C_φ / (2 * Real.pi) ^ d :=
      div_nonneg (by dsimp only [C_φ]; positivity) hpow_pos.le
    have hdiff_ge : (2 * Real.pi) ^ d * ε ≤ (2 * Real.pi) ^ d * H v - C_φ := by
      have h1 : C_φ + (2 * Real.pi) ^ d * ε < (2 * Real.pi) ^ d * H v := by
        calc C_φ + (2 * Real.pi) ^ d * ε
            = (2 * Real.pi) ^ d * (C_φ / (2 * Real.pi) ^ d + ε) := by field_simp [hpow_pos.ne']
          _ < (2 * Real.pi) ^ d * H v := mul_lt_mul_of_pos_left hHv_ge hpow_pos
      linarith
    calc (2 * Real.pi) ^ d * ε ^ 2 = ε * ((2 * Real.pi) ^ d * ε) := by ring
      _ ≤ H v * ((2 * Real.pi) ^ d * H v - C_φ) :=
          mul_le_mul (by linarith) hdiff_ge (by positivity) (by linarith)
      _ = (2 * Real.pi) ^ d * H v ^ 2 - C_φ * H v := by ring
  have hint_H : IntegrableOn H (Metric.ball u r) volume :=
    (hH_cont.continuousOn.integrableOn_compact (isCompact_closedBall u r)).mono_set
      Metric.ball_subset_closedBall
  have hint_H2 : IntegrableOn (fun v ↦ H v ^ 2) (Metric.ball u r) volume :=
    ((hH_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall u r)).mono_set
      Metric.ball_subset_closedBall
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball u r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume u hr0).ne' measure_ball_lt_top.ne
  have hconst : ∫ _ in Metric.ball u r, (2 * Real.pi) ^ d * ε ^ 2 ≤
      ∫ v in Metric.ball u r, ((2 * Real.pi) ^ d * H v ^ 2 - C_φ * H v) :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      ((hint_H2.const_mul _).sub (hint_H.const_mul _)) measurableSet_ball hlow
  rw [setIntegral_const, smul_eq_mul, integral_sub (hint_H2.const_mul _) (hint_H.const_mul _),
    integral_const_mul, integral_const_mul] at hconst
  linarith [mul_pos hvol_pos (mul_pos hpow_pos (sq_pos_of_pos hε))]

/-- **Uniform periodized Bessel bound**: for every `u ∈ ℝ^d`, `∑' m, ‖g(u + 2π m)‖²` is
summable. -/
theorem summable_norm_scalingG_shift_sq {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (u : EuclideanSpace ℝ (Fin d)) :
    Summable (fun m : Fin d → ℤ ↦ ‖scalingG A h (u + (2 * Real.pi) • intVec m)‖ ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (sum_norm_scalingG_shift_sq_le hAexp hAdet hpart hlaw u)

/-- **Uniform periodized Bessel bound**: for every `u ∈ ℝ^d`,
`∑' m, ‖g(u + 2π m)‖² ≤ ((2 * B_φ + 1)^d * ‖φ‖²) / (2π)^d`. -/
theorem tsum_norm_scalingG_shift_sq_le {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (u : EuclideanSpace ℝ (Fin d)) :
    ∑' m : Fin d → ℤ, ‖scalingG A h (u + (2 * Real.pi) • intVec m)‖ ^ 2 ≤
      (((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
          ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2) / (2 * Real.pi) ^ d :=
  (summable_norm_scalingG_shift_sq hAexp hAdet hpart hlaw u).tsum_le_of_sum_le
    (sum_norm_scalingG_shift_sq_le hAexp hAdet hpart hlaw u)

end PeriodizedBessel

/-! ### 3. Periodized Identity for `L_J(f)` -/

section FrameIdentityLemma

variable {d : ℕ}

/-- Invertibility of `Aᵀ.map ℝ` when `|det A| = 2`. -/
theorem det_transpose_map_intCast_ne_zero {A : Matrix (Fin d) (Fin d) ℤ}
    (hAdet : A.det.natAbs = 2) :
    (Aᵀ.map (Int.castRingHom ℝ)).det ≠ 0 :=
  det_map_intCast_ne_zero.mpr
    (by simpa only [Matrix.det_transpose] using Int.natAbs_ne_zero.mp (by omega : A.det.natAbs ≠ 0))

private def baseFrameTerm (A : Matrix (Fin d) (Fin d) ℤ) (h : (Fin d → ℤ) → ℂ)
    (g_L2 : L2Space d) (v : EuclideanSpace ℝ (Fin d)) (l : Fin d → ℤ) : ℂ :=
  (fourierL2 d g_L2) v *
    starRingEnd ℂ ((fourierL2 d g_L2) (v - (2 * Real.pi) • intVec l)) *
    scalingG A h (v - (2 * Real.pi) • intVec l) *
    starRingEnd ℂ (scalingG A h v)

private lemma aestronglyMeasurable_baseFrameTerm {A : Matrix (Fin d) (Fin d) ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hlaw : IsFiniteLawtonSolution A h) (g_L2 : L2Space d) (l : Fin d → ℤ) :
    AEStronglyMeasurable (fun v ↦ baseFrameTerm A h g_L2 v l) volume := by
  have hm1 : StronglyMeasurable (⇑(fourierL2 d g_L2) : EuclideanSpace ℝ (Fin d) → ℂ) :=
    Lp.stronglyMeasurable _
  have hm2 : StronglyMeasurable
      (fun v ↦ starRingEnd ℂ ((fourierL2 d g_L2) (v - (2 * Real.pi) • intVec l))) :=
    Complex.continuous_conj.comp_stronglyMeasurable
      (hm1.comp_measurable (continuous_id.sub continuous_const).measurable)
  have hm3 : Continuous (fun v ↦ scalingG A h (v - (2 * Real.pi) • intVec l)) :=
    (continuous_scalingG hAexp hlaw).comp (continuous_id.sub continuous_const)
  have hm4 : Continuous (fun v ↦ starRingEnd ℂ (scalingG A h v)) :=
    Complex.continuous_conj.comp (continuous_scalingG hAexp hlaw)
  exact (((hm1.mul hm2).mul hm3.stronglyMeasurable).mul
    hm4.stronglyMeasurable).aestronglyMeasurable

private lemma l0_frameIdentity_aux {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (g_L2 : L2Space d) :
    (∀ᵐ v ∂volume, Summable (fun l : Fin d → ℤ ↦ ‖baseFrameTerm A h g_L2 v l‖)) ∧
    Integrable (fun v ↦ ∑' l : Fin d → ℤ, ‖baseFrameTerm A h g_L2 v l‖) volume ∧
    (L0 hAexp hAdet hpart hlaw g_L2 : ℂ) =
      ((2 * Real.pi) ^ d : ℂ) * ∫ v : EuclideanSpace ℝ (Fin d),
        ∑' l : Fin d → ℤ, baseFrameTerm A h g_L2 v l := by
  have : DiscreteTopology (twoPiLattice d) := discreteTopology_twoPiLattice d
  have : IsZLattice ℝ (twoPiLattice d) := isZLattice_twoPiLattice d
  have : VAddInvariantMeasure (twoPiLattice d) (EuclideanSpace ℝ (Fin d)) volume :=
    vaddInvariant_twoPiLattice d
  have : Countable (twoPiLattice d) :=
    (Module.Free.chooseBasis ℤ (twoPiLattice d)).repr.toEquiv.countable_iff.mpr inferInstance
  have : MeasurableVAdd (twoPiLattice d) (EuclideanSpace ℝ (Fin d)) :=
    (inferInstance : MeasurableVAdd (twoPiLattice d).toAddSubgroup _)
  have hFD0 : IsAddFundamentalDomain (twoPiLattice d) (piCube d) volume := by
    rw [← shiftedPiCube_zero d]; exact isAddFundamentalDomain_shiftedPiCube d 0
  let C_φ : ℝ := ((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) *
    ‖scalingPhi hAexp hAdet hpart hlaw‖ ^ 2
  let M_φ : ℝ := C_φ / (2 * Real.pi) ^ d
  have hMφ_nn : 0 ≤ M_φ := div_nonneg (by dsimp only [C_φ]; positivity) (by positivity)
  let h_hat : EuclideanSpace ℝ (Fin d) → ℂ := ⇑(fourierL2 d g_L2)
  let g := scalingG A h
  have hh_sm : StronglyMeasurable h_hat := Lp.stronglyMeasurable _
  have hg_cont : Continuous g := continuous_scalingG hAexp hlaw
  have hh_mem : MemLp h_hat 2 volume := Lp.memLp _
  have hh_lint_lt : ∫⁻ v : EuclideanSpace ℝ (Fin d), ‖h_hat v‖ₑ ^ (2 : ℝ) < ⊤ := by
    have he := hh_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hh_mem.aestronglyMeasurable,
      eLpNorm', ENNReal.toReal_ofNat] at he
    have hr := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) he.ne
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hr
  have hh_shift_meas : ∀ m : Fin d → ℤ, AEMeasurable
      (fun u ↦ ‖h_hat (u + (2 * Real.pi) • intVec m)‖ₑ ^ (2 : ℝ))
      (volume.restrict (piCube d)) := fun m ↦
    (hh_sm.comp_measurable
      (continuous_id.add continuous_const).measurable).aestronglyMeasurable.eNorm.pow_const _
  have hh_fold_lint : ∫⁻ v : EuclideanSpace ℝ (Fin d), ‖h_hat v‖ₑ ^ (2 : ℝ) =
      ∫⁻ u in piCube d, ∑' m : Fin d → ℤ,
        ‖h_hat (u + (2 * Real.pi) • intVec m)‖ₑ ^ (2 : ℝ) := by
    rw [hFD0.lintegral_eq_tsum'', ← (twoPiLatticeEquiv d).tsum_eq]
    simp_rw [vadd_twoPiLatticeEquiv]; rw [lintegral_tsum hh_shift_meas]
  have hh_ae_summ : ∀ᵐ u ∂(volume.restrict (piCube d)),
      Summable (fun m : Fin d → ℤ ↦ ‖h_hat (u + (2 * Real.pi) • intVec m)‖ ^ 2) := by
    have hlt := hh_fold_lint ▸ hh_lint_lt
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hh_shift_meas) hlt.ne] with u hu
    have hcoe : ∑' m : Fin d → ℤ,
        (((‖h_hat (u + (2 * Real.pi) • intVec m)‖₊ ^ 2 : NNReal) : ℝ≥0∞)) ≠ ⊤ := by
      simpa only [eNorm_eq_nnNorm, ENNReal.rpow_two, ENNReal.coe_pow] using hu.ne
    simpa only [NNReal.coe_pow, coe_nnNorm] using ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hcoe
  let a : EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) → ℂ :=
    fun u m ↦ starRingEnd ℂ (h_hat (u + (2 * Real.pi) • intVec m)) *
      g (u + (2 * Real.pi) • intVec m)
  let P : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ ∑' m : Fin d → ℤ, a u m
  have ha_summ_norm : ∀ u : EuclideanSpace ℝ (Fin d),
      Summable (fun m : Fin d → ℤ ↦ ‖h_hat (u + (2 * Real.pi) • intVec m)‖ ^ 2) →
      Summable (fun m : Fin d → ℤ ↦ ‖a u m‖) ∧
      (∑' m : Fin d → ℤ, ‖a u m‖) ^ 2 ≤
        (∑' m : Fin d → ℤ, ‖h_hat (u + (2 * Real.pi) • intVec m)‖ ^ 2) * M_φ := fun u hu ↦ by
    have hg_summ := summable_norm_scalingG_shift_sq hAexp hAdet hpart hlaw u
    have hg_le : ∑' m : Fin d → ℤ, ‖g (u + (2 * Real.pi) • intVec m)‖ ^ 2 ≤ M_φ :=
      tsum_norm_scalingG_shift_sq_le hAexp hAdet hpart hlaw u
    have hs_norm : Summable (fun m : Fin d → ℤ ↦ ‖a u m‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
        dsimp only [a]; rw [norm_mul, Complex.norm_conj]
        nlinarith [sq_nonneg (‖h_hat (u + (2 * Real.pi) • intVec m)‖ -
          ‖g (u + (2 * Real.pi) • intVec m)‖)])
        ((hu.add hg_summ).mul_left (1 / 2))
    refine ⟨hs_norm, ?_⟩
    have hle_sqrt : ∑' m : Fin d → ℤ, ‖a u m‖ ≤
        Real.sqrt ((∑' m : Fin d → ℤ, ‖h_hat (u + (2 * Real.pi) • intVec m)‖ ^ 2) * M_φ) := by
      refine hs_norm.tsum_le_of_sum_le fun s ↦ Real.le_sqrt_of_sq_le ?_
      rw [show ∑ m ∈ s, ‖a u m‖ = ∑ m ∈ s, ‖h_hat (u + (2 * Real.pi) • intVec m)‖ *
          ‖g (u + (2 * Real.pi) • intVec m)‖ from Finset.sum_congr rfl fun m _ ↦ by simp [a]]
      exact (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans (mul_le_mul
        (hu.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        ((hg_summ.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans hg_le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))
    calc (∑' m : Fin d → ℤ, ‖a u m‖) ^ 2
        ≤ (Real.sqrt
            ((∑' m : Fin d → ℤ, ‖h_hat (u + (2 * Real.pi) • intVec m)‖ ^ 2) * M_φ)) ^ 2 :=
          pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hle_sqrt 2
      _ = (∑' m : Fin d → ℤ, ‖h_hat (u + (2 * Real.pi) • intVec m)‖ ^ 2) * M_φ :=
          Real.sq_sqrt (mul_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) hMφ_nn)
  have ha_sm : ∀ m : Fin d → ℤ,
      AEStronglyMeasurable (fun u ↦ a u m) (volume.restrict (piCube d)) :=
    fun m ↦ ((Complex.continuous_conj.comp_stronglyMeasurable (hh_sm.comp_measurable
      (continuous_id.add continuous_const).measurable)).mul
      (hg_cont.comp (continuous_id.add continuous_const)).stronglyMeasurable).aestronglyMeasurable
  have htsum_h2 : ∀ {u},
      Summable (fun m : Fin d → ℤ ↦ ‖h_hat (u + (2 * Real.pi) • intVec m)‖ ^ 2) →
      ∑' m : Fin d → ℤ, ‖h_hat (u + (2 * Real.pi) • intVec m)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∑' m : Fin d → ℤ, ‖h_hat (u + (2 * Real.pi) • intVec m)‖ ^ 2) :=
    fun hu ↦ by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hu]
      exact tsum_congr fun m ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two]
  have hP_memLp_FD : MemLp P 2 (fundamentalDomainMeasure (piCube d)) := by
    refine (memLp_fundamentalDomainMeasure_iff hFD0).mpr ?_
    have hP_sm : AEStronglyMeasurable P (volume.restrict (piCube d)) :=
      AEStronglyMeasurable.tsum ha_sm
    rw [memLp_iff, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hP_sm, eLpNorm',
      ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    refine (?_ : ∫⁻ u in piCube d, ‖P u‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal M_φ * ∫⁻ u in piCube d, ∑' m : Fin d → ℤ,
          ‖h_hat (u + (2 * Real.pi) • intVec m)‖ₑ ^ (2 : ℝ)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hh_fold_lint ▸ hh_lint_lt))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hh_ae_summ] with u hu
    obtain ⟨hs_n, hcs_le⟩ := ha_summ_norm u hu
    rw [show ‖P u‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖P u‖ ^ 2) by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two],
      htsum_h2 hu, ← ENNReal.ofReal_mul hMφ_nn, mul_comm M_φ]
    exact ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm hs_n) 2).trans hcs_le)
  have hinner_eq : ∀ l : Fin d → ℤ,
      ⟪g_L2, translateL2 (intVec l) (scalingPhi hAexp hAdet hpart hlaw)⟫_ℂ =
        ((2 * Real.pi) ^ d : ℂ) *
          fourierCoeffFD (twoPiLattice d) (piCube d) P (dualTwoPiEquiv d l) := fun l ↦ by
    rw [← (fourierL2 d).inner_map_map, fourierL2_translateL2, L2.inner_def]
    let integrand : EuclideanSpace ℝ (Fin d) → ℂ := fun v ↦
      Complex.exp (-Complex.I * (⟪intVec l, v⟫_ℝ : ℂ)) * (starRingEnd ℂ (h_hat v) * g v)
    have hae_v : (fun v ↦ ⟪(fourierL2 d g_L2) v,
          (modulateNegL2 (intVec l)
            (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw))) v⟫_ℂ) =ᵐ[volume]
        integrand := by
      filter_upwards [coeFn_modulateNegL2 (intVec l)
          (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)),
        coeFn_fourierL2_scalingPhi hAexp hAdet hpart hlaw] with v hvM hvG
      rw [RCLike.inner_apply, hvM, hvG,
        show (-(⟪v, intVec l⟫_ℝ : ℂ) * Complex.I) = -Complex.I * (⟪intVec l, v⟫_ℝ : ℂ) by
          rw [real_inner_comm]; ring]
      dsimp only [integrand, h_hat, g]; ring
    have hh_conj_mem : MemLp (fun v ↦ starRingEnd ℂ (h_hat v)) 2 volume :=
      hh_mem.norm.mono' (Complex.continuous_conj.comp_stronglyMeasurable hh_sm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ by rw [Complex.norm_conj])
    have hprod_int : Integrable (fun v ↦ starRingEnd ℂ (h_hat v) * g v) volume :=
      hh_conj_mem.integrable_mul (memLp_scalingG hAexp hAdet hpart hlaw)
    have hint_integrand : Integrable integrand volume :=
      hprod_int.norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hprod_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun v ↦ by
          dsimp only [integrand]; rw [norm_mul, norm_exp_neg_I_inner, one_mul])
    rw [integral_congr_ae hae_v, hFD0.integral_eq_tsum'' integrand hint_integrand,
      ← (twoPiLatticeEquiv d).tsum_eq,
      show (fun m : Fin d → ℤ ↦ ∫ u in piCube d, integrand ((twoPiLatticeEquiv d m) +ᵥ u)) =
          fun m : Fin d → ℤ ↦ ∫ u in piCube d,
            Complex.exp (-Complex.I * (⟪intVec l, u⟫_ℝ : ℂ)) * a u m from
        funext fun m ↦ setIntegral_congr_fun (measurableSet_piCube d) fun u _ ↦ by
          rw [vadd_twoPiLatticeEquiv]; simp only [integrand, exp_neg_I_inner_add_twoPi, a]]
    have hl_sum_ne_top : ∑' m : Fin d → ℤ, ∫⁻ u in piCube d,
          ‖Complex.exp (-Complex.I * (⟪intVec l, u⟫_ℝ : ℂ)) * a u m‖ₑ ≠ ⊤ := by
      rw [show (∑' m : Fin d → ℤ, ∫⁻ u in piCube d,
            ‖Complex.exp (-Complex.I * (⟪intVec l, u⟫_ℝ : ℂ)) * a u m‖ₑ) =
          ∫⁻ v : EuclideanSpace ℝ (Fin d), ‖integrand v‖ₑ by
        rw [hFD0.lintegral_eq_tsum'', ← (twoPiLatticeEquiv d).tsum_eq]
        refine tsum_congr fun m ↦ lintegral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only; rw [vadd_twoPiLatticeEquiv]
        simp only [integrand, exp_neg_I_inner_add_twoPi, a]]
      exact hint_integrand.hasFiniteIntegral.ne
    have hsm_term : ∀ m : Fin d → ℤ, AEStronglyMeasurable
        (fun u ↦ Complex.exp (-Complex.I * (⟪intVec l, u⟫_ℝ : ℂ)) * a u m)
        (volume.restrict (piCube d)) := fun m ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).mul (ha_sm m)
    have htsum_eq : (∫ u in piCube d, ∑' m : Fin d → ℤ,
          Complex.exp (-Complex.I * (⟪intVec l, u⟫_ℝ : ℂ)) * a u m) =
        ∫ u in piCube d,
          (Real.fourierChar (-⟪((dualTwoPiEquiv d l : ZLattice.dual (twoPiLattice d)) :
            EuclideanSpace ℝ (Fin d)), u⟫_ℝ) : ℂ) * P u := by
      refine setIntegral_congr_fun (measurableSet_piCube d) fun u _ ↦ ?_
      dsimp only [P]; rw [tsum_mul_left, fourierChar_neg_inner_dualTwoPiEquiv]
    rw [← integral_tsum hsm_term hl_sum_ne_top, htsum_eq,
      fourierCoeffFD_def, integral_fundamentalDomainMeasure, Complex.real_smul,
      show volume.real (piCube d) = (2 * Real.pi) ^ d by
        rw [← shiftedPiCube_zero d, volume_real_shiftedPiCube]]
    have hpow_ne : ((2 * Real.pi) ^ d : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi) ^ d ≠ 0)
    push_cast; field_simp [hpow_ne]
  have hL0_P : (L0 hAexp hAdet hpart hlaw g_L2 : ℂ) =
      ((2 * Real.pi) ^ d : ℂ) * ∫ u in piCube d, ((‖P u‖ ^ 2 : ℝ) : ℂ) := by
    have hreal : L0 hAexp hAdet hpart hlaw g_L2 =
        (2 * Real.pi) ^ d * ∫ u in piCube d, ‖P u‖ ^ 2 := by
      rw [L0_def]
      simp_rw [hinner_eq, norm_mul,
        show ‖((2 * Real.pi) ^ d : ℂ)‖ = (2 * Real.pi) ^ d by
          rw [show ((2 * Real.pi) ^ d : ℂ) = (((2 * Real.pi) ^ d : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)],
        mul_pow, tsum_mul_left,
        (dualTwoPiEquiv d).tsum_eq (fun κ : ZLattice.dual (twoPiLattice d) ↦
          ‖fourierCoeffFD (twoPiLattice d) (piCube d) P κ‖ ^ 2),
        tsum_norm_fourierCoeffFD_sq_eq (twoPiLattice d) hFD0 hP_memLp_FD,
        integral_fundamentalDomainMeasure, smul_eq_mul,
        show volume.real (piCube d) = (2 * Real.pi) ^ d by
          rw [← shiftedPiCube_zero d, volume_real_shiftedPiCube]]
      have hpow_ne : (2 * Real.pi) ^ d ≠ 0 := by positivity
      field_simp [hpow_ne]; ring
    rw [hreal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat,
      ← integral_complex_ofReal]
  let idxEquiv : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
    { toFun := fun q ↦ (q.1 - q.2, q.1), invFun := fun p ↦ (p.2, p.2 - p.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) rfl }
  have hP_sq_ae : (fun u ↦ ((‖P u‖ ^ 2 : ℝ) : ℂ)) =ᵐ[volume.restrict (piCube d)]
      fun u ↦ ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
        baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec q.1) q.2 := by
    filter_upwards [hh_ae_summ] with u hu
    obtain ⟨hs_n, _⟩ := ha_summ_norm u hu
    have hs_conj : Summable (fun n : Fin d → ℤ ↦ ‖starRingEnd ℂ (a u n)‖) := by
      simpa only [Complex.norm_conj] using hs_n
    rw [show ((‖P u‖ ^ 2 : ℝ) : ℂ) = P u * starRingEnd ℂ (P u) by
        rw [Complex.ofReal_pow, ← Complex.mul_conj'],
      show starRingEnd ℂ (P u) = ∑' n : Fin d → ℤ, starRingEnd ℂ (a u n) from Complex.conj_tsum _,
      tsum_mul_tsum_of_summable_norm hs_n hs_conj, ← idxEquiv.tsum_eq]
    refine tsum_congr fun ⟨n, l⟩ ↦ ?_
    dsimp only [idxEquiv, Equiv.coe_fn_mk, baseFrameTerm, a]
    rw [intVec_sub, smul_sub, add_sub_assoc, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  have hsm_q : ∀ q : (Fin d → ℤ) × (Fin d → ℤ), AEStronglyMeasurable
      (fun u ↦ baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec q.1) q.2)
      (volume.restrict (piCube d)) := fun q ↦
    (aestronglyMeasurable_baseFrameTerm hAexp hlaw g_L2 q.2).comp_quasiMeasurePreserving
      (measurePreserving_add_right volume ((2 * Real.pi) • intVec q.1)).quasiMeasurePreserving
      |>.restrict
  have hQ_lint_lt : ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
      ∫⁻ u in piCube d,
        ‖baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec q.1) q.2‖ₑ < ⊤ := by
    have hterm_sm : ∀ q : (Fin d → ℤ) × (Fin d → ℤ), AEMeasurable (fun u ↦
        ‖baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec q.1) q.2‖ₑ)
        (volume.restrict (piCube d)) := fun q ↦ (hsm_q q).eNorm
    rw [← lintegral_tsum hterm_sm]
    refine (?_ : ∫⁻ u in piCube d, ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
          ‖baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec q.1) q.2‖ₑ ≤
        ENNReal.ofReal M_φ * ∫⁻ u in piCube d, ∑' m : Fin d → ℤ,
          ‖h_hat (u + (2 * Real.pi) • intVec m)‖ₑ ^ (2 : ℝ)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hh_fold_lint ▸ hh_lint_lt))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hh_ae_summ] with u hu
    have htsum_eq : ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
          ‖baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec q.1) q.2‖ₑ =
        (∑' m : Fin d → ℤ, ‖a u m‖ₑ) * (∑' n : Fin d → ℤ, ‖a u n‖ₑ) := by
      symm
      rw [← ENNReal.tsum_mul_right]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [← tsum_prod, ← idxEquiv.tsum_eq]
      refine tsum_congr fun ⟨n, l⟩ ↦ ?_
      dsimp only [idxEquiv, Equiv.coe_fn_mk, baseFrameTerm, a, h_hat, g]
      rw [intVec_sub, smul_sub, add_sub_assoc]
      simp only [eNorm_mul, RCLike.eNorm_conj]; ring
    obtain ⟨hs_n, hcs_le⟩ := ha_summ_norm u hu
    have hsum_enorm : ∑' m : Fin d → ℤ, ‖a u m‖ₑ = ENNReal.ofReal (∑' m : Fin d → ℤ, ‖a u m‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs_n]
      exact tsum_congr fun m ↦ (ofReal_norm (a u m)).symm
    rw [htsum_eq, hsum_enorm, ← ENNReal.ofReal_mul (tsum_nonneg fun _ ↦ norm_nonneg _), ← sq,
      htsum_h2 hu, ← ENNReal.ofReal_mul hMφ_nn, mul_comm M_φ]
    exact ENNReal.ofReal_le_ofReal hcs_le
  have hQ_int : (∫ u in piCube d, ((‖P u‖ ^ 2 : ℝ) : ℂ)) =
      ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
        ∫ u in piCube d, baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec q.1) q.2 := by
    rw [integral_congr_ae hP_sq_ae, integral_tsum hsm_q hQ_lint_lt.ne]
  have hsumm_q_int : Summable (fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      ∫ u in piCube d, baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec q.1) q.2) := by
    have hle : ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
          ((‖∫ u in piCube d,
            baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec q.1) q.2‖₊ : NNReal) : ℝ≥0∞) ≠
        ⊤ :=
      ne_of_lt ((tsum_le_tsum fun q ↦ by
        simpa only [eNorm_eq_nnNorm] using eNorm_integral_le_lintegral_eNorm
          (fun u ↦ baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec q.1) q.2)).trans_lt
        hQ_lint_lt)
    exact Summable.of_norm
      (by simpa only [coe_nnNorm] using ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hle)
  have hl_lint_lt : ∑' l : Fin d → ℤ,
      ∫⁻ v : EuclideanSpace ℝ (Fin d), ‖baseFrameTerm A h g_L2 v l‖ₑ < ⊤ := by
    simp_rw [show ∀ l : Fin d → ℤ,
        (∫⁻ v : EuclideanSpace ℝ (Fin d), ‖baseFrameTerm A h g_L2 v l‖ₑ) =
          ∑' n : Fin d → ℤ,
            ∫⁻ u in piCube d, ‖baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec n) l‖ₑ from
      fun l ↦ by
        rw [hFD0.lintegral_eq_tsum'', ← (twoPiLatticeEquiv d).tsum_eq]
        simp_rw [vadd_twoPiLatticeEquiv]]
    rwa [← tsum_prod, ← (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).tsum_eq]
  have hfold_int_l : ∀ l : Fin d → ℤ,
      (∑' n : Fin d → ℤ,
        ∫ u in piCube d, baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec n) l) =
      ∫ v : EuclideanSpace ℝ (Fin d), baseFrameTerm A h g_L2 v l := fun l ↦ by
    have hint_l : Integrable (fun v ↦ baseFrameTerm A h g_L2 v l) volume :=
      ⟨aestronglyMeasurable_baseFrameTerm hAexp hlaw g_L2 l,
        (le_tsum (fun l' : Fin d → ℤ ↦
          ∫⁻ v : EuclideanSpace ℝ (Fin d), ‖baseFrameTerm A h g_L2 v l'‖ₑ) l).trans_lt hl_lint_lt⟩
    rw [hFD0.integral_eq_tsum'' _ hint_l, ← (twoPiLatticeEquiv d).tsum_eq]
    simp_rw [vadd_twoPiLatticeEquiv]
  have hsm_en : ∀ l : Fin d → ℤ, AEMeasurable (fun v ↦ ‖baseFrameTerm A h g_L2 v l‖ₑ) volume :=
    fun l ↦ (aestronglyMeasurable_baseFrameTerm hAexp hlaw g_L2 l).eNorm
  have hae_summ : ∀ᵐ v ∂volume, Summable (fun l : Fin d → ℤ ↦ ‖baseFrameTerm A h g_L2 v l‖) := by
    have hlt_sum : ∫⁻ v : EuclideanSpace ℝ (Fin d),
        ∑' l : Fin d → ℤ, ‖baseFrameTerm A h g_L2 v l‖ₑ < ⊤ := by
      rw [lintegral_tsum hsm_en]; exact hl_lint_lt
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hsm_en) hlt_sum.ne] with v hv
    have hcoe : (∑' l : Fin d → ℤ, ((‖baseFrameTerm A h g_L2 v l‖₊ : NNReal) : ℝ≥0∞)) ≠ ⊤ := by
      simpa only [eNorm_eq_nnNorm] using hv.ne
    simpa only [coe_nnNorm] using ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hcoe
  have hint_norm_tsum : Integrable
      (fun v ↦ ∑' l : Fin d → ℤ, ‖baseFrameTerm A h g_L2 v l‖) volume := by
    refine ⟨AEStronglyMeasurable.tsum fun l ↦
      (aestronglyMeasurable_baseFrameTerm hAexp hlaw g_L2 l).norm, ?_⟩
    change ∫⁻ v, ‖∑' l : Fin d → ℤ, ‖baseFrameTerm A h g_L2 v l‖‖ₑ < ⊤
    have hcongr : (fun v ↦ ‖∑' l : Fin d → ℤ, ‖baseFrameTerm A h g_L2 v l‖‖ₑ) =ᵐ[volume]
        fun v ↦ ∑' l : Fin d → ℤ, ‖baseFrameTerm A h g_L2 v l‖ₑ := by
      filter_upwards [hae_summ] with v hv
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hv]
      exact tsum_congr fun l ↦ ofReal_norm (baseFrameTerm A h g_L2 v l)
    rwa [lintegral_congr_ae hcongr, lintegral_tsum hsm_en]
  refine ⟨hae_summ, hint_norm_tsum, ?_⟩
  rw [hL0_P, hQ_int, ← (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).tsum_eq]
  have hsumm_comm : Summable (fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      ∫ u in piCube d, baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec q.2) q.1) :=
    (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).summable_iff.mpr hsumm_q_int
  change ((2 * Real.pi) ^ d : ℂ) *
      ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
        ∫ u in piCube d, baseFrameTerm A h g_L2 (u + (2 * Real.pi) • intVec q.2) q.1 = _
  rw [hsumm_comm.tsum_prod, tsum_congr hfold_int_l,
    ← integral_tsum (fun l ↦ aestronglyMeasurable_baseFrameTerm hAexp hlaw g_L2 l) hl_lint_lt.ne]

private lemma map_matEquiv_transpose_zpow_volume {A : Matrix (Fin d) (Fin d) ℤ}
    (hAdet : A.det.natAbs = 2) (J : ℤ) :
    Measure.map (⇑(matEquiv (Aᵀ.map (Int.castRingHom ℝ))
        (det_transpose_map_intCast_ne_zero hAdet) ^ J))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-J)) • volume := by
  let hAT := det_transpose_map_intCast_ne_zero hAdet
  let E_J := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) hAT ^ J
  have hdet_E : LinearMap.det (E_J.toLinearEquiv.toLinearMap) =
      (Aᵀ.map (Int.castRingHom ℝ)).det ^ J := det_toLinearMap_matEquiv_zpow _ hAT J
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (show LinearMap.det (E_J.toLinearEquiv.toLinearMap) ≠ 0 by
      rw [hdet_E]; exact zpow_ne_zero J hAT)
  have habs_AT : |(Aᵀ.map (Int.castRingHom ℝ)).det| = 2 := by
    have hm := RingHom.map_det (Int.castRingHom ℝ) Aᵀ
    rw [RingHom.mapMatrix_apply] at hm; rw [← hm, Matrix.det_transpose]
    rcases Int.natAbs_eq_iff.mp hAdet with h | h <;> simp [h]
  rwa [show |(LinearMap.det (E_J.toLinearEquiv.toLinearMap))⁻¹| = (2 : ℝ) ^ (-J) by
    rw [hdet_E, abs_inv, abs_zpow, habs_AT, ← zpow_neg]] at hmap

private lemma baseFrameTerm_dilate_ae {A : Matrix (Fin d) (Fin d) ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAdet : A.det.natAbs = 2) (J : ℤ) (f : L2Space d) :
    let E := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet)
    ∀ᵐ v ∂volume, ∀ l : Fin d → ℤ,
      baseFrameTerm A h ((dilateIntL2 A ^ (-J)) f) v l = ((2 : ℝ) ^ J : ℂ) *
        ((fourierL2 d f) ((E ^ J) v) *
          starRingEnd ℂ ((fourierL2 d f) ((E ^ J) v - (2 * Real.pi) • ((E ^ J) (intVec l)))) *
          scalingG A h ((E ^ (-J)) ((E ^ J) v) - (2 * Real.pi) • intVec l) *
          starRingEnd ℂ (scalingG A h ((E ^ (-J)) ((E ^ J) v)))) := by
  intro E
  let g_L2 := (dilateIntL2 A ^ (-J)) f
  have hfourier_eq : (⇑(fourierL2 d g_L2) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun v ↦ (Real.sqrt ((2 : ℝ) ^ J) : ℂ) * (fourierL2 d f) ((E ^ J) v) := by
    rw [show fourierL2 d g_L2 = (fourierConj (dilateIntL2 A) ^ (-J)) (fourierL2 d f) by
      dsimp only [g_L2]
      rw [← fourierConj_zpow, fourierConj_apply, LinearIsometryEquiv.symm_apply_apply]]
    have hmat_eq : Aᵀ.map (Int.castRingHom ℝ) = (A.map (Int.castRingHom ℝ))ᵀ := by ext i j; simp
    filter_upwards [coeFn_fourierConj_dilateIntL2_zpow hAdet (-J) f] with v hv
    rw [hv, ← Complex.ofReal_inv, show (Real.sqrt ((2 : ℝ) ^ (-J)))⁻¹ = Real.sqrt ((2 : ℝ) ^ J) by
      rw [zpow_neg, Real.sqrt_inv, inv_inv], neg_neg]
    dsimp only [E]; simp_rw [← hmat_eq]
  have hshift_ae : ∀ l : Fin d → ℤ,
      (fun v ↦ (fourierL2 d g_L2) (v - (2 * Real.pi) • intVec l)) =ᵐ[volume]
      fun v ↦ (Real.sqrt ((2 : ℝ) ^ J) : ℂ) *
        (fourierL2 d f) ((E ^ J) v - (2 * Real.pi) • ((E ^ J) (intVec l))) := fun l ↦ by
    filter_upwards [(measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
      ((2 * Real.pi) • intVec l)).quasiMeasurePreserving.ae_eq_comp hfourier_eq] with v hv
    dsimp only [Function.comp_apply] at hv; rw [hv, map_sub, map_smul]
  filter_upwards [hfourier_eq, ae_all_iff.mpr hshift_ae] with v hv hvl l
  dsimp only [baseFrameTerm]
  rw [hv, hvl l, map_mul, Complex.conj_ofReal, show (E ^ (-J)) ((E ^ J) v) = v by
    change (E ^ (-J) * E ^ J) v = v; rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl]
  have hsq2 : (Real.sqrt ((2 : ℝ) ^ J) : ℂ) * (Real.sqrt ((2 : ℝ) ^ J) : ℂ) =
      ((2 : ℝ) ^ J : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  rw [← hsq2]; ring

/-- **Integrability and a.e. summability for the scale-`J` frame identity**: the series norm
`t ↦ ∑' l, ‖f̂(t) conj(f̂(t - 2π (Aᵀ)^J l)) g((Aᵀ)^{-J} t - 2π l) conj(g((Aᵀ)^{-J} t))‖`
is integrable and a.e. summable on `ℝ^d`. -/
theorem integrable_frameIdentity_norm_tsum {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    let E := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet)
    (∀ᵐ t ∂volume, Summable (fun l : Fin d → ℤ ↦
      ‖(fourierL2 d f) t *
        starRingEnd ℂ ((fourierL2 d f) (t - (2 * Real.pi) • ((E ^ J) (intVec l)))) *
        scalingG A h ((E ^ (-J)) t - (2 * Real.pi) • intVec l) *
        starRingEnd ℂ (scalingG A h ((E ^ (-J)) t))‖)) ∧
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ∑' l : Fin d → ℤ,
      ‖(fourierL2 d f) t *
        starRingEnd ℂ ((fourierL2 d f) (t - (2 * Real.pi) • ((E ^ J) (intVec l)))) *
        scalingG A h ((E ^ (-J)) t - (2 * Real.pi) • intVec l) *
        starRingEnd ℂ (scalingG A h ((E ^ (-J)) t))‖) volume := by
  intro E
  let g_L2 := (dilateIntL2 A ^ (-J)) f
  obtain ⟨hae₀, hint₀, _⟩ := l0_frameIdentity_aux hAexp hAdet hpart hlaw g_L2
  have hae_rel := baseFrameTerm_dilate_ae (h := h) hAdet J f
  let T_J : EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) → ℂ := fun t l ↦
    (fourierL2 d f) t *
      starRingEnd ℂ ((fourierL2 d f) (t - (2 * Real.pi) • ((E ^ J) (intVec l)))) *
      scalingG A h ((E ^ (-J)) t - (2 * Real.pi) • intVec l) *
      starRingEnd ℂ (scalingG A h ((E ^ (-J)) t))
  let eM : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (E ^ J).toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map (⇑eM) volume = ENNReal.ofReal ((2 : ℝ) ^ (-J)) • volume :=
    map_matEquiv_transpose_zpow_volume hAdet J
  have hnorm_c : ‖((2 : ℝ) ^ J : ℂ)‖ = (2 : ℝ) ^ J := by
    rw [show ((2 : ℝ) ^ J : ℂ) = (((2 : ℝ) ^ J : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hae_v_summ : ∀ᵐ v ∂volume, Summable (fun l : Fin d → ℤ ↦ ‖T_J (eM v) l‖) := by
    filter_upwards [hae₀, hae_rel] with v hv0 hvr
    rw [show (fun l ↦ ‖baseFrameTerm A h g_L2 v l‖) = fun l ↦ (2 : ℝ) ^ J * ‖T_J (eM v) l‖ from
      funext fun l ↦ by
        change ‖baseFrameTerm A h g_L2 v l‖ = (2 : ℝ) ^ J * ‖T_J ((E ^ J) v) l‖
        rw [hvr l, norm_mul, hnorm_c]] at hv0
    exact (summable_mul_left_iff (by positivity : (2 : ℝ) ^ J ≠ 0)).mp hv0
  have hqmp_inv : QuasiMeasurePreserving (⇑eM.symm) volume volume := by
    refine ⟨eM.symm.measurable.aemeasurable, ?_⟩
    rw [show (⇑eM.symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = ⇑(E ^ (-J)) from
        funext fun x ↦ by change ((E ^ J).symm) x = (E ^ (-J)) x; rw [zpow_neg]; rfl,
      map_matEquiv_transpose_zpow_volume hAdet (-J)]
    exact Measure.smul_absolutelyContinuous
  have hint_v : Integrable (fun v ↦ ∑' l : Fin d → ℤ, ‖T_J (eM v) l‖) volume := by
    refine (hint₀.const_mul ((2 : ℝ) ^ (-J))).congr ?_
    filter_upwards [hae_rel] with v hvr
    rw [show (fun l ↦ ‖baseFrameTerm A h g_L2 v l‖) = fun l ↦ (2 : ℝ) ^ J * ‖T_J (eM v) l‖ from
        funext fun l ↦ by
          change ‖baseFrameTerm A h g_L2 v l‖ = (2 : ℝ) ^ J * ‖T_J ((E ^ J) v) l‖
          rw [hvr l, norm_mul, hnorm_c],
      tsum_mul_left, ← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  have hae_t_summ : ∀ᵐ t ∂volume, Summable (fun l : Fin d → ℤ ↦ ‖T_J t l‖) := by
    filter_upwards [hqmp_inv.ae hae_v_summ] with t ht
    simpa [eM] using ht
  refine ⟨hae_t_summ, ?_⟩
  have hne0 : ENNReal.ofReal ((2 : ℝ) ^ (-J)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  rwa [← integrable_smul_measure hne0 ENNReal.ofReal_ne_top, ← hmap,
    eM.measurableEmbedding.integrable_map_iff]

/-- **Scale-`J` frame identity (`scalingG` form)**: periodized Fourier-domain representation of
`L_J(f)` in terms of `scalingG A h`. -/
theorem LJ_eq_integral_tsum_scalingG {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    let E := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet)
    (LJ hAexp hAdet hpart hlaw J f : ℂ) =
      ((2 * Real.pi) ^ d : ℂ) * ∫ t : EuclideanSpace ℝ (Fin d), ∑' l : Fin d → ℤ,
        (fourierL2 d f) t *
          starRingEnd ℂ ((fourierL2 d f) (t - (2 * Real.pi) • ((E ^ J) (intVec l)))) *
          scalingG A h ((E ^ (-J)) t - (2 * Real.pi) • intVec l) *
          starRingEnd ℂ (scalingG A h ((E ^ (-J)) t)) := by
  intro E
  let g_L2 := (dilateIntL2 A ^ (-J)) f
  obtain ⟨_, _, hL0⟩ := l0_frameIdentity_aux hAexp hAdet hpart hlaw g_L2
  rw [LJ_eq_L0_adjoint hAexp hAdet hpart hlaw J f, hL0]
  congr 1
  let T_J : EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) → ℂ := fun t l ↦
    (fourierL2 d f) t *
      starRingEnd ℂ ((fourierL2 d f) (t - (2 * Real.pi) • ((E ^ J) (intVec l)))) *
      scalingG A h ((E ^ (-J)) t - (2 * Real.pi) • intVec l) *
      starRingEnd ℂ (scalingG A h ((E ^ (-J)) t))
  have hae_tsum : (fun v ↦ ∑' l : Fin d → ℤ, baseFrameTerm A h g_L2 v l) =ᵐ[volume]
      fun v ↦ ((2 : ℝ) ^ J : ℂ) * ∑' l : Fin d → ℤ, T_J ((E ^ J) v) l := by
    filter_upwards [baseFrameTerm_dilate_ae (h := h) hAdet J f] with v hvr
    rw [funext hvr, tsum_mul_left]
  let eM : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (E ^ J).toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map (⇑eM) volume = ENNReal.ofReal ((2 : ℝ) ^ (-J)) • volume :=
    map_matEquiv_transpose_zpow_volume hAdet J
  rw [integral_congr_ae hae_tsum, integral_const_mul]
  change ((2 : ℝ) ^ J : ℂ) * ∫ v, ∑' l : Fin d → ℤ, T_J (eM v) l = ∫ t, ∑' l : Fin d → ℤ, T_J t l
  rw [← eM.measurableEmbedding.integral_map (fun t ↦ ∑' l : Fin d → ℤ, T_J t l),
    hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
    ← mul_assoc,
    show ((2 : ℝ) ^ J : ℂ) * (((2 : ℝ) ^ (-J) : ℝ) : ℂ) = 1 by
      rw [show ((2 : ℝ) ^ J : ℂ) = (((2 : ℝ) ^ J : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero,
        Complex.ofReal_one],
    one_mul]

/-- **Scale-`J` frame identity (`fourierL2 scalingPhi` form)**: periodized Fourier-domain
representation of `L_J(f)` in terms of `fourierL2 d scalingPhi`. -/
theorem LJ_eq_integral_tsum_fourierPhi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    let E := matEquiv (Aᵀ.map (Int.castRingHom ℝ)) (det_transpose_map_intCast_ne_zero hAdet)
    (LJ hAexp hAdet hpart hlaw J f : ℂ) =
      ((2 * Real.pi) ^ d : ℂ) * ∫ t : EuclideanSpace ℝ (Fin d), ∑' l : Fin d → ℤ,
        (fourierL2 d f) t *
          starRingEnd ℂ ((fourierL2 d f) (t - (2 * Real.pi) • ((E ^ J) (intVec l)))) *
          (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw))
            ((E ^ (-J)) t - (2 * Real.pi) • intVec l) *
          starRingEnd ℂ ((fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) ((E ^ (-J)) t)) := by
  intro E
  rw [LJ_eq_integral_tsum_scalingG hAexp hAdet hpart hlaw J f]
  congr 1
  have hφ := coeFn_fourierL2_scalingPhi hAexp hAdet hpart hlaw
  have hqmp_E : QuasiMeasurePreserving (⇑(E ^ (-J))) volume volume := by
    refine ⟨(E ^ (-J)).continuous.measurable.aemeasurable, ?_⟩
    rw [map_matEquiv_transpose_zpow_volume hAdet (-J)]; exact Measure.smul_absolutelyContinuous
  have hae0 :
      (fun t ↦ (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw)) ((E ^ (-J)) t)) =ᵐ[volume]
      fun t ↦ scalingG A h ((E ^ (-J)) t) := hqmp_E.ae_eq_comp hφ
  have hae_l : ∀ l : Fin d → ℤ,
      (fun t ↦ (fourierL2 d (scalingPhi hAexp hAdet hpart hlaw))
        ((E ^ (-J)) t - (2 * Real.pi) • intVec l)) =ᵐ[volume]
      fun t ↦ scalingG A h ((E ^ (-J)) t - (2 * Real.pi) • intVec l) := fun l ↦
    ((measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
      ((2 * Real.pi) • intVec l)).quasiMeasurePreserving.comp hqmp_E).ae_eq_comp hφ
  refine integral_congr_ae ?_
  filter_upwards [hae0, ae_all_iff.mpr hae_l] with t ht0 htl
  exact tsum_congr fun l ↦ by rw [ht0, htl l]

end FrameIdentityLemma

end Papers.arxiv_1608_00208
