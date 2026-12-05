module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Kozitsky, M. P. Kozlovskii, O. A.
   Dobush, "A phase transition in a Curie-Weiss system with binary interactions",
   arXiv:1610.01845 (v4), https://arxiv.org/abs/1610.01845, DOI:
   https://doi.org/10.5488/CMP.23.23502. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_01845.LebesguePoisson
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Continuum Curie-Weiss Cell Partitions, Energy, and Partition Function

Formalization of the cubic cell partition, pair potential, stability condition, occupation numbers,
grand canonical partition function, Fourier transform, and single-cell weight series
representations in Sections 2.1 and 2.2 of Yu. V. Kozitsky, M. P. Kozlovskii, and O. A. Dobush,
*A phase transition in a Curie-Weiss system with binary interactions*
(`arXiv:1610.01845v4`, `Dobush_cor.tex`, lines 221–406).

## Main declarations

- **Cubic cells and partitions (`§2.1`)**:
  `Papers.arxiv_1610_01845.centeredHalfOpenCell`, `Papers.arxiv_1610_01845.CellPartition`,
  `Papers.arxiv_1610_01845.CellPartition.canonical`,
  `Papers.arxiv_1610_01845.CellPartition.cell`,
  `Papers.arxiv_1610_01845.CellPartition.region`,
  `Papers.arxiv_1610_01845.CellPartition.cellVol`.
- **Pair potential, energy, stability, and occupation numbers (`§2.1`)**:
  `Papers.arxiv_1610_01845.CellPartition.pairPotential`,
  `Papers.arxiv_1610_01845.CellPartition.configEnergy`,
  `Papers.arxiv_1610_01845.CellPartition.setIntegral_pairPotential_pos`,
  `Papers.arxiv_1610_01845.CellPartition.occupationNumber`,
  `Papers.arxiv_1610_01845.CellPartition.occupationVec`,
  `Papers.arxiv_1610_01845.CellPartition.sum_pairPotential_eq`.
- **Grand canonical partition function and Fourier/series representations (`§2.1–2.2`)**:
  `Papers.arxiv_1610_01845.cellOccupationWeight`,
  `Papers.arxiv_1610_01845.CellPartition.partitionFunction`,
  `Papers.arxiv_1610_01845.CellPartition.partitionFunction_eq_physical`,
  `Papers.arxiv_1610_01845.CellPartition.partitionFunction_eq_integral_occupationWeight`,
  `Papers.arxiv_1610_01845.kroneckerDelta_eq_integral`,
  `Papers.arxiv_1610_01845.CellPartition.cellCharFun`,
  `Papers.arxiv_1610_01845.CellPartition.cellCharFun_eq_exp`,
  `Papers.arxiv_1610_01845.CellPartition.singleCellWeight`,
  `Papers.arxiv_1610_01845.CellPartition.singleCellWeight_zero_p`,
  `Papers.arxiv_1610_01845.CellPartition.partitionFunction_eq_tsum`,
  `Papers.arxiv_1610_01845.CellPartition.partitionFunction_eq_tsum_singleCellWeight`,
  `Papers.arxiv_1610_01845.CellPartition.partitionFunction_eq_tsum_fourier`,
  `Papers.arxiv_1610_01845.exists_canonical_partitionFunction_pos`.

## Source correspondence

- `Dobush_cor.tex` (§2.1–2.2, lines 221–406):
  cells and partition, Eq. (2.2), Eq. (2.3), Eqs. (2.4)–(2.8), and Eqs. (2.9)–(2.12).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace WithLp
open TauCeti.Probability
open scoped ENNReal NNReal BigOperators Pointwise

namespace Papers.arxiv_1610_01845

/-! ### 1. Centered Cubic Cells and Cell Partitions -/

section CellsAndPartitions

/-- Centered half-open cubic cell `Δ = (-c/2, c/2]^d ⊂ ℝ^d`. -/
@[expose]
def centeredHalfOpenCell (d : ℕ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, -(c / 2) < x i ∧ x i ≤ c / 2}

/-- Defining equation for `centeredHalfOpenCell`. -/
theorem centeredHalfOpenCell_def (d : ℕ) (c : ℝ) :
    centeredHalfOpenCell d c =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, -(c / 2) < x i ∧ x i ≤ c / 2} := (rfl)

/-- Membership characterization for `centeredHalfOpenCell d c`. -/
@[simp, grind =] theorem mem_centeredHalfOpenCell {d : ℕ} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ centeredHalfOpenCell d c ↔ ∀ i, -(c / 2) < x i ∧ x i ≤ c / 2 := (Iff.rfl)

/-- The origin `0` belongs to `centeredHalfOpenCell d c` whenever `0 < c`. -/
theorem zero_mem_centeredHalfOpenCell {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ centeredHalfOpenCell d c := fun _ ↦ by
  simp only [PiLp.zero_apply]; constructor <;> linarith

/-- Measurability of `centeredHalfOpenCell d c`. -/
theorem measurableSet_centeredHalfOpenCell (d : ℕ) (c : ℝ) :
    MeasurableSet (centeredHalfOpenCell d c) := by
  rw [show centeredHalfOpenCell d c = (ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
    (Set.univ.pi fun _ ↦ Set.Ioc (-(c / 2)) (c / 2)) by ext x; simp]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)

/-- Boundedness of `centeredHalfOpenCell d c`. -/
theorem isBounded_centeredHalfOpenCell (d : ℕ) (c : ℝ) :
    IsBounded (centeredHalfOpenCell d c) := by
  have hsub : centeredHalfOpenCell d c ⊆
      (ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
        (Set.univ.pi fun _ ↦ Set.Icc (-(c / 2)) (c / 2)) := fun x hx i _ ↦
    ⟨(hx i).1.le, (hx i).2⟩
  exact ((PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).isBounded.subset hsub

/-- Exact Lebesgue volume of `centeredHalfOpenCell d c` for `0 ≤ c`: `ENNReal.ofReal (c ^ d)`. -/
@[simp, grind =] theorem volume_centeredHalfOpenCell {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    volume (centeredHalfOpenCell d c) = ENNReal.ofReal (c ^ d) := by
  rw [show centeredHalfOpenCell d c = (ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
    (Set.univ.pi fun _ ↦ Set.Ioc (-(c / 2)) (c / 2)) by ext x; simp,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ioc, sub_neg_eq_add, add_halves, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact (ENNReal.ofReal_pow hc d).symm

/-- Real Lebesgue volume `volume.real (centeredHalfOpenCell d c) = c ^ d` for `0 ≤ c`. -/
@[simp, grind =] theorem volume_real_centeredHalfOpenCell {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    volume.real (centeredHalfOpenCell d c) = c ^ d := by
  rw [measureReal_def, volume_centeredHalfOpenCell hc, ENNReal.toReal_ofReal (pow_nonneg hc d)]

/-- A partition of a bounded region `V ⊂ ℝ^d` into `N > 0` pairwise disjoint translates
`Δ_ℓ = centers ℓ +ᵥ (-c/2, c/2]^d` of side length `c > 0`. -/
@[ext]
structure CellPartition (d N : ℕ) (c : ℝ) where
  /-- Centers of the `N` congruent cubic cells. -/
  centers : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Positivity of the cell side length `c`. -/
  c_pos : 0 < c
  /-- Positivity of the number `N` of cells. -/
  N_pos : 0 < N
  /-- Pairwise disjointness of the `N` translated cells `centers ℓ +ᵥ centeredHalfOpenCell d c`. -/
  disjoint : Pairwise (Disjoint on fun ℓ ↦ centers ℓ +ᵥ centeredHalfOpenCell d c)

namespace CellPartition

/-- The `ℓ`-th cubic cell `Δ_ℓ = centers ℓ +ᵥ centeredHalfOpenCell d c`. -/
@[expose]
def cell {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (ℓ : Fin N) :
    Set (EuclideanSpace ℝ (Fin d)) := P.centers ℓ +ᵥ centeredHalfOpenCell d c
/-- Defining equation for `CellPartition.cell`. -/
theorem cell_def {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (ℓ : Fin N) :
    P.cell ℓ = P.centers ℓ +ᵥ centeredHalfOpenCell d c := (rfl)
/-- Pairwise disjointness of `P.cell`. -/
theorem cell_disjoint {d N : ℕ} {c : ℝ} (P : CellPartition d N c) :
    Pairwise (Disjoint on P.cell) := P.disjoint
/-- Measurability of each cell `P.cell ℓ`. -/
theorem measurableSet_cell {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (ℓ : Fin N) :
    MeasurableSet (P.cell ℓ) := (measurableSet_centeredHalfOpenCell d c).const_vadd (P.centers ℓ)
/-- Boundedness of each cell `P.cell ℓ`. -/
theorem isBounded_cell {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (ℓ : Fin N) :
    IsBounded (P.cell ℓ) := isBounded_vadd (P.centers ℓ) (isBounded_centeredHalfOpenCell d c)
/-- Exact Lebesgue volume of each cell `P.cell ℓ`. -/
@[simp, grind =] theorem volume_cell {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (ℓ : Fin N) :
    volume (P.cell ℓ) = ENNReal.ofReal (c ^ d) := by
  rw [cell_def, measure_vadd, volume_centeredHalfOpenCell P.c_pos.le]
/-- Real Lebesgue volume of each cell `P.cell ℓ`. -/
@[simp, grind =] theorem volume_real_cell {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (ℓ : Fin N) :
    volume.real (P.cell ℓ) = c ^ d := by
  rw [measureReal_def, P.volume_cell ℓ, ENNReal.toReal_ofReal (pow_nonneg P.c_pos.le d)]
/-- The finite cell volume `υ = c ^ d` of `P`. -/
@[expose]
def cellVol {d N : ℕ} {c : ℝ} (_P : CellPartition d N c) : ℝ := c ^ d
/-- Defining equation for `CellPartition.cellVol`. -/
theorem cellVol_def {d N : ℕ} {c : ℝ} (P : CellPartition d N c) : P.cellVol = c ^ d := (rfl)
/-- Positivity of `P.cellVol`. -/
theorem cellVol_pos {d N : ℕ} {c : ℝ} (P : CellPartition d N c) : 0 < P.cellVol :=
  pow_pos P.c_pos d
/-- The bounded region `V = ⋃ ℓ, Δ_ℓ` covered by the partition `P`. -/
@[expose]
def region {d N : ℕ} {c : ℝ} (P : CellPartition d N c) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ ℓ : Fin N, P.cell ℓ
/-- Defining equation for `CellPartition.region`. -/
theorem region_def {d N : ℕ} {c : ℝ} (P : CellPartition d N c) :
    P.region = ⋃ ℓ : Fin N, P.cell ℓ := (rfl)
/-- Membership characterization for `P.region`. -/
@[simp, grind =] theorem mem_region {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ P.region ↔ ∃ ℓ : Fin N, x ∈ P.cell ℓ := Set.mem_iUnion
/-- Every cell `P.cell ℓ` is a subset of `P.region`. -/
theorem cell_subset_region {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (ℓ : Fin N) :
    P.cell ℓ ⊆ P.region := Set.subset_iUnion P.cell ℓ
/-- Measurability of `P.region`. -/
theorem measurableSet_region {d N : ℕ} {c : ℝ} (P : CellPartition d N c) :
    MeasurableSet P.region := MeasurableSet.iUnion P.measurableSet_cell
/-- Boundedness of `P.region`. -/
theorem isBounded_region {d N : ℕ} {c : ℝ} (P : CellPartition d N c) :
    IsBounded P.region := Bornology.isBounded_iUnion.mpr P.isBounded_cell
/-- Exact Lebesgue volume of `P.region`: `ENNReal.ofReal ((N : ℝ) * c ^ d)`. -/
@[simp, grind =] theorem volume_region {d N : ℕ} {c : ℝ} (P : CellPartition d N c) :
    volume P.region = ENNReal.ofReal ((N : ℝ) * c ^ d) := by
  rw [region_def, measure_iUnion P.cell_disjoint P.measurableSet_cell, tsum_fintype]
  simp only [volume_cell, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
/-- Real Lebesgue volume `volume.real P.region = (N : ℝ) * c ^ d`. -/
@[simp, grind =] theorem volume_real_region {d N : ℕ} {c : ℝ} (P : CellPartition d N c) :
    volume.real P.region = (N : ℝ) * c ^ d := by
  have hc := P.c_pos.le
  rw [measureReal_def, P.volume_region, ENNReal.toReal_ofReal (by positivity)]
/-- `volume P.region ≠ ⊤`. -/
theorem volume_region_ne_top {d N : ℕ} {c : ℝ} (P : CellPartition d N c) :
    volume P.region ≠ ⊤ := by rw [P.volume_region]; exact ENNReal.ofReal_ne_top
/-- Every `x ∈ P.region` belongs to a unique cell `P.cell ℓ`. -/
theorem exists_unique_cell_of_mem_region {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.region) :
    ∃! ℓ : Fin N, x ∈ P.cell ℓ := by
  obtain ⟨ℓ, hℓ⟩ := P.mem_region.mp hx
  exact ⟨ℓ, hℓ, fun ℓ' hℓ' ↦ by_contra fun hne ↦ (P.cell_disjoint hne).le_bot ⟨hℓ', hℓ⟩⟩

/-- Canonical concrete instantiation of `CellPartition d N c` along the first coordinate axis for
positive `d, N : ℕ` and `0 < c`. -/
@[expose]
def canonical (d N : ℕ) [NeZero d] [NeZero N] {c : ℝ} (hc : 0 < c) : CellPartition d N c where
  centers ℓ := toLp 2 fun i : Fin d ↦ if i.1 = 0 then (ℓ : ℝ) * c else 0
  c_pos := hc
  N_pos := NeZero.pos N
  disjoint ℓ₁ ℓ₂ hne := by
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨u₁, hu₁, hx₁⟩ ⟨u₂, hu₂, hx₂⟩
    wlog hlt : (ℓ₁ : ℕ) < ℓ₂ generalizing ℓ₁ ℓ₂ u₁ u₂
    · exact this ℓ₂ ℓ₁ hne.symm u₂ hu₂ hx₂ u₁ hu₁ hx₁
        (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)
    let i₀ : Fin d := ⟨0, NeZero.pos d⟩
    have heq := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i₀) (hx₁.trans hx₂.symm)
    simp only [vadd_eq_add, PiLp.add_apply] at heq
    have h1 := hu₁ i₀; have h2 := hu₂ i₀
    have hle : ((ℓ₁ : ℕ) : ℝ) + 1 ≤ ((ℓ₂ : ℕ) : ℝ) := by exact_mod_cast hlt
    change (ℓ₁ : ℝ) * c + u₁ i₀ = (ℓ₂ : ℝ) * c + u₂ i₀ at heq; nlinarith

end CellPartition

end CellsAndPartitions

/-! ### 2. Pair Potential, Configuration Energy, Stability, and Occupation Numbers -/

section EnergyAndOccupation

namespace CellPartition

/-- Pair potential `Φ_N(x, y) = -J₁ / N + J₂ ∑_{ℓ=1}^N I_{Δ_ℓ}(x) I_{Δ_ℓ}(y)` (Eq. (2.2)). -/
@[expose]
def pairPotential {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (J₁ J₂ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(J₁ / (N : ℝ)) + J₂ * ∑ ℓ : Fin N,
    (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) x * (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) y
/-- Defining equation for `CellPartition.pairPotential`. -/
theorem pairPotential_def {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (J₁ J₂ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    P.pairPotential J₁ J₂ x y = -(J₁ / (N : ℝ)) + J₂ * ∑ ℓ : Fin N,
      (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) x *
        (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) y := (rfl)
/-- Symmetry of `P.pairPotential J₁ J₂`. -/
theorem pairPotential_comm {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (J₁ J₂ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    P.pairPotential J₁ J₂ x y = P.pairPotential J₁ J₂ y x := by
  simp only [pairPotential_def]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Joint measurability of `P.pairPotential J₁ J₂`. -/
@[fun_prop] theorem measurable_pairPotential {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (J₁ J₂ : ℝ) : Measurable (Function.uncurry (P.pairPotential J₁ J₂)) := by
  simp only [Function.uncurry_def, pairPotential_def]
  refine measurable_const.add
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun ℓ _ ↦ ?_))
  exact ((measurable_const (a := (1 : ℝ))).indicator (P.measurableSet_cell ℓ)
      |>.comp measurable_fst).mul
    ((measurable_const (a := (1 : ℝ))).indicator (P.measurableSet_cell ℓ) |>.comp measurable_snd)

/-- Simplified form of `P.pairPotential J₁ J₂ x y` when `x ∈ P.cell ℓ`. -/
theorem pairPotential_eq_of_mem_cell {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (J₁ J₂ : ℝ) {ℓ : Fin N} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.cell ℓ)
    (y : EuclideanSpace ℝ (Fin d)) :
    P.pairPotential J₁ J₂ x y = -(J₁ / (N : ℝ)) + (P.cell ℓ).indicator (fun _ ↦ J₂) y := by
  rw [pairPotential_def]
  have hsum : (∑ ℓ' : Fin N, (P.cell ℓ').indicator (fun _ ↦ (1 : ℝ)) x *
      (P.cell ℓ').indicator (fun _ ↦ (1 : ℝ)) y) =
      (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) y := by
    rw [Finset.sum_eq_single ℓ]
    · simp [hx]
    · intro ℓ' _ hne; have hx' : x ∉ P.cell ℓ' := fun h ↦ (P.cell_disjoint hne).le_bot ⟨h, hx⟩
      rw [Set.indicator_of_notMem hx', zero_mul]
    · simp
  rw [hsum]; by_cases hy : y ∈ P.cell ℓ <;> simp [hy]

/-- Exact integral of `P.pairPotential J₁ J₂ x ·` over `P.region` for `x ∈ P.region`:
`(J₂ - J₁) * c ^ d`. -/
theorem setIntegral_pairPotential {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (J₁ J₂ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.region) :
    ∫ y in P.region, P.pairPotential J₁ J₂ x y = (J₂ - J₁) * c ^ d := by
  obtain ⟨ℓ, hℓ⟩ := P.mem_region.mp hx
  have hcongr : ∫ y in P.region, P.pairPotential J₁ J₂ x y =
      ∫ y in P.region, -(J₁ / (N : ℝ)) + (P.cell ℓ).indicator (fun _ ↦ J₂) y :=
    setIntegral_congr_fun P.measurableSet_region fun y _ ↦
      P.pairPotential_eq_of_mem_cell J₁ J₂ hℓ y
  have : IsFiniteMeasure (volume.restrict P.region) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact P.volume_region_ne_top.lt_top⟩
  have hint1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ -(J₁ / (N : ℝ)))
      P.region volume := integrableOn_const (hs := P.volume_region_ne_top)
  have hint2 : IntegrableOn ((P.cell ℓ).indicator (fun _ ↦ J₂)) P.region volume :=
    (integrable_const J₂).indicator (P.measurableSet_cell ℓ)
  rw [hcongr, integral_add hint1 hint2, setIntegral_const, smul_eq_mul, P.volume_real_region,
    setIntegral_indicator (P.measurableSet_cell ℓ),
    Set.inter_eq_right.mpr (P.cell_subset_region ℓ), setIntegral_const, smul_eq_mul,
    P.volume_real_cell ℓ]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.N_pos.ne'; field_simp [hN]; ring

/-- **Stability condition** (Eq. (2.3)): when `J₁ < J₂`, the pair-potential integral over `P.region`
equals `(J₂ - J₁) * c ^ d` and is strictly positive for every `x ∈ P.region`. -/
theorem setIntegral_pairPotential_pos {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    {J₁ J₂ : ℝ} (hJ : J₁ < J₂) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.region) :
    ∫ y in P.region, P.pairPotential J₁ J₂ x y = (J₂ - J₁) * c ^ d ∧ 0 < (J₂ - J₁) * c ^ d :=
  ⟨P.setIntegral_pairPotential J₁ J₂ hx, mul_pos (sub_pos.mpr hJ) P.cellVol_pos⟩

/-- Occupation number `|γ_ℓ| = (γ.pts ∩ Δ_ℓ).ncard` of cell `ℓ` in configuration `γ`. -/
@[expose]
def occupationNumber {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (ℓ : Fin N)
    (γ : PointConfig (EuclideanSpace ℝ (Fin d))) : ℕ := windowCount (P.cell ℓ) γ
/-- Defining equation for `CellPartition.occupationNumber`. -/
theorem occupationNumber_def {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (ℓ : Fin N)
    (γ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    P.occupationNumber ℓ γ = windowCount (P.cell ℓ) γ := (rfl)
/-- Measurability of `P.occupationNumber ℓ`. -/
@[fun_prop] theorem measurable_occupationNumber {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (ℓ : Fin N) : Measurable (P.occupationNumber ℓ) :=
  measurable_windowCount_of_isBounded (P.isBounded_cell ℓ) (P.measurableSet_cell ℓ)

/-- Cell occupation sum formula (Eq. (2.6)): `|γ_ℓ| = ∑_{x ∈ γ ∩ V} I_{Δ_ℓ}(x)`. -/
theorem occupationNumber_eq_sum_indicator {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (ℓ : Fin N) (γ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    (P.occupationNumber ℓ γ : ℝ) =
      ∑ x ∈ γ.windowFinset P.isBounded_region, (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  have hsub : (γ.pts ∩ P.region) ∩ P.cell ℓ = γ.pts ∩ P.cell ℓ := by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr (P.cell_subset_region ℓ)]
  have hfilt : (↑((γ.windowFinset P.isBounded_region).filter (· ∈ P.cell ℓ)) :
      Set (EuclideanSpace ℝ (Fin d))) = ↑(γ.windowFinset P.isBounded_region) ∩ P.cell ℓ := by
    ext x; simp
  have hcard : P.occupationNumber ℓ γ =
      ((γ.windowFinset P.isBounded_region).filter (· ∈ P.cell ℓ)).card := by
    rw [occupationNumber_def, windowCount_apply, ← hsub, ← γ.coe_windowFinset P.isBounded_region,
      ← hfilt, Set.ncard_coe_finset]
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ P.cell ℓ <;> simp [hx]

/-- Sum of cell occupation numbers equals the total particle count `windowCount P.region γ`. -/
theorem sum_occupationNumber_eq_windowCount {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (γ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    ∑ ℓ : Fin N, P.occupationNumber ℓ γ = windowCount P.region γ := by
  rw [windowCount_apply, region_def, Set.inter_iUnion]
  have hdisj : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      fun ℓ ↦ γ.pts ∩ P.cell ℓ :=
    fun ℓ₁ _ ℓ₂ _ hne ↦ (P.cell_disjoint hne).mono Set.inter_subset_right Set.inter_subset_right
  have hbi : (⋃ ℓ : Fin N, γ.pts ∩ P.cell ℓ) =
      ⋃ ℓ ∈ (Finset.univ : Finset (Fin N)), γ.pts ∩ P.cell ℓ := by simp
  rw [hbi, γ.ncard_biUnion_inter hdisj fun ℓ _ ↦ P.isBounded_cell ℓ]
  simp only [occupationNumber_def, windowCount_apply]

/-- Occupation number of `tupleToConfig x` for an injective tuple `x`. -/
theorem occupationNumber_tupleToConfig_of_injective {d N n : ℕ} {c : ℝ}
    (P : CellPartition d N c) (ℓ : Fin N) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : Function.Injective x) :
    (P.occupationNumber ℓ (tupleToConfig x) : ℝ) =
      ∑ j : Fin n, (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) (x j) := by
  classical
  have himg : x '' (↑(Finset.univ.filter fun j : Fin n ↦ x j ∈ P.cell ℓ) : Set (Fin n)) =
      Set.range x ∩ P.cell ℓ := by
    ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_range]
    exact ⟨fun ⟨j, hj, hjy⟩ ↦ ⟨⟨j, hjy⟩, hjy ▸ hj⟩, fun ⟨⟨j, hjy⟩, hy⟩ ↦ ⟨j, hjy.symm ▸ hy, hjy⟩⟩
  have hcard : P.occupationNumber ℓ (tupleToConfig x) =
      (Finset.univ.filter fun j : Fin n ↦ x j ∈ P.cell ℓ).card := by
    rw [occupationNumber_def, windowCount_apply, pts_tupleToConfig, ← himg,
      Set.ncard_image_of_injective _ hx, Set.ncard_coe_finset]
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : x j ∈ P.cell ℓ <;> simp [hj]

/-- Occupation vector `ν(γ) = (|γ_1|, ..., |γ_N|) ∈ ℕ^N` (Eq. (2.8)). -/
@[expose]
def occupationVec {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (γ : PointConfig (EuclideanSpace ℝ (Fin d))) : Fin N → ℕ := fun ℓ ↦ P.occupationNumber ℓ γ
/-- Defining equation for `CellPartition.occupationVec`. -/
theorem occupationVec_def {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (γ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    P.occupationVec γ = fun ℓ ↦ P.occupationNumber ℓ γ := (rfl)
/-- Coordinate evaluation of `P.occupationVec γ`. -/
@[simp, grind =] theorem occupationVec_apply {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (γ : PointConfig (EuclideanSpace ℝ (Fin d))) (ℓ : Fin N) :
    P.occupationVec γ ℓ = P.occupationNumber ℓ γ := (rfl)
/-- Measurability of `P.occupationVec`. -/
@[fun_prop] theorem measurable_occupationVec {d N : ℕ} {c : ℝ} (P : CellPartition d N c) :
    Measurable P.occupationVec := Measurable.of_eval fun ℓ ↦ P.measurable_occupationNumber ℓ

/-- Total interaction energy `W_N(γ) = (1/2) ∑_{x, y ∈ γ ∩ V} Φ_N(x, y)` (Eq. (2.2)). -/
@[expose]
def configEnergy {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (J₁ J₂ : ℝ)
    (γ : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ γ.windowFinset P.isBounded_region,
    ∑ y ∈ γ.windowFinset P.isBounded_region, P.pairPotential J₁ J₂ x y
/-- Defining equation for `CellPartition.configEnergy`. -/
theorem configEnergy_def {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (J₁ J₂ : ℝ)
    (γ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    P.configEnergy J₁ J₂ γ = (1 / 2 : ℝ) * ∑ x ∈ γ.windowFinset P.isBounded_region,
      ∑ y ∈ γ.windowFinset P.isBounded_region, P.pairPotential J₁ J₂ x y := (rfl)

private lemma sum_sum_cell_indicator_sq {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (γ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    (∑ x ∈ γ.windowFinset P.isBounded_region, ∑ y ∈ γ.windowFinset P.isBounded_region,
        ∑ ℓ : Fin N, (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) x *
          (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) y) =
      ∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℝ) ^ 2 := by
  let S := γ.windowFinset P.isBounded_region
  calc (∑ x ∈ S, ∑ y ∈ S, ∑ ℓ : Fin N, (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) x *
          (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) y)
      = ∑ x ∈ S, ∑ ℓ : Fin N, ∑ y ∈ S, (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) x *
          (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) y :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ ℓ : Fin N, ∑ x ∈ S, ∑ y ∈ S, (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) x *
          (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) y := Finset.sum_comm
    _ = ∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun ℓ _ ↦ by
          rw [P.occupationNumber_eq_sum_indicator ℓ γ, sq, Finset.sum_mul_sum]

/-- Quadratic reduction of `∑_{x,y} Φ_N(x, y)` to cell occupation numbers. -/
theorem sum_pairPotential_eq {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (J₁ J₂ : ℝ)
    (γ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    (∑ x ∈ γ.windowFinset P.isBounded_region,
        ∑ y ∈ γ.windowFinset P.isBounded_region, P.pairPotential J₁ J₂ x y) =
      -(J₁ / (N : ℝ)) * (∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℝ)) ^ 2 +
        J₂ * ∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℝ) ^ 2 := by
  let S := γ.windowFinset P.isBounded_region
  have hcard : (S.card : ℝ) = ∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℝ) := by
    rw [γ.card_windowFinset_eq_ncard P.isBounded_region, ← windowCount_apply,
      ← P.sum_occupationNumber_eq_windowCount γ, Nat.cast_sum]
  simp_rw [pairPotential_def, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, P.sum_sum_cell_indicator_sq γ]
  rw [hcard]; ring

/-- Expression of `P.configEnergy J₁ J₂ γ` in terms of `P.occupationNumber`. -/
theorem configEnergy_eq_occupationNumber {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (J₁ J₂ : ℝ) (γ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    P.configEnergy J₁ J₂ γ =
      (1 / 2 : ℝ) * (-(J₁ / (N : ℝ)) * (∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℝ)) ^ 2 +
        J₂ * ∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℝ) ^ 2) := by
  rw [configEnergy_def, P.sum_pairPotential_eq]

/-- Measurability of `P.configEnergy J₁ J₂`. -/
@[fun_prop] theorem measurable_configEnergy {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (J₁ J₂ : ℝ) : Measurable (P.configEnergy J₁ J₂) := by
  rw [show P.configEnergy J₁ J₂ = fun γ ↦ (1 / 2 : ℝ) *
      (-(J₁ / (N : ℝ)) * (∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℝ)) ^ 2 +
        J₂ * ∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℝ) ^ 2) from
      funext (P.configEnergy_eq_occupationNumber J₁ J₂)]
  refine measurable_const.mul ((measurable_const.mul (Measurable.pow_const
    (Finset.measurable_sum Finset.univ fun ℓ _ ↦
      Measurable.of_discrete.comp (P.measurable_occupationNumber ℓ)) 2)).add
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun ℓ _ ↦
      Measurable.pow_const (Measurable.of_discrete.comp (P.measurable_occupationNumber ℓ)) 2)))

end CellPartition

end EnergyAndOccupation

/-! ### 3. Occupation Weight and Grand Canonical Partition Function -/

section PartitionFunction

/-- Cell occupation weight `F_N(ϱ, p, μ)` (Eq. (2.7) of the source paper). -/
@[expose]
def cellOccupationWeight (N : ℕ) (a : ℝ) (ϱ : Fin N → ℕ) (p μ : ℝ) : ℝ :=
  Real.exp ((p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2 +
    μ * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) - (a * p / 2) * ∑ ℓ : Fin N, (ϱ ℓ : ℝ) ^ 2)
/-- Defining equation for `cellOccupationWeight`. -/
theorem cellOccupationWeight_def (N : ℕ) (a : ℝ) (ϱ : Fin N → ℕ) (p μ : ℝ) :
    cellOccupationWeight N a ϱ p μ =
      Real.exp ((p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2 +
        μ * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) - (a * p / 2) * ∑ ℓ : Fin N, (ϱ ℓ : ℝ) ^ 2) := (rfl)
/-- Positivity of `cellOccupationWeight`. -/
theorem cellOccupationWeight_pos (N : ℕ) (a : ℝ) (ϱ : Fin N → ℕ) (p μ : ℝ) :
    0 < cellOccupationWeight N a ϱ p μ := Real.exp_pos _

/-- Uniform upper bound on `cellOccupationWeight N a ϱ p μ` for `1 < a` and `0 < p`. -/
theorem cellOccupationWeight_le_exp_of_one_lt {N : ℕ} (hN : 0 < N) {a p : ℝ} (ha : 1 < a)
    (hp : 0 < p) (μ : ℝ) (ϱ : Fin N → ℕ) :
    cellOccupationWeight N a ϱ p μ ≤ Real.exp ((N : ℝ) * μ ^ 2 / (2 * (a - 1) * p)) := by
  rw [cellOccupationWeight_def]; apply Real.exp_le_exp.mpr
  have hcs : (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2 ≤ (N : ℝ) * ∑ ℓ : Fin N, (ϱ ℓ : ℝ) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun ℓ ↦ (ϱ ℓ : ℝ))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hquad1 : (p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2 ≤
      (p / 2) * ∑ ℓ : Fin N, (ϱ ℓ : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by field_simp [hN_pos.ne'])
  have hquad2 (n : ℝ) : μ * n - ((a - 1) * p / 2) * n ^ 2 ≤ μ ^ 2 / (2 * (a - 1) * p) := by
    have hden : 0 < 2 * (a - 1) * p := by nlinarith
    have hsq : 0 ≤ ((a - 1) * p / 2) * (n - μ / ((a - 1) * p)) ^ 2 := by positivity
    have hid : μ ^ 2 / (2 * (a - 1) * p) - (μ * n - ((a - 1) * p / 2) * n ^ 2) =
        ((a - 1) * p / 2) * (n - μ / ((a - 1) * p)) ^ 2 := by field_simp [hden.ne']; ring
    linarith
  calc (p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2 +
        μ * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) - (a * p / 2) * ∑ ℓ : Fin N, (ϱ ℓ : ℝ) ^ 2
      ≤ (p / 2) * ∑ ℓ : Fin N, (ϱ ℓ : ℝ) ^ 2 + μ * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) -
          (a * p / 2) * ∑ ℓ : Fin N, (ϱ ℓ : ℝ) ^ 2 := by linarith
    _ = ∑ ℓ : Fin N, (μ * (ϱ ℓ : ℝ) - ((a - 1) * p / 2) * (ϱ ℓ : ℝ) ^ 2) := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    _ ≤ ∑ _ : Fin N, (μ ^ 2 / (2 * (a - 1) * p)) :=
        Finset.sum_le_sum fun ℓ _ ↦ hquad2 (ϱ ℓ : ℝ)
    _ = (N : ℝ) * μ ^ 2 / (2 * (a - 1) * p) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

namespace CellPartition

/-- The grand canonical partition function `Ξ_N(p, μ)` in region `P.region` (Eq. (2.5)). -/
@[expose]
def partitionFunction {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (a p μ : ℝ) : ℝ :=
  ∫ γ in {γ | γ.pts ⊆ P.region},
    Real.exp (μ * (windowCount P.region γ : ℝ) +
      (p / (2 * (N : ℝ))) * (windowCount P.region γ : ℝ) ^ 2 -
      (a * p / 2) * ∑ x ∈ γ.windowFinset P.isBounded_region,
        ∑ y ∈ γ.windowFinset P.isBounded_region,
          ∑ ℓ : Fin N, (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) x *
            (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) y)
    ∂(lebesguePoissonMeasure d)
/-- Defining equation for `CellPartition.partitionFunction`. -/
theorem partitionFunction_def {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (a p μ : ℝ) :
    P.partitionFunction a p μ =
      ∫ γ in {γ | γ.pts ⊆ P.region},
        Real.exp (μ * (windowCount P.region γ : ℝ) +
          (p / (2 * (N : ℝ))) * (windowCount P.region γ : ℝ) ^ 2 -
          (a * p / 2) * ∑ x ∈ γ.windowFinset P.isBounded_region,
            ∑ y ∈ γ.windowFinset P.isBounded_region,
              ∑ ℓ : Fin N, (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) x *
                (P.cell ℓ).indicator (fun _ ↦ (1 : ℝ)) y)
        ∂(lebesguePoissonMeasure d) := (rfl)

/-- Physical representation of `Ξ_N(p, μ)` with `p = β * J₁` and `a = J₂ / J₁`
(Eqs. (2.4)–(2.5)). -/
theorem partitionFunction_eq_physical {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    {J₁ : ℝ} (hJ₁ : 0 < J₁) (J₂ β μ : ℝ) :
    P.partitionFunction (J₂ / J₁) (β * J₁) μ =
      ∫ γ in {γ | γ.pts ⊆ P.region},
        Real.exp (μ * (windowCount P.region γ : ℝ) - β * P.configEnergy J₁ J₂ γ)
        ∂(lebesguePoissonMeasure d) := by
  refine setIntegral_congr_fun (measurableSet_pts_subset P.measurableSet_region) fun γ _ ↦ ?_
  rw [configEnergy_def]
  have hcard : (windowCount P.region γ : ℝ) = ((γ.windowFinset P.isBounded_region).card : ℝ) := by
    rw [windowCount_apply, γ.card_windowFinset_eq_ncard P.isBounded_region]
  have hconst : (∑ _ ∈ γ.windowFinset P.isBounded_region,
      ∑ _ ∈ γ.windowFinset P.isBounded_region, -(J₁ / (N : ℝ))) =
      -(J₁ / (N : ℝ)) * (windowCount P.region γ : ℝ) ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  simp_rw [pairPotential_def, Finset.sum_add_distrib, ← Finset.mul_sum, hconst]
  congr 1; field_simp [hJ₁.ne']; ring

/-- Occupation-weight integral `Ξ_N(p, μ) = ∫_{Γ_V} F_N(ν(γ), p, μ) λ(dγ)` (Eq. (2.8)). -/
theorem partitionFunction_eq_integral_occupationWeight {d N : ℕ} {c : ℝ}
    (P : CellPartition d N c) (a p μ : ℝ) :
    P.partitionFunction a p μ =
      ∫ γ in {γ | γ.pts ⊆ P.region}, cellOccupationWeight N a (P.occupationVec γ) p μ
        ∂(lebesguePoissonMeasure d) := by
  refine setIntegral_congr_fun (measurableSet_pts_subset P.measurableSet_region) fun γ _ ↦ ?_
  rw [cellOccupationWeight_def, P.sum_sum_cell_indicator_sq γ,
    show (windowCount P.region γ : ℝ) = ∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℝ) by
      rw [← P.sum_occupationNumber_eq_windowCount γ, Nat.cast_sum]]
  simp only [occupationVec_apply]; congr 1; ring

/-- Integrability of `γ ↦ cellOccupationWeight N a (P.occupationVec γ) p μ` on
`{γ | γ.pts ⊆ P.region}` for `a > 1` and `p > 0`. -/
theorem integrableOn_cellOccupationWeight {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ) :
    IntegrableOn (fun γ ↦ cellOccupationWeight N a (P.occupationVec γ) p μ)
      {γ | γ.pts ⊆ P.region} (lebesguePoissonMeasure d) := by
  have hm : Measurable fun γ ↦ cellOccupationWeight N a (P.occupationVec γ) p μ := by
    simp only [cellOccupationWeight_def]
    refine Real.measurable_exp.comp (((measurable_const.mul (Measurable.pow_const
      (Finset.measurable_sum Finset.univ fun ℓ _ ↦
        Measurable.of_discrete.comp (P.measurable_occupationNumber ℓ)) 2)).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun ℓ _ ↦
        Measurable.of_discrete.comp (P.measurable_occupationNumber ℓ)))).sub
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun ℓ _ ↦
        Measurable.pow_const
          (Measurable.of_discrete.comp (P.measurable_occupationNumber ℓ)) 2)))
  refine integrableOn_lebesguePoissonMeasure_subset_of_bound P.isBounded_region
    P.measurableSet_region hm.aestronglyMeasurable
    (C := Real.exp ((N : ℝ) * μ ^ 2 / (2 * (a - 1) * p))) fun γ _ ↦ ?_
  rw [Real.norm_of_nonneg (cellOccupationWeight_pos _ _ _ _ _).le]
  exact cellOccupationWeight_le_exp_of_one_lt P.N_pos ha hp μ (P.occupationVec γ)

end CellPartition

end PartitionFunction

/-! ### 4. Fourier Representation, Characteristic Function, and Series Formulas -/

section FourierAndSeries

/-- Fourier integral representation of the Kronecker delta on `ℕ`:
`∫_0^1 exp(2πi t (n - m)) dt = δ_{n, m}`. -/
theorem kroneckerDelta_eq_integral (n m : ℕ) :
    ∫ t in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) - m)) =
      if n = m then (1 : ℂ) else 0 := by
  by_cases h : n = m
  · subst h; simp
  · let k : ℤ := (n : ℤ) - m
    have hk_ne : k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, or_self, false_or]; exact hk_ne
    let F : ℝ → ℂ := fun t ↦ Complex.exp (c * (t : ℂ)) / c
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) - m))) t := by
      intro t _
      have hinner : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have heq : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) - m)) =
          Complex.exp (c * (t : ℂ)) := by
        congr 1; simp only [c, k, Int.cast_sub, Int.cast_natCast]; ring
      rw [heq]; convert (hinner.cexp).div_const c using 1; field_simp [hc_ne]
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) - m)))
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp c = 1 := by
      simp only [c, show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [F, h1, h]

/-- `N`-dimensional Fourier Kronecker delta on `[0, 1]^N`. -/
theorem kroneckerDelta_eq_setIntegral_pi {N : ℕ} (ϱ σ : Fin N → ℕ) :
    ∫ t : Fin N → ℝ in Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1),
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ ℓ : Fin N, ((ϱ ℓ : ℂ) - (σ ℓ : ℂ)) * (t ℓ : ℂ)) =
      if ϱ = σ then (1 : ℂ) else 0 := by
  have hprod : (fun t : Fin N → ℝ ↦ Complex.exp (2 * Real.pi * Complex.I *
      ∑ ℓ : Fin N, ((ϱ ℓ : ℂ) - (σ ℓ : ℂ)) * (t ℓ : ℂ))) =
      fun t ↦ ∏ ℓ : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (t ℓ : ℂ) * ((ϱ ℓ : ℂ) - (σ ℓ : ℂ))) := by
    ext t; rw [Finset.mul_sum, Complex.exp_sum]; exact Finset.prod_congr rfl fun ℓ _ ↦ by ring_nf
  rw [hprod, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (E := fun _ : Fin N ↦ ℝ)
      (fun ℓ t ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((ϱ ℓ : ℂ) - (σ ℓ : ℂ))))]
  have h1d (ℓ : Fin N) :
      ∫ t in Set.Icc (0 : ℝ) 1,
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((ϱ ℓ : ℂ) - (σ ℓ : ℂ))) =
        if ϱ ℓ = σ ℓ then (1 : ℂ) else 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact kroneckerDelta_eq_integral (ϱ ℓ) (σ ℓ)
  simp_rw [h1d]
  by_cases h : ϱ = σ
  · subst h; simp
  · simp only [h, ↓reduceIte]; obtain ⟨ℓ₀, hℓ₀⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by simp [hℓ₀])

namespace CellPartition

/-- The cell characteristic function `R_N(t₁, ..., t_N)` (Eq. (2.10) of the source paper). -/
@[expose]
def cellCharFun {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (t : Fin N → ℝ) : ℂ :=
  ∫ γ in {γ | γ.pts ⊆ P.region},
    Complex.exp (-2 * Real.pi * Complex.I *
      ∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℂ) * (t ℓ : ℂ))
    ∂(lebesguePoissonMeasure d)
/-- Defining equation for `CellPartition.cellCharFun`. -/
theorem cellCharFun_def {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (t : Fin N → ℝ) :
    P.cellCharFun t =
      ∫ γ in {γ | γ.pts ⊆ P.region},
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℂ) * (t ℓ : ℂ))
        ∂(lebesguePoissonMeasure d) := (rfl)

/-- Closed-form exponential formula for `R_N(t)` (Eq. (2.10)):
`R_N(t) = exp(υ ∑_{ℓ=1}^N exp(-2πi t_ℓ))`. -/
theorem cellCharFun_eq_exp {d N : ℕ} [NeZero d] {c : ℝ} (P : CellPartition d N c)
    (t : Fin N → ℝ) :
    P.cellCharFun t =
      Complex.exp ((P.cellVol : ℂ) *
        ∑ ℓ : Fin N, Complex.exp (-2 * Real.pi * Complex.I * (t ℓ : ℂ))) := by
  rw [cellCharFun_def]
  let G : PointConfig (EuclideanSpace ℝ (Fin d)) → ℂ := fun γ ↦
    Complex.exp (-2 * Real.pi * Complex.I *
      ∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℂ) * (t ℓ : ℂ))
  have hGm : Measurable G := Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun ℓ _ ↦
      ((Complex.continuous_ofReal.measurable.comp (Measurable.of_discrete.comp
        (P.measurable_occupationNumber ℓ))).mul measurable_const)))
  have hGint : IntegrableOn G {γ | γ.pts ⊆ P.region} (lebesguePoissonMeasure d) := by
    refine integrableOn_lebesguePoissonMeasure_subset_of_bound P.isBounded_region
      P.measurableSet_region hGm.aestronglyMeasurable (C := 1) fun γ _ ↦ ?_
    have hre : (-2 * Real.pi * Complex.I *
        ∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℂ) * (t ℓ : ℂ)) =
        ((-2 * Real.pi * ∑ ℓ : Fin N, (P.occupationNumber ℓ γ : ℝ) * t ℓ : ℝ) : ℂ) *
          Complex.I := by push_cast; ring
    dsimp only [G]; rw [hre, Complex.norm_exp_ofReal_mul_I]
  rw [integral_lebesguePoissonMeasure_subset_eq_tsum P.measurableSet_region hGint]
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦
    Complex.exp (-2 * Real.pi * Complex.I *
      ∑ ℓ : Fin N, ((P.cell ℓ).indicator (fun _ ↦ (1 : ℂ)) y) * (t ℓ : ℂ))
  have hterm (n : ℕ) :
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d) in Set.univ.pi (fun _ ↦ P.region),
        G (tupleToConfig x) ∂Measure.pi (fun _ ↦ volume) = (∫ y in P.region, g y ∂volume) ^ n := by
    have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦
          (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
            (Set.univ.pi fun _ ↦ P.region),
        G (tupleToConfig x) = ∏ j : Fin n, g (x j) := by
      filter_upwards [ae_restrict_of_ae (ae_injective_measure_pi (d := d) n)] with x hx
      dsimp only [G, g]; rw [← Complex.exp_sum]; congr 1
      have hsum : (∑ ℓ : Fin N, (P.occupationNumber ℓ (tupleToConfig x) : ℂ) * (t ℓ : ℂ)) =
          ∑ j : Fin n, ∑ ℓ : Fin N,
            (P.cell ℓ).indicator (fun _ ↦ (1 : ℂ)) (x j) * (t ℓ : ℂ) := by
        have hocc (ℓ : Fin N) : (P.occupationNumber ℓ (tupleToConfig x) : ℂ) =
            ∑ j : Fin n, (P.cell ℓ).indicator (fun _ ↦ (1 : ℂ)) (x j) := by
          have hc := congrArg Complex.ofReal (P.occupationNumber_tupleToConfig_of_injective ℓ hx)
          simp only [Complex.ofReal_sum, Complex.ofReal_natCast] at hc
          rw [hc]; exact Finset.sum_congr rfl fun j _ ↦ by
            by_cases hj : x j ∈ P.cell ℓ <;> simp [hj]
        simp_rw [hocc, Finset.sum_mul]; exact Finset.sum_comm
      rw [hsum, Finset.mul_sum]
    rw [integral_congr_ae hae, Measure.restrict_pi_pi, integral_fintype_prod_eq_pow,
      Fintype.card_fin]
  simp_rw [hterm]
  have hint1 : ∫ y in P.region, g y ∂volume =
      (P.cellVol : ℂ) * ∑ ℓ : Fin N, Complex.exp (-2 * Real.pi * Complex.I * (t ℓ : ℂ)) := by
    have hgi (ℓ : Fin N) : IntegrableOn g (P.cell ℓ) volume := by
      have : IsFiniteMeasure (volume.restrict (P.cell ℓ)) := ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, P.volume_cell ℓ]
        exact ENNReal.ofReal_lt_top⟩
      have hgm : Measurable g := Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun ℓ' _ ↦
          (measurable_const.indicator (P.measurableSet_cell ℓ')).mul measurable_const))
      refine Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
      have hsum_eq : (∑ ℓ' : Fin N, (P.cell ℓ').indicator (fun _ ↦ (1 : ℂ)) y * (t ℓ' : ℂ)) =
          ((∑ ℓ' : Fin N, (P.cell ℓ').indicator (fun _ ↦ (1 : ℝ)) y * t ℓ' : ℝ) : ℂ) := by
        push_cast; exact Finset.sum_congr rfl fun ℓ' _ ↦ by
          by_cases hy : y ∈ P.cell ℓ' <;> simp [hy]
      dsimp only [g]; rw [hsum_eq, show (-2 * Real.pi * Complex.I *
          (↑(∑ ℓ', (P.cell ℓ').indicator (fun _ ↦ (1 : ℝ)) y * t ℓ') : ℂ)) =
          ((-2 * Real.pi * ∑ ℓ', (P.cell ℓ').indicator (fun _ ↦ (1 : ℝ)) y * t ℓ' : ℝ) : ℂ) *
            Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [region_def, integral_iUnion_fintype P.measurableSet_cell P.cell_disjoint hgi]
    have hcell (ℓ : Fin N) : ∫ y in P.cell ℓ, g y ∂volume =
        (P.cellVol : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (t ℓ : ℂ)) := by
      have hcongr : ∫ y in P.cell ℓ, g y ∂volume =
          ∫ _ in P.cell ℓ, Complex.exp (-2 * Real.pi * Complex.I * (t ℓ : ℂ)) ∂volume := by
        refine setIntegral_congr_fun (P.measurableSet_cell ℓ) fun y hy ↦ ?_
        dsimp only [g]; congr 2; rw [Finset.sum_eq_single ℓ]
        · simp [hy]
        · intro ℓ' _ hne
          have hy' : y ∉ P.cell ℓ' := fun h ↦ (P.cell_disjoint hne).le_bot ⟨h, hy⟩
          rw [Set.indicator_of_notMem hy', zero_mul]
        · simp
      rw [hcongr, setIntegral_const, Complex.real_smul, P.volume_real_cell ℓ, P.cellVol_def]
    simp_rw [hcell, ← Finset.mul_sum]
  rw [hint1]
  have hs := (NormedSpace.expSeries_div_hasSum_exp
    ((P.cellVol : ℂ) * ∑ ℓ : Fin N, Complex.exp (-2 * Real.pi * Complex.I * (t ℓ : ℂ)))).tsum_eq
  rw [← Complex.exp_eq_exp_ℂ] at hs; rw [← hs]
  refine tsum_congr fun n ↦ ?_; rw [Complex.real_smul, div_eq_inv_mul]; simp

private lemma integral_fourier_exp_exp_neg (v : ℂ) (k : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
        Complex.exp (v * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))) =
      v ^ k / (k.factorial : ℂ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  let F : ℕ → ℝ → ℂ := fun m t ↦
    (v ^ m / (m.factorial : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((k : ℂ) - m))
  have hpt (t : ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
        Complex.exp (v * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))) =
      ∑' m : ℕ, F m t := by
    have hser := (NormedSpace.expSeries_div_hasSum_exp
      (v * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)))).tsum_eq
    rw [← Complex.exp_eq_exp_ℂ] at hser; rw [← hser, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_; dsimp only [F]; rw [mul_pow, ← Complex.exp_nat_mul]
    rw [show Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
        (v ^ m * Complex.exp (↑m * (-2 * Real.pi * Complex.I * (t : ℂ))) / (m.factorial : ℂ)) =
        (v ^ m / (m.factorial : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
            Complex.exp (↑m * (-2 * Real.pi * Complex.I * (t : ℂ)))) by ring,
      ← Complex.exp_add]; congr 2; ring
  simp_rw [hpt]
  have hF_int (m : ℕ) : Integrable (F m) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    Continuous.integrableOn_Ioc (f := F m) (by fun_prop)
  have hF_norm (m : ℕ) : ∫ t in Set.Ioc (0 : ℝ) 1, ‖F m t‖ = ‖v‖ ^ m / (m.factorial : ℝ) := by
    have hpt_n (t : ℝ) : ‖F m t‖ = ‖v‖ ^ m / (m.factorial : ℝ) := by
      dsimp only [F]; rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast,
        show (2 * Real.pi * Complex.I * (t : ℂ) * ((k : ℂ) - m)) =
          ((2 * Real.pi * t * ((k : ℝ) - m) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simp_rw [hpt_n, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one,
      sub_zero, one_mul]
  have hF_sum : Summable fun m : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖F m t‖ := by
    simp_rw [hF_norm]; exact Real.summable_pow_div_factorial ‖v‖
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm (m : ℕ) :
      ∫ t in Set.Ioc (0 : ℝ) 1, F m t = if m = k then v ^ k / (k.factorial : ℂ) else 0 := by
    dsimp only [F]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      kroneckerDelta_eq_integral k m]
    by_cases h : m = k
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm, tsum_ite_eq]

/-- The `[0, 1]^N` Fourier coefficient of `P.cellCharFun` at `ϱ` is `∏ ℓ, υ^(ϱ ℓ) / (ϱ ℓ)!`. -/
theorem integral_fourier_cellCharFun {d N : ℕ} [NeZero d] {c : ℝ}
    (P : CellPartition d N c) (ϱ : Fin N → ℕ) :
    ∫ t : Fin N → ℝ in Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1),
      Complex.exp (2 * Real.pi * Complex.I * ∑ ℓ : Fin N, (ϱ ℓ : ℂ) * (t ℓ : ℂ)) *
        P.cellCharFun t =
      ∏ ℓ : Fin N, ((P.cellVol : ℂ) ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℂ)) := by
  have heq : (fun t : Fin N → ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ∑ ℓ : Fin N, (ϱ ℓ : ℂ) * (t ℓ : ℂ)) *
        P.cellCharFun t) =
      fun t ↦ ∏ ℓ : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (ϱ ℓ : ℂ) * (t ℓ : ℂ)) *
          Complex.exp ((P.cellVol : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (t ℓ : ℂ))) := by
    ext t; rw [P.cellCharFun_eq_exp t, Finset.mul_sum, Finset.mul_sum, Complex.exp_sum,
      Complex.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ℓ _ ↦ by ring_nf
  rw [heq, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (E := fun _ : Fin N ↦ ℝ)
      (fun ℓ t ↦ Complex.exp (2 * Real.pi * Complex.I * (ϱ ℓ : ℂ) * (t : ℂ)) *
        Complex.exp ((P.cellVol : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))))]
  exact Finset.prod_congr rfl fun ℓ _ ↦ integral_fourier_exp_exp_neg (P.cellVol : ℂ) (ϱ ℓ)

/-- Single-cell weight `π(n, μ) = (υ^n / n!) exp(μ n - (1/2) a p n^2)` (Eq. (2.12)). -/
@[expose]
def singleCellWeight {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (a p μ : ℝ) (n : ℕ) : ℝ :=
  (P.cellVol ^ n / (n.factorial : ℝ)) * Real.exp (μ * (n : ℝ) - (1 / 2 : ℝ) * a * p * (n : ℝ) ^ 2)
/-- Defining equation for `CellPartition.singleCellWeight`. -/
theorem singleCellWeight_def {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (a p μ : ℝ) (n : ℕ) :
    P.singleCellWeight a p μ n = (P.cellVol ^ n / (n.factorial : ℝ)) *
      Real.exp (μ * (n : ℝ) - (1 / 2 : ℝ) * a * p * (n : ℝ) ^ 2) := (rfl)
/-- Positivity of `P.singleCellWeight a p μ n`. -/
theorem singleCellWeight_pos {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (a p μ : ℝ) (n : ℕ) :
    0 < P.singleCellWeight a p μ n :=
  mul_pos (div_pos (pow_pos P.cellVol_pos n) (Nat.cast_pos.mpr (Nat.factorial_pos n)))
    (Real.exp_pos _)

/-- At `p = 0`, `π(n, μ)` reduces to the unnormalized Poisson weight `(υ e^μ)^n / n!`
(`Dobush_cor.tex`, lines 401–403). -/
theorem singleCellWeight_zero_p {d N : ℕ} {c : ℝ} (P : CellPartition d N c) (a μ : ℝ) (n : ℕ) :
    P.singleCellWeight a 0 μ n = (P.cellVol * Real.exp μ) ^ n / (n.factorial : ℝ) := by
  rw [singleCellWeight_def, mul_zero, zero_mul, sub_zero, mul_comm μ (n : ℝ), Real.exp_nat_mul,
    mul_pow, div_mul_eq_mul_div]

/-- At `p = 0`, normalizing `P.singleCellWeight a 0 μ n` gives the Poisson probability mass
with parameter `υ * exp μ`. -/
theorem singleCellWeight_zero_p_eq_poissonMeasure {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (a μ : ℝ) (n : ℕ) :
    Real.exp (-(P.cellVol * Real.exp μ)) * P.singleCellWeight a 0 μ n =
      (poissonMeasure (P.cellVol * Real.exp μ).toNNReal).real {n} := by
  rw [P.singleCellWeight_zero_p, poissonMeasure_real_singleton,
    Real.coe_toNNReal _ (mul_pos P.cellVol_pos (Real.exp_pos μ)).le]; ring

/-- Rescaling cell volume `P₂.cellVol = exp δ * P₁.cellVol` shifts the chemical potential `μ`
to `μ + δ` in `singleCellWeight`. -/
theorem singleCellWeight_cellVol_shift {d₁ N₁ d₂ N₂ : ℕ} {c₁ c₂ : ℝ}
    (P₁ : CellPartition d₁ N₁ c₁) (P₂ : CellPartition d₂ N₂ c₂) {a p μ δ : ℝ}
    (hvol : P₂.cellVol = Real.exp δ * P₁.cellVol) (n : ℕ) :
    P₂.singleCellWeight a p μ n = P₁.singleCellWeight a p (μ + δ) n := by
  rw [singleCellWeight_def, singleCellWeight_def, hvol, mul_pow, ← Real.exp_nat_mul]
  have heq : (Real.exp (n * δ) * P₁.cellVol ^ n / (n.factorial : ℝ)) *
      Real.exp (μ * n - (1 / 2 : ℝ) * a * p * (n : ℝ) ^ 2) =
      (P₁.cellVol ^ n / (n.factorial : ℝ)) *
        (Real.exp (n * δ) * Real.exp (μ * n - (1 / 2 : ℝ) * a * p * (n : ℝ) ^ 2)) := by ring
  rw [heq, ← Real.exp_add]; congr 2; ring

private lemma cellOccupationWeight_mul_prod_eq {d N : ℕ} {c : ℝ} (P : CellPartition d N c)
    (a p μ : ℝ) (ϱ : Fin N → ℕ) :
    cellOccupationWeight N a ϱ p μ * ∏ ℓ : Fin N, P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ) =
      Real.exp ((p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2) *
        ∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ) := by
  simp only [cellOccupationWeight_def, singleCellWeight_def, Finset.prod_mul_distrib,
    ← Real.exp_sum]
  calc Real.exp ((p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2 +
        μ * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) - (a * p / 2) * ∑ ℓ : Fin N, (ϱ ℓ : ℝ) ^ 2) *
        ∏ ℓ : Fin N, P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ)
      = (Real.exp ((p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2) *
          Real.exp (∑ x : Fin N, (μ * (ϱ x : ℝ) - (1 / 2 : ℝ) * a * p * (ϱ x : ℝ) ^ 2))) *
          ∏ ℓ : Fin N, P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ) := by
        rw [← Real.exp_add]; congr 2
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    _ = Real.exp ((p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2) *
          ((∏ ℓ : Fin N, P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ)) *
            Real.exp (∑ x : Fin N, (μ * (ϱ x : ℝ) - (1 / 2 : ℝ) * a * p * (ϱ x : ℝ) ^ 2))) := by
        ring

/-- Pushforward of `windowPoissonConfigMeasure 1 volume P.region` along `P.occupationVec` is the
product of independent `Poisson(c^d)` distributions. -/
theorem map_occupationVec_windowPoissonConfigMeasure {d N : ℕ} [NeZero d] {c : ℝ}
    (P : CellPartition d N c) :
    (windowPoissonConfigMeasure 1 volume P.region).map P.occupationVec =
      Measure.pi fun _ : Fin N ↦ poissonMeasure P.cellVol.toNNReal := by
  have := nontrivial_euclideanSpace_of_neZero d
  let ψ : PointConfig (EuclideanSpace ℝ (Fin d)) →
      (Fin N → PointConfig (EuclideanSpace ℝ (Fin d))) := fun γ ℓ ↦ γ.window (P.cell ℓ)
  let Φ : (Fin N → PointConfig (EuclideanSpace ℝ (Fin d))) → (Fin N → ℕ) :=
    fun g ℓ ↦ windowCount (P.cell ℓ) (g ℓ)
  have hψ : Measurable ψ := Measurable.of_eval fun ℓ ↦
    measurable_window_of_measurableSet (P.measurableSet_cell ℓ)
  have hΦ : Measurable Φ := Measurable.of_eval fun ℓ ↦
    (measurable_windowCount_of_isBounded (P.isBounded_cell ℓ)
      (P.measurableSet_cell ℓ)).comp (measurable_pi_apply ℓ)
  have hcomp : P.occupationVec = Φ ∘ ψ := by
    ext γ ℓ; simp only [occupationVec_apply, occupationNumber_def, Function.comp_apply, Φ, ψ,
      windowCount_apply, PointConfig.pts_window]; rw [Set.inter_assoc, Set.inter_self]
  rw [hcomp, ← Measure.map_map hΦ hψ, region_def,
    map_window_windowPoissonConfigMeasure_iUnion_eq_pi 1 volume P.measurableSet_cell
      P.cell_disjoint]
  rw [Measure.pi_map_pi (μ := fun ℓ : Fin N ↦ windowPoissonConfigMeasure 1 volume (P.cell ℓ))
    (f := fun ℓ ↦ windowCount (P.cell ℓ))
    (fun ℓ ↦ (measurable_windowCount_of_isBounded (P.isBounded_cell ℓ)
      (P.measurableSet_cell ℓ)).aemeasurable)]
  congr 1; ext ℓ : 1
  have hprm : IsPoissonRandomMeasure (windowPoissonConfigMeasure 1 volume (P.cell ℓ))
      PointConfig.toMeasure (volume.restrict (P.cell ℓ)) := by
    simpa only [one_smul] using isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure
      (1 : ℝ≥0) (volume : Measure (EuclideanSpace ℝ (Fin d))) (P.measurableSet_cell ℓ)
  have hfin_cell : volume.restrict (P.cell ℓ) (P.cell ℓ) < ∞ := by
    rw [Measure.restrict_apply (P.measurableSet_cell ℓ), Set.inter_self, P.volume_cell ℓ]
    exact ENNReal.ofReal_lt_top
  have hlaw := hprm.hasLaw_natFloor (P.measurableSet_cell ℓ) hfin_cell
  have hrate : (volume.restrict (P.cell ℓ) (P.cell ℓ)).toNNReal = P.cellVol.toNNReal := by
    rw [Measure.restrict_apply (P.measurableSet_cell ℓ), Set.inter_self, P.volume_cell ℓ,
      P.cellVol_def]; rfl
  rw [hrate] at hlaw; rw [← hlaw.map_eq]; congr 1; ext γ
  rw [windowCount_apply, γ.toMeasure_apply (P.measurableSet_cell ℓ),
    ← (γ.finite_inter (P.isBounded_cell ℓ)).cast_ncard_eq, ENat.toENNReal_coe,
    ENNReal.toNNReal_natCast, Nat.floor_natCast]

/-- Pushforward of `(lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ P.region}` along
`P.occupationVec`, assigning to `{ϱ}` mass `∏ ℓ, υ^(ϱ ℓ) / (ϱ ℓ)!`. -/
theorem map_occupationVec_restrict_lebesguePoissonMeasure_singleton {d N : ℕ} [NeZero d] {c : ℝ}
    (P : CellPartition d N c) (ϱ : Fin N → ℕ) :
    (((lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ P.region}).map P.occupationVec).real {ϱ} =
      ∏ ℓ : Fin N, P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ) := by
  rw [restrict_lebesguePoissonMeasure_subset P.measurableSet_region P.volume_region_ne_top,
    Measure.map_smul _ P.measurable_occupationVec.aemeasurable,
    P.map_occupationVec_windowPoissonConfigMeasure, measureReal_def, smul_apply, smul_eq_mul,
    Measure.pi_singleton, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    P.volume_real_region]
  have hprod_enn : (∏ ℓ : Fin N, poissonMeasure P.cellVol.toNNReal {ϱ ℓ}).toReal =
      ∏ ℓ : Fin N, Real.exp (-P.cellVol) * P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ) := by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun ℓ _ ↦ by
      rw [← measureReal_def, poissonMeasure_real_singleton, Real.coe_toNNReal _ P.cellVol_pos.le]
  have hexp_N : Real.exp ((N : ℝ) * c ^ d) * ∏ _ : Fin N, Real.exp (-P.cellVol) = 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
      ← Real.exp_add, P.cellVol_def]; simp
  have hsplit : (∏ ℓ : Fin N, Real.exp (-P.cellVol) * P.cellVol ^ (ϱ ℓ) /
      ((ϱ ℓ).factorial : ℝ)) =
      (∏ _ : Fin N, Real.exp (-P.cellVol)) *
        (∏ ℓ : Fin N, P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ)) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun ℓ _ ↦ by ring
  rw [hprod_enn, hsplit, ← mul_assoc, hexp_N, one_mul]

private lemma summable_partitionFunction_terms {d N : ℕ} [NeZero d] {c : ℝ}
    (P : CellPartition d N c) {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ) :
    Summable fun ϱ : Fin N → ℕ ↦ cellOccupationWeight N a ϱ p μ *
      ∏ ℓ : Fin N, P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ) := by
  let ν := ((lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ P.region}).map P.occupationVec
  have hint_ϱ : Integrable (fun ϱ : Fin N → ℕ ↦ cellOccupationWeight N a ϱ p μ) ν :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      P.measurable_occupationVec.aemeasurable).mpr (P.integrableOn_cellOccupationWeight ha hp μ)
  have hsumm := (Measure.sum_smul_dirac ν ▸ hint_ϱ).summable_of_dirac
  convert hsumm using 1; ext ϱ
  rw [← P.map_occupationVec_restrict_lebesguePoissonMeasure_singleton ϱ, measureReal_def,
    Real.norm_of_nonneg (cellOccupationWeight_pos _ _ _ _ _).le, mul_comm]

/-- Series representation of `Ξ_N(p, μ)` over occupation vectors `ϱ : Fin N → ℕ` (Eq. (2.11),
first identity), for `a > 1`, `p > 0`. -/
theorem partitionFunction_eq_tsum {d N : ℕ} [NeZero d] {c : ℝ} (P : CellPartition d N c)
    {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ) :
    P.partitionFunction a p μ =
      ∑' ϱ : Fin N → ℕ, cellOccupationWeight N a ϱ p μ *
        ∏ ℓ : Fin N, P.cellVol ^ (ϱ ℓ) / ((ϱ ℓ).factorial : ℝ) := by
  rw [P.partitionFunction_eq_integral_occupationWeight a p μ]
  let F : (Fin N → ℕ) → ℝ := fun ϱ ↦ cellOccupationWeight N a ϱ p μ
  let ν := ((lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ P.region}).map P.occupationVec
  have hint_ϱ : Integrable F ν :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      P.measurable_occupationVec.aemeasurable).mpr (P.integrableOn_cellOccupationWeight ha hp μ)
  change ∫ γ, F (P.occupationVec γ)
    ∂((lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ P.region}) = _
  rw [← integral_map P.measurable_occupationVec.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, integral_countable hint_ϱ]
  refine tsum_congr fun ϱ ↦ ?_
  rw [smul_eq_mul, mul_comm, P.map_occupationVec_restrict_lebesguePoissonMeasure_singleton ϱ]

/-- Series representation of `Ξ_N(p, μ)` in terms of `π(n, μ)` (Eq. (2.11), second identity),
for `a > 1`, `p > 0`. -/
theorem partitionFunction_eq_tsum_singleCellWeight {d N : ℕ} [NeZero d] {c : ℝ}
    (P : CellPartition d N c) {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ) :
    P.partitionFunction a p μ =
      ∑' ϱ : Fin N → ℕ,
        Real.exp ((p / (2 * (N : ℝ))) * (∑ ℓ : Fin N, (ϱ ℓ : ℝ)) ^ 2) *
          ∏ ℓ : Fin N, P.singleCellWeight a p μ (ϱ ℓ) := by
  rw [P.partitionFunction_eq_tsum ha hp μ]
  exact tsum_congr fun ϱ ↦ P.cellOccupationWeight_mul_prod_eq a p μ ϱ

/-- Fourier series representation of `Ξ_N(p, μ)` (Eq. (2.9)), for `a > 1`, `p > 0`. -/
theorem partitionFunction_eq_tsum_fourier {d N : ℕ} [NeZero d] {c : ℝ}
    (P : CellPartition d N c) {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ) :
    (P.partitionFunction a p μ : ℂ) =
      ∑' ϱ : Fin N → ℕ, (cellOccupationWeight N a ϱ p μ : ℂ) *
        ∫ t : Fin N → ℝ in Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1),
          Complex.exp (2 * Real.pi * Complex.I * ∑ ℓ : Fin N, (ϱ ℓ : ℂ) * (t ℓ : ℂ)) *
            P.cellCharFun t := by
  rw [P.partitionFunction_eq_tsum ha hp μ, Complex.ofReal_tsum]
  refine tsum_congr fun ϱ ↦ ?_; rw [P.integral_fourier_cellCharFun ϱ]; push_cast; rfl

/-- Lower bound `1 ≤ P.partitionFunction a p μ` for `d ≥ 1`, `a > 1`, `p > 0`. -/
theorem one_le_partitionFunction {d N : ℕ} [NeZero d] {c : ℝ} (P : CellPartition d N c)
    {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ) :
    1 ≤ P.partitionFunction a p μ := by
  rw [P.partitionFunction_eq_tsum ha hp μ]
  have hle := (P.summable_partitionFunction_terms ha hp μ).le_tsum (0 : Fin N → ℕ) fun ϱ _ ↦
    mul_nonneg (cellOccupationWeight_pos _ _ _ _ _).le
      (Finset.prod_nonneg fun ℓ _ ↦ div_nonneg (pow_nonneg P.cellVol_pos.le _) (by positivity))
  simpa [cellOccupationWeight_def] using hle

/-- Strict positivity `0 < P.partitionFunction a p μ` for `d ≥ 1`, `a > 1`, `p > 0`. -/
theorem partitionFunction_pos {d N : ℕ} [NeZero d] {c : ℝ} (P : CellPartition d N c)
    {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (μ : ℝ) :
    0 < P.partitionFunction a p μ :=
  zero_lt_one.trans_le (P.one_le_partitionFunction ha hp μ)

end CellPartition

end FourierAndSeries

/-! ### 5. Non-Vacuity Witness on Canonical Partition -/

section Witness

/-- Concrete non-vacuity witness: on `CellPartition.canonical 3 2 one_pos`, the hypotheses
`1 < a` and `0 < p` are inhabited and `partitionFunction` is strictly positive. -/
theorem exists_canonical_partitionFunction_pos :
    ∃ (P : CellPartition 3 2 1) (a p μ : ℝ), 1 < a ∧ 0 < p ∧ 0 < P.partitionFunction a p μ :=
  ⟨CellPartition.canonical 3 2 one_pos, 2, 1, 0, one_lt_two, one_pos,
    (CellPartition.canonical 3 2 one_pos).partitionFunction_pos one_lt_two one_pos 0⟩

end Witness

end Papers.arxiv_1610_01845
