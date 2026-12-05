module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1608_00208.FrameWavelet

import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Non-Haar Example and Reduced Lawton System

Formalization of Section 11, Example 2 (including the 12-equation reduced Lawton system
`\label{eq:lawtoneq3d}`, compactly supported Parseval frame wavelet construction for
`det A = -2`, and Table 1 `\label{tb:2sol}`) of Xingde Dai, *Equations For Parseval's Frame
Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports* (`arXiv:1608.00208v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1608_00208.example2MatA`, `Papers.arxiv_1608_00208.example2VecLA`,
  `Papers.arxiv_1608_00208.example2VecQA`
* `Papers.arxiv_1608_00208.det_example2MatA`,
  `Papers.arxiv_1608_00208.det_natAbs_example2MatA`,
  `Papers.arxiv_1608_00208.eval_charpoly_example2MatA`,
  `Papers.arxiv_1608_00208.isExpansive_example2MatA`
* `Papers.arxiv_1608_00208.intLatticeSubgroup_example2MatA`,
  `Papers.arxiv_1608_00208.intLatticeSubgroup_example2MatA_eq_span`,
  `Papers.arxiv_1608_00208.intLatticeSubgroup_example2MatA_transpose`,
  `Papers.arxiv_1608_00208.isPartitionTriple_example2MatA`
* `Papers.arxiv_1608_00208.example2Support`,
  `Papers.arxiv_1608_00208.IsExample2ReducedLawton`,
  `Papers.arxiv_1608_00208.isFiniteLawtonSolution_example2_iff`,
  `Papers.arxiv_1608_00208.isParsevalFrameWavelet_example2_of_reducedLawton`
* `Papers.arxiv_1608_00208.example2TableSol1`,
  `Papers.arxiv_1608_00208.example2TableSol2`,
  `Papers.arxiv_1608_00208.example2LawtonResiduals`,
  `Papers.arxiv_1608_00208.isExample2ReducedLawton_iff_residuals_eq_zero`,
  `Papers.arxiv_1608_00208.example2TableSol1_residuals_lt`,
  `Papers.arxiv_1608_00208.example2TableSol2_residuals_lt`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`), Section 11,
Example 2 (lines 1894–1996):
* Lines 1894–1925: `3 × 3` dilation matrix `example2MatA` with `det A = -2`, expansiveness,
  image lattice `A ℤ^3 = Aᵀ ℤ^3`, and partition triple `(A, l_A, q_A)`.
* Lines 1926–1948 (`\label{eq:lawtoneq3d}`): support set `Λ₀ = {0,1,2,3} × {0,1} × {0,1}`,
  the 12-equation reduced Lawton system `IsExample2ReducedLawton`, and its exact equivalence with
  `IsFiniteLawtonSolution` for real filters supported on `Λ₀` (noting that in equations 2–4 on
  lines 1935–1937, the upper summation limits `3`, `2`, `1` include boundary terms `h_{4,β,γ}`
  outside `Λ₀`, which vanish when `h` is supported in `Λ₀`).
* Lines 1951–1996 (Table 1, `\label{tb:2sol}`): two 16-tap numerical approximate solutions and
  rigorous verification that all 12 residuals have absolute value strictly below `10⁻¹⁰`.

## Formalization notes

None on the statements formalized here.
-/

public section
noncomputable section

namespace Papers.arxiv_1608_00208

open Matrix

/-! ### 1. Matrix, Expansiveness, Image Lattice, and Partition Triple -/

section MatrixAndPartition

/-- The `3 × 3` dilation matrix `A` of determinant `-2`. -/
def example2MatA : Matrix (Fin 3) (Fin 3) ℤ := ![![-2, 1, -2], ![1, 0, 0], ![2, 0, 2]]

/-- Definitional equation for `example2MatA`. -/
theorem example2MatA_def : example2MatA = ![![-2, 1, -2], ![1, 0, 0], ![2, 0, 2]] := by rfl

/-- Entrywise evaluation of `example2MatA`. -/
@[simp, grind =]
theorem example2MatA_apply (i j : Fin 3) :
    example2MatA i j = match i, j with
      | 0, 0 => -2 | 0, 1 => 1 | 0, 2 => -2
      | 1, 0 => 1 | 2, 0 => 2 | 2, 2 => 2
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The coset representative vector `l_A = (0, 0, 1)ᵀ` for `example2MatA`. -/
def example2VecLA : Fin 3 → ℤ := ![0, 0, 1]

/-- Definitional equation for `example2VecLA`. -/
theorem example2VecLA_def : example2VecLA = ![0, 0, 1] := by rfl

/-- Coordinatewise evaluation of `example2VecLA`. -/
@[simp, grind =]
theorem example2VecLA_apply (i : Fin 3) :
    example2VecLA i = match i with | 2 => 1 | _ => 0 := by fin_cases i <;> rfl

/-- The parity functional vector `q_A = (0, 0, 1)ᵀ` for `example2MatA`. -/
def example2VecQA : Fin 3 → ℤ := ![0, 0, 1]

/-- Definitional equation for `example2VecQA`. -/
theorem example2VecQA_def : example2VecQA = ![0, 0, 1] := by rfl

/-- Coordinatewise evaluation of `example2VecQA`. -/
@[simp, grind =]
theorem example2VecQA_apply (i : Fin 3) :
    example2VecQA i = match i with | 2 => 1 | _ => 0 := by fin_cases i <;> rfl

/-- `example2MatA` has determinant `-2`. -/
theorem det_example2MatA : example2MatA.det = -2 := by
  rw [Matrix.det_fin_three]; simp [example2MatA_apply]

/-- `|det example2MatA| = 2`. -/
theorem det_natAbs_example2MatA : example2MatA.det.natAbs = 2 := by rw [det_example2MatA]; rfl

/-- Evaluation of the complex characteristic polynomial of `example2MatA`:
`det(μ I - A) = μ^3 - μ + 2`. -/
theorem eval_charpoly_example2MatA (μ : ℂ) :
    ((example2MatA.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).charpoly.eval μ =
      μ ^ 3 - μ + 2 := by
  rw [Matrix.eval_charpoly,
    show Matrix.scalar (Fin 3) μ = μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply],
    Matrix.det_fin_three]
  simp [example2MatA_apply]; ring

/-- `example2MatA` is an expansive matrix: every root `μ ∈ ℂ` of `μ^3 - μ + 2 = 0` satisfies
`1 < ‖μ‖`. -/
theorem isExpansive_example2MatA : (example2MatA.map (Int.castRingHom ℝ)).IsExpansive := by
  rw [Matrix.isExpansive_iff]
  intro μ hμ
  rw [Polynomial.IsRoot, eval_charpoly_example2MatA] at hμ
  have hprod : μ * (μ ^ 2 - 1) = -2 := by linear_combination hμ
  have hnorm_prod : ‖μ‖ * ‖μ ^ 2 - 1‖ = 2 := by
    have h := congrArg (‖·‖) hprod; rw [norm_mul] at h; norm_num at h; exact h
  by_contra hle
  have hμ_le : ‖μ‖ ≤ 1 := le_of_not_gt hle
  have hμ_nn : 0 ≤ ‖μ‖ := norm_nonneg μ
  have htri : ‖μ ^ 2 - 1‖ ≤ ‖μ‖ ^ 2 + 1 := by
    calc ‖μ ^ 2 - 1‖ = ‖μ ^ 2 + (-1 : ℂ)‖ := by rw [sub_eq_add_neg]
      _ ≤ ‖μ ^ 2‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
      _ = ‖μ‖ ^ 2 + 1 := by rw [norm_pow]; norm_num
  have hsq_le : ‖μ‖ ^ 2 ≤ 1 := by nlinarith
  have hμ_eq_one : ‖μ‖ = 1 := by nlinarith [norm_nonneg (μ ^ 2 - 1)]
  have hsub_eq_two : ‖μ ^ 2 - 1‖ = 2 := by nlinarith
  let z : ℂ := μ ^ 2
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h : ‖z‖ ^ 2 = 1 ^ 2 := congrArg (· ^ 2) (by simp [z, norm_pow, hμ_eq_one] : ‖z‖ = 1)
    rw [Complex.sq_norm, Complex.normSq_apply] at h; nlinarith
  have hz_sub_sq : (z.re - 1) ^ 2 + z.im ^ 2 = 4 := by
    have h : ‖z - 1‖ ^ 2 = 2 ^ 2 := congrArg (· ^ 2) hsub_eq_two
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
    nlinarith
  have hz_re : z.re = -1 := by linarith
  have hz_im : z.im = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hz_eq : μ ^ 2 = -1 := Complex.ext (by simp [z, hz_re]) (by simp [z, hz_im])
  have hμ_one : μ = 1 := by rw [hz_eq] at hprod; linear_combination (-1 / 2 : ℂ) * hprod
  rw [hμ_one] at hz_eq; norm_num at hz_eq

/-- Membership in `example2MatA ℤ^3` is characterized by evenness of the third coordinate. -/
theorem intLatticeSubgroup_example2MatA (v : Fin 3 → ℤ) :
    v ∈ Matrix.intLatticeSubgroup example2MatA ↔ Even (v 2) := by
  rw [Matrix.mem_intLatticeSubgroup_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x 0 + x 2, by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example2MatA_apply]; ring⟩
  · rintro ⟨m, hm⟩
    refine ⟨![v 1, v 0 + 2 * m, m - v 1], ?_⟩
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example2MatA_apply]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example2MatA_apply]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example2MatA_apply]; omega

/-- Explicit span decomposition `example2MatA ℤ^3 = {α e₁ + β e₂ + 2 u | α, β ∈ ℤ, u ∈ ℤ^3}`. -/
theorem intLatticeSubgroup_example2MatA_eq_span :
    (Matrix.intLatticeSubgroup example2MatA : Set (Fin 3 → ℤ)) =
      {v | ∃ (α β : ℤ) (u : Fin 3 → ℤ),
        v = α • Pi.single 0 1 + β • Pi.single 1 1 + (2 : ℤ) • u} := by
  ext v
  simp only [SetLike.mem_coe, intLatticeSubgroup_example2MatA, Set.mem_ofPred]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨v 0, v 1, ![0, 0, m], by ext i; fin_cases i <;> simp [hm, two_mul]⟩,
    fun ⟨α, β, u, hv⟩ ↦ ⟨u 2, by simp [hv, two_mul]⟩⟩

/-- Equality of image lattices `example2MatA ℤ^3 = example2MatAᵀ ℤ^3`. -/
theorem intLatticeSubgroup_example2MatA_transpose :
    Matrix.intLatticeSubgroup example2MatA = Matrix.intLatticeSubgroup example2MatAᵀ := by
  ext v
  rw [intLatticeSubgroup_example2MatA, Matrix.mem_intLatticeSubgroup_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨![v 1, v 0 - 2 * m, m + v 1], ?_⟩
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example2MatA_apply]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example2MatA_apply]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example2MatA_apply]; omega
  · rintro ⟨x, rfl⟩
    exact ⟨x 2 - x 0, by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example2MatA_apply]; ring⟩

/-- `(example2MatA, example2VecLA, example2VecQA)` forms a determinant-`±2` lattice partition
triple (`IsPartitionTriple`). -/
theorem isPartitionTriple_example2MatA :
    IsPartitionTriple example2MatA example2VecLA example2VecQA := by
  have hcoset : ∀ v : Fin 3 → ℤ,
      v ∈ (fun u ↦ example2VecLA + u) ''
        (Matrix.intLatticeSubgroup example2MatA : Set (Fin 3 → ℤ)) ↔ Odd (v 2) := fun v ↦
    ⟨fun ⟨u, hu, hvu⟩ ↦ by
      rcases (intLatticeSubgroup_example2MatA u).mp hu with ⟨m, hm⟩
      exact ⟨m, by simp [← hvu, example2VecLA_apply, hm]; ring⟩,
     fun ⟨m, hm⟩ ↦ ⟨v - example2VecLA,
      (intLatticeSubgroup_example2MatA _).mpr ⟨m, by simp [example2VecLA_apply, hm]; omega⟩,
      add_sub_cancel example2VecLA v⟩⟩
  have hdot : ∀ v : Fin 3 → ℤ, example2VecQA ⬝ᵥ v = v 2 := fun v ↦ by
    simp [dotProduct, Fin.sum_univ_three, example2VecQA_apply]
  refine IsPartitionTriple.of_core det_natAbs_example2MatA
    intLatticeSubgroup_example2MatA_transpose ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · exact Set.disjoint_left.mpr fun v hv1 hv2 ↦
      Int.not_even_iff_odd.mpr ((hcoset v).mp hv1) ((intLatticeSubgroup_example2MatA v).mp hv2)
  · ext v
    simp only [Set.mem_union, hcoset, SetLike.mem_coe, intLatticeSubgroup_example2MatA,
      Set.mem_univ, iff_true]
    exact (Int.even_or_odd (v 2)).symm
  · intro v hv; rw [hdot]; exact (intLatticeSubgroup_example2MatA v).mp hv
  · intro v hv; rw [hdot]; exact (hcoset v).mp hv

end MatrixAndPartition

/-! ### 2. Support Set `Λ₀` and Reduced 12-Equation Lawton System -/

section ReducedLawtonSystem

/-- The 16-element support box `Λ₀ = {0, 1, 2, 3} × {0, 1} × {0, 1}` in `ℤ^3`. -/
def example2Support : Finset (Fin 3 → ℤ) :=
  (Finset.Icc (0 : ℤ) 3 ×ˢ (Finset.Icc (0 : ℤ) 1 ×ˢ Finset.Icc (0 : ℤ) 1)).map
    ⟨fun p : ℤ × ℤ × ℤ ↦ ![p.1, p.2.1, p.2.2], by
      rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
      exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))⟩

/-- Definitional equation for `example2Support`. -/
theorem example2Support_def :
    example2Support =
      (Finset.Icc (0 : ℤ) 3 ×ˢ (Finset.Icc (0 : ℤ) 1 ×ˢ Finset.Icc (0 : ℤ) 1)).map
        ⟨fun p : ℤ × ℤ × ℤ ↦ ![p.1, p.2.1, p.2.2], by
          rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
          exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))⟩ := by rfl

/-- Membership characterization for `example2Support`. -/
@[simp, grind =]
theorem mem_example2Support_iff {n : Fin 3 → ℤ} :
    n ∈ example2Support ↔
      n 0 ∈ Finset.Icc 0 3 ∧ n 1 ∈ Finset.Icc 0 1 ∧ n 2 ∈ Finset.Icc 0 1 := by
  rw [example2Support_def, Finset.mem_map]
  exact ⟨fun ⟨⟨_, _, _⟩, hp, hn⟩ ↦ by subst hn; simpa using hp,
    fun ⟨h0, h1, h2⟩ ↦ ⟨(n 0, (n 1, n 2)), by simp [h0, h1, h2], by ext i; fin_cases i <;> rfl⟩⟩

/-- `example2Support` has cardinality `16`. -/
theorem card_example2Support : example2Support.card = 16 := by
  rw [example2Support_def, Finset.card_map]; decide

/-- `example2Support` is contained in the integer cube `cubeLattice 3 3 = [-3, 3]^3 ∩ ℤ^3`. -/
theorem example2Support_subset_cubeLattice : example2Support ⊆ cubeLattice 3 3 := by
  intro n hn
  rw [mem_example2Support_iff] at hn; simp only [Finset.mem_Icc] at hn
  rw [mem_cubeLattice_iff]; intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- Any sequence vanishing outside `example2Support` is supported in `cubeLattice 3 3`. -/
theorem isSupportedInCube_of_example2Support {h : (Fin 3 → ℤ) → ℂ}
    (hh : ∀ n : Fin 3 → ℤ, n ∉ example2Support → h n = 0) :
    IsSupportedInCube 3 h :=
  fun n hn ↦ hh n fun hmem ↦ hn (example2Support_subset_cubeLattice hmem)

/-- The 12-equation reduced Lawton system associated with `example2MatA` and support `Λ₀`. -/
def IsExample2ReducedLawton (h : (Fin 3 → ℤ) → ℝ) : Prop :=
  (∑ n ∈ example2Support, h n ^ 2 = 1) ∧
  (∑ k ∈ Finset.Icc (0 : ℤ) 3, (h ![k, 0, 0] * h ![1 + k, 0, 0] +
    h ![k, 0, 1] * h ![1 + k, 0, 1] + h ![k, 1, 0] * h ![1 + k, 1, 0] +
    h ![k, 1, 1] * h ![1 + k, 1, 1]) = 0) ∧
  (∑ k ∈ Finset.Icc (0 : ℤ) 2, (h ![k, 0, 0] * h ![2 + k, 0, 0] +
    h ![k, 0, 1] * h ![2 + k, 0, 1] + h ![k, 1, 0] * h ![2 + k, 1, 0] +
    h ![k, 1, 1] * h ![2 + k, 1, 1]) = 0) ∧
  (∑ k ∈ Finset.Icc (0 : ℤ) 1, (h ![k, 0, 0] * h ![3 + k, 0, 0] +
    h ![k, 0, 1] * h ![3 + k, 0, 1] + h ![k, 1, 0] * h ![3 + k, 1, 0] +
    h ![k, 1, 1] * h ![3 + k, 1, 1]) = 0) ∧
  (∑ k ∈ Finset.Icc (0 : ℤ) 0, (h ![k, 0, 0] * h ![3 + k, 1, 0] +
    h ![k, 0, 1] * h ![3 + k, 1, 1]) = 0) ∧
  (∑ k ∈ Finset.Icc (0 : ℤ) 1, (h ![k, 0, 0] * h ![2 + k, 1, 0] +
    h ![k, 0, 1] * h ![2 + k, 1, 1]) = 0) ∧
  (∑ k ∈ Finset.Icc (0 : ℤ) 2, (h ![k, 0, 0] * h ![1 + k, 1, 0] +
    h ![k, 0, 1] * h ![1 + k, 1, 1]) = 0) ∧
  (∑ k ∈ Finset.Icc (0 : ℤ) 3, (h ![k, 0, 0] * h ![k, 1, 0] +
    h ![k, 0, 1] * h ![k, 1, 1]) = 0) ∧
  (∑ k ∈ Finset.Icc (1 : ℤ) 3, (h ![k, 0, 0] * h ![k - 1, 1, 0] +
    h ![k, 0, 1] * h ![k - 1, 1, 1]) = 0) ∧
  (∑ k ∈ Finset.Icc (2 : ℤ) 3, (h ![k, 0, 0] * h ![k - 2, 1, 0] +
    h ![k, 0, 1] * h ![k - 2, 1, 1]) = 0) ∧
  (∑ k ∈ Finset.Icc (3 : ℤ) 3, (h ![k, 0, 0] * h ![k - 3, 1, 0] +
    h ![k, 0, 1] * h ![k - 3, 1, 1]) = 0) ∧
  (∑ n ∈ example2Support, h n = Real.sqrt 2)

/-- Definitional equation for `IsExample2ReducedLawton`. -/
theorem isExample2ReducedLawton_def (h : (Fin 3 → ℤ) → ℝ) :
    IsExample2ReducedLawton h = (
      (∑ n ∈ example2Support, h n ^ 2 = 1) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 3, (h ![k, 0, 0] * h ![1 + k, 0, 0] +
        h ![k, 0, 1] * h ![1 + k, 0, 1] + h ![k, 1, 0] * h ![1 + k, 1, 0] +
        h ![k, 1, 1] * h ![1 + k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 2, (h ![k, 0, 0] * h ![2 + k, 0, 0] +
        h ![k, 0, 1] * h ![2 + k, 0, 1] + h ![k, 1, 0] * h ![2 + k, 1, 0] +
        h ![k, 1, 1] * h ![2 + k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 1, (h ![k, 0, 0] * h ![3 + k, 0, 0] +
        h ![k, 0, 1] * h ![3 + k, 0, 1] + h ![k, 1, 0] * h ![3 + k, 1, 0] +
        h ![k, 1, 1] * h ![3 + k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 0, (h ![k, 0, 0] * h ![3 + k, 1, 0] +
        h ![k, 0, 1] * h ![3 + k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 1, (h ![k, 0, 0] * h ![2 + k, 1, 0] +
        h ![k, 0, 1] * h ![2 + k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 2, (h ![k, 0, 0] * h ![1 + k, 1, 0] +
        h ![k, 0, 1] * h ![1 + k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 3, (h ![k, 0, 0] * h ![k, 1, 0] +
        h ![k, 0, 1] * h ![k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (1 : ℤ) 3, (h ![k, 0, 0] * h ![k - 1, 1, 0] +
        h ![k, 0, 1] * h ![k - 1, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (2 : ℤ) 3, (h ![k, 0, 0] * h ![k - 2, 1, 0] +
        h ![k, 0, 1] * h ![k - 2, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (3 : ℤ) 3, (h ![k, 0, 0] * h ![k - 3, 1, 0] +
        h ![k, 0, 1] * h ![k - 3, 1, 1]) = 0) ∧
      (∑ n ∈ example2Support, h n = Real.sqrt 2)) := by rfl

/-- Logical unfolding of `IsExample2ReducedLawton`. -/
@[simp, grind =]
theorem isExample2ReducedLawton_iff {h : (Fin 3 → ℤ) → ℝ} :
    IsExample2ReducedLawton h ↔
      (∑ n ∈ example2Support, h n ^ 2 = 1) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 3, (h ![k, 0, 0] * h ![1 + k, 0, 0] +
        h ![k, 0, 1] * h ![1 + k, 0, 1] + h ![k, 1, 0] * h ![1 + k, 1, 0] +
        h ![k, 1, 1] * h ![1 + k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 2, (h ![k, 0, 0] * h ![2 + k, 0, 0] +
        h ![k, 0, 1] * h ![2 + k, 0, 1] + h ![k, 1, 0] * h ![2 + k, 1, 0] +
        h ![k, 1, 1] * h ![2 + k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 1, (h ![k, 0, 0] * h ![3 + k, 0, 0] +
        h ![k, 0, 1] * h ![3 + k, 0, 1] + h ![k, 1, 0] * h ![3 + k, 1, 0] +
        h ![k, 1, 1] * h ![3 + k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 0, (h ![k, 0, 0] * h ![3 + k, 1, 0] +
        h ![k, 0, 1] * h ![3 + k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 1, (h ![k, 0, 0] * h ![2 + k, 1, 0] +
        h ![k, 0, 1] * h ![2 + k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 2, (h ![k, 0, 0] * h ![1 + k, 1, 0] +
        h ![k, 0, 1] * h ![1 + k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) 3, (h ![k, 0, 0] * h ![k, 1, 0] +
        h ![k, 0, 1] * h ![k, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (1 : ℤ) 3, (h ![k, 0, 0] * h ![k - 1, 1, 0] +
        h ![k, 0, 1] * h ![k - 1, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (2 : ℤ) 3, (h ![k, 0, 0] * h ![k - 2, 1, 0] +
        h ![k, 0, 1] * h ![k - 2, 1, 1]) = 0) ∧
      (∑ k ∈ Finset.Icc (3 : ℤ) 3, (h ![k, 0, 0] * h ![k - 3, 1, 0] +
        h ![k, 0, 1] * h ![k - 3, 1, 1]) = 0) ∧
      (∑ n ∈ example2Support, h n = Real.sqrt 2) := by rw [isExample2ReducedLawton_def]

private def autoCorr (h : (Fin 3 → ℤ) → ℝ) (m : Fin 3 → ℤ) : ℝ :=
  ∑ n ∈ example2Support, h n * h (n + m)

private lemma sum_icc_0_3 (F : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) 3, F k = F 0 + F 1 + F 2 + F 3 := by
  rw [show Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3} by decide]
  simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)), Finset.sum_singleton]; ring

private lemma sum_icc_0_2 (F : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) 2, F k = F 0 + F 1 + F 2 := by
  rw [show Finset.Icc (0 : ℤ) 2 = {0, 1, 2} by decide]
  simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), Finset.sum_singleton]; ring

private lemma sum_icc_0_1 (F : ℤ → ℝ) : ∑ k ∈ Finset.Icc (0 : ℤ) 1, F k = F 0 + F 1 := by
  rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide]
  simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]

private lemma sum_icc_0_0 (F : ℤ → ℝ) : ∑ k ∈ Finset.Icc (0 : ℤ) 0, F k = F 0 := by
  rw [show Finset.Icc (0 : ℤ) 0 = {0} by decide, Finset.sum_singleton]

private lemma sum_icc_1_3 (F : ℤ → ℝ) : ∑ k ∈ Finset.Icc (1 : ℤ) 3, F k = F 1 + F 2 + F 3 := by
  rw [show Finset.Icc (1 : ℤ) 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)), Finset.sum_singleton]; ring

private lemma sum_icc_2_3 (F : ℤ → ℝ) : ∑ k ∈ Finset.Icc (2 : ℤ) 3, F k = F 2 + F 3 := by
  rw [show Finset.Icc (2 : ℤ) 3 = {2, 3} by decide]
  simp only [Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)), Finset.sum_singleton]

private lemma sum_icc_3_3 (F : ℤ → ℝ) : ∑ k ∈ Finset.Icc (3 : ℤ) 3, F k = F 3 := by
  rw [show Finset.Icc (3 : ℤ) 3 = {3} by decide, Finset.sum_singleton]

private lemma sum_example2Support_expand (F : (Fin 3 → ℤ) → ℝ) :
    ∑ n ∈ example2Support, F n =
      F ![0, 0, 0] + F ![0, 0, 1] + F ![0, 1, 0] + F ![0, 1, 1] +
      F ![1, 0, 0] + F ![1, 0, 1] + F ![1, 1, 0] + F ![1, 1, 1] +
      F ![2, 0, 0] + F ![2, 0, 1] + F ![2, 1, 0] + F ![2, 1, 1] +
      F ![3, 0, 0] + F ![3, 0, 1] + F ![3, 1, 0] + F ![3, 1, 1] := by
  rw [example2Support_def, Finset.sum_map, Finset.sum_product]
  have hinner : ∀ a : ℤ,
      (∑ x ∈ Finset.Icc (0 : ℤ) 1 ×ˢ Finset.Icc (0 : ℤ) 1, F ![a, x.1, x.2]) =
        F ![a, 0, 0] + F ![a, 0, 1] + F ![a, 1, 0] + F ![a, 1, 1] := fun a ↦ by
    rw [Finset.sum_product, sum_icc_0_1, sum_icc_0_1, sum_icc_0_1]; ring
  simp only [Function.Embedding.coeFn_mk, hinner, sum_icc_0_3]; ring

private lemma autoCorr_neg {h : (Fin 3 → ℤ) → ℝ}
    (hsupp : ∀ n : Fin 3 → ℤ, n ∉ example2Support → h n = 0) (m : Fin 3 → ℤ) :
    autoCorr h (-m) = autoCorr h m := by
  classical
  dsimp only [autoCorr]
  have hflt : ∀ k : Fin 3 → ℤ, ∑ n ∈ example2Support, h n * h (n + k) =
      ∑ n ∈ example2Support with n + k ∈ example2Support, h n * h (n + k) := fun k ↦ by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hmem
    · rfl
    · rw [hsupp _ hmem, mul_zero]
  rw [hflt (-m), hflt m]
  refine Finset.sum_bij (fun n _ ↦ n + -m) ?_ ?_ ?_ ?_
  · intro n hn; rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.2, by simpa [add_assoc] using hn.1⟩
  · intro n₁ _ n₂ _ heq; exact add_right_cancel heq
  · intro u hu; rw [Finset.mem_filter] at hu
    exact ⟨u + m, Finset.mem_filter.mpr ⟨hu.2, by simpa [add_assoc] using hu.1⟩,
      add_neg_cancel_right u m⟩
  · intro n _; rw [neg_add_cancel_right, mul_comm]

private lemma vec3_add (a b c x y z : ℤ) : ![a, b, c] + ![x, y, z] = ![a + x, b + y, c + z] := by
  ext i; fin_cases i <;> rfl

private lemma h_out {h : (Fin 3 → ℤ) → ℝ}
    (hsupp : ∀ n : Fin 3 → ℤ, n ∉ example2Support → h n = 0) (a b c : ℤ)
    (ha : a < 0 ∨ 3 < a ∨ b < 0 ∨ 1 < b) : h ![a, b, c] = 0 := by
  apply hsupp; rw [mem_example2Support_iff]
  simp only [Finset.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]; omega

private lemma autoCorr_shift_b1 {h : (Fin 3 → ℤ) → ℝ}
    (hsupp : ∀ n : Fin 3 → ℤ, n ∉ example2Support → h n = 0) (a : ℤ) :
    autoCorr h ![a, 1, 0] =
      (h ![0, 0, 0] * h ![a, 1, 0] + h ![0, 0, 1] * h ![a, 1, 1]) +
      (h ![1, 0, 0] * h ![1 + a, 1, 0] + h ![1, 0, 1] * h ![1 + a, 1, 1]) +
      (h ![2, 0, 0] * h ![2 + a, 1, 0] + h ![2, 0, 1] * h ![2 + a, 1, 1]) +
      (h ![3, 0, 0] * h ![3 + a, 1, 0] + h ![3, 0, 1] * h ![3 + a, 1, 1]) := by
  dsimp only [autoCorr]; rw [sum_example2Support_expand]; simp only [vec3_add]
  have hb2 : ∀ x c : ℤ, h ![x, 1 + 1, c] = 0 := fun x c ↦ h_out hsupp x 2 c (by omega)
  simp only [hb2, mul_zero, zero_add, add_zero]; ring

/-- Exact equivalence between `IsFiniteLawtonSolution example2MatA` and the 12-equation reduced
system `IsExample2ReducedLawton` for real-valued filters supported in `example2Support`. -/
theorem isFiniteLawtonSolution_example2_iff {h : (Fin 3 → ℤ) → ℝ}
    (hsupp : ∀ n : Fin 3 → ℤ, n ∉ example2Support → h n = 0) :
    IsFiniteLawtonSolution example2MatA (fun n ↦ (h n : ℂ)) ↔ IsExample2ReducedLawton h := by
  let hC : (Fin 3 → ℤ) → ℂ := fun n ↦ (h n : ℂ)
  have hcube : IsSupportedInCube 3 hC :=
    isSupportedInCube_of_example2Support fun n hn ↦ by simp [hC, hsupp n hn]
  have htsum_corr : ∀ m : Fin 3 → ℤ,
      (∑' n : Fin 3 → ℤ, hC n * starRingEnd ℂ (hC (n + m))) = (autoCorr h m : ℂ) := fun m ↦ by
    rw [tsum_eq_sum (s := example2Support) fun n hn ↦ by simp [hC, hsupp n hn]]
    dsimp only [autoCorr, hC]; push_cast
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Complex.conj_ofReal]
  have horth_iff :
      (∀ m ∈ Matrix.intLatticeSubgroup example2MatA,
        (∑' n : Fin 3 → ℤ, hC n * starRingEnd ℂ (hC (n + m))) = if m = 0 then 1 else 0) ↔
      (∀ m ∈ Matrix.intLatticeSubgroup example2MatA,
        autoCorr h m = if m = 0 then 1 else 0) :=
    forall₂_congr fun m _ ↦ by
      rw [htsum_corr m]; by_cases hm : m = 0 <;> simp [hm, ← Complex.ofReal_one, Complex.ofReal_inj]
  have hlin_iff : (∑' n : Fin 3 → ℤ, hC n) = (Real.sqrt 2 : ℂ) ↔
      ∑ n ∈ example2Support, h n = Real.sqrt 2 := by
    rw [tsum_eq_sum (s := example2Support) fun n hn ↦ by simp [hC, hsupp n hn]]
    dsimp only [hC]; rw [← Complex.ofReal_sum, Complex.ofReal_inj]
  have ho : ∀ a b c : ℤ, (a < 0 ∨ 3 < a) → h ![a, b, c] = 0 :=
    fun a b c ha ↦ h_out hsupp a b c (by omega)
  have h00 : autoCorr h ![0, 0, 0] = ∑ n ∈ example2Support, h n ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [show n + ![0, 0, 0] = n by ext i; fin_cases i <;> simp, sq]
  have h10 : autoCorr h ![1, 0, 0] = ∑ k ∈ Finset.Icc (0 : ℤ) 3,
      (h ![k, 0, 0] * h ![1 + k, 0, 0] + h ![k, 0, 1] * h ![1 + k, 0, 1] +
        h ![k, 1, 0] * h ![1 + k, 1, 0] + h ![k, 1, 1] * h ![1 + k, 1, 1]) := by
    dsimp only [autoCorr]; rw [sum_example2Support_expand, sum_icc_0_3]
    simp only [vec3_add]; norm_num; ring
  have h20 : autoCorr h ![2, 0, 0] = ∑ k ∈ Finset.Icc (0 : ℤ) 2,
      (h ![k, 0, 0] * h ![2 + k, 0, 0] + h ![k, 0, 1] * h ![2 + k, 0, 1] +
        h ![k, 1, 0] * h ![2 + k, 1, 0] + h ![k, 1, 1] * h ![2 + k, 1, 1]) := by
    dsimp only [autoCorr]; rw [sum_example2Support_expand, sum_icc_0_2]; simp only [vec3_add]
    norm_num [ho 5 0 0 (by omega), ho 5 0 1 (by omega), ho 5 1 0 (by omega), ho 5 1 1 (by omega)]
    ring
  have h30 : autoCorr h ![3, 0, 0] = ∑ k ∈ Finset.Icc (0 : ℤ) 1,
      (h ![k, 0, 0] * h ![3 + k, 0, 0] + h ![k, 0, 1] * h ![3 + k, 0, 1] +
        h ![k, 1, 0] * h ![3 + k, 1, 0] + h ![k, 1, 1] * h ![3 + k, 1, 1]) := by
    dsimp only [autoCorr]; rw [sum_example2Support_expand, sum_icc_0_1]; simp only [vec3_add]
    norm_num [ho 5 0 0 (by omega), ho 5 0 1 (by omega), ho 5 1 0 (by omega), ho 5 1 1 (by omega),
      ho 6 0 0 (by omega), ho 6 0 1 (by omega), ho 6 1 0 (by omega), ho 6 1 1 (by omega)]; ring
  have h31 : autoCorr h ![3, 1, 0] = ∑ k ∈ Finset.Icc (0 : ℤ) 0,
      (h ![k, 0, 0] * h ![3 + k, 1, 0] + h ![k, 0, 1] * h ![3 + k, 1, 1]) := by
    rw [autoCorr_shift_b1 hsupp, sum_icc_0_0]
    norm_num [ho 4 1 0 (by omega), ho 4 1 1 (by omega), ho 5 1 0 (by omega), ho 5 1 1 (by omega),
      ho 6 1 0 (by omega), ho 6 1 1 (by omega)]
  have h21 : autoCorr h ![2, 1, 0] = ∑ k ∈ Finset.Icc (0 : ℤ) 1,
      (h ![k, 0, 0] * h ![2 + k, 1, 0] + h ![k, 0, 1] * h ![2 + k, 1, 1]) := by
    rw [autoCorr_shift_b1 hsupp, sum_icc_0_1]
    norm_num [ho 4 1 0 (by omega), ho 4 1 1 (by omega), ho 5 1 0 (by omega), ho 5 1 1 (by omega)]
  have h11 : autoCorr h ![1, 1, 0] = ∑ k ∈ Finset.Icc (0 : ℤ) 2,
      (h ![k, 0, 0] * h ![1 + k, 1, 0] + h ![k, 0, 1] * h ![1 + k, 1, 1]) := by
    rw [autoCorr_shift_b1 hsupp, sum_icc_0_2]; norm_num [ho 4 1 0 (by omega), ho 4 1 1 (by omega)]
  have h01 : autoCorr h ![0, 1, 0] = ∑ k ∈ Finset.Icc (0 : ℤ) 3,
      (h ![k, 0, 0] * h ![k, 1, 0] + h ![k, 0, 1] * h ![k, 1, 1]) := by
    rw [autoCorr_shift_b1 hsupp, sum_icc_0_3]; norm_num
  have hm11 : autoCorr h ![-1, 1, 0] = ∑ k ∈ Finset.Icc (1 : ℤ) 3,
      (h ![k, 0, 0] * h ![k - 1, 1, 0] + h ![k, 0, 1] * h ![k - 1, 1, 1]) := by
    rw [autoCorr_shift_b1 hsupp, sum_icc_1_3]
    norm_num [ho (-1) 1 0 (by omega), ho (-1) 1 1 (by omega)]
  have hm21 : autoCorr h ![-2, 1, 0] = ∑ k ∈ Finset.Icc (2 : ℤ) 3,
      (h ![k, 0, 0] * h ![k - 2, 1, 0] + h ![k, 0, 1] * h ![k - 2, 1, 1]) := by
    rw [autoCorr_shift_b1 hsupp, sum_icc_2_3]
    norm_num [ho (-2) 1 0 (by omega), ho (-2) 1 1 (by omega), ho (-1) 1 0 (by omega),
      ho (-1) 1 1 (by omega)]
  have hm31 : autoCorr h ![-3, 1, 0] = ∑ k ∈ Finset.Icc (3 : ℤ) 3,
      (h ![k, 0, 0] * h ![k - 3, 1, 0] + h ![k, 0, 1] * h ![k - 3, 1, 1]) := by
    rw [autoCorr_shift_b1 hsupp, sum_icc_3_3]
    norm_num [ho (-3) 1 0 (by omega), ho (-3) 1 1 (by omega), ho (-2) 1 0 (by omega),
      ho (-2) 1 1 (by omega), ho (-1) 1 0 (by omega), ho (-1) 1 1 (by omega)]
  rw [isFiniteLawtonSolution_iff, isLawtonSolution_iff, horth_iff, hlin_iff,
    isExample2ReducedLawton_iff]
  have eq_z0 : (![0, 0, 0] : Fin 3 → ℤ) = 0 := by ext i; fin_cases i <;> rfl
  have nz : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → (![a, b, 0] : Fin 3 → ℤ) ≠ 0 := by
    rintro a b (ha | hb) h0
    · exact ha (congrFun h0 0)
    · exact hb (congrFun h0 1)
  constructor
  · rintro ⟨_, horth, hlin⟩
    have mem_z0 : ∀ a b : ℤ, ![a, b, 0] ∈ Matrix.intLatticeSubgroup example2MatA :=
      fun a b ↦ (intLatticeSubgroup_example2MatA ![a, b, 0]).mpr ⟨0, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlin⟩
    · have h0 := horth ![0, 0, 0] (mem_z0 0 0)
      rwa [h00, ite_eq_left_iff.mpr fun hn ↦ (hn eq_z0).elim] at h0
    · simpa [h10, nz 1 0 (Or.inl (by decide))] using horth ![1, 0, 0] (mem_z0 1 0)
    · simpa [h20, nz 2 0 (Or.inl (by decide))] using horth ![2, 0, 0] (mem_z0 2 0)
    · simpa [h30, nz 3 0 (Or.inl (by decide))] using horth ![3, 0, 0] (mem_z0 3 0)
    · simpa [h31, nz 3 1 (Or.inl (by decide))] using horth ![3, 1, 0] (mem_z0 3 1)
    · simpa [h21, nz 2 1 (Or.inl (by decide))] using horth ![2, 1, 0] (mem_z0 2 1)
    · simpa [h11, nz 1 1 (Or.inl (by decide))] using horth ![1, 1, 0] (mem_z0 1 1)
    · simpa [h01, nz 0 1 (Or.inr (by decide))] using horth ![0, 1, 0] (mem_z0 0 1)
    · simpa [hm11, nz (-1) 1 (Or.inl (by decide))] using horth ![-1, 1, 0] (mem_z0 (-1) 1)
    · simpa [hm21, nz (-2) 1 (Or.inl (by decide))] using horth ![-2, 1, 0] (mem_z0 (-2) 1)
    · simpa [hm31, nz (-3) 1 (Or.inl (by decide))] using horth ![-3, 1, 0] (mem_z0 (-3) 1)
  · rintro ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩
    refine ⟨⟨3, hcube⟩, fun m hm ↦ ?_, e11⟩
    rcases (intLatticeSubgroup_example2MatA m).mp hm with ⟨r, hr⟩
    by_cases hout : m 0 < -3 ∨ 3 < m 0 ∨ m 1 < -1 ∨ 1 < m 1 ∨ m 2 < -1 ∨ 1 < m 2
    · have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0] at hout; simp at hout
      rw [ite_eq_right_iff.mpr fun h0 ↦ (hm_ne h0).elim]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [mem_example2Support_iff] at hn; simp only [Finset.mem_Icc] at hn
      have hnot : n + m ∉ example2Support := by
        rw [mem_example2Support_iff]; simp only [Finset.mem_Icc, Pi.add_apply]; omega
      rw [hsupp _ hnot, mul_zero]
    · push Not at hout
      rcases hout with ⟨ha1, ha2, hb1, hb2, hc1, hc2⟩
      have hm2 : m 2 = 0 := by omega
      rw [show m = ![m 0, m 1, 0] by ext i; fin_cases i <;> simp [hm2]]
      have neg_ab : ∀ a b : ℤ, autoCorr h ![a, b, 0] = autoCorr h ![-a, -b, 0] := fun a b ↦ by
        rw [← autoCorr_neg hsupp]; congr 1; ext i; fin_cases i <;> simp
      have if_nz : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
          (if (![a, b, 0] : Fin 3 → ℤ) = 0 then (1 : ℝ) else 0) = 0 :=
        fun a b hab ↦ ite_eq_right_iff.mpr fun h0 ↦ (nz a b hab h0).elim
      have hb1_eq : ∀ a : ℤ, -3 ≤ a → a ≤ 3 → autoCorr h ![a, 1, 0] = 0 := fun a hlo hhi ↦ by
        have hac : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
        rcases hac with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hm31, e10]
        · rw [hm21, e9]
        · rw [hm11, e8]
        · rw [h01, e7]
        · rw [h11, e6]
        · rw [h21, e5]
        · rw [h31, e4]
      have hb0_pos : ∀ a : ℤ, 1 ≤ a → a ≤ 3 → autoCorr h ![a, 0, 0] = 0 := fun a hlo hhi ↦ by
        have hac : a = 1 ∨ a = 2 ∨ a = 3 := by omega
        rcases hac with rfl | rfl | rfl
        · rw [h10, e1]
        · rw [h20, e2]
        · rw [h30, e3]
      have hb_cases : m 1 = -1 ∨ m 1 = 0 ∨ m 1 = 1 := by omega
      rcases hb_cases with hb | hb | hb
      · rw [hb, if_nz _ _ (Or.inr (by decide)), neg_ab, show -(-1 : ℤ) = 1 by rfl]
        exact hb1_eq (-m 0) (by omega) (by omega)
      · rw [hb]
        rcases lt_trichotomy (m 0) 0 with hlt | hzero | hgt
        · rw [if_nz _ _ (Or.inl hlt.ne), neg_ab, neg_zero]
          exact hb0_pos (-m 0) (by omega) (by omega)
        · rw [hzero, ite_eq_left_iff.mpr fun hn ↦ (hn eq_z0).elim, h00, e0]
        · rw [if_nz _ _ (Or.inl hgt.ne')]
          exact hb0_pos (m 0) (by omega) ha2
      · rw [hb, if_nz _ _ (Or.inr (by decide))]
        exact hb1_eq (m 0) ha1 ha2

/-- Every real solution `h` supported on `example2Support` of the 12-equation reduced system
`IsExample2ReducedLawton h` induces a compactly supported Parseval's frame wavelet associated
with `example2MatA` (`det = -2`). -/
theorem isParsevalFrameWavelet_example2_of_reducedLawton {h : (Fin 3 → ℤ) → ℝ}
    (hsupp : ∀ n : Fin 3 → ℤ, n ∉ example2Support → h n = 0)
    (hlaw12 : IsExample2ReducedLawton h) :
    let hlaw := (isFiniteLawtonSolution_example2_iff hsupp).mpr hlaw12
    let ψ := waveletPsi isExpansive_example2MatA det_natAbs_example2MatA
      isPartitionTriple_example2MatA hlaw
    IsParsevalFrameWavelet example2MatA ψ ∧
      ∃ ψc : EuclideanSpace ℝ (Fin 3) → ℂ, HasCompactSupport ψc ∧ Measurable ψc ∧
        ψc =ᵐ[MeasureTheory.volume] (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) := by
  intro hlaw ψ
  exact ⟨isParsevalFrameWavelet_waveletPsi isExpansive_example2MatA det_natAbs_example2MatA
      isPartitionTriple_example2MatA hlaw,
    exists_compactSupport_ae_eq_waveletPsi isExpansive_example2MatA det_natAbs_example2MatA
      isPartitionTriple_example2MatA hlaw⟩

end ReducedLawtonSystem

/-! ### 3. Table 1 Numerical Solutions and Residual Bounds -/

section TableOneVerification

/-- First 16-tap floating-point approximate solution to `IsExample2ReducedLawton`
(`0` outside `example2Support`). -/
def example2TableSol1 (n : Fin 3 → ℤ) : ℝ :=
  match n 0, n 1, n 2 with
  | 0, 0, 0 => 0.00000000000000003754 | 1, 0, 0 => 0.08378339374280850000
  | 2, 0, 0 => 0.49453510790101500000 | 3, 0, 0 => 0.00000000000000024969
  | 0, 1, 0 => 0.00000000000000002218 | 1, 1, 0 => 0.35330635188230000000
  | 2, 1, 0 => -0.22451807131547000000 | 3, 1, 0 => 0.00000000000000011746
  | 0, 0, 1 => 0.00000000000000007270 | 1, 0, 1 => 0.16226597620431900000
  | 2, 0, 1 => -0.25534514772672400000 | 3, 0, 1 => -0.00000000000000012892
  | 0, 1, 1 => 0.00000000000000004295 | 1, 1, 1 => 0.68425970262500800000
  | 2, 1, 1 => 0.11592624905984000000 | 3, 1, 1 => -0.00000000000000006065
  | _, _, _ => 0

/-- Definitional equation for `example2TableSol1`. -/
theorem example2TableSol1_def :
    example2TableSol1 = fun n ↦
      match n 0, n 1, n 2 with
      | 0, 0, 0 => 0.00000000000000003754 | 1, 0, 0 => 0.08378339374280850000
      | 2, 0, 0 => 0.49453510790101500000 | 3, 0, 0 => 0.00000000000000024969
      | 0, 1, 0 => 0.00000000000000002218 | 1, 1, 0 => 0.35330635188230000000
      | 2, 1, 0 => -0.22451807131547000000 | 3, 1, 0 => 0.00000000000000011746
      | 0, 0, 1 => 0.00000000000000007270 | 1, 0, 1 => 0.16226597620431900000
      | 2, 0, 1 => -0.25534514772672400000 | 3, 0, 1 => -0.00000000000000012892
      | 0, 1, 1 => 0.00000000000000004295 | 1, 1, 1 => 0.68425970262500800000
      | 2, 1, 1 => 0.11592624905984000000 | 3, 1, 1 => -0.00000000000000006065
      | _, _, _ => 0 := by rfl

/-- Pointwise evaluation of `example2TableSol1`. -/
@[simp, grind =]
theorem example2TableSol1_apply (n : Fin 3 → ℤ) :
    example2TableSol1 n =
      match n 0, n 1, n 2 with
      | 0, 0, 0 => 0.00000000000000003754 | 1, 0, 0 => 0.08378339374280850000
      | 2, 0, 0 => 0.49453510790101500000 | 3, 0, 0 => 0.00000000000000024969
      | 0, 1, 0 => 0.00000000000000002218 | 1, 1, 0 => 0.35330635188230000000
      | 2, 1, 0 => -0.22451807131547000000 | 3, 1, 0 => 0.00000000000000011746
      | 0, 0, 1 => 0.00000000000000007270 | 1, 0, 1 => 0.16226597620431900000
      | 2, 0, 1 => -0.25534514772672400000 | 3, 0, 1 => -0.00000000000000012892
      | 0, 1, 1 => 0.00000000000000004295 | 1, 1, 1 => 0.68425970262500800000
      | 2, 1, 1 => 0.11592624905984000000 | 3, 1, 1 => -0.00000000000000006065
      | _, _, _ => 0 := by rfl

/-- `example2TableSol1` vanishes outside `example2Support`. -/
theorem example2TableSol1_eq_zero_of_notMem {n : Fin 3 → ℤ} (hn : n ∉ example2Support) :
    example2TableSol1 n = 0 := by
  rw [mem_example2Support_iff] at hn; simp only [Finset.mem_Icc] at hn
  rw [example2TableSol1_apply]
  split <;> first | rfl | exfalso; exact hn ⟨by omega, by omega, by omega⟩

/-- Second 16-tap floating-point approximate solution to `IsExample2ReducedLawton`
(`0` outside `example2Support`). -/
def example2TableSol2 (n : Fin 3 → ℤ) : ℝ :=
  match n 0, n 1, n 2 with
  | 0, 0, 0 => -0.00000000000000000294 | 1, 0, 0 => 0.03292120287539430000
  | 2, 0, 0 => -0.13290357845020300000 | 3, 0, 0 => 0.00000000000000017890
  | 0, 1, 0 => 0.00000000000000004947 | 1, 1, 0 => 0.55716952051625900000
  | 2, 1, 0 => 0.24991965790058100000 | 3, 1, 0 => -0.00000000000000000691
  | 0, 0, 1 => -0.00000000000000000396 | 1, 0, 1 => 0.04430091724524290000
  | 2, 0, 1 => 0.09876422297993930000 | 3, 0, 1 => -0.00000000000000013295
  | 0, 1, 1 => 0.00000000000000006657 | 1, 1, 1 => 0.74976363753740400000
  | 2, 1, 1 => -0.18572201823152200000 | 3, 1, 1 => 0.00000000000000000514
  | _, _, _ => 0

/-- Definitional equation for `example2TableSol2`. -/
theorem example2TableSol2_def :
    example2TableSol2 = fun n ↦
      match n 0, n 1, n 2 with
      | 0, 0, 0 => -0.00000000000000000294 | 1, 0, 0 => 0.03292120287539430000
      | 2, 0, 0 => -0.13290357845020300000 | 3, 0, 0 => 0.00000000000000017890
      | 0, 1, 0 => 0.00000000000000004947 | 1, 1, 0 => 0.55716952051625900000
      | 2, 1, 0 => 0.24991965790058100000 | 3, 1, 0 => -0.00000000000000000691
      | 0, 0, 1 => -0.00000000000000000396 | 1, 0, 1 => 0.04430091724524290000
      | 2, 0, 1 => 0.09876422297993930000 | 3, 0, 1 => -0.00000000000000013295
      | 0, 1, 1 => 0.00000000000000006657 | 1, 1, 1 => 0.74976363753740400000
      | 2, 1, 1 => -0.18572201823152200000 | 3, 1, 1 => 0.00000000000000000514
      | _, _, _ => 0 := by rfl

/-- Pointwise evaluation of `example2TableSol2`. -/
@[simp, grind =]
theorem example2TableSol2_apply (n : Fin 3 → ℤ) :
    example2TableSol2 n =
      match n 0, n 1, n 2 with
      | 0, 0, 0 => -0.00000000000000000294 | 1, 0, 0 => 0.03292120287539430000
      | 2, 0, 0 => -0.13290357845020300000 | 3, 0, 0 => 0.00000000000000017890
      | 0, 1, 0 => 0.00000000000000004947 | 1, 1, 0 => 0.55716952051625900000
      | 2, 1, 0 => 0.24991965790058100000 | 3, 1, 0 => -0.00000000000000000691
      | 0, 0, 1 => -0.00000000000000000396 | 1, 0, 1 => 0.04430091724524290000
      | 2, 0, 1 => 0.09876422297993930000 | 3, 0, 1 => -0.00000000000000013295
      | 0, 1, 1 => 0.00000000000000006657 | 1, 1, 1 => 0.74976363753740400000
      | 2, 1, 1 => -0.18572201823152200000 | 3, 1, 1 => 0.00000000000000000514
      | _, _, _ => 0 := by rfl

/-- `example2TableSol2` vanishes outside `example2Support`. -/
theorem example2TableSol2_eq_zero_of_notMem {n : Fin 3 → ℤ} (hn : n ∉ example2Support) :
    example2TableSol2 n = 0 := by
  rw [mem_example2Support_iff] at hn; simp only [Finset.mem_Icc] at hn
  rw [example2TableSol2_apply]
  split <;> first | rfl | exfalso; exact hn ⟨by omega, by omega, by omega⟩

/-- Residual vector (left-hand side minus right-hand side) for each of the 12 equations in
`IsExample2ReducedLawton`. -/
def example2LawtonResiduals (h : (Fin 3 → ℤ) → ℝ) (i : Fin 12) : ℝ :=
  match i with
  | ⟨0, _⟩ => (∑ n ∈ example2Support, h n ^ 2) - 1
  | ⟨1, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 3, (h ![k, 0, 0] * h ![1 + k, 0, 0] +
      h ![k, 0, 1] * h ![1 + k, 0, 1] + h ![k, 1, 0] * h ![1 + k, 1, 0] +
      h ![k, 1, 1] * h ![1 + k, 1, 1])
  | ⟨2, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 2, (h ![k, 0, 0] * h ![2 + k, 0, 0] +
      h ![k, 0, 1] * h ![2 + k, 0, 1] + h ![k, 1, 0] * h ![2 + k, 1, 0] +
      h ![k, 1, 1] * h ![2 + k, 1, 1])
  | ⟨3, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 1, (h ![k, 0, 0] * h ![3 + k, 0, 0] +
      h ![k, 0, 1] * h ![3 + k, 0, 1] + h ![k, 1, 0] * h ![3 + k, 1, 0] +
      h ![k, 1, 1] * h ![3 + k, 1, 1])
  | ⟨4, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 0, (h ![k, 0, 0] * h ![3 + k, 1, 0] +
      h ![k, 0, 1] * h ![3 + k, 1, 1])
  | ⟨5, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 1, (h ![k, 0, 0] * h ![2 + k, 1, 0] +
      h ![k, 0, 1] * h ![2 + k, 1, 1])
  | ⟨6, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 2, (h ![k, 0, 0] * h ![1 + k, 1, 0] +
      h ![k, 0, 1] * h ![1 + k, 1, 1])
  | ⟨7, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 3, (h ![k, 0, 0] * h ![k, 1, 0] +
      h ![k, 0, 1] * h ![k, 1, 1])
  | ⟨8, _⟩ => ∑ k ∈ Finset.Icc (1 : ℤ) 3, (h ![k, 0, 0] * h ![k - 1, 1, 0] +
      h ![k, 0, 1] * h ![k - 1, 1, 1])
  | ⟨9, _⟩ => ∑ k ∈ Finset.Icc (2 : ℤ) 3, (h ![k, 0, 0] * h ![k - 2, 1, 0] +
      h ![k, 0, 1] * h ![k - 2, 1, 1])
  | ⟨10, _⟩ => ∑ k ∈ Finset.Icc (3 : ℤ) 3, (h ![k, 0, 0] * h ![k - 3, 1, 0] +
      h ![k, 0, 1] * h ![k - 3, 1, 1])
  | ⟨11, _⟩ => (∑ n ∈ example2Support, h n) - Real.sqrt 2

/-- Definitional equation for `example2LawtonResiduals`. -/
theorem example2LawtonResiduals_def (h : (Fin 3 → ℤ) → ℝ) :
    example2LawtonResiduals h = fun i ↦
      match i with
      | ⟨0, _⟩ => (∑ n ∈ example2Support, h n ^ 2) - 1
      | ⟨1, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 3, (h ![k, 0, 0] * h ![1 + k, 0, 0] +
          h ![k, 0, 1] * h ![1 + k, 0, 1] + h ![k, 1, 0] * h ![1 + k, 1, 0] +
          h ![k, 1, 1] * h ![1 + k, 1, 1])
      | ⟨2, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 2, (h ![k, 0, 0] * h ![2 + k, 0, 0] +
          h ![k, 0, 1] * h ![2 + k, 0, 1] + h ![k, 1, 0] * h ![2 + k, 1, 0] +
          h ![k, 1, 1] * h ![2 + k, 1, 1])
      | ⟨3, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 1, (h ![k, 0, 0] * h ![3 + k, 0, 0] +
          h ![k, 0, 1] * h ![3 + k, 0, 1] + h ![k, 1, 0] * h ![3 + k, 1, 0] +
          h ![k, 1, 1] * h ![3 + k, 1, 1])
      | ⟨4, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 0, (h ![k, 0, 0] * h ![3 + k, 1, 0] +
          h ![k, 0, 1] * h ![3 + k, 1, 1])
      | ⟨5, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 1, (h ![k, 0, 0] * h ![2 + k, 1, 0] +
          h ![k, 0, 1] * h ![2 + k, 1, 1])
      | ⟨6, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 2, (h ![k, 0, 0] * h ![1 + k, 1, 0] +
          h ![k, 0, 1] * h ![1 + k, 1, 1])
      | ⟨7, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 3, (h ![k, 0, 0] * h ![k, 1, 0] +
          h ![k, 0, 1] * h ![k, 1, 1])
      | ⟨8, _⟩ => ∑ k ∈ Finset.Icc (1 : ℤ) 3, (h ![k, 0, 0] * h ![k - 1, 1, 0] +
          h ![k, 0, 1] * h ![k - 1, 1, 1])
      | ⟨9, _⟩ => ∑ k ∈ Finset.Icc (2 : ℤ) 3, (h ![k, 0, 0] * h ![k - 2, 1, 0] +
          h ![k, 0, 1] * h ![k - 2, 1, 1])
      | ⟨10, _⟩ => ∑ k ∈ Finset.Icc (3 : ℤ) 3, (h ![k, 0, 0] * h ![k - 3, 1, 0] +
          h ![k, 0, 1] * h ![k - 3, 1, 1])
      | ⟨11, _⟩ => (∑ n ∈ example2Support, h n) - Real.sqrt 2 := by rfl

/-- Componentwise evaluation of `example2LawtonResiduals`. -/
@[simp, grind =]
theorem example2LawtonResiduals_apply (h : (Fin 3 → ℤ) → ℝ) (i : Fin 12) :
    example2LawtonResiduals h i =
      match i with
      | ⟨0, _⟩ => (∑ n ∈ example2Support, h n ^ 2) - 1
      | ⟨1, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 3, (h ![k, 0, 0] * h ![1 + k, 0, 0] +
          h ![k, 0, 1] * h ![1 + k, 0, 1] + h ![k, 1, 0] * h ![1 + k, 1, 0] +
          h ![k, 1, 1] * h ![1 + k, 1, 1])
      | ⟨2, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 2, (h ![k, 0, 0] * h ![2 + k, 0, 0] +
          h ![k, 0, 1] * h ![2 + k, 0, 1] + h ![k, 1, 0] * h ![2 + k, 1, 0] +
          h ![k, 1, 1] * h ![2 + k, 1, 1])
      | ⟨3, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 1, (h ![k, 0, 0] * h ![3 + k, 0, 0] +
          h ![k, 0, 1] * h ![3 + k, 0, 1] + h ![k, 1, 0] * h ![3 + k, 1, 0] +
          h ![k, 1, 1] * h ![3 + k, 1, 1])
      | ⟨4, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 0, (h ![k, 0, 0] * h ![3 + k, 1, 0] +
          h ![k, 0, 1] * h ![3 + k, 1, 1])
      | ⟨5, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 1, (h ![k, 0, 0] * h ![2 + k, 1, 0] +
          h ![k, 0, 1] * h ![2 + k, 1, 1])
      | ⟨6, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 2, (h ![k, 0, 0] * h ![1 + k, 1, 0] +
          h ![k, 0, 1] * h ![1 + k, 1, 1])
      | ⟨7, _⟩ => ∑ k ∈ Finset.Icc (0 : ℤ) 3, (h ![k, 0, 0] * h ![k, 1, 0] +
          h ![k, 0, 1] * h ![k, 1, 1])
      | ⟨8, _⟩ => ∑ k ∈ Finset.Icc (1 : ℤ) 3, (h ![k, 0, 0] * h ![k - 1, 1, 0] +
          h ![k, 0, 1] * h ![k - 1, 1, 1])
      | ⟨9, _⟩ => ∑ k ∈ Finset.Icc (2 : ℤ) 3, (h ![k, 0, 0] * h ![k - 2, 1, 0] +
          h ![k, 0, 1] * h ![k - 2, 1, 1])
      | ⟨10, _⟩ => ∑ k ∈ Finset.Icc (3 : ℤ) 3, (h ![k, 0, 0] * h ![k - 3, 1, 0] +
          h ![k, 0, 1] * h ![k - 3, 1, 1])
      | ⟨11, _⟩ => (∑ n ∈ example2Support, h n) - Real.sqrt 2 := by rfl

/-- `IsExample2ReducedLawton h` holds if and only if all 12 components of `example2LawtonResiduals`
vanish. -/
theorem isExample2ReducedLawton_iff_residuals_eq_zero (h : (Fin 3 → ℤ) → ℝ) :
    IsExample2ReducedLawton h ↔ ∀ i : Fin 12, example2LawtonResiduals h i = 0 := by
  rw [isExample2ReducedLawton_iff]
  refine ⟨fun ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ i ↦ ?_, fun hall ↦
    ⟨sub_eq_zero.mp (hall ⟨0, by decide⟩), hall ⟨1, by decide⟩, hall ⟨2, by decide⟩,
      hall ⟨3, by decide⟩, hall ⟨4, by decide⟩, hall ⟨5, by decide⟩, hall ⟨6, by decide⟩,
      hall ⟨7, by decide⟩, hall ⟨8, by decide⟩, hall ⟨9, by decide⟩, hall ⟨10, by decide⟩,
      sub_eq_zero.mp (hall ⟨11, by decide⟩)⟩⟩
  fin_cases i <;> rw [example2LawtonResiduals_apply] <;>
    first | exact sub_eq_zero.mpr e0 | exact sub_eq_zero.mpr e11 | assumption

private lemma abs_sub_sqrt_two_lt {s : ℝ}
    (hlo : (141421356237310 : ℝ) / 10 ^ 14 - (10 : ℝ) ^ (-10 : ℤ) < s)
    (hhi : s < (141421356237309 : ℝ) / 10 ^ 14 + (10 : ℝ) ^ (-10 : ℤ)) :
    |s - Real.sqrt 2| < (10 : ℝ) ^ (-10 : ℤ) := by
  have hsq_lo : (141421356237309 : ℝ) / 10 ^ 14 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by positivity)]; norm_num
  have hsq_hi : Real.sqrt 2 < (141421356237310 : ℝ) / 10 ^ 14 := by
    rw [Real.sqrt_lt' (by positivity)]; norm_num
  rw [abs_lt]
  exact ⟨calc -(10 : ℝ) ^ (-10 : ℤ)
      = ((141421356237310 : ℝ) / 10 ^ 14 - (10 : ℝ) ^ (-10 : ℤ)) -
          (141421356237310 : ℝ) / 10 ^ 14 := by ring
    _ < s - Real.sqrt 2 := sub_lt_sub hlo hsq_hi,
   calc s - Real.sqrt 2
      < ((141421356237309 : ℝ) / 10 ^ 14 + (10 : ℝ) ^ (-10 : ℤ)) -
          (141421356237309 : ℝ) / 10 ^ 14 := sub_lt_sub hhi hsq_lo
    _ = (10 : ℝ) ^ (-10 : ℤ) := by ring⟩

/-- Every equation of the reduced Lawton system is satisfied by `example2TableSol1` with residual
strictly smaller than `10⁻¹⁰`. -/
theorem example2TableSol1_residuals_lt :
    ∀ i : Fin 12, |example2LawtonResiduals example2TableSol1 i| < (10 : ℝ) ^ (-10 : ℤ) := by
  let s := example2TableSol1
  have hv :
      s ![0, 0, 0] = 0.00000000000000003754 ∧ s ![1, 0, 0] = 0.08378339374280850000 ∧
      s ![2, 0, 0] = 0.49453510790101500000 ∧ s ![3, 0, 0] = 0.00000000000000024969 ∧
      s ![0, 1, 0] = 0.00000000000000002218 ∧ s ![1, 1, 0] = 0.35330635188230000000 ∧
      s ![2, 1, 0] = -0.22451807131547000000 ∧ s ![3, 1, 0] = 0.00000000000000011746 ∧
      s ![0, 0, 1] = 0.00000000000000007270 ∧ s ![1, 0, 1] = 0.16226597620431900000 ∧
      s ![2, 0, 1] = -0.25534514772672400000 ∧ s ![3, 0, 1] = -0.00000000000000012892 ∧
      s ![0, 1, 1] = 0.00000000000000004295 ∧ s ![1, 1, 1] = 0.68425970262500800000 ∧
      s ![2, 1, 1] = 0.11592624905984000000 ∧ s ![3, 1, 1] = -0.00000000000000006065 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨v000, v100, v200, v300, v010, v110, v210, v310,
    v001, v101, v201, v301, v011, v111, v211, v311⟩ := hv
  have v4 : ∀ b c : ℤ, example2TableSol1 ![4, b, c] = 0 := fun _ _ ↦ rfl
  intro i
  fin_cases i <;> (dsimp only; rw [example2LawtonResiduals_apply]; dsimp only)
  · rw [sum_example2Support_expand (fun n ↦ example2TableSol1 n ^ 2)]
    norm_num [s, v000, v100, v200, v300, v010, v110, v210, v310,
      v001, v101, v201, v301, v011, v111, v211, v311]
  · rw [sum_icc_0_3]; norm_num [s, v000, v100, v200, v300, v010, v110, v210, v310,
      v001, v101, v201, v301, v011, v111, v211, v311, v4 0 0, v4 0 1, v4 1 0, v4 1 1]
  · rw [sum_icc_0_2]; norm_num [s, v000, v100, v200, v300, v010, v110, v210, v310,
      v001, v101, v201, v301, v011, v111, v211, v311, v4 0 0, v4 0 1, v4 1 0, v4 1 1]
  · rw [sum_icc_0_1]; norm_num [s, v000, v300, v001, v301, v010, v310, v011, v311,
      v4 0 0, v4 0 1, v4 1 0, v4 1 1]
  · rw [sum_icc_0_0]; norm_num [s, v000, v310, v001, v311]
  · rw [sum_icc_0_1]; norm_num [s, v000, v210, v001, v211, v100, v310, v101, v311]
  · rw [sum_icc_0_2]; norm_num [s, v000, v110, v001, v111, v100, v210, v101, v211,
      v200, v310, v201, v311]
  · rw [sum_icc_0_3]; norm_num [s, v000, v010, v001, v011, v100, v110, v101, v111,
      v200, v210, v201, v211, v300, v310, v301, v311]
  · rw [sum_icc_1_3]; norm_num [s, v100, v010, v101, v011, v200, v110, v201, v111,
      v300, v210, v301, v211]
  · rw [sum_icc_2_3]; norm_num [s, v200, v010, v201, v011, v300, v110, v301, v111]
  · rw [sum_icc_3_3]; norm_num [s, v300, v010, v301, v011]
  · refine abs_sub_sqrt_two_lt ?_ ?_ <;> rw [sum_example2Support_expand example2TableSol1] <;>
      norm_num [s, v000, v100, v200, v300, v010, v110, v210, v310,
        v001, v101, v201, v301, v011, v111, v211, v311]

/-- Every equation of the reduced Lawton system is satisfied by `example2TableSol2` with residual
strictly smaller than `10⁻¹⁰`. -/
theorem example2TableSol2_residuals_lt :
    ∀ i : Fin 12, |example2LawtonResiduals example2TableSol2 i| < (10 : ℝ) ^ (-10 : ℤ) := by
  let s := example2TableSol2
  have hv :
      s ![0, 0, 0] = -0.00000000000000000294 ∧ s ![1, 0, 0] = 0.03292120287539430000 ∧
      s ![2, 0, 0] = -0.13290357845020300000 ∧ s ![3, 0, 0] = 0.00000000000000017890 ∧
      s ![0, 1, 0] = 0.00000000000000004947 ∧ s ![1, 1, 0] = 0.55716952051625900000 ∧
      s ![2, 1, 0] = 0.24991965790058100000 ∧ s ![3, 1, 0] = -0.00000000000000000691 ∧
      s ![0, 0, 1] = -0.00000000000000000396 ∧ s ![1, 0, 1] = 0.04430091724524290000 ∧
      s ![2, 0, 1] = 0.09876422297993930000 ∧ s ![3, 0, 1] = -0.00000000000000013295 ∧
      s ![0, 1, 1] = 0.00000000000000006657 ∧ s ![1, 1, 1] = 0.74976363753740400000 ∧
      s ![2, 1, 1] = -0.18572201823152200000 ∧ s ![3, 1, 1] = 0.00000000000000000514 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨v000, v100, v200, v300, v010, v110, v210, v310,
    v001, v101, v201, v301, v011, v111, v211, v311⟩ := hv
  have v4 : ∀ b c : ℤ, example2TableSol2 ![4, b, c] = 0 := fun _ _ ↦ rfl
  intro i
  fin_cases i <;> (dsimp only; rw [example2LawtonResiduals_apply]; dsimp only)
  · rw [sum_example2Support_expand (fun n ↦ example2TableSol2 n ^ 2)]
    norm_num [s, v000, v100, v200, v300, v010, v110, v210, v310,
      v001, v101, v201, v301, v011, v111, v211, v311]
  · rw [sum_icc_0_3]; norm_num [s, v000, v100, v200, v300, v010, v110, v210, v310,
      v001, v101, v201, v301, v011, v111, v211, v311, v4 0 0, v4 0 1, v4 1 0, v4 1 1]
  · rw [sum_icc_0_2]; norm_num [s, v000, v100, v200, v300, v010, v110, v210, v310,
      v001, v101, v201, v301, v011, v111, v211, v311, v4 0 0, v4 0 1, v4 1 0, v4 1 1]
  · rw [sum_icc_0_1]; norm_num [s, v000, v300, v001, v301, v010, v310, v011, v311,
      v4 0 0, v4 0 1, v4 1 0, v4 1 1]
  · rw [sum_icc_0_0]; norm_num [s, v000, v310, v001, v311]
  · rw [sum_icc_0_1]; norm_num [s, v000, v210, v001, v211, v100, v310, v101, v311]
  · rw [sum_icc_0_2]; norm_num [s, v000, v110, v001, v111, v100, v210, v101, v211,
      v200, v310, v201, v311]
  · rw [sum_icc_0_3]; norm_num [s, v000, v010, v001, v011, v100, v110, v101, v111,
      v200, v210, v201, v211, v300, v310, v301, v311]
  · rw [sum_icc_1_3]; norm_num [s, v100, v010, v101, v011, v200, v110, v201, v111,
      v300, v210, v301, v211]
  · rw [sum_icc_2_3]; norm_num [s, v200, v010, v201, v011, v300, v110, v301, v111]
  · rw [sum_icc_3_3]; norm_num [s, v300, v010, v301, v011]
  · refine abs_sub_sqrt_two_lt ?_ ?_ <;> rw [sum_example2Support_expand example2TableSol2] <;>
      norm_num [s, v000, v100, v200, v300, v010, v110, v210, v310,
        v001, v101, v201, v301, v011, v111, v211, v311]

end TableOneVerification

end Papers.arxiv_1608_00208
