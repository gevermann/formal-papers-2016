module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua You, Man Yang, JInxi Li, Liyong Ren,
   "Spectrum of a class of matrices and its applications", arXiv:1612.00648,
   https://arxiv.org/abs/1612.00648. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Probability.Queueing.HypoexponentialRate

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Preliminaries on Matrix Orders, Perron–Frobenius Bounds, and Graph/Digraph Spectral Radii

This module formalizes the definitions, Perron–Frobenius preliminaries, monotonicity laws, and
row-sum spectral bounds from Section 1 and Lemma 2.1–2.4 of Lihua You, Man Yang, Jinxi Li, and
Liyong Ren, *Spectrum of a class of matrices and its applications* (`arXiv:1612.00648v1`),
proved in Lean under standard Lean axioms. Directed-digraph matrices, subdigraph monotonicity, and
complete/cycle extremal bounds live in `Papers/arxiv_1612_00648/DigraphSpectra.lean`.

## Main declarations

- **Matrix entrywise orders and row-sum Perron–Frobenius theory**:
  `matrixLe`, `matrixLt`, `matrixStrictLt`, `realSpectralRadius_reindex`,
  `realSpectralRadius_mono`, `realSpectralRadius_lt_of_matrixLt`, `matrixRowSum`,
  `inf_matrixRowSum_le_realSpectralRadius`, `realSpectralRadius_le_sup_matrixRowSum`,
  `realSpectralRadius_eq_inf_or_sup_matrixRowSum_iff`, `realSpectralRadius_eq_of_matrixRowSum_eq`,
  `isIrreducible_of_matrixLe`, `exists_pos_unit_eigenvector_of_isIrreducible`.
- **Undirected graph spectral radii and Perron–Frobenius properties**:
  `graphAdjSpectralRadius`, `graphSignlessLapSpectralRadius`, `lapSpectralRadius`,
  `lapSpectralRadius_eq_maxLapEigenvalue`, `distSpectralRadius`, `distLapSpectralRadius`,
  isomorphism invariance, irreducibility and positive unit eigenvectors for `A(G)`, `Q(G)`,
  `D(G)`, and `Q_D(G)` on connected nontrivial graphs, and undirected spanning-subgraph
  monotonicity (`graph_adj_signlessLap_mono`, `graph_adj_signlessLap_lt_of_lt`,
  `graph_dist_distSignlessLap_anti`, `graph_dist_distSignlessLap_lt_of_lt`).

## Source correspondence

All references below correspond to `main.tex` (`arXiv:1612.00648v1`,
lines 90–243):
- Section 1 (lines 93–126): undirected adjacency, (signless) Laplacian, distance, and distance
  (signless) Laplacian matrices and spectral radii, together with Perron–Frobenius irreducibility
  and positive unit eigenvectors (`[Nontrivial V]` is included when strict positivity of the
  spectral radius or irreducibility on loopless carriers is asserted, since a 1-vertex loopless
  graph has zero matrix).
- Definition 2.1: `matrixLe`, `matrixLt`, `matrixStrictLt`.
- Lemma 2.2: `realSpectralRadius_mono`, `realSpectralRadius_lt_of_matrixLt`.
- Corollary 2.3 (`\label{cor23}`, undirected part): `graph_adj_signlessLap_mono`,
  `graph_adj_signlessLap_lt_of_lt`, `graph_dist_distSignlessLap_anti`,
  `graph_dist_distSignlessLap_lt_of_lt`.
- Lemma 2.4: `inf_matrixRowSum_le_realSpectralRadius`,
  `realSpectralRadius_le_sup_matrixRowSum`, `realSpectralRadius_eq_inf_or_sup_matrixRowSum_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_1612_00648

/-! ### 1. Matrix Entrywise Orders, Reindexing, Monotonicity, and Row-Sum Bounds -/

section MatrixPreliminaries

/-- Entrywise weak inequality `A ≤ B` (`∀ i j, A i j ≤ B i j`) on real matrices. -/
def matrixLe {m n : Type*} (A B : Matrix m n ℝ) : Prop :=
  ∀ i j, A i j ≤ B i j

/-- Definitional unfolding of `matrixLe`. -/
lemma matrixLe_def {m n : Type*} (A B : Matrix m n ℝ) :
    matrixLe A B = ∀ i j, A i j ≤ B i j := rfl

/-- Entrywise characterization of `matrixLe`. -/
@[simp, grind =]
theorem matrixLe_iff {m n : Type*} {A B : Matrix m n ℝ} :
    matrixLe A B ↔ ∀ i j, A i j ≤ B i j := Iff.rfl

/-- Entrywise semistrict inequality `A < B` (`A ≤ B ∧ A ≠ B`) on real matrices. -/
def matrixLt {m n : Type*} (A B : Matrix m n ℝ) : Prop :=
  matrixLe A B ∧ A ≠ B

/-- Definitional unfolding of `matrixLt`. -/
lemma matrixLt_def {m n : Type*} (A B : Matrix m n ℝ) :
    matrixLt A B = (matrixLe A B ∧ A ≠ B) := rfl

/-- Characterization of `matrixLt` as entrywise `≤` together with `A ≠ B`. -/
@[simp, grind =]
theorem matrixLt_iff {m n : Type*} {A B : Matrix m n ℝ} :
    matrixLt A B ↔ (∀ i j, A i j ≤ B i j) ∧ A ≠ B := Iff.rfl

/-- Strict entrywise inequality `A ≪ B` (`∀ i j, A i j < B i j`) on real matrices. -/
def matrixStrictLt {m n : Type*} (A B : Matrix m n ℝ) : Prop :=
  ∀ i j, A i j < B i j

/-- Definitional unfolding of `matrixStrictLt`. -/
lemma matrixStrictLt_def {m n : Type*} (A B : Matrix m n ℝ) :
    matrixStrictLt A B = ∀ i j, A i j < B i j := rfl

/-- Entrywise characterization of `matrixStrictLt`. -/
@[simp, grind =]
theorem matrixStrictLt_iff {m n : Type*} {A B : Matrix m n ℝ} :
    matrixStrictLt A B ↔ ∀ i j, A i j < B i j := Iff.rfl

/-- Reflexivity of `matrixLe`. -/
theorem matrixLe_refl {m n : Type*} (A : Matrix m n ℝ) : matrixLe A A :=
  fun _ _ ↦ le_rfl

/-- Transitivity of `matrixLe`. -/
theorem matrixLe_trans {m n : Type*} {A B C : Matrix m n ℝ}
    (hAB : matrixLe A B) (hBC : matrixLe B C) : matrixLe A C :=
  fun i j ↦ (hAB i j).trans (hBC i j)

/-- Antisymmetry of `matrixLe`. -/
theorem matrixLe_antisymm {m n : Type*} {A B : Matrix m n ℝ}
    (hAB : matrixLe A B) (hBA : matrixLe B A) : A = B :=
  Matrix.ext fun i j ↦ le_antisymm (hAB i j) (hBA i j)

/-- On nonempty index types, `matrixStrictLt A B` implies `matrixLt A B`. -/
theorem matrixLt_of_matrixStrictLt {m n : Type*} [Nonempty m] [Nonempty n]
    {A B : Matrix m n ℝ} (h : matrixStrictLt A B) : matrixLt A B := by
  obtain ⟨i⟩ := ‹Nonempty m›
  obtain ⟨j⟩ := ‹Nonempty n›
  exact ⟨fun a b ↦ (h a b).le, fun hEq ↦ (h i j).ne (congrFun (congrFun hEq i) j)⟩

private lemma spectrum_map_reindex_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] (e : m ≃ n) (A : Matrix m m ℝ) :
    spectrum ℂ ((A.reindex e e).map Complex.ofRealHom : Matrix n n ℂ) =
      spectrum ℂ (A.map Complex.ofRealHom : Matrix m m ℂ) := by
  have : Nonempty n := ‹Nonempty m›.map e
  ext μ
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨w, hw, hAw⟩
    refine ⟨w ∘ e, fun h0 ↦ hw (funext fun j ↦ by
        simpa using congrFun h0 (e.symm j)), ?_⟩
    ext i
    have hi := congrFun hAw (e i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Pi.smul_apply, Function.comp_apply] at hi ⊢
    rw [← hi]
    refine Fintype.sum_equiv e (fun k ↦ (Complex.ofRealHom (A i k)) * w (e k))
      (fun j ↦ (Complex.ofRealHom (A (e.symm (e i)) (e.symm j))) * w j) fun k ↦ ?_
    simp only [e.symm_apply_apply]
  · rintro ⟨v, hv, hAv⟩
    refine ⟨v ∘ e.symm, fun h0 ↦ hv (funext fun i ↦ by
        simpa using congrFun h0 (e i)), ?_⟩
    ext j
    have hj := congrFun hAv (e.symm j)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Pi.smul_apply, Function.comp_apply] at hj ⊢
    rw [← hj]
    exact Fintype.sum_equiv e.symm
      (fun i ↦ (Complex.ofRealHom (A (e.symm j) (e.symm i))) * v (e.symm i))
      (fun k ↦ (Complex.ofRealHom (A (e.symm j) k)) * v k) fun _ ↦ rfl

/-- Reindexing rows and columns of a square real matrix by the same equivalence preserves
`Matrix.realSpectralRadius`. -/
theorem realSpectralRadius_reindex {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A : Matrix m m ℝ) :
    (A.reindex e e).realSpectralRadius = A.realSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty m with hm | hm
  · have : IsEmpty n := e.symm.isEmpty
    rw [Matrix.realSpectralRadius_isEmpty, Matrix.realSpectralRadius_isEmpty]
  · have : Nonempty n := hm.map e
    have hspec : spectralRadius ℂ ((A.reindex e e).map Complex.ofRealHom : Matrix n n ℂ) =
        spectralRadius ℂ (A.map Complex.ofRealHom : Matrix m m ℂ) := by
      rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum_map_reindex_eq e A]
    rw [Matrix.realSpectralRadius_def, Matrix.realSpectralRadius_def, hspec]

/-- If `A` is irreducible and `A ≤ B` entrywise (`matrixLe A B`), then `B` is irreducible. -/
theorem isIrreducible_of_matrixLe {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.IsIrreducible) (hAB : matrixLe A B) : B.IsIrreducible := by
  refine ⟨fun i j ↦ (hA.nonneg i j).trans (hAB i j), fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hA.connected i j
  let F : @Prefunctor n A.toQuiver n B.toQuiver :=
    @Prefunctor.mk n A.toQuiver n B.toQuiver id fun {u v} e ↦ ⟨lt_of_lt_of_le e.down (hAB u v)⟩
  refine ⟨@Prefunctor.mapPath n A.toQuiver n B.toQuiver F i j p, ?_⟩
  rwa [@Prefunctor.length_mapPath n n A.toQuiver B.toQuiver F i j p]

/-- For any irreducible real square matrix `A` on a nonempty finite index type, `0 < ρ(A)` and
there exists a strictly positive unit eigenvector `v` (`v ⬝ᵥ v = 1`, `A *ᵥ v = ρ(A) • v`). -/
theorem exists_pos_unit_eigenvector_of_isIrreducible {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    0 < A.realSpectralRadius ∧
      ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧ A *ᵥ v = A.realSpectralRadius • v := by
  obtain ⟨r, hr_pos, w, hw_pos, hAw⟩ := hA.exists_mulVec_eq_smul
  have hr_eq : A.realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hA.nonneg hw_pos hAw
  have hw_ne : w ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact fun h0 ↦ (hw_pos i₀).ne' (congrFun h0 i₀)
  have hw_dot : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hw_dot)
  refine ⟨hr_eq ▸ hr_pos, s • w, fun i ↦ mul_pos hs_pos (hw_pos i), ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by
      simp only [s, ← mul_inv, Real.mul_self_sqrt hw_dot.le]
    rw [hsq, inv_mul_cancel₀ hw_dot.ne']
  · rw [Matrix.mulVec_smul, hAw, hr_eq, smul_comm]

/-- Entrywise monotonicity of `Matrix.realSpectralRadius` for nonnegative matrices: if
`0 ≤ A ≤ B` entrywise, then `A.realSpectralRadius ≤ B.realSpectralRadius`. -/
theorem realSpectralRadius_mono {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : matrixLe 0 A) (hAB : matrixLe A B) :
    A.realSpectralRadius ≤ B.realSpectralRadius := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Matrix.realSpectralRadius_isEmpty, Matrix.realSpectralRadius_isEmpty]
  · have hA_nn : ∀ i j, 0 ≤ A i j := hA
    have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hAB i j)
    obtain ⟨r, hr0, hρ, y, hy0, hy_ne, hAy⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA_nn
    have hr_eq : A.realSpectralRadius = r := by
      rw [Matrix.realSpectralRadius_def]
      change (spectralRadius ℂ (A.map (↑) : Matrix n n ℂ)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    have hle_vec : r • y ≤ B *ᵥ y := fun i ↦ by
      rw [← congrFun hAy i]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hy0 j)
    have hof := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hB_nn hy0 hy_ne hle_vec
    change ENNReal.ofReal r ≤
      spectralRadius ℂ (B.map Complex.ofRealHom : Matrix n n ℂ) at hof
    rw [← B.ofReal_realSpectralRadius_eq] at hof
    rw [hr_eq]
    exact (ENNReal.ofReal_le_ofReal_iff B.realSpectralRadius_nonneg).mp hof

/-- Strict entrywise monotonicity of `Matrix.realSpectralRadius` when `B` is irreducible: if
`B.IsIrreducible`, `0 ≤ A`, and `A < B` (`matrixLt A B`), then
`A.realSpectralRadius < B.realSpectralRadius`. -/
theorem realSpectralRadius_lt_of_matrixLt {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hB : B.IsIrreducible) (hA : matrixLe 0 A) (hAB : matrixLt A B) :
    A.realSpectralRadius < B.realSpectralRadius := by
  refine (realSpectralRadius_mono hA hAB.1).lt_of_ne fun heq ↦ hAB.2 ?_
  have hn : Nonempty n := by
    by_contra hemp
    have : IsEmpty n := not_nonempty_iff.mp hemp
    exact hAB.2 (Subsingleton.elim A B)
  obtain ⟨r, hr0, hρ, y, hy0, hy_ne, hAy⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : A.realSpectralRadius = r := by
    rw [Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ (A.map (↑) : Matrix n n ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  obtain ⟨s, -, v, hv_pos, hBv⟩ := hB.exists_mulVec_eq_smul
  have hs_eq : B.realSpectralRadius = s :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hB.nonneg hv_pos hBv
  have hrs : r = s := hr_eq.symm.trans (heq.trans hs_eq)
  have hle_vec : s • y ≤ B *ᵥ y := fun i ↦ by
    rw [← hrs, ← congrFun hAy i]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB.1 i j) (hy0 j)
  have hBy : B *ᵥ y = s • y :=
    hB.mulVec_eq_smul_of_smul_le_mulVec hv_pos hBv hle_vec
  have hy_pos : ∀ j, 0 < y j := hB.pos_of_mulVec_eq_smul hy0 hy_ne hBy
  ext i j
  have hrow : ∑ k : n, (B i k - A i k) * y k = 0 := by
    have hsub : ((B - A) *ᵥ y) i = 0 := by
      rw [Matrix.sub_mulVec, Pi.sub_apply, hBy, hAy, hrs, sub_self]
    simpa only [Matrix.mulVec, dotProduct, Matrix.sub_apply] using hsub
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (sub_nonneg.mpr (hAB.1 i k)) (hy_pos k).le).mp hrow j (Finset.mem_univ j)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_right (hy_pos j).ne')).symm

/-- The `i`-th row sum `∑ j, A i j` of a finite real square matrix `A`. -/
def matrixRowSum {n : Type*} [Fintype n] (A : Matrix n n ℝ) (i : n) : ℝ :=
  ∑ j : n, A i j

/-- Definitional unfolding of `matrixRowSum`. -/
lemma matrixRowSum_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (i : n) :
    matrixRowSum A i = ∑ j : n, A i j := rfl

/-- Coordinate evaluation of `matrixRowSum` as action on the all-ones vector. -/
@[simp, grind =]
theorem matrixRowSum_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ) (i : n) :
    matrixRowSum A i = (A *ᵥ (1 : n → ℝ)) i := by
  simp [matrixRowSum_def, Matrix.mulVec, dotProduct]

/-- Frobenius minimum row-sum lower bound: for any nonnegative matrix `A` on a nonempty finite
index type, `min_i r_i ≤ A.realSpectralRadius`. -/
theorem inf_matrixRowSum_le_realSpectralRadius {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : matrixLe 0 A) :
    Finset.univ.inf' Finset.univ_nonempty (matrixRowSum A) ≤ A.realSpectralRadius := by
  let rmin := Finset.univ.inf' Finset.univ_nonempty (matrixRowSum A)
  have hone_nn : (0 : n → ℝ) ≤ (1 : n → ℝ) := fun _ ↦ zero_le_one
  have hone_ne : (1 : n → ℝ) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact fun h0 ↦ one_ne_zero (congrFun h0 i₀)
  have hle_vec : rmin • (1 : n → ℝ) ≤ A *ᵥ (1 : n → ℝ) := fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, ← matrixRowSum_apply]
    exact Finset.inf'_le (matrixRowSum A) (Finset.mem_univ i)
  have hof := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA hone_nn hone_ne hle_vec
  change ENNReal.ofReal rmin ≤
    spectralRadius ℂ (A.map Complex.ofRealHom : Matrix n n ℂ) at hof
  rw [← A.ofReal_realSpectralRadius_eq] at hof
  exact (ENNReal.ofReal_le_ofReal_iff A.realSpectralRadius_nonneg).mp hof

/-- Frobenius maximum row-sum upper bound: for any nonnegative matrix `A` on a nonempty finite
index type, `A.realSpectralRadius ≤ max_i r_i`. -/
theorem realSpectralRadius_le_sup_matrixRowSum {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : matrixLe 0 A) :
    A.realSpectralRadius ≤ Finset.univ.sup' Finset.univ_nonempty (matrixRowSum A) := by
  let rmax := Finset.univ.sup' Finset.univ_nonempty (matrixRowSum A)
  obtain ⟨r, hr0, hρ, y, hy0, hy_ne, hAy⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : A.realSpectralRadius = r := by
    rw [Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ (A.map (↑) : Matrix n n ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have hy_pos : 0 < y i₀ := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy_ne
    exact lt_of_lt_of_le ((hy0 j).lt_of_ne' hj) (hi₀_max j (Finset.mem_univ j))
  have hrow := congrFun hAy i₀
  rw [Pi.smul_apply, smul_eq_mul] at hrow
  have hbound : r * y i₀ ≤ rmax * y i₀ := by
    calc
      r * y i₀ = (A *ᵥ y) i₀ := hrow.symm
      _ = ∑ j : n, A i₀ j * y j := rfl
      _ ≤ ∑ j : n, A i₀ j * y i₀ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (hA i₀ j)
      _ = matrixRowSum A i₀ * y i₀ := (Finset.sum_mul _ _ _).symm
      _ ≤ rmax * y i₀ := mul_le_mul_of_nonneg_right
          (Finset.le_sup' (matrixRowSum A) (Finset.mem_univ i₀)) hy_pos.le
  rw [hr_eq]
  exact le_of_mul_le_mul_right hbound hy_pos

/-- Frobenius row-sum equality characterization for irreducible matrices: if `A` is irreducible on
a nonempty finite index type, then `A.realSpectralRadius` equals the minimum or maximum row sum of
`A` if and only if all row sums of `A` are equal. -/
theorem realSpectralRadius_eq_inf_or_sup_matrixRowSum_iff {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    (A.realSpectralRadius = Finset.univ.inf' Finset.univ_nonempty (matrixRowSum A) ∨
      A.realSpectralRadius = Finset.univ.sup' Finset.univ_nonempty (matrixRowSum A)) ↔
      ∀ i j : n, matrixRowSum A i = matrixRowSum A j := by
  obtain ⟨r, -, v, hv_pos, hAv⟩ := hA.exists_mulVec_eq_smul
  have hr_eq : A.realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hA.nonneg hv_pos hAv
  constructor
  · rintro (hinf | hsup)
    · have hle_vec : r • (1 : n → ℝ) ≤ A *ᵥ (1 : n → ℝ) := fun i ↦ by
        rw [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, ← hr_eq, hinf, ← matrixRowSum_apply]
        exact Finset.inf'_le (matrixRowSum A) (Finset.mem_univ i)
      have heig := hA.mulVec_eq_smul_of_smul_le_mulVec hv_pos hAv hle_vec
      intro i j
      rw [matrixRowSum_apply, matrixRowSum_apply, heig]
      simp
    · have hle_vec : r • (-1 : n → ℝ) ≤ A *ᵥ (-1 : n → ℝ) := fun i ↦ by
        have hrow_le : matrixRowSum A i ≤ r := by
          rw [← hr_eq, hsup]
          exact Finset.le_sup' (matrixRowSum A) (Finset.mem_univ i)
        have hact : (A *ᵥ (-1 : n → ℝ)) i = -matrixRowSum A i := by
          simp [Matrix.mulVec, dotProduct]
        rw [hact, Pi.smul_apply, Pi.neg_apply, Pi.one_apply, smul_eq_mul, mul_neg, mul_one]
        exact neg_le_neg hrow_le
      have heig := hA.mulVec_eq_smul_of_smul_le_mulVec hv_pos hAv hle_vec
      intro i j
      have hi := congrFun heig i
      have hj := congrFun heig j
      simp only [Matrix.mulVec_neg, Pi.neg_apply, ← matrixRowSum_apply, Pi.smul_apply,
        Pi.one_apply, smul_eq_mul, mul_neg, mul_one] at hi hj
      linarith
  · intro hconst
    obtain ⟨i₀⟩ := ‹Nonempty n›
    left
    have hmin : Finset.univ.inf' Finset.univ_nonempty (matrixRowSum A) = matrixRowSum A i₀ :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ i₀))
        (Finset.le_inf' _ _ fun i _ ↦ (hconst i₀ i).le)
    have hmax : Finset.univ.sup' Finset.univ_nonempty (matrixRowSum A) = matrixRowSum A i₀ :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hconst i i₀).le)
        (Finset.le_sup' _ (Finset.mem_univ i₀))
    exact le_antisymm
      ((realSpectralRadius_le_sup_matrixRowSum hA.nonneg).trans_eq (hmax.trans hmin.symm))
      (inf_matrixRowSum_le_realSpectralRadius hA.nonneg)

/-- Constant row-sum evaluation of `Matrix.realSpectralRadius`: if `A` is entrywise nonnegative on
a nonempty finite index type and every row of `A` sums to `c`, then `A.realSpectralRadius = c`. -/
theorem realSpectralRadius_eq_of_matrixRowSum_eq {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : matrixLe 0 A) {c : ℝ} (hc : ∀ i : n, matrixRowSum A i = c) :
    A.realSpectralRadius = c := by
  have heig : A *ᵥ (1 : n → ℝ) = c • (1 : n → ℝ) := by
    ext i
    rw [← matrixRowSum_apply, hc i, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hA (fun _ ↦ zero_lt_one) heig

end MatrixPreliminaries

/-! ### 2. Undirected Graph Matrices, Spectral Radii, and Spanning-Subgraph Monotonicity -/

section UndirectedGraphSpectra

variable {V W : Type*}

/-- Decidability-free adjacency spectral radius `ρ(G)` of a finite simple graph `G`. -/
noncomputable def graphAdjSpectralRadius [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical exact G.adjSpectralRadius

/-- `graphAdjSpectralRadius G` agrees with `G.adjSpectralRadius` for any `[DecidableRel G.Adj]`. -/
theorem graphAdjSpectralRadius_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphAdjSpectralRadius G = G.adjSpectralRadius := by
  unfold graphAdjSpectralRadius
  exact SimpleGraph.adjSpectralRadius_congr _ _

/-- `graphAdjSpectralRadius G` equals `(G.adjMatrix ℝ).realSpectralRadius`. -/
theorem graphAdjSpectralRadius_eq_realSpectralRadius [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    graphAdjSpectralRadius G = (G.adjMatrix ℝ).realSpectralRadius :=
  graphAdjSpectralRadius_def G

/-- Isomorphic simple graphs have equal `graphAdjSpectralRadius`. -/
theorem graphAdjSpectralRadius_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    graphAdjSpectralRadius G = graphAdjSpectralRadius H := by
  classical
  rw [graphAdjSpectralRadius_def, graphAdjSpectralRadius_def]
  exact e.adjSpectralRadius_eq

/-- Decidability-free signless Laplacian spectral radius `q(G)` of a finite simple graph `G`. -/
noncomputable def graphSignlessLapSpectralRadius [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical exact G.signlessLapSpectralRadius

/-- `graphSignlessLapSpectralRadius G` agrees with `G.signlessLapSpectralRadius`. -/
theorem graphSignlessLapSpectralRadius_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphSignlessLapSpectralRadius G = G.signlessLapSpectralRadius := by
  unfold graphSignlessLapSpectralRadius
  exact SimpleGraph.signlessLapSpectralRadius_congr _ _

/-- `graphSignlessLapSpectralRadius G` equals `(G.signlessLapMatrix ℝ).realSpectralRadius`. -/
theorem graphSignlessLapSpectralRadius_eq_realSpectralRadius [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphSignlessLapSpectralRadius G = (G.signlessLapMatrix ℝ).realSpectralRadius := by
  rw [graphSignlessLapSpectralRadius_def, G.signlessLapSpectralRadius_def]

/-- Isomorphic simple graphs have equal `graphSignlessLapSpectralRadius`. -/
theorem graphSignlessLapSpectralRadius_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    graphSignlessLapSpectralRadius G = graphSignlessLapSpectralRadius H := by
  classical
  rw [graphSignlessLapSpectralRadius_def, graphSignlessLapSpectralRadius_def]
  exact e.signlessLapSpectralRadius_eq

private lemma reindex_lapMatrix [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    (G.lapMatrix ℝ).reindex e e = H.lapMatrix ℝ := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  let u' : V := e.symm u
  let v' : V := e.symm v
  have hu' : e u' = u := e.apply_symm_apply u
  have hv' : e v' = v := e.apply_symm_apply v
  change G.lapMatrix ℝ u' v' = H.lapMatrix ℝ u v
  by_cases huv : u = v
  · subst huv
    have hdeg : H.degree u = G.degree u' := by
      rw [← hu']
      exact e.toEmbedding.degree_eq_of_neighborSet_subset_range
        fun w _ ↦ ⟨e.symm w, e.apply_symm_apply w⟩
    simp [show v' = u' from rfl, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hdeg]
  · have huv' : u' ≠ v' := fun h ↦ huv (by rw [← hu', ← hv', h])
    have hadj : G.Adj u' v' ↔ H.Adj u v := by
      simpa only [hu', hv'] using (e.map_rel_iff (a := u') (b := v')).symm
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, huv, huv', SimpleGraph.adjMatrix_apply,
      hadj]

/-- The Laplacian spectral radius `μ(G)` of a finite simple graph `G`, defined as
`(G.lapMatrix ℝ).realSpectralRadius`. -/
noncomputable def lapSpectralRadius [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical exact (G.lapMatrix ℝ).realSpectralRadius

/-- Definitional evaluation of `lapSpectralRadius` for any decidability instances. -/
theorem lapSpectralRadius_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapSpectralRadius G = (G.lapMatrix ℝ).realSpectralRadius := by
  unfold lapSpectralRadius
  congr 1
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.degree,
      SimpleGraph.neighborFinset]
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, huv, SimpleGraph.adjMatrix_apply]

/-- The Laplacian spectral radius `lapSpectralRadius G` coincides with `G.maxLapEigenvalue`. -/
theorem lapSpectralRadius_eq_maxLapEigenvalue [Fintype V] (G : SimpleGraph V) :
    lapSpectralRadius G = G.maxLapEigenvalue := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [lapSpectralRadius_def, Matrix.realSpectralRadius_isEmpty, G.maxLapEigenvalue_isEmpty]
  · rw [lapSpectralRadius_def]
    let hS := G.isSymm_lapMatrix ℝ
    rw [hS.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue]
    obtain ⟨v, hv1, heig⟩ := hS.exists_unit_eigenvector_minEigenvalue
    have hpsd : 0 ≤ v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) := by
      simpa only [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg v
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hpsd
    have hmax_eq : hS.maxEigenvalue = G.maxLapEigenvalue := by
      rw [hS.maxEigenvalue_eq_eigenvalues₀_zero, G.maxLapEigenvalue_def]
      simp [Fintype.card_pos]
    have hmax_nn : 0 ≤ hS.maxEigenvalue := hmax_eq ▸ G.maxLapEigenvalue_nonneg
    rw [max_eq_left (by linarith), hmax_eq]

/-- Direct identification `(G.lapMatrix ℝ).realSpectralRadius = G.maxLapEigenvalue`. -/
theorem realSpectralRadius_lapMatrix_eq_maxLapEigenvalue [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).realSpectralRadius = G.maxLapEigenvalue := by
  rw [← lapSpectralRadius_def, lapSpectralRadius_eq_maxLapEigenvalue]

/-- Isomorphic simple graphs have equal `lapSpectralRadius`. -/
theorem lapSpectralRadius_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    lapSpectralRadius G = lapSpectralRadius H := by
  classical
  rw [lapSpectralRadius_def, lapSpectralRadius_def, ← reindex_lapMatrix e,
    realSpectralRadius_reindex]

/-- The distance spectral radius `ρ^D(G)` of a finite simple graph `G`, defined as
`(G.distanceMatrix ℝ).realSpectralRadius`. -/
noncomputable def distSpectralRadius [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.distanceMatrix ℝ).realSpectralRadius

/-- Definitional unfolding of `distSpectralRadius`. -/
theorem distSpectralRadius_def [Fintype V] (G : SimpleGraph V) :
    distSpectralRadius G = (G.distanceMatrix ℝ).realSpectralRadius := rfl

/-- Nonnegativity of `distSpectralRadius`. -/
theorem distSpectralRadius_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ distSpectralRadius G :=
  (G.distanceMatrix ℝ).realSpectralRadius_nonneg

/-- On an empty vertex type, `distSpectralRadius` is `0`. -/
@[simp]
theorem distSpectralRadius_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    distSpectralRadius G = 0 :=
  (G.distanceMatrix ℝ).realSpectralRadius_isEmpty

/-- On a nonempty finite vertex type, `distSpectralRadius G` equals `maxEigenvalue` of
`G.distanceMatrix ℝ`. -/
theorem distSpectralRadius_eq_maxEigenvalue [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    distSpectralRadius G = (G.isSymm_distanceMatrix ℝ).maxEigenvalue :=
  (G.isSymm_distanceMatrix ℝ).realSpectralRadius_eq_maxEigenvalue_of_nonneg G.distanceMatrix_nonneg

/-- Isomorphic simple graphs have equal `distSpectralRadius`. -/
theorem distSpectralRadius_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    distSpectralRadius G = distSpectralRadius H := by
  rw [distSpectralRadius_def, distSpectralRadius_def, ← e.reindex_distanceMatrix ℝ,
    realSpectralRadius_reindex]

private lemma distLapMatrix_congr [Fintype V] (G : SimpleGraph V) (d₁ d₂ : DecidableEq V) :
    @SimpleGraph.distLapMatrix V _ d₁ G ℝ _ _ _ =
      @SimpleGraph.distLapMatrix V _ d₂ G ℝ _ _ _ := by
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst hd
  rfl

/-- The distance Laplacian spectral radius `μ^D(G)` of a finite simple graph `G`, defined as
`(G.distLapMatrix ℝ).realSpectralRadius`. -/
noncomputable def distLapSpectralRadius [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical exact (G.distLapMatrix ℝ).realSpectralRadius

/-- Definitional evaluation of `distLapSpectralRadius` for any `[DecidableEq V]`. -/
theorem distLapSpectralRadius_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    distLapSpectralRadius G = (G.distLapMatrix ℝ).realSpectralRadius := by
  unfold distLapSpectralRadius
  exact congrArg Matrix.realSpectralRadius (distLapMatrix_congr G _ _)

/-- On a nonempty finite vertex type, `distLapSpectralRadius G` equals `maxEigenvalue` of
`G.distLapMatrix ℝ`. -/
theorem distLapSpectralRadius_eq_maxEigenvalue [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) :
    distLapSpectralRadius G = (G.isSymm_distLapMatrix ℝ).maxEigenvalue := by
  rw [distLapSpectralRadius_def]
  let hS := G.isSymm_distLapMatrix ℝ
  rw [hS.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue]
  obtain ⟨v, hv1, heig⟩ := hS.exists_unit_eigenvector_minEigenvalue
  have h2nn : 0 ≤ 2 * (v ⬝ᵥ (G.distLapMatrix ℝ *ᵥ v)) := by
    rw [G.two_mul_dotProduct_distLapMatrix_mulVec]
    positivity
  have hmin_nn : 0 ≤ hS.minEigenvalue := by
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at h2nn
    linarith
  have hmin_le_max : hS.minEigenvalue ≤ hS.maxEigenvalue := by
    have hray := hS.dotProduct_mulVec_le_maxEigenvalue_mul v
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hray
    exact hray
  exact max_eq_left (by linarith)

/-- Isomorphic simple graphs have equal `distLapSpectralRadius`. -/
theorem distLapSpectralRadius_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    distLapSpectralRadius G = distLapSpectralRadius H := by
  classical
  rw [distLapSpectralRadius_def, distLapSpectralRadius_def, ← e.reindex_distLapMatrix ℝ,
    realSpectralRadius_reindex]

/-- For a connected finite simple graph on a nontrivial vertex type, `G.signlessLapMatrix ℝ` is
irreducible. -/
theorem isIrreducible_signlessLapMatrix [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.signlessLapMatrix ℝ).IsIrreducible := by
  refine isIrreducible_of_matrixLe hG.isIrreducible_adjMatrix fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv
    simp
  · simp [SimpleGraph.signlessLapMatrix_apply_ne G ℝ huv, SimpleGraph.adjMatrix_apply]

/-- For a connected finite simple graph on a nontrivial vertex type, `G.distanceMatrix ℝ` is
irreducible. -/
theorem isIrreducible_distanceMatrix [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (G.distanceMatrix ℝ).IsIrreducible := by
  classical
  have := Fintype.ofFinite V
  refine isIrreducible_of_matrixLe hG.isIrreducible_adjMatrix fun u v ↦ ?_
  simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.distanceMatrix_apply]
  split_ifs with huv
  · exact_mod_cast hG.pos_dist_of_ne huv.ne
  · exact Nat.cast_nonneg _

/-- For a connected finite simple graph on a nontrivial vertex type, `G.distSignlessLapMatrix ℝ` is
irreducible. -/
theorem isIrreducible_distSignlessLapMatrix [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (G.distSignlessLapMatrix ℝ).IsIrreducible := by
  refine isIrreducible_of_matrixLe (isIrreducible_distanceMatrix hG) fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv
    simp
  · simp [SimpleGraph.distSignlessLapMatrix_apply_ne G ℝ huv]

/-- Perron–Frobenius positivity and unit eigenvectors for `A(G)`, `Q(G)`, `D(G)`, and `Q_D(G)` of a
connected finite simple graph on a nontrivial vertex type. -/
theorem connected_perron_frobenius [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (0 < graphAdjSpectralRadius G ∧
      ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
        G.adjMatrix ℝ *ᵥ v = graphAdjSpectralRadius G • v) ∧
    (0 < graphSignlessLapSpectralRadius G ∧
      ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
        G.signlessLapMatrix ℝ *ᵥ v = graphSignlessLapSpectralRadius G • v) ∧
    (0 < distSpectralRadius G ∧
      ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
        G.distanceMatrix ℝ *ᵥ v = distSpectralRadius G • v) ∧
    (0 < G.distSignlessLapSpectralRadius ∧
      ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
        G.distSignlessLapMatrix ℝ *ᵥ v = G.distSignlessLapSpectralRadius • v) := by
  have : Nonempty V := hG.nonempty
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [graphAdjSpectralRadius_eq_realSpectralRadius]
    exact exists_pos_unit_eigenvector_of_isIrreducible hG.isIrreducible_adjMatrix
  · rw [graphSignlessLapSpectralRadius_eq_realSpectralRadius]
    exact exists_pos_unit_eigenvector_of_isIrreducible (isIrreducible_signlessLapMatrix hG)
  · rw [distSpectralRadius_def]
    exact exists_pos_unit_eigenvector_of_isIrreducible (isIrreducible_distanceMatrix hG)
  · rw [G.distSignlessLapSpectralRadius_def]
    exact exists_pos_unit_eigenvector_of_isIrreducible (isIrreducible_distSignlessLapMatrix hG)

private lemma nontrivial_of_lt_simpleGraph {H G : SimpleGraph V} (h : H < G) : Nontrivial V := by
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  apply h.ne
  ext u v
  cases Subsingleton.elim u v
  simp

/-- Spanning-subgraph monotonicity for `ρ(G)` and `q(G)` on finite simple graphs: if `H ≤ G`, then
`ρ(H) ≤ ρ(G)` and `q(H) ≤ q(G)`. -/
theorem graph_adj_signlessLap_mono [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    graphAdjSpectralRadius H ≤ graphAdjSpectralRadius G ∧
      graphSignlessLapSpectralRadius H ≤ graphSignlessLapSpectralRadius G := by
  classical
  rw [graphAdjSpectralRadius_def, graphAdjSpectralRadius_def,
    graphSignlessLapSpectralRadius_def, graphSignlessLapSpectralRadius_def]
  exact ⟨SimpleGraph.adjSpectralRadius_mono hHG, SimpleGraph.signlessLapSpectralRadius_mono hHG⟩

/-- Strict spanning-subgraph monotonicity for `ρ(G)` and `q(G)` when `G` is connected and `H < G`.
-/
theorem graph_adj_signlessLap_lt_of_lt [Fintype V] {H G : SimpleGraph V} (hG : G.Connected)
    (hHG : H < G) :
    graphAdjSpectralRadius H < graphAdjSpectralRadius G ∧
      graphSignlessLapSpectralRadius H < graphSignlessLapSpectralRadius G := by
  classical
  have : Nontrivial V := nontrivial_of_lt_simpleGraph hHG
  refine ⟨?_, ?_⟩
  · rw [graphAdjSpectralRadius_def, graphAdjSpectralRadius_def]
    exact hG.adjSpectralRadius_lt_of_lt_right hHG
  · rw [graphSignlessLapSpectralRadius_eq_realSpectralRadius,
      graphSignlessLapSpectralRadius_eq_realSpectralRadius]
    refine realSpectralRadius_lt_of_matrixLt (isIrreducible_signlessLapMatrix hG)
      H.signlessLapMatrix_nonneg ⟨fun u v ↦ ?_, fun hEq ↦ hHG.ne ?_⟩
    · by_cases huv : u = v
      · subst huv
        simp only [SimpleGraph.signlessLapMatrix_apply_eq, Nat.cast_le]
        rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun w hw ↦
          (G.mem_neighborFinset u w).mpr (hHG.le ((H.mem_neighborFinset u w).mp hw))
      · simp only [SimpleGraph.signlessLapMatrix_apply_ne _ ℝ huv]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hHG.le h1) h2
        · exact zero_le_one
        · exact le_rfl
    · ext u v
      by_cases huv : u = v
      · subst huv
        simp
      · have hij := congrFun (congrFun hEq u) v
        simp only [SimpleGraph.signlessLapMatrix_apply_ne _ ℝ huv] at hij
        by_cases h1 : H.Adj u v
        · exact iff_of_true h1 (hHG.le h1)
        · by_cases h2 : G.Adj u v
          · simp only [h1, ↓reduceIte, h2] at hij
            norm_num at hij
          · exact iff_of_false h1 h2

private lemma simpleGraph_dist_le_of_le {H G : SimpleGraph V} (hH : H.Connected) (hHG : H ≤ G)
    (u v : V) : G.dist u v ≤ H.dist u v := by
  obtain ⟨p, hp⟩ := (hH u v).exists_walk_length_eq_dist
  rw [← hp, ← SimpleGraph.Walk.length_mapLe hHG p]
  exact SimpleGraph.dist_le (p.mapLe hHG)

/-- Spanning-subgraph antitonicity for `ρ^D(G)` and `q^D(G)` on connected finite simple graphs: if
`H` is connected and `H ≤ G`, then `ρ^D(G) ≤ ρ^D(H)` and `q^D(G) ≤ q^D(H)`. -/
theorem graph_dist_distSignlessLap_anti [Fintype V] {H G : SimpleGraph V} (hH : H.Connected)
    (hHG : H ≤ G) :
    distSpectralRadius G ≤ distSpectralRadius H ∧
      G.distSignlessLapSpectralRadius ≤ H.distSignlessLapSpectralRadius := by
  classical
  have hdist : ∀ u v, G.dist u v ≤ H.dist u v := simpleGraph_dist_le_of_le hH hHG
  have htr : ∀ v, G.transmission v ≤ H.transmission v := fun v ↦
    Finset.sum_le_sum fun w _ ↦ hdist v w
  refine ⟨realSpectralRadius_mono G.distanceMatrix_nonneg fun u v ↦ ?_, ?_⟩
  · simpa only [SimpleGraph.distanceMatrix_apply] using Nat.cast_le (α := ℝ).mpr (hdist u v)
  · rw [G.distSignlessLapSpectralRadius_def, H.distSignlessLapSpectralRadius_def]
    refine realSpectralRadius_mono G.distSignlessLapMatrix_nonneg fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv
      simpa only [SimpleGraph.distSignlessLapMatrix_apply_eq] using
        Nat.cast_le (α := ℝ).mpr (htr u)
    · simpa only [SimpleGraph.distSignlessLapMatrix_apply_ne _ ℝ huv] using
        Nat.cast_le (α := ℝ).mpr (hdist u v)

/-- Strict spanning-subgraph antitonicity for `ρ^D(G)` and `q^D(G)` when `H` is connected and
`H < G`. -/
theorem graph_dist_distSignlessLap_lt_of_lt [Fintype V] {H G : SimpleGraph V} (hH : H.Connected)
    (hHG : H < G) :
    distSpectralRadius G < distSpectralRadius H ∧
      G.distSignlessLapSpectralRadius < H.distSignlessLapSpectralRadius := by
  classical
  have : Nontrivial V := nontrivial_of_lt_simpleGraph hHG
  have hdist : ∀ u v, G.dist u v ≤ H.dist u v := simpleGraph_dist_le_of_le hH hHG.le
  have htr : ∀ v, G.transmission v ≤ H.transmission v := fun v ↦
    Finset.sum_le_sum fun w _ ↦ hdist v w
  obtain ⟨u, v, huvG, huvH⟩ : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
    by_contra! hall
    exact hHG.ne (SimpleGraph.ext (funext₂ fun a b ↦ propext ⟨fun h ↦ hHG.le h, hall a b⟩))
  have hne : u ≠ v := huvG.ne
  have hdG : G.dist u v = 1 :=
    le_antisymm (SimpleGraph.dist_le (SimpleGraph.Walk.cons huvG SimpleGraph.Walk.nil))
      ((hH.mono hHG.le).pos_dist_of_ne hne)
  have hdH_gt : 1 < H.dist u v := by
    have hpos := hH.pos_dist_of_ne hne
    refine lt_of_le_of_ne hpos fun h1 ↦ huvH ?_
    obtain ⟨p, hp⟩ := (hH u v).exists_walk_length_eq_dist
    have hlen1 : p.length = 1 := hp.trans h1.symm
    cases p with
    | nil => simp at hlen1
    | @cons _ w _ hadj q =>
      have hq0 : q.length = 0 := by simpa using hlen1
      cases SimpleGraph.Walk.eq_of_length_eq_zero hq0
      exact hadj
  refine ⟨realSpectralRadius_lt_of_matrixLt (isIrreducible_distanceMatrix hH)
      G.distanceMatrix_nonneg ⟨fun a b ↦ ?_, fun hEq ↦ ?_⟩, ?_⟩
  · simpa only [SimpleGraph.distanceMatrix_apply] using Nat.cast_le (α := ℝ).mpr (hdist a b)
  · have hij : (G.dist u v : ℝ) = (H.dist u v : ℝ) := congrFun (congrFun hEq u) v
    have hij_nat : G.dist u v = H.dist u v := Nat.cast_injective hij
    omega
  · rw [G.distSignlessLapSpectralRadius_def, H.distSignlessLapSpectralRadius_def]
    refine realSpectralRadius_lt_of_matrixLt (isIrreducible_distSignlessLapMatrix hH)
      G.distSignlessLapMatrix_nonneg ⟨fun a b ↦ ?_, fun hEq ↦ ?_⟩
    · by_cases hab : a = b
      · subst hab
        simpa only [SimpleGraph.distSignlessLapMatrix_apply_eq] using
          Nat.cast_le (α := ℝ).mpr (htr a)
      · simpa only [SimpleGraph.distSignlessLapMatrix_apply_ne _ ℝ hab] using
          Nat.cast_le (α := ℝ).mpr (hdist a b)
    · have hij := congrFun (congrFun hEq u) v
      simp only [SimpleGraph.distSignlessLapMatrix_apply_ne _ ℝ hne, Nat.cast_inj] at hij
      omega

/-- Equality characterization for `ρ(H) = ρ(G)` under `H ≤ G` when `G` is connected. -/
theorem graphAdjSpectralRadius_eq_iff_eq_of_le [Fintype V] {H G : SimpleGraph V} (hG : G.Connected)
    (hHG : H ≤ G) :
    graphAdjSpectralRadius H = graphAdjSpectralRadius G ↔ H = G :=
  ⟨fun h ↦ by_contra fun hne ↦ (graph_adj_signlessLap_lt_of_lt hG (lt_of_le_of_ne hHG hne)).1.ne h,
    fun h ↦ h ▸ rfl⟩

/-- Equality characterization for `q(H) = q(G)` under `H ≤ G` when `G` is connected. -/
theorem graphSignlessLapSpectralRadius_eq_iff_eq_of_le [Fintype V] {H G : SimpleGraph V}
    (hG : G.Connected) (hHG : H ≤ G) :
    graphSignlessLapSpectralRadius H = graphSignlessLapSpectralRadius G ↔ H = G :=
  ⟨fun h ↦ by_contra fun hne ↦ (graph_adj_signlessLap_lt_of_lt hG (lt_of_le_of_ne hHG hne)).2.ne h,
    fun h ↦ h ▸ rfl⟩

/-- Equality characterization for `ρ^D(G) = ρ^D(H)` under `H ≤ G` when `H` is connected. -/
theorem distSpectralRadius_eq_iff_eq_of_le [Fintype V] {H G : SimpleGraph V} (hH : H.Connected)
    (hHG : H ≤ G) :
    distSpectralRadius G = distSpectralRadius H ↔ H = G :=
  ⟨fun h ↦ by_contra fun hne ↦
      (graph_dist_distSignlessLap_lt_of_lt hH (lt_of_le_of_ne hHG hne)).1.ne h,
    fun h ↦ h ▸ rfl⟩

/-- Equality characterization for `q^D(G) = q^D(H)` under `H ≤ G` when `H` is connected. -/
theorem distSignlessLapSpectralRadius_eq_iff_eq_of_le [Fintype V] {H G : SimpleGraph V}
    (hH : H.Connected) (hHG : H ≤ G) :
    G.distSignlessLapSpectralRadius = H.distSignlessLapSpectralRadius ↔ H = G :=
  ⟨fun h ↦ by_contra fun hne ↦
      (graph_dist_distSignlessLap_lt_of_lt hH (lt_of_le_of_ne hHG hne)).2.ne h,
    fun h ↦ h ▸ rfl⟩

end UndirectedGraphSpectra

end Papers.arxiv_1612_00648
