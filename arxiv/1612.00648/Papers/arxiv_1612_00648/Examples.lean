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

public import Papers.arxiv_1612_00648.Preliminaries
public import Papers.arxiv_1612_00648.QuotientSpectrum
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases

/-!
# Concrete Graph Examples: Petersen Graph and Complete `t`-Partite Graphs

This module formalizes Examples 3.3 and 3.5 of Lihua You, Man Yang, Jinxi Li, and Liyong Ren,
*Spectrum of a class of matrices and its applications* (`arXiv:1612.00648v1`, lines 321–387 and
432–521), proved in Lean under standard Lean axioms, together with `roots_X_sub_C_pow_real` used by
`CliqueStar.lean` (Example 3.6).

## Main declarations

- **Shared algebraic helper**: `roots_X_sub_C_pow_real`.
- **Example 3.3 (Petersen graph `GP(5, 2)`, Figure 1)**:
  `petersenGraph`, `petersenPartition`, equitability and exact `2 × 2` quotient matrices for all
  six graph matrices (`A`, `L`, `Q`, `D`, `L_D`, `Q_D`), their quotient spectral radii
  `(3, 2, 6, 15, 18, 30)`, exact Petersen spectral radii `(3, 5, 6, 15, 18, 30)`, and separation
  `ρ(B(L)) ≠ μ(G)` (`2 ≠ 5`).
- **Example 3.5 (Complete `t`-partite graphs `K_{n_1, ..., n_t}`, `t ≥ 2`)**:
  exact `affineOnesBlockMatrix` identifications, quotient matrices, characteristic polynomials
  `(1)–(6)`, and exact real root multisets of `L` and `L_D`.

## Source correspondence

All references below correspond to `main.tex` (`arXiv:1612.00648v1`):
- Example 3.3 (`\label{exam33}`, lines 321–387): `petersenGraph`, `petersenPartition`,
  `petersen_quotientMatrices`, `petersen_quotient_spectralRadii`, `petersen_spectralRadii`,
  `petersen_laplacian_quotient_ne`.
- Example 3.5 (`\label{exam35}`, lines 432–521):
  `completeMultipartite_affineOnesBlockMatrices`, `completeMultipartite_quotientMatrices`,
  `completeMultipartite_charpoly_adj`, `completeMultipartite_charpoly_lap`,
  `completeMultipartite_charpoly_signlessLap`, `completeMultipartite_charpoly_dist`,
  `completeMultipartite_charpoly_distLap`, `completeMultipartite_charpoly_distSignlessLap`,
  `completeMultipartite_roots_lap`, `completeMultipartite_roots_distLap`.

## Formalization Notes

None (see `CliqueStar.lean` for the Example 3.6 `(2)`, `(3)`, and `(5)` formula errata).
-/

@[expose] public section

open Finset Function
open scoped Matrix Polynomial

namespace Papers.arxiv_1612_00648

/-! ### Common Algebraic Determinant and Root-Multiset Helpers -/

section Helpers

theorem roots_X_sub_C_pow_real (c : ℝ) (m : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ m).roots = Multiset.replicate m c := by
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma realSpectralRadius_fin_two_symm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then a else b).realSpectralRadius = a + b := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then a else b
  refine realSpectralRadius_eq_of_matrixRowSum_eq (fun i j ↦ ?_) (fun i ↦ ?_)
  · dsimp [M]; split_ifs <;> assumption
  · rw [matrixRowSum_def, Fin.sum_univ_two]
    fin_cases i <;> simp [add_comm]

private lemma realSpectralRadius_fin_two_lap (c : ℝ) (hc : 0 ≤ c) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then c else -c).realSpectralRadius = 2 * c := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then c else -c
  have hS : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hcp : M.charpoly = (Polynomial.X - Polynomial.C (2 * c)) * Polynomial.X := by
    have hM : M = !![c, -c; -c, c] := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    rw [hM, Matrix.charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, map_sub, map_mul, map_neg, Polynomial.C_ofNat]; ring
  have hroot_of_eig : ∀ (μ : ℝ) (v : Fin 2 → ℝ), dotProduct v v = 1 → M *ᵥ v = μ • v →
      μ = 2 * c ∨ μ = 0 := fun μ v hv1 heig ↦ by
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hdet : (Matrix.scalar (Fin 2) μ - M).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨v, hv0, by simp [Matrix.sub_mulVec, Matrix.scalar_apply, heig]⟩
    have hrt : Polynomial.IsRoot M.charpoly μ := by
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
      simpa using hdet
    rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero] at hrt
    rcases hrt with h | h <;> [left; right] <;> linarith
  have hS_max : hS.maxEigenvalue = 2 * c := le_antisymm
    (by
      obtain ⟨v, hv1, heig⟩ := hS.exists_unit_eigenvector_maxEigenvalue
      rcases hroot_of_eig _ v hv1 heig with h | h <;> linarith)
    (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (v := ![1, -1]) (fun h0 ↦ by have := congrFun h0 0; norm_num at this) (by
        ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)).2
  have hS_min : hS.minEigenvalue = 0 := le_antisymm
    (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (v := ![1, 1]) (fun h0 ↦ by have := congrFun h0 0; norm_num at this) (by
        ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two])).1
    (by
      obtain ⟨v, hv1, heig⟩ := hS.exists_unit_eigenvector_minEigenvalue
      rcases hroot_of_eig _ v hv1 heig with h | h <;> linarith)
  rw [hS.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue, hS_max, hS_min, neg_zero]
  exact max_eq_left (by linarith)

end Helpers

/-! ### 1. Example 3.3: The Petersen Graph and Its Equitable Two-Cell Quotient -/

section PetersenExample

/-- The Petersen graph `GP(5, 2)` on `ZMod 5 ⊕ ZMod 5` (outer pentagon `V₁ = inl _` and inner
pentagram `V₂ = inr _`). -/
abbrev petersenGraph : SimpleGraph (ZMod 5 ⊕ ZMod 5) :=
  SimpleGraph.generalizedPetersenGraph 5 2

/-- The two-cell partition `π : ZMod 5 ⊕ ZMod 5 → Fin 2` mapping outer vertices `V₁` to `0` and
inner vertices `V₂` to `1`. -/
def petersenPartition : ZMod 5 ⊕ ZMod 5 → Fin 2
  | .inl _ => 0
  | .inr _ => 1

/-- Definitional expansion of `petersenPartition`. -/
theorem petersenPartition_def (v : ZMod 5 ⊕ ZMod 5) :
    petersenPartition v = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) v := by
  cases v <;> rfl

@[simp, grind =]
theorem petersenPartition_inl (i : ZMod 5) : petersenPartition (.inl i) = 0 := rfl

@[simp, grind =]
theorem petersenPartition_inr (i : ZMod 5) : petersenPartition (.inr i) = 1 := rfl

theorem surjective_petersenPartition : Function.Surjective petersenPartition := fun i ↦ by
  fin_cases i
  · exact ⟨.inl 0, rfl⟩
  · exact ⟨.inr 0, rfl⟩

/-- Connectedness of `petersenGraph`. -/
theorem connected_petersenGraph : petersenGraph.Connected :=
  SimpleGraph.connected_generalizedPetersenGraph (by decide)

private lemma petersen_fiber_zero :
    Finset.univ.filter (fun v : ZMod 5 ⊕ ZMod 5 ↦ petersenPartition v = 0) =
      (Finset.univ : Finset (ZMod 5)).map ⟨Sum.inl, Sum.inl_injective⟩ := by ext (i | i) <;> simp

private lemma petersen_fiber_one :
    Finset.univ.filter (fun v : ZMod 5 ⊕ ZMod 5 ↦ petersenPartition v = 1) =
      (Finset.univ : Finset (ZMod 5)).map ⟨Sum.inr, Sum.inr_injective⟩ := by ext (i | i) <;> simp

private lemma petersen_sum_fiber_zero (f : ZMod 5 ⊕ ZMod 5 → ℝ) :
    ∑ v ∈ Finset.univ.filter (fun v : ZMod 5 ⊕ ZMod 5 ↦ petersenPartition v = 0), f v =
      ∑ j : ZMod 5, f (.inl j) := by rw [petersen_fiber_zero, Finset.sum_map]; rfl

private lemma petersen_sum_fiber_one (f : ZMod 5 ⊕ ZMod 5 → ℝ) :
    ∑ v ∈ Finset.univ.filter (fun v : ZMod 5 ⊕ ZMod 5 ↦ petersenPartition v = 1), f v =
      ∑ j : ZMod 5, f (.inr j) := by rw [petersen_fiber_one, Finset.sum_map]; rfl

private lemma sum_zmod5 {α : Type*} [AddCommMonoid α] (f : ZMod 5 → α) :
    ∑ i : ZMod 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have h : ∑ i : ZMod 5, f i = ∑ x : Fin 5, f (ZMod.finEquiv 5 |>.symm x) :=
    Fintype.sum_equiv (ZMod.finEquiv 5).toEquiv _ _ fun i ↦ by simp
  rw [h, Fin.sum_univ_five]; rfl

private lemma petersen_adj_row_sums (u : ZMod 5 ⊕ ZMod 5) (b : Fin 2) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ petersenPartition v = b),
        petersenGraph.adjMatrix ℝ u v =
      (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) (petersenPartition u) b := by
  have h00_1 : (∑ x : ZMod 5, petersenGraph.adjMatrix ℝ (.inl 0) (.inl x)) = 2 := by
    have hnat : (∑ x : ZMod 5, if petersenGraph.Adj (.inl 0) (.inl x) then (1 : ℕ) else 0) = 2 := by
      rw [sum_zmod5]; decide
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    rw [Nat.cast_sum] at hcast
    convert hcast using 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have h00_2 : (∑ x : ZMod 5, petersenGraph.adjMatrix ℝ (.inr 0) (.inr x)) = 2 := by
    have hnat : (∑ x : ZMod 5, if petersenGraph.Adj (.inr 0) (.inr x) then (1 : ℕ) else 0) = 2 := by
      rw [sum_zmod5]; decide
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    rw [Nat.cast_sum] at hcast
    convert hcast using 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hadj_shift : ∀ (d : ZMod 5) (x y : ZMod 5 ⊕ ZMod 5),
      petersenGraph.adjMatrix ℝ ((SimpleGraph.gpShift 5 2 d) x) ((SimpleGraph.gpShift 5 2 d) y) =
        petersenGraph.adjMatrix ℝ x y := fun d x y ↦ by
    simp only [SimpleGraph.adjMatrix_apply, (SimpleGraph.gpShift 5 2 d).map_adj_iff]
  rcases u with i | i
  · rcases eq_or_ne b 0 with rfl | hb
    · rw [petersen_sum_fiber_zero]; simp only [petersenPartition_inl, Matrix.of_apply,
        Matrix.cons_val_zero]
      rw [show (∑ j : ZMod 5, petersenGraph.adjMatrix ℝ (.inl i) (.inl j)) =
          ∑ x : ZMod 5, petersenGraph.adjMatrix ℝ (.inl 0) (.inl x) from
        Fintype.sum_equiv (Equiv.addLeft (-i)) _ _ fun j ↦ by
          have h := hadj_shift (-i) (.inl i) (.inl j)
          simp only [SimpleGraph.gpShift_apply_inl, add_neg_cancel] at h
          change petersenGraph.adjMatrix ℝ (.inl i) (.inl j) =
            petersenGraph.adjMatrix ℝ (.inl 0) (.inl (-i + j))
          rw [← h, add_comm (-i) j]]
      exact h00_1
    · obtain rfl : b = 1 := by omega
      rw [petersen_sum_fiber_one]; simp only [petersenPartition_inl, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, SimpleGraph.adjMatrix_apply,
        SimpleGraph.generalizedPetersenGraph_adj_inl_inr]
      rw [Finset.sum_eq_single i]; · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  · rcases eq_or_ne b 0 with rfl | hb
    · rw [petersen_sum_fiber_zero]; simp only [petersenPartition_inr, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, SimpleGraph.adjMatrix_apply,
        SimpleGraph.generalizedPetersenGraph_adj_inr_inl]
      rw [Finset.sum_eq_single i]; · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · obtain rfl : b = 1 := by omega
      rw [petersen_sum_fiber_one]; simp only [petersenPartition_inr, Matrix.of_apply,
        Matrix.cons_val_one]
      rw [show (∑ j : ZMod 5, petersenGraph.adjMatrix ℝ (.inr i) (.inr j)) =
          ∑ x : ZMod 5, petersenGraph.adjMatrix ℝ (.inr 0) (.inr x) from
        Fintype.sum_equiv (Equiv.addLeft (-i)) _ _ fun j ↦ by
          have h := hadj_shift (-i) (.inr i) (.inr j)
          simp only [SimpleGraph.gpShift_apply_inr, add_neg_cancel] at h
          change petersenGraph.adjMatrix ℝ (.inr i) (.inr j) =
            petersenGraph.adjMatrix ℝ (.inr 0) (.inr (-i + j))
          rw [← h, add_comm (-i) j]]
      exact h00_2

private lemma petersen_dist_sum_zmod5 (f : ℕ → ℕ) (g : ZMod 5 → ℕ)
    (hg : ∀ x : ℕ, x < 5 → g (x : ZMod 5) = f x) (k : ℕ)
    (hk : f 0 + f 1 + f 2 + f 3 + f 4 = k) :
    (∑ x : ZMod 5, (g x : ℝ)) = (k : ℝ) := by
  have hnat : (∑ x : ZMod 5, g x) = k := by
    rw [sum_zmod5]
    change g ((0 : ℕ) : ZMod 5) + g ((1 : ℕ) : ZMod 5) + g ((2 : ℕ) : ZMod 5) +
      g ((3 : ℕ) : ZMod 5) + g ((4 : ℕ) : ZMod 5) = k
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]
    exact hk
  exact_mod_cast hnat

private lemma petersen_dist_shift_sum (toSum : ZMod 5 → ZMod 5 ⊕ ZMod 5)
    (h_shift : ∀ (a j : ZMod 5), (SimpleGraph.gpShift 5 2 a) (toSum j) = toSum (j + a))
    (i : ZMod 5) (f : ℕ → ℕ)
    (hg : ∀ x : ℕ, x < 5 → petersenGraph.dist (toSum 0) (toSum (x : ZMod 5)) = f x)
    (k : ℕ) (hk : f 0 + f 1 + f 2 + f 3 + f 4 = k) :
    (∑ j : ZMod 5, petersenGraph.distanceMatrix ℝ (toSum i) (toSum j)) = (k : ℝ) := by
  have hdist_shift : ∀ (a : ZMod 5) (x y : ZMod 5 ⊕ ZMod 5),
      petersenGraph.dist ((SimpleGraph.gpShift 5 2 a) x) ((SimpleGraph.gpShift 5 2 a) y) =
        petersenGraph.dist x y := fun a x y ↦ (SimpleGraph.gpShift 5 2 a).dist_eq x y
  simp only [SimpleGraph.distanceMatrix_apply]
  rw [show (∑ j : ZMod 5, (petersenGraph.dist (toSum i) (toSum j) : ℝ)) =
      ∑ x : ZMod 5, (petersenGraph.dist (toSum 0) (toSum x) : ℝ) from
    Fintype.sum_equiv (Equiv.addLeft (-i)) _ _ fun j ↦ by
      have h := hdist_shift (-i) (toSum i) (toSum j)
      rw [h_shift, h_shift, add_neg_cancel] at h
      change (petersenGraph.dist (toSum i) (toSum j) : ℝ) =
        (petersenGraph.dist (toSum 0) (toSum (-i + j)) : ℝ)
      rw [← h, add_comm (-i) j]]
  exact petersen_dist_sum_zmod5 f _ hg k hk

private lemma petersen_dist_shift_mixed (s₁ s₂ : ZMod 5 → ZMod 5 ⊕ ZMod 5)
    (h₁ : ∀ a j, (SimpleGraph.gpShift 5 2 a) (s₁ j) = s₁ (j + a))
    (h₂ : ∀ a j, (SimpleGraph.gpShift 5 2 a) (s₂ j) = s₂ (j + a)) (i : ZMod 5)
    (hg : ∀ x : ℕ, x < 5 →
      petersenGraph.dist (s₁ 0) (s₂ (x : ZMod 5)) = SimpleGraph.gpMixedDist 5 2 x + 1) :
    (∑ j : ZMod 5, petersenGraph.distanceMatrix ℝ (s₁ i) (s₂ j)) = 9 := by
  have hdist_shift : ∀ (a : ZMod 5) (x y : ZMod 5 ⊕ ZMod 5),
      petersenGraph.dist ((SimpleGraph.gpShift 5 2 a) x) ((SimpleGraph.gpShift 5 2 a) y) =
        petersenGraph.dist x y := fun a x y ↦ (SimpleGraph.gpShift 5 2 a).dist_eq x y
  simp only [SimpleGraph.distanceMatrix_apply]
  rw [show (∑ j : ZMod 5, (petersenGraph.dist (s₁ i) (s₂ j) : ℝ)) =
      ∑ x : ZMod 5, (petersenGraph.dist (s₁ 0) (s₂ x) : ℝ) from
    Fintype.sum_equiv (Equiv.addLeft (-i)) _ _ fun j ↦ by
      have h := hdist_shift (-i) (s₁ i) (s₂ j)
      rw [h₁, h₂, add_neg_cancel] at h
      change (petersenGraph.dist (s₁ i) (s₂ j) : ℝ) =
        (petersenGraph.dist (s₁ 0) (s₂ (-i + j)) : ℝ)
      rw [← h, add_comm (-i) j]]
  exact petersen_dist_sum_zmod5 (fun x ↦ SimpleGraph.gpMixedDist 5 2 x + 1) _ hg 9 (by decide)

private lemma petersen_dist_row_sums (u : ZMod 5 ⊕ ZMod 5) (b : Fin 2) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ petersenPartition v = b),
        petersenGraph.distanceMatrix ℝ u v =
      (!![6, 9; 9, 6] : Matrix (Fin 2) (Fin 2) ℝ) (petersenPartition u) b := by
  rcases u with i | i <;> rcases eq_or_ne b 0 with rfl | hb
  · rw [petersen_sum_fiber_zero]; simp only [petersenPartition_inl, Matrix.of_apply,
      Matrix.cons_val_zero]
    exact petersen_dist_shift_sum Sum.inl (fun _ _ ↦ rfl) i _
      (fun _ hx ↦ SimpleGraph.dist_generalizedPetersenGraph_inl_zero_inl
        (by decide) (by decide) (by decide) hx) 6 (by decide)
  · obtain rfl : b = 1 := by omega
    rw [petersen_sum_fiber_one]; simp only [petersenPartition_inl, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact petersen_dist_shift_mixed Sum.inl Sum.inr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) i
      (fun _ hx ↦ SimpleGraph.dist_generalizedPetersenGraph_inl_zero_inr
        (by decide) (by decide) (by decide) hx)
  · rw [petersen_sum_fiber_zero]; simp only [petersenPartition_inr, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact petersen_dist_shift_mixed Sum.inr Sum.inl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) i
      (fun _ hx ↦ SimpleGraph.dist_generalizedPetersenGraph_inr_zero_inl
        (by decide) (by decide) (by decide) hx)
  · obtain rfl : b = 1 := by omega
    rw [petersen_sum_fiber_one]; simp only [petersenPartition_inr, Matrix.of_apply,
      Matrix.cons_val_one]
    exact petersen_dist_shift_sum Sum.inr (fun _ _ ↦ rfl) i _
      (fun _ hx ↦ SimpleGraph.dist_generalizedPetersenGraph_inr_zero_inr
        (by decide) (by decide) (by decide) hx) 6 (by decide)

private lemma petersen_degree_eq (u : ZMod 5 ⊕ ZMod 5) : petersenGraph.degree u = 3 :=
  (SimpleGraph.isRegularOfDegree_generalizedPetersenGraph (n := 5) (k := 2)
    (by decide) (by decide) (by decide)).degree_eq u

private lemma petersen_transmission_eq (u : ZMod 5 ⊕ ZMod 5) :
    petersenGraph.transmission u = 15 := by
  rw [SimpleGraph.transmission_def]
  have hsum : (∑ v : ZMod 5 ⊕ ZMod 5, (petersenGraph.dist u v : ℝ)) = 15 := by
    have hsplit : ∑ v : ZMod 5 ⊕ ZMod 5, (petersenGraph.dist u v : ℝ) =
        (∑ v ∈ Finset.univ.filter (fun v ↦ petersenPartition v = 0),
          petersenGraph.distanceMatrix ℝ u v) +
        (∑ v ∈ Finset.univ.filter (fun v ↦ petersenPartition v = 1),
          petersenGraph.distanceMatrix ℝ u v) := by
      have hunion := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod 5 ⊕ ZMod 5))
        (fun v ↦ petersenPartition v = 0) (fun v ↦ (petersenGraph.dist u v : ℝ))
      have hnot : (Finset.univ.filter (fun v : ZMod 5 ⊕ ZMod 5 ↦ ¬ petersenPartition v = 0)) =
          Finset.univ.filter (fun v ↦ petersenPartition v = 1) := by
        ext (v | v) <;> simp
      rw [← hunion, hnot]; rfl
    rw [hsplit, petersen_dist_row_sums u 0, petersen_dist_row_sums u 1]
    rcases u with i | i <;> simp <;> norm_num
  exact_mod_cast hsum

private lemma petersen_quotient_eq_of_equitable {M : Matrix (ZMod 5 ⊕ ZMod 5) (ZMod 5 ⊕ ZMod 5) ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hrow : ∀ u b, ∑ v ∈ Finset.univ.filter (fun v ↦ petersenPartition v = b), M u v =
      B (petersenPartition u) b) :
    IsEquitableBlockPartition petersenPartition M ∧ quotientMatrix petersenPartition M = B := by
  have heqPart : Matrix.IsEquitablePartition petersenPartition B M := hrow
  have hq : quotientMatrix petersenPartition M = B :=
    quotientMatrix_eq_of_isEquitablePartition surjective_petersenPartition heqPart
  have heq : IsEquitableBlockPartition petersenPartition M :=
    (isEquitableBlockPartition_iff_isEquitablePartition petersenPartition M).mpr
      ⟨surjective_petersenPartition, hq ▸ heqPart⟩
  exact ⟨heq, hq⟩

/-- **Example 3.3 (Quotient matrices of the Petersen graph)**:
With partition `V₁ = inl _` (`0`) and `V₂ = inr _` (`1`), the six graph matrices `A, L, Q, D, L_D,
Q_D` are all equitable with exact `2 × 2` quotient matrices
`B(A) = !![2, 1; 1, 2]`, `B(L) = !![1, -1; -1, 1]`, `B(Q) = !![5, 1; 1, 5]`,
`B(D) = !![6, 9; 9, 6]`, `B(L_D) = !![9, -9; -9, 9]`, and `B(Q_D) = !![21, 9; 9, 21]`. -/
theorem petersen_quotientMatrices :
    (IsEquitableBlockPartition petersenPartition (petersenGraph.adjMatrix ℝ) ∧
      quotientMatrix petersenPartition (petersenGraph.adjMatrix ℝ) = !![2, 1; 1, 2]) ∧
    (IsEquitableBlockPartition petersenPartition (petersenGraph.lapMatrix ℝ) ∧
      quotientMatrix petersenPartition (petersenGraph.lapMatrix ℝ) = !![1, -1; -1, 1]) ∧
    (IsEquitableBlockPartition petersenPartition (petersenGraph.signlessLapMatrix ℝ) ∧
      quotientMatrix petersenPartition (petersenGraph.signlessLapMatrix ℝ) = !![5, 1; 1, 5]) ∧
    (IsEquitableBlockPartition petersenPartition (petersenGraph.distanceMatrix ℝ) ∧
      quotientMatrix petersenPartition (petersenGraph.distanceMatrix ℝ) = !![6, 9; 9, 6]) ∧
    (IsEquitableBlockPartition petersenPartition (petersenGraph.distLapMatrix ℝ) ∧
      quotientMatrix petersenPartition (petersenGraph.distLapMatrix ℝ) = !![9, -9; -9, 9]) ∧
    (IsEquitableBlockPartition petersenPartition (petersenGraph.distSignlessLapMatrix ℝ) ∧
      quotientMatrix petersenPartition (petersenGraph.distSignlessLapMatrix ℝ) =
        !![21, 9; 9, 21]) := by
  have hA := petersen_quotient_eq_of_equitable petersen_adj_row_sums
  have hD := petersen_quotient_eq_of_equitable petersen_dist_row_sums
  have hdiag : ∀ (d : ℝ) (M : Matrix (ZMod 5 ⊕ ZMod 5) (ZMod 5 ⊕ ZMod 5) ℝ),
      (∀ u v, M u v = if u = v then d else 0) →
      ∀ u b, ∑ v ∈ Finset.univ.filter (fun v ↦ petersenPartition v = b), M u v =
        (if petersenPartition u = b then d else 0) := by
    intro d M hM u b; simp_rw [hM]
    by_cases hub : petersenPartition u = b
    · simp only [hub, ↓reduceIte]; rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [Ne.symm hvu]
      · intro hu; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hub⟩) hu
    · simp only [hub, ↓reduceIte]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hne : u ≠ v := fun heq ↦ hub (heq ▸ (Finset.mem_filter.mp hv).2)
      simp [hne]
  have hdeg := hdiag 3 (petersenGraph.degMatrix ℝ) fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.degMatrix, petersen_degree_eq]
    · simp [SimpleGraph.degMatrix, huv]
  have htr := hdiag 15 (petersenGraph.transmissionMatrix ℝ) fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.transmissionMatrix_apply_eq, petersen_transmission_eq]
    · simp [SimpleGraph.transmissionMatrix_apply_ne, huv]
  have hL : ∀ u b, ∑ v ∈ Finset.univ.filter (fun v ↦ petersenPartition v = b),
      petersenGraph.lapMatrix ℝ u v =
        (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) (petersenPartition u) b := fun u b ↦ by
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, Finset.sum_sub_distrib,
      hdeg u b, petersen_adj_row_sums u b]
    rcases u with i | i <;> fin_cases b <;> norm_num
  have hQ : ∀ u b, ∑ v ∈ Finset.univ.filter (fun v ↦ petersenPartition v = b),
      petersenGraph.signlessLapMatrix ℝ u v =
        (!![5, 1; 1, 5] : Matrix (Fin 2) (Fin 2) ℝ) (petersenPartition u) b := fun u b ↦ by
    simp only [SimpleGraph.signlessLapMatrix_def, Matrix.add_apply, Finset.sum_add_distrib,
      hdeg u b, petersen_adj_row_sums u b]
    rcases u with i | i <;> fin_cases b <;> norm_num
  have hLD : ∀ u b, ∑ v ∈ Finset.univ.filter (fun v ↦ petersenPartition v = b),
      petersenGraph.distLapMatrix ℝ u v =
        (!![9, -9; -9, 9] : Matrix (Fin 2) (Fin 2) ℝ) (petersenPartition u) b := fun u b ↦ by
    simp only [SimpleGraph.distLapMatrix_def, Matrix.sub_apply, Finset.sum_sub_distrib,
      htr u b, petersen_dist_row_sums u b]
    rcases u with i | i <;> fin_cases b <;> norm_num
  have hQD : ∀ u b, ∑ v ∈ Finset.univ.filter (fun v ↦ petersenPartition v = b),
      petersenGraph.distSignlessLapMatrix ℝ u v =
        (!![21, 9; 9, 21] : Matrix (Fin 2) (Fin 2) ℝ) (petersenPartition u) b := fun u b ↦ by
    simp only [SimpleGraph.distSignlessLapMatrix_def, Matrix.add_apply, Finset.sum_add_distrib,
      htr u b, petersen_dist_row_sums u b]
    rcases u with i | i <;> fin_cases b <;> norm_num
  exact ⟨hA, petersen_quotient_eq_of_equitable hL, petersen_quotient_eq_of_equitable hQ, hD,
    petersen_quotient_eq_of_equitable hLD, petersen_quotient_eq_of_equitable hQD⟩

/-- **Example 3.3 (Quotient spectral radii of the Petersen graph)**:
`ρ(B(A)) = 3`, `ρ(B(L)) = 2`, `ρ(B(Q)) = 6`, `ρ(B(D)) = 15`, `ρ(B(L_D)) = 18`, `ρ(B(Q_D)) = 30`. -/
theorem petersen_quotient_spectralRadii :
    (quotientMatrix petersenPartition (petersenGraph.adjMatrix ℝ)).realSpectralRadius = 3 ∧
    (quotientMatrix petersenPartition (petersenGraph.lapMatrix ℝ)).realSpectralRadius = 2 ∧
    (quotientMatrix petersenPartition (petersenGraph.signlessLapMatrix ℝ)).realSpectralRadius = 6 ∧
    (quotientMatrix petersenPartition (petersenGraph.distanceMatrix ℝ)).realSpectralRadius = 15 ∧
    (quotientMatrix petersenPartition (petersenGraph.distLapMatrix ℝ)).realSpectralRadius = 18 ∧
    (quotientMatrix petersenPartition
      (petersenGraph.distSignlessLapMatrix ℝ)).realSpectralRadius = 30 := by
  obtain ⟨hA, hL, hQ, hD, hLD, hQD⟩ := petersen_quotientMatrices
  have hmat : ∀ (a b : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      M = !![a, b; b, a] → M = Matrix.of fun i j : Fin 2 ↦ if i = j then a else b := by
    intro a b M hM; rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmat 2 1 _ hA.2, realSpectralRadius_fin_two_symm 2 1 (by norm_num) (by norm_num)]; norm_num
  · rw [hmat 1 (-1) _ hL.2, realSpectralRadius_fin_two_lap 1 (by norm_num)]; norm_num
  · rw [hmat 5 1 _ hQ.2, realSpectralRadius_fin_two_symm 5 1 (by norm_num) (by norm_num)]; norm_num
  · rw [hmat 6 9 _ hD.2, realSpectralRadius_fin_two_symm 6 9 (by norm_num) (by norm_num)]; norm_num
  · rw [hmat 9 (-9) _ hLD.2, realSpectralRadius_fin_two_lap 9 (by norm_num)]; norm_num
  · rw [hmat 21 9 _ hQD.2, realSpectralRadius_fin_two_symm 21 9 (by norm_num) (by norm_num)]
    norm_num

private lemma petersen_dist_formula (u v : ZMod 5 ⊕ ZMod 5) :
    petersenGraph.distanceMatrix ℝ u v =
      if u = v then 0 else if petersenGraph.Adj u v then 1 else 2 := by
  have hle2 : petersenGraph.dist u v ≤ 2 :=
    (SimpleGraph.dist_le_diam
      (SimpleGraph.connected_iff_ediam_ne_top.mp connected_petersenGraph)).trans_eq
      SimpleGraph.diam_generalizedPetersenGraph_five_two
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    by_cases hadj : petersenGraph.Adj u v
    · simp [hadj, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    · have hpos : 0 < petersenGraph.dist u v := connected_petersenGraph.pos_dist_of_ne huv
      have hne1 : petersenGraph.dist u v ≠ 1 := fun h1 ↦
        hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      have h2 : petersenGraph.dist u v = 2 := by omega
      simp [hadj, h2]

private lemma petersen_adjMatrix_sq_add_adjMatrix :
    petersenGraph.adjMatrix ℝ * petersenGraph.adjMatrix ℝ + petersenGraph.adjMatrix ℝ =
      (2 : ℝ) • (1 : Matrix (ZMod 5 ⊕ ZMod 5) (ZMod 5 ⊕ ZMod 5) ℝ) +
        Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by
  ext u v
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, mul_one]
  have hrow_nat : ∀ a b : ZMod 5 ⊕ ZMod 5,
      ∑ w : ZMod 5 ⊕ ZMod 5,
          (if petersenGraph.Adj a w ∧ petersenGraph.Adj w b then (1 : ℕ) else 0) =
        if a = b then 3 else if petersenGraph.Adj a b then 0 else 1 := by
    have hshift : ∀ (d : ZMod 5) (x y : ZMod 5 ⊕ ZMod 5),
        (∑ w : ZMod 5 ⊕ ZMod 5,
          if petersenGraph.Adj ((SimpleGraph.gpShift 5 2 d) x) w ∧
              petersenGraph.Adj w ((SimpleGraph.gpShift 5 2 d) y) then (1 : ℕ) else 0) =
        ∑ w : ZMod 5 ⊕ ZMod 5,
          if petersenGraph.Adj x w ∧ petersenGraph.Adj w y then (1 : ℕ) else 0 := fun d x y ↦
      (Fintype.sum_equiv (SimpleGraph.gpShift 5 2 d).toEquiv _ _ fun w ↦ by
        simp only [RelIso.coe_fn_toEquiv]
        simp only [(SimpleGraph.gpShift 5 2 d).map_adj_iff]).symm
    intro a b
    have hfin : ∀ y : ZMod 5 ⊕ ZMod 5,
        (∑ w : ZMod 5 ⊕ ZMod 5,
          if petersenGraph.Adj (.inl 0) w ∧ petersenGraph.Adj w y then (1 : ℕ) else 0) =
        if (.inl 0 : ZMod 5 ⊕ ZMod 5) = y then 3
        else if petersenGraph.Adj (.inl 0) y then 0 else 1 := by
      rintro (j | j) <;> fin_cases j <;> decide
    have hfin_r : ∀ y : ZMod 5 ⊕ ZMod 5,
        (∑ w : ZMod 5 ⊕ ZMod 5,
          if petersenGraph.Adj (.inr 0) w ∧ petersenGraph.Adj w y then (1 : ℕ) else 0) =
        if (.inr 0 : ZMod 5 ⊕ ZMod 5) = y then 3
        else if petersenGraph.Adj (.inr 0) y then 0 else 1 := by
      rintro (j | j) <;> fin_cases j <;> decide
    have hiff0 : ∀ x y : ZMod 5, x = y ↔ (0 : ZMod 5) = -x + y := fun x y ↦
      ⟨fun h ↦ by linear_combination h, fun h ↦ by
        have h1 : -x + y = 0 := h.symm
        calc x = x + 0 := (add_zero x).symm
          _ = x + (-x + y) := by rw [h1]
          _ = y := by ring⟩
    rcases a with i | i <;> rcases b with j | j
    · rw [← hshift (-i) (.inl i) (.inl j)]
      simp only [SimpleGraph.gpShift_apply_inl, add_neg_cancel]
      rw [add_comm j (-i), hfin (.inl (-i + j))]
      simp only [Sum.inl.injEq, SimpleGraph.generalizedPetersenGraph_adj_inl_inl]
      by_cases hij : i = j
      · subst hij; simp
      · have h0 : (0 : ZMod 5) ≠ -i + j := fun h ↦ hij ((hiff0 i j).mpr h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        by_cases hadj : j = i + 1 ∨ i = j + 1
        · have h1 : -i + j = (1 : ZMod 5) ∨ (0 : ZMod 5) = -i + j + 1 := by
            rcases hadj with h | h <;> [left; right] <;> linear_combination h
          simp only [zero_add, h0, hij, h1, hadj, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        · have h1 : ¬ (-i + j = (1 : ZMod 5) ∨ (0 : ZMod 5) = -i + j + 1) := by
            rintro (h | h) <;> apply hadj <;> [left; right] <;> linear_combination h
          simp only [zero_add, h1, hadj, and_false, ↓reduceIte]
    · rw [← hshift (-i) (.inl i) (.inr j)]
      simp only [SimpleGraph.gpShift_apply_inl, SimpleGraph.gpShift_apply_inr, add_neg_cancel]
      rw [add_comm j (-i), hfin (.inr (-i + j))]
      simp only [SimpleGraph.generalizedPetersenGraph_adj_inl_inr]
      have hne : (.inl i : ZMod 5 ⊕ ZMod 5) ≠ .inr j := by simp
      have hne0 : (.inl 0 : ZMod 5 ⊕ ZMod 5) ≠ .inr (-i + j) := by simp
      simp [hne, hne0, hiff0 i j]
    · rw [← hshift (-i) (.inr i) (.inl j)]
      simp only [SimpleGraph.gpShift_apply_inr, SimpleGraph.gpShift_apply_inl, add_neg_cancel]
      rw [add_comm j (-i), hfin_r (.inl (-i + j))]
      simp only [SimpleGraph.generalizedPetersenGraph_adj_inr_inl]
      have hne : (.inr i : ZMod 5 ⊕ ZMod 5) ≠ .inl j := by simp
      have hne0 : (.inr 0 : ZMod 5 ⊕ ZMod 5) ≠ .inl (-i + j) := by simp
      simp [hne, hne0, hiff0 i j]
    · rw [← hshift (-i) (.inr i) (.inr j)]
      simp only [SimpleGraph.gpShift_apply_inr, add_neg_cancel]
      rw [add_comm j (-i), hfin_r (.inr (-i + j))]
      simp only [Sum.inr.injEq, SimpleGraph.generalizedPetersenGraph_adj_inr_inr]
      by_cases hij : i = j
      · subst hij; simp
      · have h0 : (0 : ZMod 5) ≠ -i + j := fun h ↦ hij ((hiff0 i j).mpr h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        have hadj_iff : (0 ≠ -i + j ∧ (-i + j = (2 : ZMod 5) ∨ 0 = -i + j + 2)) ↔
            (i ≠ j ∧ (j = i + 2 ∨ i = j + 2)) := by
          simp only [h0, hij, ne_eq, not_false_eq_true, true_and]
          exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by linear_combination h))
              (fun h ↦ Or.inr (by linear_combination h)),
            fun h ↦ h.elim (fun h ↦ Or.inl (by linear_combination h))
              (fun h ↦ Or.inr (by linear_combination h))⟩
        simp only [Nat.cast_ofNat, zero_add] at hadj_iff ⊢
        simp only [hadj_iff]
  have hrow : ∑ w : ZMod 5 ⊕ ZMod 5, petersenGraph.adjMatrix ℝ u w *
      petersenGraph.adjMatrix ℝ w v =
      if u = v then 3 else if petersenGraph.Adj u v then 0 else 1 := by
    have hcast := congrArg (Nat.cast (R := ℝ)) (hrow_nat u v)
    rw [Nat.cast_sum] at hcast
    have h1 : (∑ w : ZMod 5 ⊕ ZMod 5, petersenGraph.adjMatrix ℝ u w *
        petersenGraph.adjMatrix ℝ w v) =
        ∑ w : ZMod 5 ⊕ ZMod 5,
          ((if petersenGraph.Adj u w ∧ petersenGraph.Adj w v then 1 else 0 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [SimpleGraph.adjMatrix_apply]
      split_ifs <;> simp_all
    rw [h1, hcast]; split_ifs <;> norm_num
  rw [hrow]
  by_cases huv : u = v
  · subst huv; simp [SimpleGraph.adjMatrix_apply]; norm_num
  · by_cases hadj : petersenGraph.Adj u v <;> simp [huv, hadj, SimpleGraph.adjMatrix_apply]

private lemma petersen_adj_eigenvalue_of_sum_zero {μ : ℝ} {x : ZMod 5 ⊕ ZMod 5 → ℝ} (hx0 : x ≠ 0)
    (hs0 : ∑ w : ZMod 5 ⊕ ZMod 5, x w = 0)
    (hAx : petersenGraph.adjMatrix ℝ *ᵥ x = μ • x) :
    μ = 1 ∨ μ = -2 := by
  have hAx2 : petersenGraph.adjMatrix ℝ *ᵥ (petersenGraph.adjMatrix ℝ *ᵥ x) =
      (μ ^ 2) • x := by
    rw [hAx, Matrix.mulVec_smul, hAx, smul_smul, sq]
  have hid : (petersenGraph.adjMatrix ℝ * petersenGraph.adjMatrix ℝ +
      petersenGraph.adjMatrix ℝ) *ᵥ x = ((2 : ℝ) • (1 : Matrix _ _ ℝ) +
        Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)) *ᵥ x :=
    congrArg (· *ᵥ x) petersen_adjMatrix_sq_add_adjMatrix
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hAx2, hAx, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec] at hid
  have hJ : Matrix.vecMulVec (fun _ : ZMod 5 ⊕ ZMod 5 ↦ (1 : ℝ)) (fun _ ↦ 1) *ᵥ x = 0 := by
    ext u; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, hs0]
  rw [hJ, add_zero] at hid
  have hpoly : ((μ ^ 2 + μ - 2) • x) = 0 := by
    ext u
    have hu := congrFun hid u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linarith
  have hcoeff : μ ^ 2 + μ - 2 = 0 := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx0
    have h0 := congrFun hpoly u
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h0
    exact h0.resolve_right hu
  have hfac : (μ - 1) * (μ + 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (by linarith)

private lemma petersen_adj_eigenvalue_bounds {μ : ℝ} {x : ZMod 5 ⊕ ZMod 5 → ℝ} (hx0 : x ≠ 0)
    (hAx : petersenGraph.adjMatrix ℝ *ᵥ x = μ • x) :
    μ = 3 ∨ μ = 1 ∨ μ = -2 := by
  let s : ℝ := ∑ w : ZMod 5 ⊕ ZMod 5, x w
  by_cases hs0 : s = 0
  · exact Or.inr (petersen_adj_eigenvalue_of_sum_zero hx0 hs0 hAx)
  · have hsum_Ax : ∑ u : ZMod 5 ⊕ ZMod 5, (petersenGraph.adjMatrix ℝ *ᵥ x) u = 3 * s := by
      calc ∑ u, (petersenGraph.adjMatrix ℝ *ᵥ x) u
          = ((1 : ZMod 5 ⊕ ZMod 5 → ℝ)) ⬝ᵥ (petersenGraph.adjMatrix ℝ *ᵥ x) := by
              simp [dotProduct]
        _ = (petersenGraph.adjMatrix ℝ *ᵥ x) ⬝ᵥ 1 := dotProduct_comm _ _
        _ = x ⬝ᵥ (petersenGraph.adjMatrix ℝ *ᵥ 1) := by
              rw [dotProduct_comm, (petersenGraph.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm]
        _ = (petersenGraph.adjMatrix ℝ *ᵥ 1) ⬝ᵥ x := dotProduct_comm _ _
        _ = ((3 : ℝ) • (1 : ZMod 5 ⊕ ZMod 5 → ℝ)) ⬝ᵥ x := by
              have hreg : petersenGraph.IsRegularOfDegree 3 :=
                SimpleGraph.isRegularOfDegree_generalizedPetersenGraph (by decide) (by decide)
                  (by decide)
              have h1 : petersenGraph.adjMatrix ℝ *ᵥ (1 : ZMod 5 ⊕ ZMod 5 → ℝ) =
                  (3 : ℝ) • (1 : ZMod 5 ⊕ ZMod 5 → ℝ) := by
                ext u
                rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
                  mul_one]
                simp only [Pi.one_apply, Finset.sum_const,
                  SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq u, nsmul_eq_mul,
                  mul_one]
                norm_num
              rw [h1]
        _ = 3 * s := by
              simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
                ← Finset.mul_sum, s]
    have hsum_eq : μ * s = 3 * s := by
      have h1 : ∑ u, (petersenGraph.adjMatrix ℝ *ᵥ x) u = ∑ u, (μ • x) u := by rw [hAx]
      rw [hsum_Ax] at h1
      have h2 : ∑ u, (μ • x) u = μ * s := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, s]
      exact h2.symm.trans h1.symm
    exact Or.inl (mul_right_cancel₀ hs0 hsum_eq)

/-- **Example 3.3 (Exact spectral radii of the Petersen graph)**:
`ρ(G) = 3`, `μ(G) = 5`, `q(G) = 6`, `ρ^D(G) = 15`, `μ^D(G) = 18`, and `q^D(G) = 30`. -/
theorem petersen_spectralRadii :
    graphAdjSpectralRadius petersenGraph = 3 ∧
    lapSpectralRadius petersenGraph = 5 ∧
    graphSignlessLapSpectralRadius petersenGraph = 6 ∧
    distSpectralRadius petersenGraph = 15 ∧
    distLapSpectralRadius petersenGraph = 18 ∧
    petersenGraph.distSignlessLapSpectralRadius = 30 := by
  have hreg : petersenGraph.IsRegularOfDegree 3 :=
    SimpleGraph.isRegularOfDegree_generalizedPetersenGraph (by decide) (by decide) (by decide)
  have hA3 : graphAdjSpectralRadius petersenGraph = 3 := by
    rw [graphAdjSpectralRadius_def]
    refine realSpectralRadius_eq_of_matrixRowSum_eq (fun u v ↦ ?_) (fun u ↦ ?_)
    · simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    · rw [matrixRowSum_def]
      calc ∑ v, petersenGraph.adjMatrix ℝ u v
          = (petersenGraph.adjMatrix ℝ *ᵥ 1) u := by simp [Matrix.mulVec, dotProduct]
        _ = ((petersenGraph.degree u : ℝ)) := by
              rw [SimpleGraph.adjMatrix_mulVec_apply]
              simp [SimpleGraph.card_neighborFinset_eq_degree]
        _ = 3 := by simpa using congrArg (Nat.cast (R := ℝ)) (hreg.degree_eq u)
  have hQ6 : graphSignlessLapSpectralRadius petersenGraph = 6 := by
    rw [graphSignlessLapSpectralRadius_def, hreg.signlessLapSpectralRadius_eq]; norm_num
  have hD15 : distSpectralRadius petersenGraph = 15 := by
    rw [distSpectralRadius_def]
    refine realSpectralRadius_eq_of_matrixRowSum_eq
      (fun u v ↦ SimpleGraph.distanceMatrix_nonneg _ u v) (fun u ↦ ?_)
    change matrixRowSum (petersenGraph.distanceMatrix ℝ) u = 15
    rw [matrixRowSum_def]
    have htr := petersen_transmission_eq u
    rw [SimpleGraph.transmission_def] at htr
    have hcast : (∑ v : ZMod 5 ⊕ ZMod 5, (petersenGraph.dist u v : ℝ)) = 15 := by
      exact_mod_cast htr
    simpa [SimpleGraph.distanceMatrix_apply] using hcast
  have hQD30 : petersenGraph.distSignlessLapSpectralRadius = 30 := by
    rw [SimpleGraph.distSignlessLapSpectralRadius_def]
    refine realSpectralRadius_eq_of_matrixRowSum_eq
      (fun u v ↦ petersenGraph.distSignlessLapMatrix_nonneg u v) (fun u ↦ ?_)
    rw [matrixRowSum_def]
    have htr := petersen_transmission_eq u
    have hsum : ∑ v : ZMod 5 ⊕ ZMod 5, petersenGraph.distSignlessLapMatrix ℝ u v =
        (petersenGraph.transmission u : ℝ) +
          ∑ v : ZMod 5 ⊕ ZMod 5, (petersenGraph.dist u v : ℝ) := by
      simp_rw [SimpleGraph.distSignlessLapMatrix_def, Matrix.add_apply,
        Finset.sum_add_distrib, SimpleGraph.transmissionMatrix_def, Matrix.diagonal_apply]
      simp
    have htr_sum : (∑ v : ZMod 5 ⊕ ZMod 5, (petersenGraph.dist u v : ℝ)) = 15 := by
      rw [SimpleGraph.transmission_def] at htr; exact_mod_cast htr
    rw [hsum, htr, htr_sum]; norm_num
  let f2inZ : ZMod 5 → ℤ := fun | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1 | 4 => 0
  let f2outZ : ZMod 5 → ℤ := fun | 0 => -1 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0
  let f2in : ZMod 5 → ℝ := fun i ↦ (f2inZ i : ℝ)
  let f2out : ZMod 5 → ℝ := fun i ↦ (f2outZ i : ℝ)
  have hmulVec_inl : ∀ (g1 g2 : ZMod 5 → ℝ) (i : ZMod 5),
      (petersenGraph.adjMatrix ℝ *ᵥ Sum.elim g1 g2) (.inl i) =
        g1 (i + 1) + g1 (i - 1) + g2 i := by
    intro g1 g2 i
    have hsum1 : (∑ j : ZMod 5, petersenGraph.adjMatrix ℝ (.inl i) (.inl j) * g1 j) =
        g1 (i + 1) + g1 (i - 1) := by
      have hsub : Finset.univ.filter (fun j : ZMod 5 ↦ petersenGraph.Adj (.inl i) (.inl j)) =
          {i + 1, i - 1} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, SimpleGraph.generalizedPetersenGraph_adj_inl_inl]
        have h1ne : i + 1 ≠ i := SimpleGraph.zmod_add_one_ne_self (by omega) i
        have h2ne : i - 1 ≠ i := SimpleGraph.zmod_sub_one_ne_self (by omega) i
        constructor
        · rintro ⟨hne, h | h⟩
          · exact Or.inl h
          · exact Or.inr (eq_sub_of_add_eq h.symm)
        · rintro (rfl | rfl)
          · exact ⟨h1ne.symm, Or.inl rfl⟩
          · exact ⟨h2ne.symm, Or.inr (by ring)⟩
      have hpair : i + 1 ≠ i - 1 := SimpleGraph.zmod_add_one_ne_sub_one (by omega) i
      calc ∑ j : ZMod 5, petersenGraph.adjMatrix ℝ (.inl i) (.inl j) * g1 j
          = ∑ j : ZMod 5, if petersenGraph.Adj (.inl i) (.inl j) then g1 j else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [SimpleGraph.adjMatrix_apply]
        _ = ∑ j ∈ Finset.univ.filter (fun j : ZMod 5 ↦ petersenGraph.Adj (.inl i) (.inl j)),
              g1 j := by rw [Finset.sum_filter]
        _ = g1 (i + 1) + g1 (i - 1) := by rw [hsub, Finset.sum_pair hpair]
    have hsum2 : (∑ j : ZMod 5, petersenGraph.adjMatrix ℝ (.inl i) (.inr j) * g2 j) = g2 i := by
      rw [Finset.sum_eq_single i]
      · simp [SimpleGraph.adjMatrix_apply]
      · intro j _ hji; simp [SimpleGraph.adjMatrix_apply, hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hsum1, hsum2]
  have hmulVec_inr : ∀ (g1 g2 : ZMod 5 → ℝ) (i : ZMod 5),
      (petersenGraph.adjMatrix ℝ *ᵥ Sum.elim g1 g2) (.inr i) =
        g1 i + g2 (i + 2) + g2 (i - 2) := by
    intro g1 g2 i
    have hsum1 : (∑ j : ZMod 5, petersenGraph.adjMatrix ℝ (.inr i) (.inl j) * g1 j) = g1 i := by
      rw [Finset.sum_eq_single i]
      · simp [SimpleGraph.adjMatrix_apply]
      · intro j _ hji; simp [SimpleGraph.adjMatrix_apply, hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum2 : (∑ j : ZMod 5, petersenGraph.adjMatrix ℝ (.inr i) (.inr j) * g2 j) =
        g2 (i + 2) + g2 (i - 2) := by
      have h2ne0 : (2 : ZMod 5) ≠ 0 := by decide
      have h4ne0 : (4 : ZMod 5) ≠ 0 := by decide
      have h1ne : i + 2 ≠ i := fun h ↦ h2ne0 (add_left_cancel (h.trans (add_zero i).symm))
      have h2ne : i - 2 ≠ i := fun h ↦ h2ne0 (by
        have : i = i + 2 := eq_add_of_sub_eq h
        exact add_left_cancel (this.symm.trans (add_zero i).symm))
      have hpair : i + 2 ≠ i - 2 := fun h ↦ h4ne0 (by
        have h4 : (4 : ZMod 5) = (i + 2) - (i - 2) := by ring
        rw [h, sub_self] at h4; exact h4)
      have hsub : Finset.univ.filter (fun j : ZMod 5 ↦ petersenGraph.Adj (.inr i) (.inr j)) =
          {i + 2, i - 2} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, SimpleGraph.generalizedPetersenGraph_adj_inr_inr]
        constructor
        · rintro ⟨hne, h | h⟩
          · exact Or.inl h
          · exact Or.inr (eq_sub_of_add_eq h.symm)
        · rintro (rfl | rfl)
          · exact ⟨h1ne.symm, Or.inl rfl⟩
          · exact ⟨h2ne.symm, Or.inr (by ring)⟩
      calc ∑ j : ZMod 5, petersenGraph.adjMatrix ℝ (.inr i) (.inr j) * g2 j
          = ∑ j : ZMod 5, if petersenGraph.Adj (.inr i) (.inr j) then g2 j else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [SimpleGraph.adjMatrix_apply]
        _ = ∑ j ∈ Finset.univ.filter (fun j : ZMod 5 ↦ petersenGraph.Adj (.inr i) (.inr j)),
              g2 j := by rw [Finset.sum_filter]
        _ = g2 (i + 2) + g2 (i - 2) := by rw [hsub, Finset.sum_pair hpair]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hsum1, hsum2]; ring
  let w2 : ZMod 5 ⊕ ZMod 5 → ℝ := Sum.elim f2in f2out
  have hw2_ne : w2 ≠ 0 := fun h ↦ by have := congrFun h (.inl 0); norm_num [w2, f2in, f2inZ] at this
  have hw2_eig : petersenGraph.adjMatrix ℝ *ᵥ w2 = (-2 : ℝ) • w2 := by
    have h1 : ∀ i : ZMod 5, f2inZ (i + 1) + f2inZ (i - 1) + f2outZ i = -2 * f2inZ i := by decide
    have h2 : ∀ i : ZMod 5, f2inZ i + f2outZ (i + 2) + f2outZ (i - 2) = -2 * f2outZ i := by decide
    ext u; rcases u with i | i
    · change (petersenGraph.adjMatrix ℝ *ᵥ Sum.elim f2in f2out) (.inl i) = (-2 : ℝ) * f2in i
      rw [hmulVec_inl]
      have hc := congrArg (Int.cast (R := ℝ)) (h1 i)
      push_cast at hc; exact hc
    · change (petersenGraph.adjMatrix ℝ *ᵥ Sum.elim f2in f2out) (.inr i) = (-2 : ℝ) * f2out i
      rw [hmulVec_inr]
      have hc := congrArg (Int.cast (R := ℝ)) (h2 i)
      push_cast at hc; exact hc
  let f1inZ : ZMod 5 → ℤ := fun | 0 => 1 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1
  let f1outZ : ZMod 5 → ℤ := fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => -1
  let f1in : ZMod 5 → ℝ := fun i ↦ (f1inZ i : ℝ)
  let f1out : ZMod 5 → ℝ := fun i ↦ (f1outZ i : ℝ)
  let w1 : ZMod 5 ⊕ ZMod 5 → ℝ := Sum.elim f1in f1out
  have hw1_ne : w1 ≠ 0 := fun h ↦ by have := congrFun h (.inl 0); norm_num [w1, f1in, f1inZ] at this
  have hw1_sum : ∑ u, w1 u = 0 := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_zmod5, w1, f1in, f1out, f1inZ,
      f1outZ]
    norm_num
  have hw1_eig : petersenGraph.adjMatrix ℝ *ᵥ w1 = (1 : ℝ) • w1 := by
    have h1 : ∀ i : ZMod 5, f1inZ (i + 1) + f1inZ (i - 1) + f1outZ i = f1inZ i := by decide
    have h2 : ∀ i : ZMod 5, f1inZ i + f1outZ (i + 2) + f1outZ (i - 2) = f1outZ i := by decide
    ext u; rcases u with i | i
    · change (petersenGraph.adjMatrix ℝ *ᵥ Sum.elim f1in f1out) (.inl i) = 1 * f1in i
      rw [hmulVec_inl, one_mul]
      have hc := congrArg (Int.cast (R := ℝ)) (h1 i)
      push_cast at hc; exact hc
    · change (petersenGraph.adjMatrix ℝ *ᵥ Sum.elim f1in f1out) (.inr i) = 1 * f1out i
      rw [hmulVec_inr, one_mul]
      have hc := congrArg (Int.cast (R := ℝ)) (h2 i)
      push_cast at hc; exact hc
  have hL_rel : petersenGraph.lapMatrix ℝ =
      (3 : ℝ) • (1 : Matrix (ZMod 5 ⊕ ZMod 5) (ZMod 5 ⊕ ZMod 5) ℝ) - petersenGraph.adjMatrix ℝ := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, petersen_degree_eq]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, huv]
  have hL_symm : (petersenGraph.lapMatrix ℝ).IsSymm := petersenGraph.isSymm_lapMatrix ℝ
  have hL5 : lapSpectralRadius petersenGraph = 5 := by
    rw [lapSpectralRadius_def,
      hL_symm.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue]
    have hL_ge0 : 0 ≤ hL_symm.minEigenvalue := by
      rw [Matrix.IsSymm.minEigenvalue_def]; refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩; exact (petersenGraph.posSemidef_lapMatrix ℝ).eigenvalues_nonneg i
    have hL_le5 : hL_symm.maxEigenvalue ≤ 5 := by
      obtain ⟨x, hx1, hLx⟩ := hL_symm.exists_unit_eigenvector_maxEigenvalue
      have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
      have hAx : petersenGraph.adjMatrix ℝ *ᵥ x = (3 - hL_symm.maxEigenvalue) • x := by
        have hx' := congrArg (fun M : Matrix _ _ ℝ ↦ M *ᵥ x) hL_rel
        rw [hLx, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hx'
        ext u; have hu := congrFun hx' u
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hu ⊢; linarith
      rcases petersen_adj_eigenvalue_bounds hx0 hAx with h | h | h <;> linarith
    have h5_le : 5 ≤ hL_symm.maxEigenvalue := by
      refine (hL_symm.eigenvalue_mem_Icc_of_mulVec_eq_smul hw2_ne ?_).2
      rw [hL_rel, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hw2_eig]
      ext u; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [le_antisymm hL_le5 h5_le, max_eq_left (by linarith)]
  have hD_rel : petersenGraph.distanceMatrix ℝ =
      (2 : ℝ) • Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) -
        (2 : ℝ) • (1 : Matrix (ZMod 5 ⊕ ZMod 5) (ZMod 5 ⊕ ZMod 5) ℝ) -
        petersenGraph.adjMatrix ℝ := by
    ext u v
    rw [petersen_dist_formula, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul,
      mul_one]
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.adjMatrix_apply]
    · by_cases hadj : petersenGraph.Adj u v
      · simp [huv, hadj, SimpleGraph.adjMatrix_apply]; norm_num
      · simp [huv, hadj, SimpleGraph.adjMatrix_apply]
  have hLD_rel : petersenGraph.distLapMatrix ℝ =
      (17 : ℝ) • (1 : Matrix (ZMod 5 ⊕ ZMod 5) (ZMod 5 ⊕ ZMod 5) ℝ) -
        (2 : ℝ) • Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) + petersenGraph.adjMatrix ℝ := by
    ext u v; have htr := petersen_transmission_eq u
    rw [SimpleGraph.distLapMatrix_def, Matrix.sub_apply]
    have hDuv := congrFun (congrFun hD_rel u) v
    by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.transmissionMatrix_apply_eq, htr, Nat.cast_ofNat, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.sub_apply,
        Matrix.vecMulVec_apply] at hDuv ⊢; linarith
    · simp only [SimpleGraph.transmissionMatrix_apply_ne _ _ huv, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul, mul_zero, Matrix.sub_apply,
        Matrix.vecMulVec_apply, mul_one] at hDuv ⊢; linarith
  have hLD_symm : (petersenGraph.distLapMatrix ℝ).IsSymm := petersenGraph.isSymm_distLapMatrix ℝ
  have hLD18 : distLapSpectralRadius petersenGraph = 18 := by
    rw [distLapSpectralRadius_def,
      hLD_symm.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue]
    have hLD_ge0 : 0 ≤ hLD_symm.minEigenvalue := by
      rw [Matrix.IsSymm.minEigenvalue_def]; refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      have hpsd : (petersenGraph.distLapMatrix ℝ).PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (petersenGraph.isHermitian_distLapMatrix ℝ) fun x ↦ ?_
        rw [star_trivial]
        have h2 := petersenGraph.two_mul_dotProduct_distLapMatrix_mulVec (R := ℝ) x
        have hnn : 0 ≤ ∑ u, ∑ v, (petersenGraph.dist u v : ℝ) * (x u - x v) ^ 2 :=
          Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by positivity
        linarith
      exact hpsd.eigenvalues_nonneg i
    have hLD_le18 : hLD_symm.maxEigenvalue ≤ 18 := by
      obtain ⟨x, hx1, hLx⟩ := hLD_symm.exists_unit_eigenvector_maxEigenvalue
      have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
      let μ := hLD_symm.maxEigenvalue
      by_cases hs0 : (∑ u, x u) = 0
      · have hJ0 : Matrix.vecMulVec (fun _ : ZMod 5 ⊕ ZMod 5 ↦ (1 : ℝ)) (fun _ ↦ 1) *ᵥ x =
            0 := by ext u; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, hs0]
        have hAx : petersenGraph.adjMatrix ℝ *ᵥ x = (μ - 17) • x := by
          have hx' := congrArg (fun M : Matrix _ _ ℝ ↦ M *ᵥ x) hLD_rel
          rw [hLx, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Matrix.smul_mulVec, hJ0, smul_zero, sub_zero] at hx'
          ext u; have hu := congrFun hx' u
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu ⊢; linarith
        rcases petersen_adj_eigenvalue_of_sum_zero hx0 hs0 hAx with h | h <;> linarith
      · have hsum_Lx : ∑ u, (petersenGraph.distLapMatrix ℝ *ᵥ x) u = 0 := by
          calc ∑ u, (petersenGraph.distLapMatrix ℝ *ᵥ x) u
              = (1 : ZMod 5 ⊕ ZMod 5 → ℝ) ⬝ᵥ (petersenGraph.distLapMatrix ℝ *ᵥ x) := by
                  simp [dotProduct]
            _ = (petersenGraph.distLapMatrix ℝ *ᵥ x) ⬝ᵥ 1 := dotProduct_comm _ _
            _ = (petersenGraph.distLapMatrix ℝ *ᵥ 1) ⬝ᵥ x := by
                  rw [dotProduct_comm, dotProduct_comm _ x, hLD_symm.dotProduct_mulVec_comm]
            _ = 0 := by
                  have h1 : petersenGraph.distLapMatrix ℝ *ᵥ (1 : ZMod 5 ⊕ ZMod 5 → ℝ) = 0 := by
                    ext u; rw [SimpleGraph.distLapMatrix_mulVec_apply]; simp
                  rw [h1, zero_dotProduct]
        have hsum_eq : μ * ∑ u, x u = 0 := by
          have h1 : ∑ u, (petersenGraph.distLapMatrix ℝ *ᵥ x) u = ∑ u, (μ • x) u := by rw [hLx]
          rw [hsum_Lx, Finset.sum_congr rfl fun u _ ↦ rfl] at h1
          have h2 : ∑ u, (μ • x) u = μ * ∑ u, x u := by
            simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          exact h2.symm.trans h1.symm
        have hμ0 : μ = 0 := (mul_eq_zero.mp hsum_eq).resolve_right hs0
        linarith
    have h18_le : 18 ≤ hLD_symm.maxEigenvalue := by
      refine (hLD_symm.eigenvalue_mem_Icc_of_mulVec_eq_smul hw1_ne ?_).2
      have hJ0 : Matrix.vecMulVec (fun _ : ZMod 5 ⊕ ZMod 5 ↦ (1 : ℝ)) (fun _ ↦ 1) *ᵥ w1 =
          0 := by ext u; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, hw1_sum]
      rw [hLD_rel, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, hJ0, smul_zero, sub_zero, hw1_eig]
      ext u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [le_antisymm hLD_le18 h18_le, max_eq_left (by linarith)]
  exact ⟨hA3, hL5, hQ6, hD15, hLD18, hQD30⟩

/-- **Example 3.3 (Quotient-vs-Laplacian separation)**:
For the Petersen graph `G` and partition `{V₁, V₂}`, the quotient spectral radii of `A, Q, D, L_D,
Q_D` equal the graph spectral radii `(3, 6, 15, 18, 30)`, whereas `ρ(B(L)) = 2 ≠ 5 = μ(G)`. -/
theorem petersen_laplacian_quotient_ne :
    (quotientMatrix petersenPartition (petersenGraph.adjMatrix ℝ)).realSpectralRadius =
      graphAdjSpectralRadius petersenGraph ∧
    (quotientMatrix petersenPartition (petersenGraph.signlessLapMatrix ℝ)).realSpectralRadius =
      graphSignlessLapSpectralRadius petersenGraph ∧
    (quotientMatrix petersenPartition (petersenGraph.distanceMatrix ℝ)).realSpectralRadius =
      distSpectralRadius petersenGraph ∧
    (quotientMatrix petersenPartition (petersenGraph.distLapMatrix ℝ)).realSpectralRadius =
      distLapSpectralRadius petersenGraph ∧
    (quotientMatrix petersenPartition
      (petersenGraph.distSignlessLapMatrix ℝ)).realSpectralRadius =
      petersenGraph.distSignlessLapSpectralRadius ∧
    (quotientMatrix petersenPartition (petersenGraph.lapMatrix ℝ)).realSpectralRadius ≠
      lapSpectralRadius petersenGraph := by
  obtain ⟨qA, qL, qQ, qD, qLD, qQD⟩ := petersen_quotient_spectralRadii
  obtain ⟨gA, gL, gQ, gD, gLD, gQD⟩ := petersen_spectralRadii
  refine ⟨qA.trans gA.symm, qQ.trans gQ.symm, qD.trans gD.symm, qLD.trans gLD.symm,
    qQD.trans gQD.symm, ?_⟩
  rw [qL, gL]; norm_num

end PetersenExample

/-! ### 2. Example 3.5: Complete `t`-Partite Graphs `K_{n_1, \dots, n_t}` (`t ≥ 2`) -/

private lemma nonempty_fin_of_one_le {t : ℕ} (c : Fin t → ℕ) (hc : ∀ i, 1 ≤ c i) (i : Fin t) :
    Nonempty (Fin (c i)) := ⟨⟨0, hc i⟩⟩

private lemma exists_ne_fin_of_two_le {t : ℕ} (ht : 2 ≤ t) (i : Fin t) : ∃ j : Fin t, j ≠ i := by
  by_cases hi : i.1 = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩; have hv : (1 : ℕ) = i.1 := congrArg Fin.val h; omega
  · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩; exact hi (congrArg Fin.val h).symm

private lemma dist_completeMultipartiteGraphFin {t : ℕ} (ht : 2 ≤ t) (c : Fin t → ℕ)
    (hc : ∀ i, 1 ≤ c i) (u v : Σ i : Fin t, Fin (c i)) :
    (SimpleGraph.completeMultipartiteGraphFin c).dist u v =
      if u = v then 0 else if u.1 = v.1 then 2 else 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    by_cases hpart : u.1 = v.1
    · simp only [hpart, ↓reduceIte]
      have hne_adj : ¬ (SimpleGraph.completeMultipartiteGraphFin c).Adj u v := fun hadj ↦
        (SimpleGraph.completeMultipartiteGraphFin_adj.mp hadj) hpart
      obtain ⟨j, hj⟩ := exists_ne_fin_of_two_le ht u.1
      let w : Σ a : Fin t, Fin (c a) := ⟨j, ⟨0, hc j⟩⟩
      have huw : (SimpleGraph.completeMultipartiteGraphFin c).Adj u w :=
        SimpleGraph.completeMultipartiteGraphFin_adj.mpr hj.symm
      have hwv : (SimpleGraph.completeMultipartiteGraphFin c).Adj w v :=
        SimpleGraph.completeMultipartiteGraphFin_adj.mpr (by simpa [w, hpart] using hj)
      have h2 : (SimpleGraph.completeMultipartiteGraphFin c).edist u v = 2 := by
        rw [SimpleGraph.edist_eq_two_iff]
        refine ⟨huv, hne_adj, ⟨w, ?_⟩⟩
        rw [SimpleGraph.mem_commonNeighbors]; exact ⟨huw, hwv.symm⟩
      rw [SimpleGraph.dist, h2]; rfl
    · simp only [hpart, ↓reduceIte]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr
        (SimpleGraph.completeMultipartiteGraphFin_adj.mpr hpart)

private lemma transmission_completeMultipartiteGraphFin {t : ℕ} (ht : 2 ≤ t) (c : Fin t → ℕ)
    (hc : ∀ i, 1 ≤ c i) (i : Fin t) (x : Fin (c i)) :
    (SimpleGraph.completeMultipartiteGraphFin c).transmission ⟨i, x⟩ =
      (∑ j : Fin t, c j) + c i - 2 := by
  rw [SimpleGraph.transmission_def]
  have hsum : ∑ v : Σ j : Fin t, Fin (c j),
      (SimpleGraph.completeMultipartiteGraphFin c).dist ⟨i, x⟩ v =
      ∑ v : Σ j : Fin t, Fin (c j),
        (if (⟨i, x⟩ : Σ j : Fin t, Fin (c j)) = v then 0 else if i = v.1 then 2 else 1) :=
    Finset.sum_congr rfl fun v _ ↦ dist_completeMultipartiteGraphFin ht c hc ⟨i, x⟩ v
  rw [hsum, Fintype.sum_sigma]
  have hpart : ∀ j : Fin t, j ≠ i →
      ∑ y : Fin (c j),
        (if (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) = ⟨j, y⟩ then 0 else if i = j then 2 else 1) =
      c j := fun j hj ↦ by
    have hne : ∀ y : Fin (c j), (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) ≠ ⟨j, y⟩ := fun y h ↦
      hj (congrArg Sigma.fst h).symm
    simp [hne, hj.symm]
  have hself : ∑ y : Fin (c i),
      (if (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) = ⟨i, y⟩ then 0 else if i = i then 2 else 1) =
      2 * (c i - 1) := by
    have hsub : ∀ y : Fin (c i),
        (if (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) = ⟨i, y⟩ then 0 else if i = i then 2 else 1) =
          if y = x then 0 else 2 := fun y ↦ by
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne : (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) ≠ ⟨i, y⟩ := fun h ↦
          hyx (eq_of_heq (Sigma.ext_iff.mp h).2).symm
        simp only [hne, ↓reduceIte, hyx]
    calc ∑ y : Fin (c i),
          (if (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) = ⟨i, y⟩ then 0 else if i = i then 2 else 1)
        = ∑ y : Fin (c i), if y = x then 0 else 2 := Finset.sum_congr rfl fun y _ ↦ hsub y
      _ = 2 * (c i - 1) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
            Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
            Fintype.card_fin]; ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hself,
    Finset.sum_congr rfl fun j hj ↦ hpart j (Finset.mem_erase.mp hj).1]
  have hle : c i ≤ ∑ j : Fin t, c j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, c j = (∑ j : Fin t, c j) - c i := by
    have h := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i); omega
  have hci : 1 ≤ c i := hc i
  rw [hsum_erase]; omega

/-- **Example 3.5 (Block decompositions of `K_{n_1,...,n_t}`)**:
For a complete `t`-partite graph `G = K_{c_0,...,c_{t-1}}` with `t ≥ 2` and `n_i = c i ≥ 1`
(total vertices `n = ∑ i, c i`), all six graph matrices `A, L, Q, D, L_D, Q_D` take the exact
`affineOnesFinBlockMatrix` forms `(1)–(6)`. -/
theorem completeMultipartite_affineOnesBlockMatrices {t : ℕ} (ht : 2 ≤ t) (c : Fin t → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    let G := SimpleGraph.completeMultipartiteGraphFin c
    let n : ℝ := (∑ i : Fin t, c i : ℕ)
    let offOne : Matrix (Fin t) (Fin t) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let offNegOne : Matrix (Fin t) (Fin t) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1
    (G.adjMatrix ℝ = affineOnesFinBlockMatrix c 0 0 offOne) ∧
    (G.lapMatrix ℝ = affineOnesFinBlockMatrix c 0 (fun i ↦ n - c i) offNegOne) ∧
    (G.signlessLapMatrix ℝ = affineOnesFinBlockMatrix c 0 (fun i ↦ n - c i) offOne) ∧
    (G.distanceMatrix ℝ =
      affineOnesFinBlockMatrix c (fun _ ↦ 2) (fun _ ↦ -2) offOne) ∧
    (G.distLapMatrix ℝ =
      affineOnesFinBlockMatrix c (fun _ ↦ -2) (fun i ↦ n + c i) offNegOne) ∧
    (G.distSignlessLapMatrix ℝ =
      affineOnesFinBlockMatrix c (fun _ ↦ 2) (fun i ↦ n + c i - 4) offOne) := by
  dsimp only
  set G := SimpleGraph.completeMultipartiteGraphFin c
  set N : ℕ := ∑ i : Fin t, c i
  set n : ℝ := (N : ℝ)
  have hle : ∀ i : Fin t, c i ≤ N := fun i ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hci2 : ∀ i : Fin t, 2 ≤ N + c i := fun i ↦ by
    obtain ⟨j, hj⟩ := exists_ne_fin_of_two_le ht i
    have hci : 1 ≤ c i := hc i; have hcj : 1 ≤ c j := hc j
    have hsum : c i + c j ≤ N := by
      have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)
      have h2 : c j ≤ ∑ a ∈ Finset.univ.erase i, c a :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
      omega
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨i, x⟩ ⟨j, y⟩
    rw [SimpleGraph.adjMatrix_apply]
    change (if G.Adj ⟨i, x⟩ ⟨j, y⟩ then (1 : ℝ) else 0) =
      affineOnesBlockMatrix (fun i ↦ Fin (c i)) 0 0
        (Matrix.of fun i j ↦ if i = j then 0 else 1) ⟨i, x⟩ ⟨j, y⟩
    rw [affineOnesBlockMatrix_apply]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ G.Adj ⟨i, x⟩ ⟨i, y⟩ := fun h ↦
        (SimpleGraph.completeMultipartiteGraphFin_adj.mp h) rfl
      simp [hnot]
    · have hadj : G.Adj ⟨i, x⟩ ⟨j, y⟩ := SimpleGraph.completeMultipartiteGraphFin_adj.mpr hij
      simp [hadj, hij]
  · ext ⟨i, x⟩ ⟨j, y⟩
    rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
    change (Matrix.diagonal (fun u ↦ (G.degree u : ℝ))) ⟨i, x⟩ ⟨j, y⟩ -
        (if G.Adj ⟨i, x⟩ ⟨j, y⟩ then (1 : ℝ) else 0) =
      affineOnesBlockMatrix (fun i ↦ Fin (c i)) 0 (fun i ↦ n - c i)
        (Matrix.of fun i j ↦ if i = j then 0 else -1) ⟨i, x⟩ ⟨j, y⟩
    rw [affineOnesBlockMatrix_apply]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ G.Adj ⟨i, x⟩ ⟨i, y⟩ := fun h ↦
        (SimpleGraph.completeMultipartiteGraphFin_adj.mp h) rfl
      by_cases hxy : x = y
      · subst hxy
        rw [Matrix.diagonal_apply_eq, SimpleGraph.degree_completeMultipartiteGraphFin,
          Nat.cast_sub (hle i), ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        simp [n, N]
      · simp [hnot, show (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) ≠ ⟨i, y⟩ from
          fun h ↦ hxy (eq_of_heq (Sigma.ext_iff.mp h).2)]
    · have hadj : G.Adj ⟨i, x⟩ ⟨j, y⟩ := SimpleGraph.completeMultipartiteGraphFin_adj.mpr hij
      simp [show (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) ≠ ⟨j, y⟩ from
        fun h ↦ hij (congrArg Sigma.fst h), hadj, hij]
  · ext ⟨i, x⟩ ⟨j, y⟩
    rw [SimpleGraph.signlessLapMatrix_def, Matrix.add_apply, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply]
    change (Matrix.diagonal (fun u ↦ (G.degree u : ℝ))) ⟨i, x⟩ ⟨j, y⟩ +
        (if G.Adj ⟨i, x⟩ ⟨j, y⟩ then (1 : ℝ) else 0) =
      affineOnesBlockMatrix (fun i ↦ Fin (c i)) 0 (fun i ↦ n - c i)
        (Matrix.of fun i j ↦ if i = j then 0 else 1) ⟨i, x⟩ ⟨j, y⟩
    rw [affineOnesBlockMatrix_apply]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ G.Adj ⟨i, x⟩ ⟨i, y⟩ := fun h ↦
        (SimpleGraph.completeMultipartiteGraphFin_adj.mp h) rfl
      by_cases hxy : x = y
      · subst hxy
        rw [Matrix.diagonal_apply_eq, SimpleGraph.degree_completeMultipartiteGraphFin,
          Nat.cast_sub (hle i), ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        simp [n, N]
      · simp [hnot, show (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) ≠ ⟨i, y⟩ from
          fun h ↦ hxy (eq_of_heq (Sigma.ext_iff.mp h).2)]
    · have hadj : G.Adj ⟨i, x⟩ ⟨j, y⟩ := SimpleGraph.completeMultipartiteGraphFin_adj.mpr hij
      simp [show (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) ≠ ⟨j, y⟩ from
        fun h ↦ hij (congrArg Sigma.fst h), hadj, hij]
  · ext ⟨i, x⟩ ⟨j, y⟩
    rw [SimpleGraph.distanceMatrix_apply, dist_completeMultipartiteGraphFin ht c hc]
    change ((if (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) = ⟨j, y⟩
          then 0 else if i = j then 2 else 1 : ℕ) : ℝ) =
      affineOnesBlockMatrix (fun i ↦ Fin (c i)) (fun _ ↦ 2) (fun _ ↦ -2)
        (Matrix.of fun i j ↦ if i = j then 0 else 1) ⟨i, x⟩ ⟨j, y⟩
    rw [affineOnesBlockMatrix_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [show (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) ≠ ⟨i, y⟩ from
          fun h ↦ hxy (eq_of_heq (Sigma.ext_iff.mp h).2)]
    · simp [show (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) ≠ ⟨j, y⟩ from fun h ↦ hij (congrArg Sigma.fst h),
        hij]
  · ext ⟨i, x⟩ ⟨j, y⟩
    rw [SimpleGraph.distLapMatrix_def, Matrix.sub_apply, SimpleGraph.distanceMatrix_apply,
      dist_completeMultipartiteGraphFin ht c hc]
    change (G.transmissionMatrix ℝ) ⟨i, x⟩ ⟨j, y⟩ -
        ((if (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) = ⟨j, y⟩
          then 0 else if i = j then 2 else 1 : ℕ) : ℝ) =
      affineOnesBlockMatrix (fun i ↦ Fin (c i)) (fun _ ↦ -2) (fun i ↦ n + c i)
        (Matrix.of fun i j ↦ if i = j then 0 else -1) ⟨i, x⟩ ⟨j, y⟩
    rw [affineOnesBlockMatrix_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hxy : x = y
      · subst hxy
        rw [SimpleGraph.transmissionMatrix_apply_eq,
          transmission_completeMultipartiteGraphFin ht c hc]
        have hcast : ((∑ j : Fin t, c j + c i - 2 : ℕ) : ℝ) = n + (c i : ℝ) - 2 := by
          rw [Nat.cast_sub (hci2 i), Nat.cast_add, Nat.cast_ofNat]
        simp only [↓reduceIte, Nat.cast_zero, sub_zero, hcast]; ring
      · simp [show (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) ≠ ⟨i, y⟩ from
          fun h ↦ hxy (eq_of_heq (Sigma.ext_iff.mp h).2)]
    · simp [show (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) ≠ ⟨j, y⟩ from fun h ↦ hij (congrArg Sigma.fst h),
        hij]
  · ext ⟨i, x⟩ ⟨j, y⟩
    rw [SimpleGraph.distSignlessLapMatrix_def, Matrix.add_apply, SimpleGraph.distanceMatrix_apply,
      dist_completeMultipartiteGraphFin ht c hc]
    change (G.transmissionMatrix ℝ) ⟨i, x⟩ ⟨j, y⟩ +
        ((if (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) = ⟨j, y⟩
          then 0 else if i = j then 2 else 1 : ℕ) : ℝ) =
      affineOnesBlockMatrix (fun i ↦ Fin (c i)) (fun _ ↦ 2) (fun i ↦ n + c i - 4)
        (Matrix.of fun i j ↦ if i = j then 0 else 1) ⟨i, x⟩ ⟨j, y⟩
    rw [affineOnesBlockMatrix_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hxy : x = y
      · subst hxy
        rw [SimpleGraph.transmissionMatrix_apply_eq,
          transmission_completeMultipartiteGraphFin ht c hc]
        have hcast : ((∑ j : Fin t, c j + c i - 2 : ℕ) : ℝ) = n + (c i : ℝ) - 2 := by
          rw [Nat.cast_sub (hci2 i), Nat.cast_add, Nat.cast_ofNat]
        simp only [↓reduceIte, Nat.cast_zero, add_zero, hcast]; ring
      · simp [show (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) ≠ ⟨i, y⟩ from
          fun h ↦ hxy (eq_of_heq (Sigma.ext_iff.mp h).2)]
    · simp [show (⟨i, x⟩ : Σ a : Fin t, Fin (c a)) ≠ ⟨j, y⟩ from fun h ↦ hij (congrArg Sigma.fst h),
        hij]

/-- **Example 3.5 (Quotient matrices of `K_{n_1,...,n_t}`)**:
Exact `t × t` quotient matrices `B(A), B(L), B(Q), B(D), B(L_D), B(Q_D)` with respect to the part
partition `Sigma.fst`. -/
theorem completeMultipartite_quotientMatrices {t : ℕ} (ht : 2 ≤ t) (c : Fin t → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    let G := SimpleGraph.completeMultipartiteGraphFin c
    let n : ℝ := (∑ i : Fin t, c i : ℕ)
    (quotientMatrix Sigma.fst (G.adjMatrix ℝ) =
      Matrix.of fun i j : Fin t ↦ if i = j then 0 else (c j : ℝ)) ∧
    (quotientMatrix Sigma.fst (G.lapMatrix ℝ) =
      Matrix.of fun i j : Fin t ↦ if i = j then n - (c i : ℝ) else -(c j : ℝ)) ∧
    (quotientMatrix Sigma.fst (G.signlessLapMatrix ℝ) =
      Matrix.of fun i j : Fin t ↦ if i = j then n - (c i : ℝ) else (c j : ℝ)) ∧
    (quotientMatrix Sigma.fst (G.distanceMatrix ℝ) =
      Matrix.of fun i j : Fin t ↦ if i = j then 2 * (c i : ℝ) - 2 else (c j : ℝ)) ∧
    (quotientMatrix Sigma.fst (G.distLapMatrix ℝ) =
      Matrix.of fun i j : Fin t ↦ if i = j then n - (c i : ℝ) else -(c j : ℝ)) ∧
    (quotientMatrix Sigma.fst (G.distSignlessLapMatrix ℝ) =
      Matrix.of fun i j : Fin t ↦ if i = j then n + 3 * (c i : ℝ) - 4 else (c j : ℝ)) := by
  let _ : ∀ i : Fin t, Nonempty (Fin (c i)) := nonempty_fin_of_one_le c hc
  obtain ⟨hA, hL, hQ, hD, hLD, hQD⟩ := completeMultipartite_affineOnesBlockMatrices ht c hc
  have hquot := quotientMatrix_affineOnesBlockMatrix (fun i : Fin t ↦ Fin (c i))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · first | rw [hA] | rw [hL] | rw [hQ] | rw [hD] | rw [hLD] | rw [hQD]
      change quotientMatrix Sigma.fst (affineOnesBlockMatrix (fun i ↦ Fin (c i)) _ _ _) = _
      rw [hquot]; ext i j
      by_cases hij : i = j
      · subst hij; simp only [Fintype.card_fin, Matrix.of_apply, ↓reduceIte, Pi.zero_apply]; ring
      · simp only [Fintype.card_fin, Matrix.of_apply, hij, ↓reduceIte]; ring

private lemma det_diag_sub_rankOne_cm {t : ℕ} (d r : Fin t → ℝ[X]) :
    (Matrix.of fun i j : Fin t ↦ if i = j then d i else -r j).det =
      (∏ i : Fin t, (d i + r i)) - ∑ i : Fin t, r i * ∏ j ∈ Finset.univ.erase i, (d j + r j) := by
  let D : Matrix (Fin t) (Fin t) ℝ[X] := Matrix.diagonal fun i ↦ d i + r i
  have hM_eq : (Matrix.of fun i j : Fin t ↦ if i = j then d i else -r j) =
      D + Matrix.vecMulVec (fun _ ↦ 1) (-r) := by
    ext i j; by_cases hij : i = j <;> simp [D, hij, Matrix.vecMulVec_apply]
  rw [hM_eq, Matrix.det_add_vecMulVec_adjugate, Matrix.det_diagonal]
  simp only [D, Matrix.adjugate_diagonal, Matrix.mulVec_diagonal, dotProduct, Pi.neg_apply,
    neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma det_diag_sub_rankOne_cm_eq_lap {t : ℕ} (ht : 1 ≤ t) (n : ℝ) (c : Fin t → ℕ)
    (hn : n = (∑ i : Fin t, c i : ℕ)) :
    (Matrix.of fun i j : Fin t ↦
        if i = j then Polynomial.X - Polynomial.C (n - (c i : ℝ)) else Polynomial.C (c j : ℝ)).det =
      Polynomial.X * (Polynomial.X - Polynomial.C n) ^ (t - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hdet := det_diag_sub_rankOne_cm
    (fun i : Fin (m + 1) ↦ Polynomial.X - Polynomial.C (n - (c i : ℝ)))
    (fun i : Fin (m + 1) ↦ -Polynomial.C (c i : ℝ))
  have heq :
      (Matrix.of fun i j : Fin (m + 1) ↦
          if i = j then Polynomial.X - Polynomial.C (n - (c i : ℝ)) else Polynomial.C (c j : ℝ)) =
        Matrix.of fun i j : Fin (m + 1) ↦
          if i = j then Polynomial.X - Polynomial.C (n - (c i : ℝ))
          else -(-Polynomial.C (c j : ℝ)) := by ext i j; by_cases hij : i = j <;> simp [hij]
  rw [heq, hdet]
  have hdiag : ∀ i : Fin (m + 1),
      (Polynomial.X - Polynomial.C (n - (c i : ℝ))) + (-Polynomial.C (c i : ℝ)) =
        Polynomial.X - Polynomial.C n := fun i ↦ by rw [map_sub]; ring
  have herase : ∀ i : Fin (m + 1),
      (Finset.univ.erase i : Finset (Fin (m + 1))).card = m := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin, herase, neg_mul,
    Finset.sum_neg_distrib, sub_neg_eq_add, ← Finset.sum_mul, ← map_sum, ← Nat.cast_sum, ← hn]
  rw [show m + 1 - 1 = m by omega,
    show (Polynomial.X - Polynomial.C n) ^ (m + 1) =
      (Polynomial.X - Polynomial.C n) * (Polynomial.X - Polynomial.C n) ^ m by ring]
  ring

private lemma charpoly_of_eq_cm {t : ℕ} (Q : Matrix (Fin t) (Fin t) ℝ) (d r : Fin t → ℝ[X])
    (hcm : Q.charmatrix = Matrix.of fun i j : Fin t ↦ if i = j then d i else -r j) :
    Q.charpoly =
      (∏ i : Fin t, (d i + r i)) - ∑ i : Fin t, r i * ∏ j ∈ Finset.univ.erase i, (d j + r j) := by
  rw [Matrix.charpoly, hcm, det_diag_sub_rankOne_cm]

private lemma sum_sub_one_eq_sum_sub {t : ℕ} (c : Fin t → ℕ) (hc : ∀ i, 1 ≤ c i) :
    ∑ i : Fin t, (c i - 1) = (∑ i : Fin t, c i) - t := by
  have hsum : ∑ i : Fin t, (c i - 1) + t = ∑ i : Fin t, c i := by
    calc ∑ i : Fin t, (c i - 1) + t
        = ∑ i : Fin t, (c i - 1) + ∑ _i : Fin t, 1 := by simp
      _ = ∑ i : Fin t, ((c i - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin t, c i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hc i)
  omega

/-- **Example 3.5 (1) — Adjacency characteristic polynomial of `K_{n_1,...,n_t}`**:
`P_A(λ) = λ^{n - t} [∏_i (λ + n_i) - ∑_i n_i ∏_{j ≠ i} (λ + n_j)]`. -/
theorem completeMultipartite_charpoly_adj {t : ℕ} (ht : 2 ≤ t) (c : Fin t → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    let G := SimpleGraph.completeMultipartiteGraphFin c
    let n : ℕ := ∑ i : Fin t, c i
    (G.adjMatrix ℝ).charpoly =
      Polynomial.X ^ (n - t) *
        (∏ i : Fin t, (Polynomial.X + Polynomial.C (c i : ℝ)) -
          ∑ i : Fin t, Polynomial.C (c i : ℝ) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (c j : ℝ))) := by
  dsimp only
  let _ : ∀ i : Fin t, Nonempty (Fin (c i)) := nonempty_fin_of_one_le c hc
  obtain ⟨hA, _, _, _, _, _⟩ := completeMultipartite_affineOnesBlockMatrices ht c hc
  obtain ⟨qA, _, _, _, _, _⟩ := completeMultipartite_quotientMatrices ht c hc
  rw [hA]; change (affineOnesBlockMatrix (fun i ↦ Fin (c i)) _ _ _).charpoly = _
  rw [charpoly_affineOnesBlockMatrix]
  change (quotientMatrix Sigma.fst (affineOnesFinBlockMatrix c _ _ _)).charpoly * _ = _
  rw [← hA, qA]
  have hprod : (∏ i : Fin t, (Polynomial.X - Polynomial.C ((0 : Fin t → ℝ) i)) ^
      (Fintype.card (Fin (c i)) - 1)) = Polynomial.X ^ ((∑ i : Fin t, c i) - t) := by
    simp only [Pi.zero_apply, map_zero, sub_zero, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
      sum_sub_one_eq_sum_sub c hc]
  rw [hprod, mul_comm (Polynomial.X ^ ((∑ i : Fin t, c i) - t))]; congr 1
  exact charpoly_of_eq_cm _ (fun _ ↦ Polynomial.X) (fun i ↦ Polynomial.C (c i : ℝ)) (by
    ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij])

/-- **Example 3.5 (2) — Laplacian characteristic polynomial of `K_{n_1,...,n_t}`**:
`P_L(λ) = λ (λ - n)^{t - 1} ∏_i (λ - n + n_i)^{n_i - 1}`. -/
theorem completeMultipartite_charpoly_lap {t : ℕ} (ht : 2 ≤ t) (c : Fin t → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    let G := SimpleGraph.completeMultipartiteGraphFin c
    let n : ℝ := (∑ i : Fin t, c i : ℕ)
    (G.lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C n) ^ (t - 1) *
        ∏ i : Fin t, (Polynomial.X - Polynomial.C (n - c i)) ^ (c i - 1) := by
  dsimp only
  let _ : ∀ i : Fin t, Nonempty (Fin (c i)) := nonempty_fin_of_one_le c hc
  obtain ⟨_, hL, _, _, _, _⟩ := completeMultipartite_affineOnesBlockMatrices ht c hc
  obtain ⟨_, qL, _, _, _, _⟩ := completeMultipartite_quotientMatrices ht c hc
  rw [hL]; change (affineOnesBlockMatrix (fun i ↦ Fin (c i)) _ _ _).charpoly = _
  rw [charpoly_affineOnesBlockMatrix]
  change (quotientMatrix Sigma.fst (affineOnesFinBlockMatrix c _ _ _)).charpoly * _ = _
  rw [← hL, qL]; simp only [Fintype.card_fin]; congr 1; rw [Matrix.charpoly]
  have hcm :
      (Matrix.of fun i j : Fin t ↦
          if i = j then ((∑ i : Fin t, c i : ℕ) : ℝ) - (c i : ℝ) else -(c j : ℝ)).charmatrix =
        Matrix.of fun i j : Fin t ↦
          if i = j then Polynomial.X - Polynomial.C (((∑ i : Fin t, c i : ℕ) : ℝ) - (c i : ℝ))
          else Polynomial.C (c j : ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
  rw [hcm]; exact det_diag_sub_rankOne_cm_eq_lap (by omega) _ c rfl

/-- **Example 3.5 (3) — Signless Laplacian characteristic polynomial of `K_{n_1,...,n_t}`**:
`P_Q(λ) = (∏_i (λ - n + n_i)^{n_i - 1}) ·`
`[∏_i (λ - n + 2 n_i) - ∑_i n_i ∏_{j ≠ i} (λ - n + 2 n_j)]`. -/
theorem completeMultipartite_charpoly_signlessLap {t : ℕ} (ht : 2 ≤ t) (c : Fin t → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    let G := SimpleGraph.completeMultipartiteGraphFin c
    let n : ℝ := (∑ i : Fin t, c i : ℕ)
    (G.signlessLapMatrix ℝ).charpoly =
      (∏ i : Fin t, (Polynomial.X - Polynomial.C (n - c i)) ^ (c i - 1)) *
        (∏ i : Fin t, (Polynomial.X - Polynomial.C (n - 2 * c i)) -
          ∑ i : Fin t, Polynomial.C (c i : ℝ) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (n - 2 * c j))) := by
  dsimp only
  let _ : ∀ i : Fin t, Nonempty (Fin (c i)) := nonempty_fin_of_one_le c hc
  obtain ⟨_, _, hQ, _, _, _⟩ := completeMultipartite_affineOnesBlockMatrices ht c hc
  obtain ⟨_, _, qQ, _, _, _⟩ := completeMultipartite_quotientMatrices ht c hc
  rw [hQ]; change (affineOnesBlockMatrix (fun i ↦ Fin (c i)) _ _ _).charpoly = _
  rw [charpoly_affineOnesBlockMatrix]
  change (quotientMatrix Sigma.fst (affineOnesFinBlockMatrix c _ _ _)).charpoly * _ = _
  rw [← hQ, qQ, mul_comm]; simp only [Fintype.card_fin]; congr 1
  rw [charpoly_of_eq_cm _
    (fun i ↦ Polynomial.X - Polynomial.C (((∑ a : Fin t, c a : ℕ) : ℝ) - (c i : ℝ)))
    (fun i ↦ Polynomial.C (c i : ℝ))]
  · have hdiag : ∀ i : Fin t,
        Polynomial.X - Polynomial.C (((∑ a : Fin t, c a : ℕ) : ℝ) - (c i : ℝ)) +
            Polynomial.C (c i : ℝ) =
          Polynomial.X - Polynomial.C (((∑ a : Fin t, c a : ℕ) : ℝ) - 2 * (c i : ℝ)) := fun i ↦ by
      rw [map_sub, map_sub, map_mul, Polynomial.C_ofNat]; ring
    simp_rw [hdiag]
  · ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]

/-- **Example 3.5 (4) — Distance characteristic polynomial of `K_{n_1,...,n_t}`**:
`P_D(λ) = (λ + 2)^{n - t} [∏_i (λ - n_i + 2) - ∑_i n_i ∏_{j ≠ i} (λ - n_j + 2)]`. -/
theorem completeMultipartite_charpoly_dist {t : ℕ} (ht : 2 ≤ t) (c : Fin t → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    let G := SimpleGraph.completeMultipartiteGraphFin c
    let n : ℕ := ∑ i : Fin t, c i
    (G.distanceMatrix ℝ).charpoly =
      (Polynomial.X + 2) ^ (n - t) *
        (∏ i : Fin t, (Polynomial.X - Polynomial.C (c i : ℝ) + 2) -
          ∑ i : Fin t, Polynomial.C (c i : ℝ) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (c j : ℝ) + 2)) := by
  dsimp only
  let _ : ∀ i : Fin t, Nonempty (Fin (c i)) := nonempty_fin_of_one_le c hc
  obtain ⟨_, _, _, hD, _, _⟩ := completeMultipartite_affineOnesBlockMatrices ht c hc
  obtain ⟨_, _, _, qD, _, _⟩ := completeMultipartite_quotientMatrices ht c hc
  rw [hD]; change (affineOnesBlockMatrix (fun i ↦ Fin (c i)) _ _ _).charpoly = _
  rw [charpoly_affineOnesBlockMatrix]
  change (quotientMatrix Sigma.fst (affineOnesFinBlockMatrix c _ _ _)).charpoly * _ = _
  rw [← hD, qD]
  have hprod :
      (∏ i : Fin t, (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ (Fintype.card (Fin (c i)) - 1)) =
        (Polynomial.X + 2) ^ ((∑ i : Fin t, c i) - t) := by
    simp only [map_neg, Polynomial.C_ofNat, sub_neg_eq_add, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, sum_sub_one_eq_sum_sub c hc]
  rw [hprod, mul_comm ((Polynomial.X + 2) ^ ((∑ i : Fin t, c i) - t))]; congr 1
  rw [charpoly_of_eq_cm _ (fun i ↦ Polynomial.X - Polynomial.C (2 * (c i : ℝ) - 2))
    (fun i ↦ Polynomial.C (c i : ℝ))]
  · have hdiag : ∀ i : Fin t,
        Polynomial.X - Polynomial.C (2 * (c i : ℝ) - 2) + Polynomial.C (c i : ℝ) =
          Polynomial.X - Polynomial.C (c i : ℝ) + 2 := fun i ↦ by
      rw [map_sub, map_mul, Polynomial.C_ofNat]; ring
    simp_rw [hdiag]
  · ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]

/-- **Example 3.5 (5) — Distance Laplacian characteristic polynomial of `K_{n_1,...,n_t}`**:
`P_{L_D}(λ) = λ (λ - n)^{t - 1} ∏_i (λ - n - n_i)^{n_i - 1}`. -/
theorem completeMultipartite_charpoly_distLap {t : ℕ} (ht : 2 ≤ t) (c : Fin t → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    let G := SimpleGraph.completeMultipartiteGraphFin c
    let n : ℝ := (∑ i : Fin t, c i : ℕ)
    (G.distLapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C n) ^ (t - 1) *
        ∏ i : Fin t, (Polynomial.X - Polynomial.C (n + c i)) ^ (c i - 1) := by
  dsimp only
  let _ : ∀ i : Fin t, Nonempty (Fin (c i)) := nonempty_fin_of_one_le c hc
  obtain ⟨_, _, _, _, hLD, _⟩ := completeMultipartite_affineOnesBlockMatrices ht c hc
  obtain ⟨_, _, _, _, qLD, _⟩ := completeMultipartite_quotientMatrices ht c hc
  rw [hLD]; change (affineOnesBlockMatrix (fun i ↦ Fin (c i)) _ _ _).charpoly = _
  rw [charpoly_affineOnesBlockMatrix]
  change (quotientMatrix Sigma.fst (affineOnesFinBlockMatrix c _ _ _)).charpoly * _ = _
  rw [← hLD, qLD]; simp only [Fintype.card_fin]; congr 1; rw [Matrix.charpoly]
  have hcm :
      (Matrix.of fun i j : Fin t ↦
          if i = j then ((∑ i : Fin t, c i : ℕ) : ℝ) - (c i : ℝ) else -(c j : ℝ)).charmatrix =
        Matrix.of fun i j : Fin t ↦
          if i = j then Polynomial.X - Polynomial.C (((∑ i : Fin t, c i : ℕ) : ℝ) - (c i : ℝ))
          else Polynomial.C (c j : ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
  rw [hcm]; exact det_diag_sub_rankOne_cm_eq_lap (by omega) _ c rfl

/-- **Example 3.5 (6) — Distance signless Laplacian characteristic polynomial of
`K_{n_1,...,n_t}`**:
`P_{Q_D}(λ) = (∏_i (λ - n - n_i + 4)^{n_i - 1}) ·`
`[∏_i (λ - n - 2 n_i + 4) - ∑_i n_i ∏_{j ≠ i} (λ - n - 2 n_j + 4)]`. -/
theorem completeMultipartite_charpoly_distSignlessLap {t : ℕ} (ht : 2 ≤ t) (c : Fin t → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    let G := SimpleGraph.completeMultipartiteGraphFin c
    let n : ℝ := (∑ i : Fin t, c i : ℕ)
    (G.distSignlessLapMatrix ℝ).charpoly =
      (∏ i : Fin t, (Polynomial.X - Polynomial.C (n + c i - 4)) ^ (c i - 1)) *
        (∏ i : Fin t, (Polynomial.X - Polynomial.C (n + 2 * c i - 4)) -
          ∑ i : Fin t, Polynomial.C (c i : ℝ) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (n + 2 * c j - 4))) := by
  dsimp only
  let _ : ∀ i : Fin t, Nonempty (Fin (c i)) := nonempty_fin_of_one_le c hc
  obtain ⟨_, _, _, _, _, hQD⟩ := completeMultipartite_affineOnesBlockMatrices ht c hc
  obtain ⟨_, _, _, _, _, qQD⟩ := completeMultipartite_quotientMatrices ht c hc
  rw [hQD]; change (affineOnesBlockMatrix (fun i ↦ Fin (c i)) _ _ _).charpoly = _
  rw [charpoly_affineOnesBlockMatrix]
  change (quotientMatrix Sigma.fst (affineOnesFinBlockMatrix c _ _ _)).charpoly * _ = _
  rw [← hQD, qQD, mul_comm]; simp only [Fintype.card_fin]; congr 1
  rw [charpoly_of_eq_cm _
    (fun i ↦ Polynomial.X - Polynomial.C (((∑ a : Fin t, c a : ℕ) : ℝ) + 3 * (c i : ℝ) - 4))
    (fun i ↦ Polynomial.C (c i : ℝ))]
  · have hdiag : ∀ i : Fin t,
        Polynomial.X - Polynomial.C (((∑ a : Fin t, c a : ℕ) : ℝ) + 3 * (c i : ℝ) - 4) +
            Polynomial.C (c i : ℝ) =
          Polynomial.X - Polynomial.C (((∑ a : Fin t, c a : ℕ) : ℝ) + 2 * (c i : ℝ) - 4) :=
      fun i ↦ by
        simp only [map_sub, map_add, map_mul, Polynomial.C_ofNat]
        norm_num
        ring
    simp_rw [hdiag]
  · ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]

private lemma roots_lap_form_cm (n : ℝ) (t : ℕ) (c : Fin t → ℕ) (f : Fin t → ℝ) :
    (Polynomial.X * (Polynomial.X - Polynomial.C n) ^ (t - 1) *
        ∏ i : Fin t, (Polynomial.X - Polynomial.C (f i)) ^ (c i - 1)).roots =
      {0} + Multiset.replicate (t - 1) n +
        ∑ i : Fin t, Multiset.replicate (c i - 1) (f i) := by
  have h1 : Polynomial.X ≠ (0 : ℝ[X]) := Polynomial.X_ne_zero
  have h2 : (Polynomial.X - Polynomial.C n) ^ (t - 1) ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).pow _).ne_zero
  have h3 : (∏ i : Fin t, (Polynomial.X - Polynomial.C (f i)) ^ (c i - 1)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦
      (Polynomial.monic_X_sub_C _).pow _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X,
    roots_X_sub_C_pow_real,
    Polynomial.roots_prod _ Finset.univ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      ((Polynomial.monic_X_sub_C _).pow _).ne_zero)]
  simp only [roots_X_sub_C_pow_real]; rfl

/-- **Example 3.5 — Exact root multiset of `L(K_{n_1,...,n_t})`**:
`σ(L) = {0, n^{[t-1]}, (n - n_i)^{[n_i - 1]} | i ∈ Fin t}`. -/
theorem completeMultipartite_roots_lap {t : ℕ} (ht : 2 ≤ t) (c : Fin t → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    let G := SimpleGraph.completeMultipartiteGraphFin c
    let n : ℝ := (∑ i : Fin t, c i : ℕ)
    (G.lapMatrix ℝ).charpoly.roots =
      {0} + Multiset.replicate (t - 1) n +
        ∑ i : Fin t, Multiset.replicate (c i - 1) (n - c i) := by
  dsimp only; rw [completeMultipartite_charpoly_lap ht c hc]; exact roots_lap_form_cm _ t c _

/-- **Example 3.5 — Exact root multiset of `L_D(K_{n_1,...,n_t})`**:
`σ(L_D) = {0, n^{[t-1]}, (n + n_i)^{[n_i - 1]} | i ∈ Fin t}`. -/
theorem completeMultipartite_roots_distLap {t : ℕ} (ht : 2 ≤ t) (c : Fin t → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    let G := SimpleGraph.completeMultipartiteGraphFin c
    let n : ℝ := (∑ i : Fin t, c i : ℕ)
    (G.distLapMatrix ℝ).charpoly.roots =
      {0} + Multiset.replicate (t - 1) n +
        ∑ i : Fin t, Multiset.replicate (c i - 1) (n + c i) := by
  dsimp only; rw [completeMultipartite_charpoly_distLap ht c hc]; exact roots_lap_form_cm _ t c _

end Papers.arxiv_1612_00648
