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
public import Papers.arxiv_1612_00648.Examples

import Mathlib.Tactic.FinCases

/-!
# Example 3.6: Clique Stars `K_{u, n_2, ..., n_{k+1}}`

This module formalizes Example 3.6 of Lihua You, Man Yang, Jinxi Li, and Liyong Ren, *Spectrum of a
class of matrices and its applications* (`arXiv:1612.00648v1`, lines 524–631), proved in Lean under
standard Lean axioms.

## Main declarations

- `CliqueStarBlock`, `cliqueStarGraph`, `connected_cliqueStarGraph`: canonical clique star graph
  `K_{u, c 0, ..., c (k - 1)}` (`k ≥ 1`, `c i ≥ 2`) with shared hub `u` and `k` petal cliques.
- `cliqueStar_affineOnesBlockMatrices`, `cliqueStar_quotientMatrices`: exact `affineOnesBlockMatrix`
  decompositions and `(k + 1) × (k + 1)` quotient matrices for `A`, `L`, `Q`, `D`, `L_D`, and
  `Q_D`.
- `cliqueStar_charpoly_adj`, `cliqueStar_charpoly_lap`, `cliqueStar_charpoly_signlessLap`,
  `cliqueStar_charpoly_dist`, `cliqueStar_charpoly_distLap`,
  `cliqueStar_charpoly_distSignlessLap`: exact characteristic polynomials `(1)–(6)` (including
  the `\prod_{i=2}^{k+1}` factors in `(2)` and `(5)`, and the repaired `X - C (n - 1)` factor in
  `(3)`).
- `cliqueStar_roots_lap`, `cliqueStar_roots_distLap`: exact real root multisets of `L` and `L_D`.
- `cliqueStar_signlessLap_charpoly_paper_formula_counterexample`,
  `cliqueStar_lap_charpoly_paper_formula_counterexample`,
  `cliqueStar_distLap_charpoly_paper_formula_counterexample`: counterexamples to the printed `(3)`
  leading factor and omitted `(2)`, `(5)` products in `arXiv:1612.00648v1` lines 609–620.

## Source correspondence

All declarations correspond to `main.tex` (`arXiv:1612.00648v1`,
Example 3.6 `\label{exam36}`, lines 524–631).

## Formalization Notes

In `arXiv:1612.00648v1`, Example 3.6 `(3)` (line 613) prints `λ` (`Polynomial.X`) as the leading
factor inside the bracket for `P_Q(λ)`, whereas the `(1, 1)`-entry of `B(Q)` (line 577) is `n - 1`
(matching `P_{Q_D}(λ)` in `(6)`). On `k = 2` with `n_2 = 2, n_3 = 3` (`n = 4`), evaluating at
`λ = 0` gives `3 ≠ 0`, refuted by `cliqueStar_signlessLap_charpoly_paper_formula_counterexample`
and repaired in `cliqueStar_charpoly_signlessLap`. Moreover, formulas `(2)` (line 609) and `(5)`
(line 620) omit `\prod_{i=2}^{k+1}` around `(λ - n_i)^{n_i - 2}` and `(λ - 2n + n_i)^{n_i - 2}`
(present in lines 629–630); refuted on `c = ![3, 3]` by
`cliqueStar_lap_charpoly_paper_formula_counterexample` and
`cliqueStar_distLap_charpoly_paper_formula_counterexample`.
-/

@[expose] public section

open Finset Function
open scoped Matrix Polynomial

namespace Papers.arxiv_1612_00648

/-! ### Arrowhead Determinant Helpers -/

section Helpers

private lemma det_arrowhead {R : Type*} [CommRing R] {k : ℕ}
    (a₀ : R) (u v d : Fin k → R) :
    (Matrix.of fun i j : Fin (k + 1) ↦
      Fin.cases (Fin.cases a₀ (fun j' ↦ -v j') j)
        (fun i' ↦ Fin.cases (-u i') (fun j' ↦ if i' = j' then d i' else 0) j) i).det =
      a₀ * (∏ i : Fin k, d i) -
        ∑ i : Fin k, u i * v i * ∏ j ∈ Finset.univ.erase i, d j := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases a₀ (fun j' ↦ -v j') j)
        (fun i' ↦ Fin.cases (-u i') (fun j' ↦ if i' = j' then d i' else 0) j) i
  let e1 : PUnit.{1} ⊕ Fin k ≃ Fin (k + 1) :=
    (Equiv.sumComm PUnit.{1} (Fin k)).trans (Equiv.optionEquivSumPUnit.{0, 0} (Fin k)).symm |>.trans
      (finSuccEquiv k).symm
  have he1_inl : e1 (.inl PUnit.unit) = 0 := rfl
  have he1_inr (i : Fin k) : e1 (.inr i) = i.succ := rfl
  have hM_re : M.reindex e1.symm e1.symm =
      Matrix.fromBlocks (Matrix.of fun _ _ : PUnit.{1} ↦ a₀)
        (-Matrix.vecMulVec (fun _ : PUnit.{1} ↦ (1 : R)) v)
        (-Matrix.vecMulVec u (fun _ : PUnit.{1} ↦ (1 : R)))
        (Matrix.diagonal d) := by
    ext (a | i) (b | j)
    · simp [M, he1_inl]
    · simp [M, he1_inl, he1_inr, Matrix.vecMulVec_apply]
    · simp [M, he1_inl, he1_inr, Matrix.vecMulVec_apply]
    · simp [M, he1_inr, Matrix.diagonal_apply]
  have hdet : M.det = (M.reindex e1.symm e1.symm).det := (Matrix.det_reindex_self e1.symm M).symm
  rw [hdet, hM_re, Matrix.det_fromBlocks_neg_vecMulVec]
  have hA_det : (Matrix.of fun _ _ : PUnit.{1} ↦ a₀).det = a₀ := by
    rw [Matrix.det_unique]; rfl
  have hA_adj : (Matrix.of fun _ _ : PUnit.{1} ↦ a₀).adjugate = 1 := by
    ext a b
    obtain rfl : a = PUnit.unit := Subsingleton.elim _ _
    obtain rfl : b = PUnit.unit := Subsingleton.elim _ _
    rw [Matrix.adjugate_apply, Matrix.one_apply_eq]
    change (Matrix.updateRow (Matrix.of fun _ _ : PUnit.{1} ↦ a₀) PUnit.unit
      (Pi.single PUnit.unit 1)).det = 1
    rw [Matrix.det_unique]
    simp
  rw [hA_det, Matrix.det_diagonal, hA_adj]
  simp only [Matrix.one_mulVec, Matrix.adjugate_diagonal, dotProduct, Fintype.sum_unique,
    one_mul, mul_one, Matrix.mulVec_diagonal]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma det_shifted_arrowhead {R : Type*} [CommRing R] {k : ℕ}
    (a₀ w : R) (u v d : Fin k → R) :
    (Matrix.of fun i j : Fin (k + 1) ↦
      Fin.cases (Fin.cases a₀ (fun j' ↦ -v j') j)
        (fun i' ↦ Fin.cases (-u i')
          (fun j' ↦ if i' = j' then d i' else -w * v j') j) i).det =
      a₀ * (∏ i : Fin k, (d i + w * v i)) -
        ∑ i : Fin k, (u i + w * a₀) * v i * ∏ j ∈ Finset.univ.erase i, (d j + w * v j) := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases a₀ (fun j' ↦ -v j') j)
        (fun i' ↦ Fin.cases (-u i') (fun j' ↦ if i' = j' then d i' else -w * v j') j) i
  let E : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases (-w) (fun j' ↦ if i' = j' then 1 else 0) j) i
  let e1 : PUnit.{1} ⊕ Fin k ≃ Fin (k + 1) :=
    (Equiv.sumComm PUnit.{1} (Fin k)).trans (Equiv.optionEquivSumPUnit.{0, 0} (Fin k)).symm |>.trans
      (finSuccEquiv k).symm
  have he1_inl : e1 (.inl PUnit.unit) = 0 := rfl
  have he1_inr (i : Fin k) : e1 (.inr i) = i.succ := rfl
  have hE_eq : E.reindex e1.symm e1.symm =
      Matrix.fromBlocks (1 : Matrix PUnit.{1} PUnit.{1} R) 0 (Matrix.of fun _ _ ↦ -w)
        (1 : Matrix (Fin k) (Fin k) R) := by
    ext (a | i) (b | j)
    · simp [E, he1_inl]
    · simp [E, he1_inl, he1_inr]
    · simp [E, he1_inl, he1_inr]
    · simp [E, he1_inr, Matrix.one_apply]
  have hE_det : E.det = 1 := by
    rw [← Matrix.det_reindex_self e1.symm E, hE_eq, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, Matrix.det_one, mul_one]
  have hEM : E * M =
      Matrix.of fun i j : Fin (k + 1) ↦
        Fin.cases (Fin.cases a₀ (fun j' ↦ -v j') j)
          (fun i' ↦ Fin.cases (-(u i' + w * a₀))
            (fun j' ↦ if i' = j' then (d i' + w * v i') else 0) j) i := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero =>
      have h0 : ∀ x : Fin k, E 0 x.succ = 0 := fun x ↦ by
        simp only [E, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
      simp only [h0, zero_mul, Finset.sum_const_zero, add_zero]
      have h00 : E 0 0 = 1 := by simp [E]
      rw [h00, one_mul]
      cases j using Fin.cases <;> simp [M]
    | succ i' =>
      have hi0 : E i'.succ 0 = -w := by simp [E]
      have his : ∀ x : Fin k, E i'.succ x.succ = if i' = x then 1 else 0 := fun x ↦ by
        simp [E]
      rw [hi0, Finset.sum_congr rfl fun x _ ↦ by rw [his x]]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      cases j using Fin.cases with
      | zero =>
        simp only [M, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
        ring
      | succ j' =>
        simp only [M, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
        by_cases hij : i' = j'
        · subst hij; simp only [↓reduceIte]; ring
        · simp only [hij, ↓reduceIte]; ring
  have hdet_eq : M.det = (E * M).det := by rw [Matrix.det_mul, hE_det, one_mul]
  rw [hdet_eq, hEM, det_arrowhead a₀ (fun i ↦ u i + w * a₀) v (fun i ↦ d i + w * v i)]

end Helpers

/-! ### Example 3.6: Clique Stars `\mathbb{K}_{u, n_2, \dots, n_{k+1}}` (`k ≥ 1`, `n_i ≥ 2`) -/

/-- Vertex block type for the clique star `\mathbb{K}_{u, c 0, \dots, c (k-1)}` obtained by gluing
`k` cliques of sizes `c i ≥ 2` at a shared hub vertex `u`: `0 : Fin (k + 1)` is the hub singleton
`{u}`, and `i.succ` indexes the `c i - 1 ≥ 1` non-hub vertices of the `i`-th clique. -/
abbrev CliqueStarBlock {k : ℕ} (c : Fin k → ℕ) : Fin (k + 1) → Type :=
  Fin.cases PUnit.{1} fun i ↦ Fin (c i - 1)

instance instFintypeCliqueStarBlock {k : ℕ} (c : Fin k → ℕ) :
    ∀ i : Fin (k + 1), Fintype (CliqueStarBlock c i) :=
  Fin.cases (inferInstanceAs (Fintype PUnit.{1})) fun i ↦ inferInstanceAs (Fintype (Fin (c i - 1)))

instance instDecidableEqCliqueStarBlock {k : ℕ} (c : Fin k → ℕ) :
    ∀ i : Fin (k + 1), DecidableEq (CliqueStarBlock c i) :=
  Fin.cases (inferInstanceAs (DecidableEq PUnit.{1}))
    fun i ↦ inferInstanceAs (DecidableEq (Fin (c i - 1)))

private lemma nonempty_cliqueStarBlock {k : ℕ} (c : Fin k → ℕ) (hc : ∀ i, 2 ≤ c i) :
    ∀ i : Fin (k + 1), Nonempty (CliqueStarBlock c i) :=
  Fin.cases ⟨PUnit.unit⟩ fun i ↦ ⟨⟨0, Nat.sub_pos_of_lt (hc i)⟩⟩

private lemma cliqueStarBlock_zero_eq {k : ℕ} (c : Fin k → ℕ) (x : CliqueStarBlock c 0) :
    x = PUnit.unit := by
  cases x; rfl

private lemma card_cliqueStarBlock_zero {k : ℕ} (c : Fin k → ℕ) :
    Fintype.card (CliqueStarBlock c 0) = 1 := by
  change Fintype.card PUnit.{1} = 1
  simp

private lemma card_cliqueStarBlock_succ {k : ℕ} (c : Fin k → ℕ) (i : Fin k) :
    Fintype.card (CliqueStarBlock c i.succ) = c i - 1 := by
  change Fintype.card (Fin (c i - 1)) = c i - 1
  simp

private lemma card_sigma_cliqueStarBlock {k : ℕ} (c : Fin k → ℕ) :
    Fintype.card (Σ i : Fin (k + 1), CliqueStarBlock c i) = 1 + ∑ i : Fin k, (c i - 1) := by
  rw [Fintype.card_sigma, Fin.sum_univ_succ, card_cliqueStarBlock_zero]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ card_cliqueStarBlock_succ c i

/-- The **clique star** `\mathbb{K}_{u, n_2, \dots, n_{k+1}}` (`c i = n_{i+2} ≥ 2`) obtained by
replacing the `i`-th edge of `K_{1, k}` by a clique `K_{c i}` sharing the common hub `u`. -/
def cliqueStarGraph {k : ℕ} (c : Fin k → ℕ) :
    SimpleGraph (Σ i : Fin (k + 1), CliqueStarBlock c i) where
  Adj u v := u ≠ v ∧ (u.1 = 0 ∨ v.1 = 0 ∨ u.1 = v.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem cliqueStarGraph_adj {k : ℕ} (c : Fin k → ℕ)
    {u v : Σ i : Fin (k + 1), CliqueStarBlock c i} :
    (cliqueStarGraph c).Adj u v ↔ u ≠ v ∧ (u.1 = 0 ∨ v.1 = 0 ∨ u.1 = v.1) := Iff.rfl

instance instDecidableRelCliqueStarGraph {k : ℕ} (c : Fin k → ℕ) :
    DecidableRel (cliqueStarGraph c).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.1 = 0 ∨ v.1 = 0 ∨ u.1 = v.1)))

/-- The hub vertex `⟨0, PUnit.unit⟩` is universal in `cliqueStarGraph c`, so `cliqueStarGraph c`
is connected. -/
theorem connected_cliqueStarGraph {k : ℕ} (c : Fin k → ℕ) :
    (cliqueStarGraph c).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, PUnit.unit⟩, fun v ↦ ?_⟩
  by_cases hv : v = ⟨0, PUnit.unit⟩
  · subst hv; exact .refl _
  · exact SimpleGraph.Adj.reachable ⟨Ne.symm hv, Or.inl rfl⟩

private lemma dist_cliqueStarGraph {k : ℕ} (c : Fin k → ℕ)
    (u v : Σ i : Fin (k + 1), CliqueStarBlock c i) :
    (cliqueStarGraph c).dist u v =
      if u = v then 0 else if (u.1 = 0 ∨ v.1 = 0 ∨ u.1 = v.1) then 1 else 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    by_cases hadj : u.1 = 0 ∨ v.1 = 0 ∨ u.1 = v.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr ⟨huv, hadj⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
      have hne_adj : ¬ (cliqueStarGraph c).Adj u v := fun h ↦ hadj h.2
      have h2 : (cliqueStarGraph c).edist u v = 2 := by
        rw [SimpleGraph.edist_eq_two_iff]
        refine ⟨huv, hne_adj, ⟨⟨0, PUnit.unit⟩, ?_⟩⟩
        rw [SimpleGraph.mem_commonNeighbors]
        have hu0 : u ≠ ⟨0, PUnit.unit⟩ := fun h ↦ hadj (Or.inl (congrArg Sigma.fst h))
        have hv0 : v ≠ ⟨0, PUnit.unit⟩ := fun h ↦ hadj (Or.inr (Or.inl (congrArg Sigma.fst h)))
        exact ⟨⟨hu0, Or.inr (Or.inl rfl)⟩, ⟨hv0, Or.inr (Or.inl rfl)⟩⟩
      rw [SimpleGraph.dist, h2]
      rfl

private lemma degree_cliqueStarGraph_zero {k : ℕ} (c : Fin k → ℕ) :
    (cliqueStarGraph c).degree ⟨0, PUnit.unit⟩ = ∑ i : Fin k, (c i - 1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hfilt : (cliqueStarGraph c).neighborFinset ⟨0, PUnit.unit⟩ =
      Finset.univ.erase ⟨0, PUnit.unit⟩ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, cliqueStarGraph_adj, Finset.mem_erase,
      Finset.mem_univ, and_true, ne_comm]
    exact ⟨And.left, fun h ↦ ⟨h, Or.inl True.intro⟩⟩
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    card_sigma_cliqueStarBlock]
  omega

private lemma degree_cliqueStarGraph_succ {k : ℕ} (c : Fin k → ℕ) (hc : ∀ i, 2 ≤ c i)
    (i : Fin k) (x : CliqueStarBlock c i.succ) :
    (cliqueStarGraph c).degree ⟨i.succ, x⟩ = c i - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let f : CliqueStarBlock c i.succ ↪ Σ a : Fin (k + 1), CliqueStarBlock c a :=
    ⟨fun y ↦ ⟨i.succ, y⟩, fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2⟩
  have hfilt : (cliqueStarGraph c).neighborFinset ⟨i.succ, x⟩ =
      insert (⟨0, PUnit.unit⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a)
        ((Finset.univ.erase x).map f) := by
    ext ⟨j, y⟩
    simp only [SimpleGraph.mem_neighborFinset, cliqueStarGraph_adj, Finset.mem_insert,
      Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hne, h0 | h0 | hij⟩
      · exact absurd h0 (Fin.succ_ne_zero i)
      · obtain rfl : j = 0 := h0
        obtain rfl : y = PUnit.unit := cliqueStarBlock_zero_eq c y
        exact Or.inl rfl
      · obtain rfl : i.succ = j := hij
        refine Or.inr ⟨y, fun hyx ↦ hne (hyx ▸ rfl), rfl⟩
    · rintro (h0 | ⟨y', hy', hsig⟩)
      · obtain ⟨rfl, rfl⟩ := h0
        exact ⟨fun h ↦ Fin.succ_ne_zero i (congrArg Sigma.fst h), Or.inr (Or.inl rfl)⟩
      · have hyx : (⟨i.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨j, y⟩ := by
          intro heq
          apply hy'
          have h1 := Sigma.ext_iff.mp (heq.trans hsig.symm)
          exact (eq_of_heq h1.2).symm
        have hij : i.succ = j := congrArg Sigma.fst hsig
        exact ⟨hyx, Or.inr (Or.inr hij)⟩
  rw [hfilt, Finset.card_insert_of_notMem, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  · rw [card_cliqueStarBlock_succ]
    have := hc i
    omega
  · simp only [Finset.mem_map, not_exists, not_and]
    intro y _ hy
    exact Fin.succ_ne_zero i (congrArg Sigma.fst hy)

private lemma transmission_cliqueStarGraph_zero {k : ℕ} (c : Fin k → ℕ) :
    (cliqueStarGraph c).transmission ⟨0, PUnit.unit⟩ = ∑ i : Fin k, (c i - 1) := by
  rw [SimpleGraph.transmission_def]
  have hsum : ∑ v : Σ i : Fin (k + 1), CliqueStarBlock c i,
      (cliqueStarGraph c).dist ⟨0, PUnit.unit⟩ v =
      ∑ v : Σ i : Fin (k + 1), CliqueStarBlock c i, if v = ⟨0, PUnit.unit⟩ then 0 else 1 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [dist_cliqueStarGraph]
    by_cases hv : v = ⟨0, PUnit.unit⟩
    · subst hv; simp
    · simp [Ne.symm hv, hv]
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    card_sigma_cliqueStarBlock]
  omega

private lemma transmission_cliqueStarGraph_succ {k : ℕ} (c : Fin k → ℕ) (hc : ∀ i, 2 ≤ c i)
    (i : Fin k) (x : CliqueStarBlock c i.succ) :
    (cliqueStarGraph c).transmission ⟨i.succ, x⟩ =
      2 * (1 + ∑ j : Fin k, (c j - 1)) - c i - 1 := by
  rw [SimpleGraph.transmission_def, Fintype.sum_sigma, Fin.sum_univ_succ]
  have h0 : ∑ y : CliqueStarBlock c 0, (cliqueStarGraph c).dist ⟨i.succ, x⟩ ⟨0, y⟩ = 1 := by
    have huniq : ∀ y : CliqueStarBlock c 0, y = PUnit.unit := cliqueStarBlock_zero_eq c
    have hsub : Subsingleton (CliqueStarBlock c 0) := ⟨fun a b ↦ (huniq a).trans (huniq b).symm⟩
    rw [Fintype.sum_subsingleton (f := fun y : CliqueStarBlock c 0 ↦
      (cliqueStarGraph c).dist ⟨i.succ, x⟩ ⟨0, y⟩) PUnit.unit]
    rw [dist_cliqueStarGraph]
    have hne : (⟨i.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨0, PUnit.unit⟩ :=
      fun h ↦ Fin.succ_ne_zero i (congrArg Sigma.fst h)
    simp [hne]
  have hj_ne : ∀ j : Fin k, j ≠ i →
      ∑ y : CliqueStarBlock c j.succ, (cliqueStarGraph c).dist ⟨i.succ, x⟩ ⟨j.succ, y⟩ =
        2 * (c j - 1) := fun j hji ↦ by
    have hterm : ∀ y : CliqueStarBlock c j.succ,
        (cliqueStarGraph c).dist ⟨i.succ, x⟩ ⟨j.succ, y⟩ = 2 := fun y ↦ by
      rw [dist_cliqueStarGraph]
      have hne : (⟨i.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨j.succ, y⟩ :=
        fun h ↦ hji (Fin.succ_inj.mp (congrArg Sigma.fst h)).symm
      have hfst : i.succ ≠ j.succ := fun h ↦ hji (Fin.succ_inj.mp h).symm
      simp [hne, Fin.succ_ne_zero, hfst]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_cliqueStarBlock_succ]
    ring
  have hi_self : ∑ y : CliqueStarBlock c i.succ, (cliqueStarGraph c).dist ⟨i.succ, x⟩ ⟨i.succ, y⟩ =
      c i - 2 := by
    have hterm : ∀ y : CliqueStarBlock c i.succ,
        (cliqueStarGraph c).dist ⟨i.succ, x⟩ ⟨i.succ, y⟩ = if y = x then 0 else 1 := fun y ↦ by
      rw [dist_cliqueStarGraph]
      by_cases hyx : y = x
      · subst hyx
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · have hne : (⟨i.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨i.succ, y⟩ :=
          fun h ↦ hyx (eq_of_heq (Sigma.ext_iff.mp h).2).symm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr (Or.inr rfl)) h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hyx)]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      smul_eq_mul, mul_one, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, card_cliqueStarBlock_succ]
    omega
  rw [h0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hi_self,
    Finset.sum_congr rfl fun j hj ↦ hj_ne j (Finset.mem_erase.mp hj).1, ← Finset.mul_sum]
  have hle : c i - 1 ≤ ∑ j : Fin k, (c j - 1) :=
    Finset.single_le_sum (f := fun j : Fin k ↦ c j - 1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  have hsum_erase :
      ∑ j ∈ Finset.univ.erase i, (c j - 1) = (∑ j : Fin k, (c j - 1)) - (c i - 1) := by
    have h := Finset.add_sum_erase Finset.univ (fun j ↦ c j - 1) (Finset.mem_univ i)
    omega
  have hci : 2 ≤ c i := hc i
  rw [hsum_erase]
  omega

/-- **Example 3.6 (Block decompositions of the clique star `\mathbb{K}_{u, n_2, \dots, n_{k+1}}`)**:
Let `n = 1 + ∑ i, (c i - 1)` be the total vertex count (`c i = n_{i+2} ≥ 2`). All six graph matrices
`A, L, Q, D, L_D, Q_D` take the exact `affineOnesBlockMatrix` forms `(1)–(6)` of Example 3.6. -/
theorem cliqueStar_affineOnesBlockMatrices {k : ℕ} (c : Fin k → ℕ)
    (hc : ∀ i, 2 ≤ c i) :
    let G := cliqueStarGraph c
    let β := CliqueStarBlock c
    let n : ℝ := (1 + ∑ i : Fin k, (c i - 1) : ℕ)
    let sHub : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 0
    let sHubNeg : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else if i = 0 ∨ j = 0 then -1 else 0
    let sDist : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2
    let sDistNeg : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else if i = 0 ∨ j = 0 then -1 else -2
    (G.adjMatrix ℝ = affineOnesBlockMatrix β
      (Fin.cases 0 fun _ ↦ 1) (Fin.cases 0 fun _ ↦ -1) sHub) ∧
    (G.lapMatrix ℝ = affineOnesBlockMatrix β
      (Fin.cases (n - 1) fun _ ↦ -1) (Fin.cases 0 fun i ↦ (c i : ℝ)) sHubNeg) ∧
    (G.signlessLapMatrix ℝ = affineOnesBlockMatrix β
      (Fin.cases (n - 1) fun _ ↦ 1) (Fin.cases 0 fun i ↦ (c i : ℝ) - 2) sHub) ∧
    (G.distanceMatrix ℝ = affineOnesBlockMatrix β
      (Fin.cases 0 fun _ ↦ 1) (Fin.cases 0 fun _ ↦ -1) sDist) ∧
    (G.distLapMatrix ℝ = affineOnesBlockMatrix β
      (Fin.cases (n - 1) fun _ ↦ -1) (Fin.cases 0 fun i ↦ 2 * n - (c i : ℝ)) sDistNeg) ∧
    (G.distSignlessLapMatrix ℝ = affineOnesBlockMatrix β
      (Fin.cases (n - 1) fun _ ↦ 1) (Fin.cases 0 fun i ↦ 2 * n - (c i : ℝ) - 2) sDist) := by
  dsimp only
  set N : ℕ := 1 + ∑ i : Fin k, (c i - 1)
  have hN_gt : ∀ i : Fin k, c i + 1 ≤ 2 * N := fun i ↦ by
    have hle : c i - 1 ≤ ∑ j : Fin k, (c j - 1) :=
      Finset.single_le_sum (f := fun j : Fin k ↦ c j - 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    have hci : 2 ≤ c i := hc i
    omega
  have hsum_cast :
      ((∑ i : Fin k, (c i - 1) : ℕ) : ℝ) = ((1 + ∑ i : Fin k, (c i - 1) : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  have hA : (cliqueStarGraph c).adjMatrix ℝ = affineOnesBlockMatrix (CliqueStarBlock c)
      (Fin.cases 0 fun _ ↦ 1) (Fin.cases 0 fun _ ↦ -1)
      (Matrix.of fun i j ↦ if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 0) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [SimpleGraph.adjMatrix_apply, affineOnesBlockMatrix_apply]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        obtain rfl := cliqueStarBlock_zero_eq c x
        obtain rfl := cliqueStarBlock_zero_eq c y
        simp [cliqueStarGraph]
      | succ j' =>
        have hne : (⟨0, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨j'.succ, y⟩ :=
          fun h ↦ Fin.succ_ne_zero j' (congrArg Sigma.fst h).symm
        simp [cliqueStarGraph, hne, (Fin.succ_ne_zero j').symm]
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have hne : (⟨i'.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨0, y⟩ :=
          fun h ↦ Fin.succ_ne_zero i' (congrArg Sigma.fst h)
        simp [cliqueStarGraph, hne, Fin.succ_ne_zero]
      | succ j' =>
        by_cases hij : i' = j'
        · subst hij
          by_cases hxy : x = y
          · subst hxy; simp [cliqueStarGraph]
          · have hne : (⟨i'.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨i'.succ, y⟩ :=
              fun h ↦ hxy (eq_of_heq (Sigma.ext_iff.mp h).2)
            simp [cliqueStarGraph, hne]
        · have hij' : i'.succ ≠ j'.succ := fun h ↦ hij (Fin.succ_inj.mp h)
          have hne : (⟨i'.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨j'.succ, y⟩ :=
            fun h ↦ hij' (congrArg Sigma.fst h)
          simp [cliqueStarGraph, hne, hij', Fin.succ_ne_zero]
  refine ⟨hA, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨i, x⟩ ⟨j, y⟩
    change ((cliqueStarGraph c).degMatrix ℝ - (cliqueStarGraph c).adjMatrix ℝ) ⟨i, x⟩ ⟨j, y⟩ = _
    rw [Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, hA,
      affineOnesBlockMatrix_apply, affineOnesBlockMatrix_apply]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        obtain rfl := cliqueStarBlock_zero_eq c x
        obtain rfl := cliqueStarBlock_zero_eq c y
        simp only [↓reduceIte, Fin.cases_zero, degree_cliqueStarGraph_zero, add_zero, sub_zero]
        exact hsum_cast
      | succ j' =>
        have hne : (⟨0, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨j'.succ, y⟩ :=
          fun h ↦ Fin.succ_ne_zero j' (congrArg Sigma.fst h).symm
        simp [hne, (Fin.succ_ne_zero j').symm]
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have hne : (⟨i'.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨0, y⟩ :=
          fun h ↦ Fin.succ_ne_zero i' (congrArg Sigma.fst h)
        simp [hne, Fin.succ_ne_zero]
      | succ j' =>
        by_cases hij : i' = j'
        · subst hij
          by_cases hxy : x = y
          · subst hxy
            simp only [↓reduceIte, Fin.cases_succ, degree_cliqueStarGraph_succ c hc]
            have hci : 2 ≤ c i' := hc i'
            rw [Nat.cast_sub (by omega : 1 ≤ c i'), Nat.cast_one]
            ring
          · have hne : (⟨i'.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨i'.succ, y⟩ :=
              fun h ↦ hxy (eq_of_heq (Sigma.ext_iff.mp h).2)
            simp [hne]
        · have hij' : i'.succ ≠ j'.succ := fun h ↦ hij (Fin.succ_inj.mp h)
          have hne : (⟨i'.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨j'.succ, y⟩ :=
            fun h ↦ hij' (congrArg Sigma.fst h)
          simp [hne, hij', Fin.succ_ne_zero]
  · ext u v
    by_cases huv : u = v
    · subst huv
      rcases u with ⟨i, x⟩
      rw [SimpleGraph.signlessLapMatrix_apply_eq, affineOnesBlockMatrix_apply, ite_eq_left rfl]
      cases i using Fin.cases with
      | zero =>
        obtain rfl := cliqueStarBlock_zero_eq c x
        rw [degree_cliqueStarGraph_zero, Fin.cases_zero, Fin.cases_zero, add_zero]
        exact hsum_cast
      | succ i' =>
        rw [degree_cliqueStarGraph_succ c hc, Fin.cases_succ, Fin.cases_succ]
        have hci : 2 ≤ c i' := hc i'
        rw [Nat.cast_sub (by omega : 1 ≤ c i'), Nat.cast_one]
        ring
    · rcases u with ⟨i, x⟩
      rcases v with ⟨j, y⟩
      rw [SimpleGraph.signlessLapMatrix_apply_ne _ ℝ huv, ← SimpleGraph.adjMatrix_apply, hA,
        affineOnesBlockMatrix_apply, affineOnesBlockMatrix_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h huv),
        ite_eq_right_iff.mpr (fun h ↦ absurd h huv)]
      by_cases hij : i = j
      · subst hij
        cases i using Fin.cases with
        | zero =>
          obtain rfl := cliqueStarBlock_zero_eq c x
          obtain rfl := cliqueStarBlock_zero_eq c y
          exact absurd rfl huv
        | succ _ => simp
      · cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j' => simp [Fin.succ_ne_zero j', (Fin.succ_ne_zero j').symm]
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp [Fin.succ_ne_zero i']
          | succ j' =>
            have hij' : i'.succ ≠ j'.succ := hij
            simp [hij', Fin.succ_ne_zero]
  · ext ⟨i, x⟩ ⟨j, y⟩
    rw [SimpleGraph.distanceMatrix_apply, dist_cliqueStarGraph, affineOnesBlockMatrix_apply]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        obtain rfl := cliqueStarBlock_zero_eq c x
        obtain rfl := cliqueStarBlock_zero_eq c y
        simp
      | succ j' =>
        have hne : (⟨0, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨j'.succ, y⟩ :=
          fun h ↦ Fin.succ_ne_zero j' (congrArg Sigma.fst h).symm
        simp [hne, (Fin.succ_ne_zero j').symm]
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have hne : (⟨i'.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨0, y⟩ :=
          fun h ↦ Fin.succ_ne_zero i' (congrArg Sigma.fst h)
        simp [hne, Fin.succ_ne_zero]
      | succ j' =>
        by_cases hij : i' = j'
        · subst hij
          by_cases hxy : x = y
          · subst hxy; simp
          · have hne : (⟨i'.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨i'.succ, y⟩ :=
              fun h ↦ hxy (eq_of_heq (Sigma.ext_iff.mp h).2)
            simp [hne]
        · have hij' : i'.succ ≠ j'.succ := fun h ↦ hij (Fin.succ_inj.mp h)
          have hne : (⟨i'.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨j'.succ, y⟩ :=
            fun h ↦ hij' (congrArg Sigma.fst h)
          simp [hne, hij', Fin.succ_ne_zero]
  · ext ⟨i, x⟩ ⟨j, y⟩
    rw [SimpleGraph.distLapMatrix_def, Matrix.sub_apply, SimpleGraph.distanceMatrix_apply,
      dist_cliqueStarGraph, affineOnesBlockMatrix_apply]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        obtain rfl := cliqueStarBlock_zero_eq c x
        obtain rfl := cliqueStarBlock_zero_eq c y
        simp only [SimpleGraph.transmissionMatrix_apply_eq, transmission_cliqueStarGraph_zero,
          ↓reduceIte, Nat.cast_zero, sub_zero, Fin.cases_zero, add_zero]
        exact hsum_cast
      | succ j' =>
        have hne : (⟨0, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨j'.succ, y⟩ :=
          fun h ↦ Fin.succ_ne_zero j' (congrArg Sigma.fst h).symm
        rw [SimpleGraph.transmissionMatrix_apply_ne _ _ hne]
        simp [hne, (Fin.succ_ne_zero j').symm]
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have hne : (⟨i'.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨0, y⟩ :=
          fun h ↦ Fin.succ_ne_zero i' (congrArg Sigma.fst h)
        rw [SimpleGraph.transmissionMatrix_apply_ne _ _ hne]
        simp [hne, Fin.succ_ne_zero]
      | succ j' =>
        by_cases hij : i' = j'
        · subst hij
          by_cases hxy : x = y
          · subst hxy
            rw [SimpleGraph.transmissionMatrix_apply_eq, transmission_cliqueStarGraph_succ c hc]
            simp only [↓reduceIte, Nat.cast_zero, sub_zero, Fin.cases_succ]
            have h1 : c i' ≤ 2 * N := by have := hN_gt i'; omega
            have h2 : 1 ≤ 2 * N - c i' := by have := hN_gt i'; omega
            rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
            ring
          · have hne : (⟨i'.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨i'.succ, y⟩ :=
              fun h ↦ hxy (eq_of_heq (Sigma.ext_iff.mp h).2)
            rw [SimpleGraph.transmissionMatrix_apply_ne _ _ hne]
            simp [hne]
        · have hij' : i'.succ ≠ j'.succ := fun h ↦ hij (Fin.succ_inj.mp h)
          have hne : (⟨i'.succ, x⟩ : Σ a : Fin (k + 1), CliqueStarBlock c a) ≠ ⟨j'.succ, y⟩ :=
            fun h ↦ hij' (congrArg Sigma.fst h)
          rw [SimpleGraph.transmissionMatrix_apply_ne _ _ hne]
          simp [hne, hij', Fin.succ_ne_zero]
  · ext u v
    by_cases huv : u = v
    · subst huv
      rcases u with ⟨i, x⟩
      rw [SimpleGraph.distSignlessLapMatrix_apply_eq, affineOnesBlockMatrix_apply, ite_eq_left rfl]
      cases i using Fin.cases with
      | zero =>
        obtain rfl := cliqueStarBlock_zero_eq c x
        rw [transmission_cliqueStarGraph_zero, Fin.cases_zero, Fin.cases_zero, add_zero]
        exact hsum_cast
      | succ i' =>
        rw [transmission_cliqueStarGraph_succ c hc, Fin.cases_succ, Fin.cases_succ]
        have h1 : c i' ≤ 2 * N := by have := hN_gt i'; omega
        have h2 : 1 ≤ 2 * N - c i' := by have := hN_gt i'; omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring
    · rcases u with ⟨i, x⟩
      rcases v with ⟨j, y⟩
      rw [SimpleGraph.distSignlessLapMatrix_apply_ne _ ℝ huv, dist_cliqueStarGraph,
        affineOnesBlockMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h huv),
        ite_eq_right_iff.mpr (fun h ↦ absurd h huv)]
      by_cases hij : i = j
      · subst hij
        cases i using Fin.cases with
        | zero =>
          obtain rfl := cliqueStarBlock_zero_eq c x
          obtain rfl := cliqueStarBlock_zero_eq c y
          exact absurd rfl huv
        | succ _ => simp
      · by_cases hi0 : i = 0
        · subst hi0
          have hj0 : (0 : Fin (k + 1)) ≠ j := hij
          simp [hj0]
        · by_cases hj0 : j = 0
          · subst hj0
            simp [hij]
          · simp [hij, hi0, hj0]

/-- **Example 3.6 (Quotient matrices of the clique star)**:
Exact `(k + 1) × (k + 1)` quotient matrices `B(A), B(L), B(Q), B(D), B(L_D), B(Q_D)` with
respect to `Sigma.fst`. -/
theorem cliqueStar_quotientMatrices {k : ℕ} (c : Fin k → ℕ) (hc : ∀ i, 2 ≤ c i) :
    let G := cliqueStarGraph c
    let n : ℝ := (1 + ∑ i : Fin k, (c i - 1) : ℕ)
    (quotientMatrix Sigma.fst (G.adjMatrix ℝ) =
      Matrix.of fun i j : Fin (k + 1) ↦
        Fin.cases (Fin.cases 0 (fun j' ↦ (c j' : ℝ) - 1) j)
          (fun i' ↦ Fin.cases 1 (fun j' ↦ if i' = j' then (c i' : ℝ) - 2 else 0) j) i) ∧
    (quotientMatrix Sigma.fst (G.lapMatrix ℝ) =
      Matrix.of fun i j : Fin (k + 1) ↦
        Fin.cases (Fin.cases (n - 1) (fun j' ↦ 1 - (c j' : ℝ)) j)
          (fun i' ↦ Fin.cases (-1) (fun j' ↦ if i' = j' then 1 else 0) j) i) ∧
    (quotientMatrix Sigma.fst (G.signlessLapMatrix ℝ) =
      Matrix.of fun i j : Fin (k + 1) ↦
        Fin.cases (Fin.cases (n - 1) (fun j' ↦ (c j' : ℝ) - 1) j)
          (fun i' ↦ Fin.cases 1 (fun j' ↦ if i' = j' then 2 * (c i' : ℝ) - 3 else 0) j) i) ∧
    (quotientMatrix Sigma.fst (G.distanceMatrix ℝ) =
      Matrix.of fun i j : Fin (k + 1) ↦
        Fin.cases (Fin.cases 0 (fun j' ↦ (c j' : ℝ) - 1) j)
          (fun i' ↦ Fin.cases 1
            (fun j' ↦ if i' = j' then (c i' : ℝ) - 2 else 2 * ((c j' : ℝ) - 1)) j) i) ∧
    (quotientMatrix Sigma.fst (G.distLapMatrix ℝ) =
      Matrix.of fun i j : Fin (k + 1) ↦
        Fin.cases (Fin.cases (n - 1) (fun j' ↦ 1 - (c j' : ℝ)) j)
          (fun i' ↦ Fin.cases (-1)
            (fun j' ↦ if i' = j' then 2 * n - 2 * (c i' : ℝ) + 1
              else -2 * ((c j' : ℝ) - 1)) j) i) ∧
    (quotientMatrix Sigma.fst (G.distSignlessLapMatrix ℝ) =
      Matrix.of fun i j : Fin (k + 1) ↦
        Fin.cases (Fin.cases (n - 1) (fun j' ↦ (c j' : ℝ) - 1) j)
          (fun i' ↦ Fin.cases 1
            (fun j' ↦ if i' = j' then 2 * n - 3 else 2 * ((c j' : ℝ) - 1)) j) i) := by
  let _ : ∀ i : Fin (k + 1), Nonempty (CliqueStarBlock c i) := nonempty_cliqueStarBlock c hc
  obtain ⟨hA, hL, hQ, hD, hLD, hQD⟩ := cliqueStar_affineOnesBlockMatrices c hc
  have hquot := quotientMatrix_affineOnesBlockMatrix (CliqueStarBlock c)
  have hcard0 : (Fintype.card (CliqueStarBlock c 0) : ℝ) = 1 := by
    rw [card_cliqueStarBlock_zero, Nat.cast_one]
  have hcardS : ∀ i : Fin k, (Fintype.card (CliqueStarBlock c i.succ) : ℝ) = (c i : ℝ) - 1 :=
    fun i ↦ by
      rw [card_cliqueStarBlock_succ, Nat.cast_sub (by have := hc i; omega), Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · first | rw [hA] | rw [hL] | rw [hQ] | rw [hD] | rw [hLD] | rw [hQD]
      rw [hquot]
      ext i j
      rw [Matrix.of_apply]
      conv_rhs => rw [Matrix.of_apply]
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hcard0]
          simp only [Fin.cases_zero]
          ring
        | succ j' =>
          have hj0 : (0 : Fin (k + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), hcardS j']
          simp only [Matrix.of_apply, hj0, ↓reduceIte, Fin.cases_zero, Fin.cases_succ, true_or]
          ring
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero i')), hcard0]
          simp only [Matrix.of_apply, Fin.succ_ne_zero i', ↓reduceIte, Fin.cases_zero,
            Fin.cases_succ, or_true]
          ring
        | succ j' =>
          by_cases hij : i' = j'
          · subst hij
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hcardS i']
            simp only [Fin.cases_succ, ↓reduceIte]
            ring
          · have hij' : i'.succ ≠ j'.succ := fun h ↦ hij (Fin.succ_inj.mp h)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij'), hcardS j']
            simp only [Matrix.of_apply, hij', ↓reduceIte, Fin.cases_succ, hij, Fin.succ_ne_zero,
              or_self, zero_mul]

/-- **Example 3.6 (1) — Adjacency characteristic polynomial of the clique star**:
`P_A(λ) = (λ + 1)^{n - k - 1} ·`
`[λ ∏_{i=1}^k (λ - n_i + 2) - ∑_{i=1}^k (n_i - 1) ∏_{j ≠ i} (λ - n_j + 2)]`. -/
theorem cliqueStar_charpoly_adj {k : ℕ} (c : Fin k → ℕ) (hc : ∀ i, 2 ≤ c i) :
    let G := cliqueStarGraph c
    let n : ℕ := 1 + ∑ i : Fin k, (c i - 1)
    (G.adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (n - k - 1) *
        (Polynomial.X * ∏ i : Fin k, (Polynomial.X - Polynomial.C ((c i : ℝ) - 2)) -
          ∑ i : Fin k, Polynomial.C ((c i : ℝ) - 1) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C ((c j : ℝ) - 2))) := by
  dsimp only
  let _ : ∀ i : Fin (k + 1), Nonempty (CliqueStarBlock c i) := nonempty_cliqueStarBlock c hc
  obtain ⟨hA, _, _, _, _, _⟩ := cliqueStar_affineOnesBlockMatrices c hc
  obtain ⟨qA, _, _, _, _, _⟩ := cliqueStar_quotientMatrices c hc
  rw [hA, charpoly_affineOnesBlockMatrix, ← hA, qA]
  have hprod :
      (∏ i : Fin (k + 1),
          (Polynomial.X - Polynomial.C ((Fin.cases (0 : ℝ) (fun _ ↦ -1) : Fin (k + 1) → ℝ) i)) ^
            (Fintype.card (CliqueStarBlock c i) - 1)) =
        (Polynomial.X + 1) ^ ((1 + ∑ i : Fin k, (c i - 1)) - k - 1) := by
    rw [Fin.prod_univ_succ, card_cliqueStarBlock_zero, Nat.sub_self, pow_zero, one_mul]
    have hcard_prod : (∏ i : Fin k, (Polynomial.X -
        Polynomial.C ((Fin.cases (0 : ℝ) (fun _ ↦ -1) : Fin (k + 1) → ℝ) i.succ)) ^
        (Fintype.card (CliqueStarBlock c i.succ) - 1)) =
        ∏ i : Fin k, (Polynomial.X + 1) ^ (c i - 2) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [Fin.cases_succ, card_cliqueStarBlock_succ, map_neg, map_one, sub_neg_eq_add]
      rfl
    rw [hcard_prod, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hk_le : k ≤ ∑ i : Fin k, (c i - 1) := by
      have h1 : ∑ _i : Fin k, 1 ≤ ∑ i : Fin k, (c i - 1) :=
        Finset.sum_le_sum fun i _ ↦ by have := hc i; omega
      simpa using h1
    have hsum : ∑ i : Fin k, (c i - 2) + k = ∑ i : Fin k, (c i - 1) := by
      calc ∑ i : Fin k, (c i - 2) + k
          = ∑ i : Fin k, (c i - 2) + ∑ _i : Fin k, 1 := by simp
        _ = ∑ i : Fin k, ((c i - 2) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin k, (c i - 1) := Finset.sum_congr rfl fun i _ ↦ by
            have := hc i; omega
    omega
  rw [hprod, mul_comm ((Polynomial.X + 1) ^ ((1 + ∑ i : Fin k, (c i - 1)) - k - 1))]
  congr 1
  rw [Matrix.charpoly, Matrix.charmatrix]
  let qA_mat : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦
    Fin.cases (Fin.cases (0 : ℝ) (fun j' ↦ (c j' : ℝ) - 1) j)
      (fun i' ↦ Fin.cases 1 (fun j' ↦ if i' = j' then (c i' : ℝ) - 2 else 0) j) i
  let qA_cm : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ[X] := Matrix.of fun i j ↦
    Fin.cases (Fin.cases Polynomial.X (fun j' ↦ -Polynomial.C ((c j' : ℝ) - 1)) j)
      (fun i' ↦ Fin.cases (-1)
        (fun j' ↦ if i' = j' then Polynomial.X - Polynomial.C ((c i' : ℝ) - 2) else 0) j) i
  have hcm : Matrix.scalar (Fin (k + 1)) Polynomial.X - qA_mat.map Polynomial.C = qA_cm := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [qA_mat, qA_cm]
      | succ j' => simp [qA_mat, qA_cm, (Fin.succ_ne_zero j').symm]
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp [qA_mat, qA_cm, Fin.succ_ne_zero i']
      | succ j' =>
        by_cases hij : i' = j'
        · subst hij; simp [qA_mat, qA_cm]
        · simp [qA_mat, qA_cm, hij]
  change (Matrix.scalar (Fin (k + 1)) Polynomial.X - qA_mat.map Polynomial.C).det = _
  rw [hcm]
  simpa [qA_cm] using det_arrowhead Polynomial.X (fun _ : Fin k ↦ (1 : ℝ[X]))
    (fun i : Fin k ↦ Polynomial.C ((c i : ℝ) - 1))
    (fun i : Fin k ↦ Polynomial.X - Polynomial.C ((c i : ℝ) - 2))

/-- **Example 3.6 (2) — Laplacian characteristic polynomial of the clique star**:
`P_L(λ) = λ (λ - n) (λ - 1)^{k - 1} ∏_{i=1}^k (λ - n_i)^{n_i - 2}`. -/
theorem cliqueStar_charpoly_lap {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℕ) (hc : ∀ i, 2 ≤ c i) :
    let G := cliqueStarGraph c
    let n : ℝ := (1 + ∑ i : Fin k, (c i - 1) : ℕ)
    (G.lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C n) * (Polynomial.X - 1) ^ (k - 1) *
        ∏ i : Fin k, (Polynomial.X - Polynomial.C (c i : ℝ)) ^ (c i - 2) := by
  dsimp only
  let _ : ∀ i : Fin (k + 1), Nonempty (CliqueStarBlock c i) := nonempty_cliqueStarBlock c hc
  obtain ⟨_, hL, _, _, _, _⟩ := cliqueStar_affineOnesBlockMatrices c hc
  obtain ⟨_, qL, _, _, _, _⟩ := cliqueStar_quotientMatrices c hc
  rw [hL, charpoly_affineOnesBlockMatrix, ← hL, qL]
  have hprod :
      (∏ i : Fin (k + 1),
          (Polynomial.X -
              Polynomial.C ((Fin.cases (0 : ℝ) (fun j ↦ (c j : ℝ)) : Fin (k + 1) → ℝ) i)) ^
            (Fintype.card (CliqueStarBlock c i) - 1)) =
        ∏ i : Fin k, (Polynomial.X - Polynomial.C (c i : ℝ)) ^ (c i - 2) := by
    rw [Fin.prod_univ_succ, card_cliqueStarBlock_zero, Nat.sub_self, pow_zero, one_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (Polynomial.X -
        Polynomial.C ((Fin.cases (0 : ℝ) (fun j ↦ (c j : ℝ)) : Fin (k + 1) → ℝ) i.succ)) ^
        (Fintype.card (CliqueStarBlock c i.succ) - 1) = _
    dsimp only
    rw [Fin.cases_succ, card_cliqueStarBlock_succ]
    rfl
  rw [hprod]
  congr 1
  rw [Matrix.charpoly, Matrix.charmatrix]
  set N : ℕ := 1 + ∑ i : Fin k, (c i - 1)
  set n : ℝ := (N : ℝ)
  let qL_mat : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦
    Fin.cases (Fin.cases (n - 1) (fun j' ↦ 1 - (c j' : ℝ)) j)
      (fun i' ↦ Fin.cases (-1) (fun j' ↦ if i' = j' then 1 else 0) j) i
  let qL_cm : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ[X] := Matrix.of fun i j ↦
    Fin.cases (Fin.cases (Polynomial.X - Polynomial.C (n - 1))
        (fun j' ↦ -Polynomial.C (1 - (c j' : ℝ))) j)
      (fun i' ↦ Fin.cases (-(-1 : ℝ[X]))
        (fun j' ↦ if i' = j' then Polynomial.X - 1 else 0) j) i
  have hcm : Matrix.scalar (Fin (k + 1)) Polynomial.X - qL_mat.map Polynomial.C = qL_cm := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [qL_mat, qL_cm]
      | succ j' => simp [qL_mat, qL_cm, (Fin.succ_ne_zero j').symm]
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp [qL_mat, qL_cm, Fin.succ_ne_zero i']
      | succ j' =>
        by_cases hij : i' = j'
        · subst hij; simp [qL_mat, qL_cm]
        · simp [qL_mat, qL_cm, hij]
  change (Matrix.scalar (Fin (k + 1)) Polynomial.X - qL_mat.map Polynomial.C).det = _
  rw [hcm, show qL_cm = Matrix.of fun i j ↦
      Fin.cases (Fin.cases (Polynomial.X - Polynomial.C (n - 1))
          (fun j' ↦ -Polynomial.C (1 - (c j' : ℝ))) j)
        (fun i' ↦ Fin.cases (-(-1 : ℝ[X]))
          (fun j' ↦ if i' = j' then Polynomial.X - 1 else 0) j) i from rfl,
    det_arrowhead (Polynomial.X - Polynomial.C (n - 1)) (fun _ : Fin k ↦ (-1 : ℝ[X]))
      (fun i : Fin k ↦ Polynomial.C (1 - (c i : ℝ))) (fun _ : Fin k ↦ Polynomial.X - 1)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have herase : ∀ i : Fin k, (Finset.univ.erase i : Finset (Fin k)).card = k - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  simp_rw [herase]
  simp only [neg_one_mul]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul, sub_neg_eq_add, ← map_sum]
  have hsum_c : ∑ i : Fin k, (1 - (c i : ℝ)) = 1 - n := by
    have hsum1 : ∑ i : Fin k, ((c i : ℝ) - 1) = n - 1 := by
      have hcast : ∑ i : Fin k, ((c i : ℝ) - 1) = ((∑ i : Fin k, (c i - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_sub (by have := hc i; omega), Nat.cast_one]
      rw [hcast]
      change ((∑ i : Fin k, (c i - 1) : ℕ) : ℝ) = ((1 + ∑ i : Fin k, (c i - 1) : ℕ) : ℝ) - 1
      rw [Nat.cast_add, Nat.cast_one]; ring
    calc ∑ i : Fin k, (1 - (c i : ℝ))
        = -∑ i : Fin k, ((c i : ℝ) - 1) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 - n := by rw [hsum1]; ring
  rw [hsum_c]
  have hpow : (Polynomial.X - 1 : ℝ[X]) ^ k =
      (Polynomial.X - 1) * (Polynomial.X - 1) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [hpow, map_sub, map_sub, map_one]
  ring

/-- **Example 3.6 (3) — Repaired signless Laplacian characteristic polynomial of the clique star**:
`P_Q(λ) = (∏_{i=1}^k (λ - n_i + 2)^{n_i - 2}) ·`
`[(λ - n + 1) ∏_{i=1}^k (λ - 2 n_i + 3) - ∑_{i=1}^k (n_i - 1) ∏_{j ≠ i} (λ - 2 n_j + 3)]`.
(Note: `arXiv:1612.00648v1` line 613 omits `- n + 1` on the leading factor inside the bracket;
see `cliqueStar_signlessLap_charpoly_paper_formula_counterexample`.) -/
theorem cliqueStar_charpoly_signlessLap {k : ℕ} (c : Fin k → ℕ) (hc : ∀ i, 2 ≤ c i) :
    let G := cliqueStarGraph c
    let n : ℝ := (1 + ∑ i : Fin k, (c i - 1) : ℕ)
    (G.signlessLapMatrix ℝ).charpoly =
      (∏ i : Fin k, (Polynomial.X - Polynomial.C ((c i : ℝ) - 2)) ^ (c i - 2)) *
        ((Polynomial.X - Polynomial.C (n - 1)) *
            ∏ i : Fin k, (Polynomial.X - Polynomial.C (2 * (c i : ℝ) - 3)) -
          ∑ i : Fin k, Polynomial.C ((c i : ℝ) - 1) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (2 * (c j : ℝ) - 3))) := by
  dsimp only
  let _ : ∀ i : Fin (k + 1), Nonempty (CliqueStarBlock c i) := nonempty_cliqueStarBlock c hc
  obtain ⟨_, _, hQ, _, _, _⟩ := cliqueStar_affineOnesBlockMatrices c hc
  obtain ⟨_, _, qQ, _, _, _⟩ := cliqueStar_quotientMatrices c hc
  rw [hQ, charpoly_affineOnesBlockMatrix, ← hQ, qQ, mul_comm]
  congr 1
  · rw [Fin.prod_univ_succ, card_cliqueStarBlock_zero, Nat.sub_self, pow_zero, one_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (Polynomial.X - Polynomial.C ((Fin.cases (0 : ℝ)
        (fun i ↦ (c i : ℝ) - 2) : Fin (k + 1) → ℝ) i.succ)) ^
        (Fintype.card (CliqueStarBlock c i.succ) - 1) = _
    dsimp only
    rw [Fin.cases_succ, card_cliqueStarBlock_succ]
    rfl
  · rw [Matrix.charpoly, Matrix.charmatrix]
    set N : ℕ := 1 + ∑ i : Fin k, (c i - 1)
    set n : ℝ := (N : ℝ)
    let qQ_mat : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦
      Fin.cases (Fin.cases (n - 1) (fun j' ↦ (c j' : ℝ) - 1) j)
        (fun i' ↦ Fin.cases 1 (fun j' ↦ if i' = j' then 2 * (c i' : ℝ) - 3 else 0) j) i
    let qQ_cm : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ[X] := Matrix.of fun i j ↦
      Fin.cases (Fin.cases (Polynomial.X - Polynomial.C (n - 1))
          (fun j' ↦ -Polynomial.C ((c j' : ℝ) - 1)) j)
        (fun i' ↦ Fin.cases (-1)
          (fun j' ↦ if i' = j' then Polynomial.X - Polynomial.C (2 * (c i' : ℝ) - 3)
            else 0) j) i
    have hcm : Matrix.scalar (Fin (k + 1)) Polynomial.X - qQ_mat.map Polynomial.C = qQ_cm := by
      ext i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp [qQ_mat, qQ_cm]
        | succ j' => simp [qQ_mat, qQ_cm, (Fin.succ_ne_zero j').symm]
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp [qQ_mat, qQ_cm, Fin.succ_ne_zero i']
        | succ j' =>
          by_cases hij : i' = j'
          · subst hij; simp [qQ_mat, qQ_cm]
          · simp [qQ_mat, qQ_cm, hij]
    change (Matrix.scalar (Fin (k + 1)) Polynomial.X - qQ_mat.map Polynomial.C).det = _
    rw [hcm]
    simpa [qQ_cm] using det_arrowhead (Polynomial.X - Polynomial.C (n - 1))
      (fun _ : Fin k ↦ (1 : ℝ[X])) (fun i : Fin k ↦ Polynomial.C ((c i : ℝ) - 1))
      (fun i : Fin k ↦ Polynomial.X - Polynomial.C (2 * (c i : ℝ) - 3))

/-- **Example 3.6 Erratum Counterexample**:
On `k = 2` with `c = ![2, 3]` (`n_2 = 2, n_3 = 3`, `n = 4`), evaluating `P_Q(λ)` at `λ = 0` gives
`3 ≠ 0`, refuting the printed leading factor `λ` (`Polynomial.X`) in `arXiv:1612.00648v1`
line 613 (`(3)`). -/
theorem cliqueStar_signlessLap_charpoly_paper_formula_counterexample :
    let c : Fin 2 → ℕ := ![2, 3]
    ((cliqueStarGraph c).signlessLapMatrix ℝ).charpoly ≠
      (∏ i : Fin 2, (Polynomial.X - Polynomial.C ((c i : ℝ) - 2)) ^ (c i - 2)) *
        (Polynomial.X * ∏ i : Fin 2, (Polynomial.X - Polynomial.C (2 * (c i : ℝ) - 3)) -
          ∑ i : Fin 2, Polynomial.C ((c i : ℝ) - 1) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (2 * (c j : ℝ) - 3))) := by
  dsimp only
  intro h
  have hev := congrArg (Polynomial.eval (0 : ℝ)) h
  have h3 := cliqueStar_charpoly_signlessLap ![2, 3] (fun i ↦ by fin_cases i <;> decide)
  rw [h3] at hev
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_ofNat] at hev
  have he0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
  rw [he0, he1] at hev
  norm_num [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hev

/-- **Example 3.6 (4) — Distance characteristic polynomial of the clique star**:
`P_D(λ) = (λ + 1)^{n - k - 1} ·`
`[λ ∏_{i=1}^k (λ + n_i) - (2 λ + 1) ∑_{i=1}^k (n_i - 1) ∏_{j ≠ i} (λ + n_j)]`. -/
theorem cliqueStar_charpoly_dist {k : ℕ} (c : Fin k → ℕ) (hc : ∀ i, 2 ≤ c i) :
    let G := cliqueStarGraph c
    let n : ℕ := 1 + ∑ i : Fin k, (c i - 1)
    (G.distanceMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (n - k - 1) *
        (Polynomial.X * ∏ i : Fin k, (Polynomial.X + Polynomial.C (c i : ℝ)) -
          (2 * Polynomial.X + 1) * ∑ i : Fin k, Polynomial.C ((c i : ℝ) - 1) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (c j : ℝ))) := by
  dsimp only
  let _ : ∀ i : Fin (k + 1), Nonempty (CliqueStarBlock c i) := nonempty_cliqueStarBlock c hc
  obtain ⟨_, _, _, hD, _, _⟩ := cliqueStar_affineOnesBlockMatrices c hc
  obtain ⟨_, _, _, qD, _, _⟩ := cliqueStar_quotientMatrices c hc
  rw [hD, charpoly_affineOnesBlockMatrix, ← hD, qD]
  have hprod :
      (∏ i : Fin (k + 1),
          (Polynomial.X - Polynomial.C ((Fin.cases (0 : ℝ) (fun _ ↦ -1) : Fin (k + 1) → ℝ) i)) ^
            (Fintype.card (CliqueStarBlock c i) - 1)) =
        (Polynomial.X + 1) ^ ((1 + ∑ i : Fin k, (c i - 1)) - k - 1) := by
    rw [Fin.prod_univ_succ, card_cliqueStarBlock_zero, Nat.sub_self, pow_zero, one_mul]
    have hcard_prod : (∏ i : Fin k, (Polynomial.X -
        Polynomial.C ((Fin.cases (0 : ℝ) (fun _ ↦ -1) : Fin (k + 1) → ℝ) i.succ)) ^
        (Fintype.card (CliqueStarBlock c i.succ) - 1)) =
        ∏ i : Fin k, (Polynomial.X + 1) ^ (c i - 2) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [Fin.cases_succ, card_cliqueStarBlock_succ, map_neg, map_one, sub_neg_eq_add]
      rfl
    rw [hcard_prod, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hk_le : k ≤ ∑ i : Fin k, (c i - 1) := by
      have h1 : ∑ _i : Fin k, 1 ≤ ∑ i : Fin k, (c i - 1) :=
        Finset.sum_le_sum fun i _ ↦ by have := hc i; omega
      simpa using h1
    have hsum : ∑ i : Fin k, (c i - 2) + k = ∑ i : Fin k, (c i - 1) := by
      calc ∑ i : Fin k, (c i - 2) + k
          = ∑ i : Fin k, (c i - 2) + ∑ _i : Fin k, 1 := by simp
        _ = ∑ i : Fin k, ((c i - 2) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin k, (c i - 1) := Finset.sum_congr rfl fun i _ ↦ by
            have := hc i; omega
    omega
  rw [hprod, mul_comm ((Polynomial.X + 1) ^ ((1 + ∑ i : Fin k, (c i - 1)) - k - 1))]
  congr 1
  rw [Matrix.charpoly, Matrix.charmatrix]
  let qD_mat : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦
    Fin.cases (Fin.cases (0 : ℝ) (fun j' ↦ (c j' : ℝ) - 1) j)
      (fun i' ↦ Fin.cases 1
        (fun j' ↦ if i' = j' then (c i' : ℝ) - 2 else 2 * ((c j' : ℝ) - 1)) j) i
  let qD_cm : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ[X] := Matrix.of fun i j ↦
    Fin.cases (Fin.cases Polynomial.X (fun j' ↦ -Polynomial.C ((c j' : ℝ) - 1)) j)
      (fun i' ↦ Fin.cases (-1)
        (fun j' ↦ if i' = j' then Polynomial.X - Polynomial.C ((c i' : ℝ) - 2)
          else -2 * Polynomial.C ((c j' : ℝ) - 1)) j) i
  have hcm : Matrix.scalar (Fin (k + 1)) Polynomial.X - qD_mat.map Polynomial.C = qD_cm := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [qD_mat, qD_cm]
      | succ j' => simp [qD_mat, qD_cm, (Fin.succ_ne_zero j').symm]
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp [qD_mat, qD_cm, Fin.succ_ne_zero i']
      | succ j' =>
        by_cases hij : i' = j'
        · subst hij; simp [qD_mat, qD_cm]
        · simp [qD_mat, qD_cm, hij, map_mul, Polynomial.C_ofNat]
  change (Matrix.scalar (Fin (k + 1)) Polynomial.X - qD_mat.map Polynomial.C).det = _
  rw [hcm, show qD_cm = Matrix.of fun i j ↦
      Fin.cases (Fin.cases Polynomial.X (fun j' ↦ -Polynomial.C ((c j' : ℝ) - 1)) j)
        (fun i' ↦ Fin.cases (-1)
          (fun j' ↦ if i' = j' then Polynomial.X - Polynomial.C ((c i' : ℝ) - 2)
            else -2 * Polynomial.C ((c j' : ℝ) - 1)) j) i from rfl,
    det_shifted_arrowhead Polynomial.X 2 (fun _ : Fin k ↦ (1 : ℝ[X]))
      (fun i : Fin k ↦ Polynomial.C ((c i : ℝ) - 1))
      (fun i : Fin k ↦ Polynomial.X - Polynomial.C ((c i : ℝ) - 2))]
  have hdiag : ∀ i : Fin k,
      Polynomial.X - Polynomial.C ((c i : ℝ) - 2) + 2 * Polynomial.C ((c i : ℝ) - 1) =
        Polynomial.X + Polynomial.C (c i : ℝ) := fun i ↦ by
    rw [map_sub, map_sub, Polynomial.C_ofNat, map_one]; ring
  simp_rw [hdiag, mul_assoc]
  rw [← Finset.mul_sum]
  refine congrArg₂ (· - ·) rfl ?_
  rw [show (1 + 2 * Polynomial.X : ℝ[X]) = 2 * Polynomial.X + 1 from by ring]

/-- **Example 3.6 (5) — Distance Laplacian characteristic polynomial of the clique star**:
`P_{L_D}(λ) = λ (λ - n) (λ - 2 n + 1)^{k - 1} ∏_{i=1}^k (λ - 2 n + n_i)^{n_i - 2}`. -/
theorem cliqueStar_charpoly_distLap {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℕ) (hc : ∀ i, 2 ≤ c i) :
    let G := cliqueStarGraph c
    let n : ℝ := (1 + ∑ i : Fin k, (c i - 1) : ℕ)
    (G.distLapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C n) *
        (Polynomial.X - Polynomial.C (2 * n - 1)) ^ (k - 1) *
        ∏ i : Fin k, (Polynomial.X - Polynomial.C (2 * n - (c i : ℝ))) ^ (c i - 2) := by
  dsimp only
  let _ : ∀ i : Fin (k + 1), Nonempty (CliqueStarBlock c i) := nonempty_cliqueStarBlock c hc
  obtain ⟨_, _, _, _, hLD, _⟩ := cliqueStar_affineOnesBlockMatrices c hc
  obtain ⟨_, _, _, _, qLD, _⟩ := cliqueStar_quotientMatrices c hc
  rw [hLD, charpoly_affineOnesBlockMatrix, ← hLD, qLD]
  have hprod :
      (∏ i : Fin (k + 1),
          (Polynomial.X - Polynomial.C ((Fin.cases (0 : ℝ)
              (fun j ↦ 2 * ((1 + ∑ i : Fin k, (c i - 1) : ℕ) : ℝ) - (c j : ℝ)) :
              Fin (k + 1) → ℝ) i)) ^
            (Fintype.card (CliqueStarBlock c i) - 1)) =
        ∏ i : Fin k,
          (Polynomial.X -
            Polynomial.C (2 * ((1 + ∑ i : Fin k, (c i - 1) : ℕ) : ℝ) - (c i : ℝ))) ^
              (c i - 2) := by
    rw [Fin.prod_univ_succ, card_cliqueStarBlock_zero, Nat.sub_self, pow_zero, one_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (Polynomial.X - Polynomial.C ((Fin.cases (0 : ℝ)
        (fun j ↦ 2 * ((1 + ∑ i : Fin k, (c i - 1) : ℕ) : ℝ) - (c j : ℝ)) :
        Fin (k + 1) → ℝ) i.succ)) ^ (Fintype.card (CliqueStarBlock c i.succ) - 1) = _
    dsimp only
    rw [Fin.cases_succ, card_cliqueStarBlock_succ]
    rfl
  rw [hprod]
  congr 1
  rw [Matrix.charpoly, Matrix.charmatrix]
  set N : ℕ := 1 + ∑ i : Fin k, (c i - 1)
  set n : ℝ := (N : ℝ)
  let qLD_mat : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦
    Fin.cases (Fin.cases (n - 1) (fun j' ↦ 1 - (c j' : ℝ)) j)
      (fun i' ↦ Fin.cases (-1)
        (fun j' ↦ if i' = j' then 2 * n - 2 * (c i' : ℝ) + 1
          else -2 * ((c j' : ℝ) - 1)) j) i
  let qLD_cm : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ[X] := Matrix.of fun i j ↦
    Fin.cases (Fin.cases (Polynomial.X - Polynomial.C (n - 1))
        (fun j' ↦ -Polynomial.C (1 - (c j' : ℝ))) j)
      (fun i' ↦ Fin.cases (-(-1 : ℝ[X]))
        (fun j' ↦ if i' = j' then
            Polynomial.X - Polynomial.C (2 * n - 2 * (c i' : ℝ) + 1)
          else -2 * Polynomial.C (1 - (c j' : ℝ))) j) i
  have hcm : Matrix.scalar (Fin (k + 1)) Polynomial.X - qLD_mat.map Polynomial.C = qLD_cm := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [qLD_mat, qLD_cm]
      | succ j' => simp [qLD_mat, qLD_cm, (Fin.succ_ne_zero j').symm]
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp [qLD_mat, qLD_cm, Fin.succ_ne_zero i']
      | succ j' =>
        by_cases hij : i' = j'
        · subst hij; simp [qLD_mat, qLD_cm]
        · simp [qLD_mat, qLD_cm, hij, map_sub, map_add, map_mul, Polynomial.C_ofNat]; ring
  change (Matrix.scalar (Fin (k + 1)) Polynomial.X - qLD_mat.map Polynomial.C).det = _
  rw [hcm, show qLD_cm = Matrix.of fun i j ↦
      Fin.cases (Fin.cases (Polynomial.X - Polynomial.C (n - 1))
          (fun j' ↦ -Polynomial.C (1 - (c j' : ℝ))) j)
        (fun i' ↦ Fin.cases (-(-1 : ℝ[X]))
          (fun j' ↦ if i' = j' then
              Polynomial.X - Polynomial.C (2 * n - 2 * (c i' : ℝ) + 1)
            else -2 * Polynomial.C (1 - (c j' : ℝ))) j) i from rfl,
    det_shifted_arrowhead (Polynomial.X - Polynomial.C (n - 1)) 2
      (fun _ : Fin k ↦ (-1 : ℝ[X])) (fun i : Fin k ↦ Polynomial.C (1 - (c i : ℝ)))
      (fun i : Fin k ↦ Polynomial.X - Polynomial.C (2 * n - 2 * (c i : ℝ) + 1))]
  have hdiag : ∀ i : Fin k,
      Polynomial.X - Polynomial.C (2 * n - 2 * (c i : ℝ) + 1) +
          2 * Polynomial.C (1 - (c i : ℝ)) =
        Polynomial.X - Polynomial.C (2 * n - 1) := fun i ↦ by
    simp only [map_add, map_sub, map_mul, map_one, Polynomial.C_ofNat]; ring
  simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have herase : ∀ i : Fin k, (Finset.univ.erase i : Finset (Fin k)).card = k - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  simp_rw [herase]
  rw [← Finset.sum_mul]
  have hsum_c :
      ∑ i : Fin k, (-1 + 2 * (Polynomial.X - Polynomial.C (n - 1))) *
          Polynomial.C (1 - (c i : ℝ)) =
        (2 * Polynomial.X - 2 * Polynomial.C n + 1) * Polynomial.C (1 - n) := by
    rw [← Finset.mul_sum, ← map_sum]
    have hsum1 : ∑ i : Fin k, ((c i : ℝ) - 1) = n - 1 := by
      have hcast : ∑ i : Fin k, ((c i : ℝ) - 1) = ((∑ i : Fin k, (c i - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_sub (by have := hc i; omega), Nat.cast_one]
      rw [hcast]
      change ((∑ i : Fin k, (c i - 1) : ℕ) : ℝ) = ((1 + ∑ i : Fin k, (c i - 1) : ℕ) : ℝ) - 1
      rw [Nat.cast_add, Nat.cast_one]; ring
    have hsum2 : ∑ i : Fin k, (1 - (c i : ℝ)) = 1 - n := by
      calc ∑ i : Fin k, (1 - (c i : ℝ))
          = -∑ i : Fin k, ((c i : ℝ) - 1) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 1 - n := by rw [hsum1]; ring
    rw [hsum2, map_sub, map_one]
    ring
  rw [hsum_c]
  have hpow : (Polynomial.X - Polynomial.C (2 * n - 1)) ^ k =
      (Polynomial.X - Polynomial.C (2 * n - 1)) *
        (Polynomial.X - Polynomial.C (2 * n - 1)) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [hpow]
  simp only [map_sub, map_mul, map_one, Polynomial.C_ofNat]
  ring

/-- **Example 3.6 (6) — Distance signless Laplacian characteristic polynomial of the clique star**:
`P_{Q_D}(λ) = (∏_{i=1}^k (λ - 2n + n_i + 2)^{n_i - 2}) [(λ - n + 1) ·`
`∏_{i=1}^k (λ - 2n + 2 n_i + 1) - (2 λ - 2 n + 3) ∑_{i=1}^k (n_i - 1) ·`
`∏_{j ≠ i} (λ - 2n + 2 n_j + 1)]`. -/
theorem cliqueStar_charpoly_distSignlessLap {k : ℕ} (c : Fin k → ℕ)
    (hc : ∀ i, 2 ≤ c i) :
    let G := cliqueStarGraph c
    let n : ℝ := (1 + ∑ i : Fin k, (c i - 1) : ℕ)
    (G.distSignlessLapMatrix ℝ).charpoly =
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (2 * n - (c i : ℝ) - 2)) ^ (c i - 2)) *
        ((Polynomial.X - Polynomial.C (n - 1)) *
            ∏ i : Fin k, (Polynomial.X - Polynomial.C (2 * n - 2 * (c i : ℝ) - 1)) -
          (2 * Polynomial.X - Polynomial.C (2 * n - 3)) *
            ∑ i : Fin k, Polynomial.C ((c i : ℝ) - 1) *
              ∏ j ∈ Finset.univ.erase i,
                (Polynomial.X - Polynomial.C (2 * n - 2 * (c j : ℝ) - 1))) := by
  dsimp only
  let _ : ∀ i : Fin (k + 1), Nonempty (CliqueStarBlock c i) := nonempty_cliqueStarBlock c hc
  obtain ⟨_, _, _, _, _, hQD⟩ := cliqueStar_affineOnesBlockMatrices c hc
  obtain ⟨_, _, _, _, _, qQD⟩ := cliqueStar_quotientMatrices c hc
  rw [hQD, charpoly_affineOnesBlockMatrix, ← hQD, qQD, mul_comm]
  congr 1
  · rw [Fin.prod_univ_succ, card_cliqueStarBlock_zero, Nat.sub_self, pow_zero, one_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (Polynomial.X - Polynomial.C ((Fin.cases (0 : ℝ)
        (fun i ↦ 2 * ((1 + ∑ i : Fin k, (c i - 1) : ℕ) : ℝ) - (c i : ℝ) - 2) :
        Fin (k + 1) → ℝ) i.succ)) ^ (Fintype.card (CliqueStarBlock c i.succ) - 1) = _
    dsimp only
    rw [Fin.cases_succ, card_cliqueStarBlock_succ]
    rfl
  · rw [Matrix.charpoly, Matrix.charmatrix]
    set N : ℕ := 1 + ∑ i : Fin k, (c i - 1)
    set n : ℝ := (N : ℝ)
    let qQD_mat : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦
      Fin.cases (Fin.cases (n - 1) (fun j' ↦ (c j' : ℝ) - 1) j)
        (fun i' ↦ Fin.cases 1
          (fun j' ↦ if i' = j' then 2 * n - 3 else 2 * ((c j' : ℝ) - 1)) j) i
    let qQD_cm : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ[X] := Matrix.of fun i j ↦
      Fin.cases (Fin.cases (Polynomial.X - Polynomial.C (n - 1))
          (fun j' ↦ -Polynomial.C ((c j' : ℝ) - 1)) j)
        (fun i' ↦ Fin.cases (-1)
          (fun j' ↦ if i' = j' then Polynomial.X - Polynomial.C (2 * n - 3)
            else -2 * Polynomial.C ((c j' : ℝ) - 1)) j) i
    have hcm : Matrix.scalar (Fin (k + 1)) Polynomial.X - qQD_mat.map Polynomial.C = qQD_cm := by
      ext i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp [qQD_mat, qQD_cm]
        | succ j' => simp [qQD_mat, qQD_cm, (Fin.succ_ne_zero j').symm]
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp [qQD_mat, qQD_cm, Fin.succ_ne_zero i']
        | succ j' =>
          by_cases hij : i' = j'
          · subst hij; simp [qQD_mat, qQD_cm]
          · simp [qQD_mat, qQD_cm, hij, map_mul, Polynomial.C_ofNat]
    change (Matrix.scalar (Fin (k + 1)) Polynomial.X - qQD_mat.map Polynomial.C).det = _
    rw [hcm, show qQD_cm = Matrix.of fun i j ↦
        Fin.cases (Fin.cases (Polynomial.X - Polynomial.C (n - 1))
            (fun j' ↦ -Polynomial.C ((c j' : ℝ) - 1)) j)
          (fun i' ↦ Fin.cases (-1)
            (fun j' ↦ if i' = j' then Polynomial.X - Polynomial.C (2 * n - 3)
              else -2 * Polynomial.C ((c j' : ℝ) - 1)) j) i from rfl,
      det_shifted_arrowhead (Polynomial.X - Polynomial.C (n - 1)) 2
        (fun _ : Fin k ↦ (1 : ℝ[X])) (fun i : Fin k ↦ Polynomial.C ((c i : ℝ) - 1))
        (fun _ : Fin k ↦ Polynomial.X - Polynomial.C (2 * n - 3))]
    have hdiag : ∀ i : Fin k,
        Polynomial.X - Polynomial.C (2 * n - 3) + 2 * Polynomial.C ((c i : ℝ) - 1) =
          Polynomial.X - Polynomial.C (2 * n - 2 * (c i : ℝ) - 1) := fun i ↦ by
      simp only [map_sub, map_mul, map_one, Polynomial.C_ofNat]; ring
    simp_rw [hdiag, mul_assoc]
    rw [← Finset.mul_sum]
    refine congrArg₂ (· - ·) rfl ?_
    have hlead : (1 + 2 * (Polynomial.X - Polynomial.C (n - 1)) : ℝ[X]) =
        2 * Polynomial.X - Polynomial.C (2 * n - 3) := by
      simp only [map_sub, map_mul, map_one, Polynomial.C_ofNat]
      ring
    rw [hlead]

/-- **Example 3.6 — Exact root multiset of `L(\mathbb{K}_{u, n_2, ..., n_{k+1}})`**:
`σ(L) = {0, n, 1^{[k-1]}, n_i^{[n_i - 2]} | i ∈ Fin k}`. -/
theorem cliqueStar_roots_lap {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℕ) (hc : ∀ i, 2 ≤ c i) :
    let G := cliqueStarGraph c
    let n : ℝ := (1 + ∑ i : Fin k, (c i - 1) : ℕ)
    (G.lapMatrix ℝ).charpoly.roots =
      {0, n} + Multiset.replicate (k - 1) 1 +
        ∑ i : Fin k, Multiset.replicate (c i - 2) (c i : ℝ) := by
  dsimp only
  rw [cliqueStar_charpoly_lap hk c hc]
  have h1 : Polynomial.X ≠ (0 : ℝ[X]) := Polynomial.X_ne_zero
  have h2 : (Polynomial.X - Polynomial.C ((1 + ∑ i : Fin k, (c i - 1) : ℕ) : ℝ)) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  have h3 : ((Polynomial.X - (1 : ℝ[X])) ^ (k - 1)) ≠ 0 :=
    ((Polynomial.monic_X_sub_C (1 : ℝ)).pow _).ne_zero
  have h4 : (∏ i : Fin k, (Polynomial.X - Polynomial.C (c i : ℝ)) ^ (c i - 2)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦
      (Polynomial.monic_X_sub_C _).pow _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X, Polynomial.roots_X_sub_C,
    show (Polynomial.X - (1 : ℝ[X])) = Polynomial.X - Polynomial.C (1 : ℝ) by simp,
    roots_X_sub_C_pow_real,
    Polynomial.roots_prod _ Finset.univ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      ((Polynomial.monic_X_sub_C _).pow _).ne_zero)]
  simp only [roots_X_sub_C_pow_real]
  rfl

/-- **Example 3.6 — Exact root multiset of `L_D(\mathbb{K}_{u, n_2, ..., n_{k+1}})`**:
`σ(L_D) = {0, n, (2n - 1)^{[k-1]}, (2n - n_i)^{[n_i - 2]} | i ∈ Fin k}`. -/
theorem cliqueStar_roots_distLap {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℕ) (hc : ∀ i, 2 ≤ c i) :
    let G := cliqueStarGraph c
    let n : ℝ := (1 + ∑ i : Fin k, (c i - 1) : ℕ)
    (G.distLapMatrix ℝ).charpoly.roots =
      {0, n} + Multiset.replicate (k - 1) (2 * n - 1) +
        ∑ i : Fin k, Multiset.replicate (c i - 2) (2 * n - (c i : ℝ)) := by
  dsimp only
  rw [cliqueStar_charpoly_distLap hk c hc]
  have h1 : Polynomial.X ≠ (0 : ℝ[X]) := Polynomial.X_ne_zero
  have h2 : (Polynomial.X - Polynomial.C ((1 + ∑ i : Fin k, (c i - 1) : ℕ) : ℝ)) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  have h3 : (Polynomial.X -
      Polynomial.C (2 * ((1 + ∑ i : Fin k, (c i - 1) : ℕ) : ℝ) - 1)) ^ (k - 1) ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).pow _).ne_zero
  have h4 : (∏ i : Fin k, (Polynomial.X -
      Polynomial.C (2 * ((1 + ∑ i : Fin k, (c i - 1) : ℕ) : ℝ) - (c i : ℝ))) ^ (c i - 2)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦
      (Polynomial.monic_X_sub_C _).pow _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X, Polynomial.roots_X_sub_C,
    roots_X_sub_C_pow_real,
    Polynomial.roots_prod _ Finset.univ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      ((Polynomial.monic_X_sub_C _).pow _).ne_zero)]
  simp only [roots_X_sub_C_pow_real]
  rfl

/-- **Example 3.6 `(2)` Erratum Counterexample**:
On `k = 2` with `c = ![3, 3]` (`n_2 = n_3 = 3`, `n = 5`), omitting `\prod_{i=2}^{k+1}` around
`(λ - n_i)^{n_i - 2}` in `arXiv:1612.00648v1` line 609 gives a degree-4 polynomial evaluating at
`λ = 2` to `6 ≠ -6` for every `i : Fin 2`. -/
theorem cliqueStar_lap_charpoly_paper_formula_counterexample (i : Fin 2) :
    let c : Fin 2 → ℕ := ![3, 3]
    let n : ℝ := (1 + ∑ j : Fin 2, (c j - 1) : ℕ)
    ((cliqueStarGraph c).lapMatrix ℝ).charpoly ≠
      Polynomial.X * (Polynomial.X - Polynomial.C n) * (Polynomial.X - 1) ^ 1 *
        (Polynomial.X - Polynomial.C (c i : ℝ)) ^ (c i - 2) := by
  dsimp only
  intro h
  have hev := congrArg (Polynomial.eval (2 : ℝ)) h
  have h2 := cliqueStar_charpoly_lap (by decide : 1 ≤ 2) ![3, 3]
    (fun j ↦ by fin_cases j <;> decide)
  rw [h2] at hev
  fin_cases i <;>
    · simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hev
      norm_num [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hev

/-- **Example 3.6 `(5)` Erratum Counterexample**:
On `k = 2` with `c = ![3, 3]` (`n_2 = n_3 = 3`, `n = 5`), omitting `\prod_{i=2}^{k+1}` around
`(λ - 2n + n_i)^{n_i - 2}` in `arXiv:1612.00648v1` line 620 gives a degree-4 polynomial
evaluating at `λ = 6` to `18 ≠ -18` for every `i : Fin 2`. -/
theorem cliqueStar_distLap_charpoly_paper_formula_counterexample (i : Fin 2) :
    let c : Fin 2 → ℕ := ![3, 3]
    let n : ℝ := (1 + ∑ j : Fin 2, (c j - 1) : ℕ)
    ((cliqueStarGraph c).distLapMatrix ℝ).charpoly ≠
      Polynomial.X * (Polynomial.X - Polynomial.C n) *
        (Polynomial.X - Polynomial.C (2 * n - 1)) ^ 1 *
        (Polynomial.X - Polynomial.C (2 * n - (c i : ℝ))) ^ (c i - 2) := by
  dsimp only
  intro h
  have hev := congrArg (Polynomial.eval (6 : ℝ)) h
  have h5 := cliqueStar_charpoly_distLap (by decide : 1 ≤ 2) ![3, 3]
    (fun j ↦ by fin_cases j <;> decide)
  rw [h5] at hev
  fin_cases i <;>
    · simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hev
      norm_num [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hev

end Papers.arxiv_1612_00648
