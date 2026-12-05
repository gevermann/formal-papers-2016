module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa J. Infeld, "Uniform Avoidance Coupling
   of Simple Random Walks", arXiv:1610.03418, https://arxiv.org/abs/1610.03418. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_1610_03418.ForbiddenStates

/-!
# Strongly Regular Graphs and Uniform Avoidance Couplings

This module formalizes Section 8.2 (Definition 8.9 through Remark 8.14) of Ewa J. Infeld,
*Uniform Avoidance Coupling of Simple Random Walks* (`arXiv:1610.03418v1`) on canonical
`SimpleGraph.IsSRGWith` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1610_03418.isSRGWith_param_bounds_of_connected_of_ne_top`,
  `Papers.arxiv_1610_03418.isSRGWith_even_valency_mul`: parameter inequalities (`0 < μ`,
  `k + 1 < n`, `0 < k`, `ℓ + 1 < k`, `μ ≤ k`, `2 ≤ k`) and parity `Even (k * ℓ)` for connected
  non-complete strongly regular graphs.
* `Papers.arxiv_1610_03418.isSRGWith_stepFail_dichotomy`,
  `Papers.arxiv_1610_03418.forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith_nat`,
  `Papers.arxiv_1610_03418.forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith`,
  `Papers.arxiv_1610_03418.forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith_mu_eq_add_one`:
  failing step-test `N(y) \ B` dichotomy, Theorem 8.10 (`F = F₀` whenever `max ℓ μ ≤ k / 2` or
  `ℓ < k / 2`), and the `μ = ℓ + 1` case (`uac2.tex:866`).
* `bipartiteMatchingPMF`,
  `isMinEntropyUniformSRWAvoidanceCoupling_of_bipartiteMatching`,
  `exists_isMinEntropyUniformSRWAvoidanceCoupling_of_bipartiteMatching`,
  `admitsUniformSRWAvoidanceCoupling_of_isSRGWith`,
  `admitsMinEntropyUniformSRWAvoidanceCoupling_of_isSRGWith`,
  `admitsUniformSRWAvoidanceCoupling_of_isSRGWith_mu_eq_add_one`,
  `admitsMinEntropyUniformSRWAvoidanceCoupling_of_isSRGWith_mu_eq_add_one`:
  bipartite-matching transition kernels, minimum-entropy optimality, Corollary 8.11, and the
  `μ = ℓ + 1` uniform avoidance coupling corollary (`uac2.tex:866`).
* `Papers.arxiv_1610_03418.forbiddenClosure_eq_forbiddenGen_zero_of_conference`,
  `Papers.arxiv_1610_03418.admitsUniformSRWAvoidanceCoupling_of_conference`,
  `Papers.arxiv_1610_03418.admitsMinEntropyUniformSRWAvoidanceCoupling_of_conference`,
  `Papers.arxiv_1610_03418.admitsMinEntropyUniformSRWAvoidanceCoupling_cycleGraph_five`:
  conference graphs (Remark 8.12) and concrete `cycleGraph 5` (`t = 1`) witness.
* `Papers.arxiv_1610_03418.isSRGWith_completeBipartiteFin3`,
  `Papers.arxiv_1610_03418.k33_degree_pos`, `Papers.arxiv_1610_03418.k33MatchingMeasure`,
  `Papers.arxiv_1610_03418.k33MatchingKernel`,
  `Papers.arxiv_1610_03418.isMinEntropyUniformSRWAvoidanceCoupling_k33Matching`,
  `Papers.arxiv_1610_03418.not_isSRWSuperMarkovianAvoidanceCoupling_k33Matching`: explicit
  non-super-Markovian minimum-entropy bipartite-matching coupling on `K_{3,3}` (Remark 8.14).

## Source correspondence

* `uac2.tex:781-784` (Definition 8.9): `SimpleGraph.IsSRGWith`,
  `isSRGWith_param_bounds_of_connected_of_ne_top`.
* `uac2.tex:788, 794-923` (Theorem 8.10): `forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith_nat`,
  `forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith`.
* `uac2.tex:790` (Corollary 8.11): `admitsUniformSRWAvoidanceCoupling_of_isSRGWith`,
  `admitsMinEntropyUniformSRWAvoidanceCoupling_of_isSRGWith`.
* `uac2.tex:866` (Section 8.2, `μ = λ + 1`):
  `forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith_mu_eq_add_one`,
  `admitsUniformSRWAvoidanceCoupling_of_isSRGWith_mu_eq_add_one`,
  `admitsMinEntropyUniformSRWAvoidanceCoupling_of_isSRGWith_mu_eq_add_one`.
* `uac2.tex:792` (Remark 8.12): `forbiddenClosure_eq_forbiddenGen_zero_of_conference`,
  `admitsUniformSRWAvoidanceCoupling_of_conference`,
  `admitsUniformSRWAvoidanceCoupling_cycleGraph_five`.
* `uac2.tex:925` (Remark 8.13): `isSRGWith_stepFail_dichotomy`.
* `uac2.tex:927-929` (Remark 8.14): `isMinEntropyUniformSRWAvoidanceCoupling_of_bipartiteMatching`,
  `isMinEntropyUniformSRWAvoidanceCoupling_k33Matching`,
  `not_isSRWSuperMarkovianAvoidanceCoupling_k33Matching`.

## Formalization notes

None in the theorem statements of Section 8.2; in the proof of Theorem 8.10 (`uac2.tex:923`),
the boundary case `|(N(y) \ B) ∩ N(x)| = 1` for odd `k = 2ℓ + 1` is closed via
`IsSRGWith.param_eq`.
-/

public section

namespace Papers.arxiv_1610_03418

open MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability InformationTheory
open scoped ENNReal

section SRGParameters

private theorem exists_nonadj_of_ne_top {V : Type*} {G : SimpleGraph V} (hntop : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h
  push Not at h
  exact hntop (by ext u v; exact ⟨fun hadj ↦ hadj.ne, h u v⟩)

private theorem exists_nonadj_commonNeighbors_nonempty {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hntop : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ (G.commonNeighbors u v).Nonempty := by
  classical
  have aux : ∀ m : ℕ, ∀ {a b : V} (w : G.Walk a b), w.length ≤ m → a ≠ b → ¬ G.Adj a b →
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ (G.commonNeighbors u v).Nonempty := by
    intro m
    induction m with
    | zero =>
      intro a b w hm hab _
      cases w with
      | nil => exact absurd rfl hab
      | cons _ _ => simp [SimpleGraph.Walk.length_cons] at hm
    | succ m ih =>
      intro a b w hm hab hnab
      cases w with
      | nil => exact absurd rfl hab
      | @cons _ z _ haz w' =>
        cases w' with
        | nil => exact absurd haz hnab
        | @cons _ u _ hzu w'' =>
          have hm'' : w''.length ≤ m := by
            simp only [SimpleGraph.Walk.length_cons] at hm; omega
          by_cases hua : u = a
          · subst hua
            exact ih w'' hm'' hab hnab
          · by_cases hnau : ¬ G.Adj a u
            · exact ⟨a, u, Ne.symm hua, hnau, z, haz, hzu.symm⟩
            · rw [Classical.not_not] at hnau
              have hm1 : (SimpleGraph.Walk.cons hnau w'').length ≤ m := by
                simp only [SimpleGraph.Walk.length_cons] at hm ⊢; omega
              exact ih (SimpleGraph.Walk.cons hnau w'') hm1 hab hnab
  obtain ⟨x, y, hxy, hnxy⟩ := exists_nonadj_of_ne_top hntop
  obtain ⟨w⟩ := hconn x y
  exact aux w.length w le_rfl hxy hnxy

private theorem card_neighborFinset_inter_eq_card_commonNeighbors {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (G.neighborFinset x ∩ G.neighborFinset y).card = Fintype.card (G.commonNeighbors x y) := by
  rw [← Fintype.card_coe (G.neighborFinset x ∩ G.neighborFinset y)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ by
    simp [G.mem_commonNeighbors])

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- Any non-complete strongly regular graph with parameters `(n, k, ℓ, μ)` satisfies
`k + 1 < n`. -/
theorem isSRGWith_add_one_lt_card_of_ne_top (hG : G.IsSRGWith n k ℓ μ) (hntop : G ≠ ⊤) :
    k + 1 < n := by
  classical
  obtain ⟨u, v, huv, hnuv⟩ := exists_nonadj_of_ne_top hntop
  have hu : u ∉ G.neighborFinset u := G.notMem_neighborFinset_self u
  have hv : v ∉ G.neighborFinset u := fun h ↦ hnuv ((G.mem_neighborFinset u v).mp h)
  have hu_ins : u ∉ insert v (G.neighborFinset u) := by simp [huv, hu]
  have hcard : (insert u (insert v (G.neighborFinset u))).card = k + 2 := by
    rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hv,
      G.card_neighborFinset_eq_degree, hG.regular u]
  have hle : (insert u (insert v (G.neighborFinset u))).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [hcard, hG.card] at hle
  omega

/-- Any connected, non-complete strongly regular graph satisfies `0 < μ`. -/
theorem isSRGWith_μ_pos_of_connected_of_ne_top (hG : G.IsSRGWith n k ℓ μ)
    (hconn : G.Connected) (hntop : G ≠ ⊤) : 0 < μ := by
  obtain ⟨u, v, huv, hnuv, ⟨w, hw⟩⟩ := exists_nonadj_commonNeighbors_nonempty hconn hntop
  have hpos : 0 < Fintype.card (G.commonNeighbors u v) := Fintype.card_pos_iff.mpr ⟨⟨w, hw⟩⟩
  rwa [hG.of_not_adj huv hnuv] at hpos

/-- Connected, non-complete strongly regular graphs satisfy `0 < μ`, `k + 1 < n`, `0 < k`,
`ℓ + 1 < k`, `μ ≤ k`, and `2 ≤ k`. -/
theorem isSRGWith_param_bounds_of_connected_of_ne_top (hG : G.IsSRGWith n k ℓ μ)
    (hconn : G.Connected) (hntop : G ≠ ⊤) :
    0 < μ ∧ k + 1 < n ∧ 0 < k ∧ ℓ + 1 < k ∧ μ ≤ k ∧ 2 ≤ k := by
  have hμ := isSRGWith_μ_pos_of_connected_of_ne_top hG hconn hntop
  have hkn := isSRGWith_add_one_lt_card_of_ne_top hG hntop
  have hk := hG.k_pos hμ hkn
  have hlk := hG.add_one_lt_k hμ hkn
  have hμk := hG.μ_le_k hkn
  exact ⟨hμ, hkn, hk, hlk, hμk, by omega⟩

/-- For any strongly regular graph on a nonempty vertex set, `k * ℓ` is even (double the edge count
of the subgraph induced on the neighborhood of any vertex). -/
theorem isSRGWith_even_valency_mul (hG : G.IsSRGWith n k ℓ μ) (hn : 0 < n) :
    Even (k * ℓ) := by
  classical
  have hcardpos : 0 < Fintype.card V := hG.card.symm ▸ hn
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hcardpos
  let H := G.induce (G.neighborSet x₀)
  have hdegH : ∀ u : G.neighborSet x₀, H.degree u = ℓ := fun u ↦ by
    have hmap := G.map_neighborFinset_induce u
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map, H.card_neighborFinset_eq_degree, ← G.neighborFinset_def,
      Finset.inter_comm, card_neighborFinset_inter_eq_card_commonNeighbors G,
      hG.of_adj x₀ u.1 u.2] at hcard
    exact hcard
  have hsum := H.sum_degrees_eq_twice_card_edges
  simp_rw [hdegH, Finset.sum_const, Finset.card_univ, G.card_neighborSet_eq_degree,
    hG.regular x₀, smul_eq_mul] at hsum
  exact ⟨H.edgeFinset.card, by rw [← two_mul]; exact hsum⟩

end SRGParameters

section SRGForbiddenZero

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

private theorem commonNeighbors_card_ge_of_stepFail [DecidableEq V]
    {x y : V} {A B : Finset V} (hne : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hA : A ⊆ G.neighborFinset x)
    (hBA : B.card < A.card)
    (hAB : ∀ u ∈ A, ∀ v ∈ G.neighborFinset y \ B, u ≠ v → G.Adj u v)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ G.neighborFinset y \ B) (hv₂ : v₂ ∈ G.neighborFinset y \ B)
    (hv₁₂ : v₁ ≠ v₂) :
    A.card ≤ Fintype.card (G.commonNeighbors v₁ v₂) := by
  let A₀ := (A.erase v₁).erase v₂
  have hy_nA : y ∉ A := fun hy ↦ hnadj ((G.mem_neighborFinset x y).mp (hA hy))
  have hx_nA : x ∉ A := fun hx ↦ G.notMem_neighborFinset_self x (hA hx)
  have hA₀_sub : A₀ ⊆ G.neighborFinset v₁ ∩ G.neighborFinset v₂ := fun u hu ↦ by
    have hu₂ : u ≠ v₂ := (Finset.mem_erase.mp hu).1
    have hu₁' := Finset.mem_erase.mp (Finset.mem_erase.mp hu).2
    have hu₁ : u ≠ v₁ := hu₁'.1
    have huA : u ∈ A := hu₁'.2
    exact Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset v₁ u).mpr (hAB u huA v₁ hv₁ hu₁).symm,
       (G.mem_neighborFinset v₂ u).mpr (hAB u huA v₂ hv₂ hu₂).symm⟩
  have hy_mem : y ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ :=
    Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset v₁ y).mpr ((G.mem_neighborFinset y v₁).mp
        (Finset.mem_sdiff.mp hv₁).1).symm,
       (G.mem_neighborFinset v₂ y).mpr ((G.mem_neighborFinset y v₂).mp
        (Finset.mem_sdiff.mp hv₂).1).symm⟩
  have hy_nA₀ : y ∉ A₀ := fun h ↦ hy_nA (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
  rw [← card_neighborFinset_inter_eq_card_commonNeighbors G]
  by_cases hvA : v₁ ∈ A ∧ v₂ ∈ A
  · have hA₂ : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨v₁, hvA.1, v₂, hvA.2, hv₁₂⟩
    have hv₂_e : v₂ ∈ A.erase v₁ := Finset.mem_erase.mpr ⟨hv₁₂.symm, hvA.2⟩
    have hcardA₀ : A₀.card = A.card - 2 := by
      dsimp only [A₀]
      rw [Finset.card_erase_of_mem hv₂_e, Finset.card_erase_of_mem hvA.1]
      omega
    have hx_mem : x ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ :=
      Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset v₁ x).mpr ((G.mem_neighborFinset x v₁).mp (hA hvA.1)).symm,
         (G.mem_neighborFinset v₂ x).mpr ((G.mem_neighborFinset x v₂).mp (hA hvA.2)).symm⟩
    have hx_nA₀ : x ∉ A₀ := fun h ↦ hx_nA (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
    have hsub : insert x (insert y A₀) ⊆ G.neighborFinset v₁ ∩ G.neighborFinset v₂ :=
      Finset.insert_subset_iff.mpr ⟨hx_mem, Finset.insert_subset_iff.mpr ⟨hy_mem, hA₀_sub⟩⟩
    have hx_nins : x ∉ insert y A₀ := by simp [hne, hx_nA₀]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx_nins, Finset.card_insert_of_notMem hy_nA₀, hcardA₀] at hle
    omega
  · have hcardA₀ : A.card - 1 ≤ A₀.card := by
      dsimp only [A₀]
      by_cases h1 : v₁ ∈ A
      · have h2 : v₂ ∉ A := fun h ↦ hvA ⟨h1, h⟩
        have h2' : v₂ ∉ A.erase v₁ := fun h ↦ h2 (Finset.erase_subset _ _ h)
        rw [Finset.erase_eq_of_notMem h2', Finset.card_erase_of_mem h1]
      · rw [Finset.erase_eq_of_notMem h1]
        exact Finset.pred_card_le_card_erase
    have hsub : insert y A₀ ⊆ G.neighborFinset v₁ ∩ G.neighborFinset v₂ :=
      Finset.insert_subset_iff.mpr ⟨hy_mem, hA₀_sub⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hy_nA₀] at hle
    have hApos : 1 ≤ A.card := by omega
    omega

private theorem commonNeighbors_left_card_ge_of_notMem [DecidableEq V]
    {x y : V} {A B : Finset V} (hnadj : ¬ G.Adj x y)
    (hA : A ⊆ G.neighborFinset x)
    (hAB : ∀ u ∈ A, ∀ v ∈ G.neighborFinset y \ B, u ≠ v → G.Adj u v)
    {v : V} (hv : v ∈ G.neighborFinset y \ B) (hvx : v ∉ G.neighborFinset x) :
    v ≠ x ∧ ¬ G.Adj x v ∧ A.card ≤ Fintype.card (G.commonNeighbors x v) := by
  have hvne : v ≠ x := fun he ↦
    hnadj ((G.mem_neighborFinset y x).mp (he ▸ (Finset.mem_sdiff.mp hv).1)).symm
  have hvnadj : ¬ G.Adj x v := fun hadj ↦ hvx ((G.mem_neighborFinset x v).mpr hadj)
  have hsub : A ⊆ G.neighborFinset x ∩ G.neighborFinset v := fun u hu ↦
    Finset.mem_inter.mpr ⟨hA hu, (G.mem_neighborFinset v u).mpr
      (hAB u hu v hv (fun he ↦ hvx (he ▸ hA hu))).symm⟩
  have hle := Finset.card_le_card hsub
  rw [card_neighborFinset_inter_eq_card_commonNeighbors G] at hle
  exact ⟨hvne, hvnadj, hle⟩

/-- **Remark 8.13 (`N(y) \ B` dichotomy)**: on any failing step-test witness `(x, y, A, B)` for
a strongly regular graph with `2 * A.card > k`, (1) if `N(y) \ B` contains an adjacent pair then
`A.card ≤ ℓ` and `k / 2 < ℓ`; (2) if `N(y) \ B` is not contained in `N(x)` then `A.card ≤ μ` and
`k / 2 < μ`; and (3) if `N(y) \ B` contains a non-adjacent distinct pair then `A.card ≤ μ` and
`k / 2 < μ`. -/
theorem isSRGWith_stepFail_dichotomy [DecidableEq V]
    (hG : G.IsSRGWith n k ℓ μ) {x y : V} {A B : Finset V}
    (hne : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hA : A ⊆ G.neighborFinset x)
    (hBA : B.card < A.card) (hAk : k < 2 * A.card)
    (hAB : ∀ u ∈ A, ∀ v ∈ G.neighborFinset y \ B, u ≠ v → G.Adj u v) :
    let C := G.neighborFinset y \ B
    ((∃ v₁ ∈ C, ∃ v₂ ∈ C, v₁ ≠ v₂ ∧ G.Adj v₁ v₂) → A.card ≤ ℓ ∧ (k : ℝ) / 2 < ℓ) ∧
    ((∃ v ∈ C, v ∉ G.neighborFinset x) → A.card ≤ μ ∧ (k : ℝ) / 2 < μ) ∧
    ((∃ v₁ ∈ C, ∃ v₂ ∈ C, v₁ ≠ v₂ ∧ ¬ G.Adj v₁ v₂) → A.card ≤ μ ∧ (k : ℝ) / 2 < μ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨v₁, hv₁, v₂, hv₂, hv₁₂, hadj⟩
    have hle := commonNeighbors_card_ge_of_stepFail hne hnadj hA hBA hAB hv₁ hv₂ hv₁₂
    rw [hG.of_adj v₁ v₂ hadj] at hle
    exact ⟨hle, by have : (k : ℝ) < 2 * (A.card : ℝ) := by exact_mod_cast hAk
                   have : (A.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hle
                   linarith⟩
  · rintro ⟨v, hv, hvx⟩
    obtain ⟨hvne, hvnadj, hle⟩ := commonNeighbors_left_card_ge_of_notMem hnadj hA hAB hv hvx
    rw [hG.of_not_adj hvne.symm hvnadj] at hle
    exact ⟨hle, by have : (k : ℝ) < 2 * (A.card : ℝ) := by exact_mod_cast hAk
                   have : (A.card : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hle
                   linarith⟩
  · rintro ⟨v₁, hv₁, v₂, hv₂, hv₁₂, hnadj₁₂⟩
    have hle := commonNeighbors_card_ge_of_stepFail hne hnadj hA hBA hAB hv₁ hv₂ hv₁₂
    rw [hG.of_not_adj hv₁₂ hnadj₁₂] at hle
    exact ⟨hle, by have : (k : ℝ) < 2 * (A.card : ℝ) := by exact_mod_cast hAk
                   have : (A.card : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hle
                   linarith⟩

private theorem exists_large_stepFail_of_not_hasAllowedStepCoupling [DecidableEq V]
    (hG : G.IsSRGWith n k ℓ μ) (hk : 0 < k) {x y : V} (hne : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hfail : ¬ HasAllowedStepCoupling G (forbiddenGen G 0) (x, y)) :
    ∃ (x₀ y₀ : V) (A₀ B₀ : Finset V),
      x₀ ≠ y₀ ∧ ¬ G.Adj x₀ y₀ ∧ A₀ ⊆ G.neighborFinset x₀ ∧ B₀ ⊆ G.neighborFinset y₀ ∧
      B₀.card < A₀.card ∧ k < 2 * A₀.card ∧
      ∀ u ∈ A₀, ∀ v ∈ G.neighborFinset y₀ \ B₀, u ≠ v → G.Adj u v := by
  rw [hasAllowedStepCoupling_iff_forall_finset_le, not_and, not_and] at hfail
  have hdx : 0 < G.degree x := by rwa [hG.regular x]
  have hdy : 0 < G.degree y := by rwa [hG.regular y]
  have hnot := hfail hdx hdy
  push Not at hnot
  rcases hnot with ⟨A, hA, B, hB, hAB0, hlt⟩
  rw [hG.regular x, hG.regular y, Nat.mul_lt_mul_right hk] at hlt
  have hAB : ∀ u ∈ A, ∀ v ∈ G.neighborFinset y \ B, u ≠ v → G.Adj u v := fun u hu v hv huv ↦ by
    rcases Finset.mem_sdiff.mp hv with ⟨hvy, hvB⟩
    have hm : (u, v) ∈ forbiddenGen G 0 := by
      by_contra hnm
      exact hvB (hAB0 u hu v hvy hnm)
    rw [mem_forbiddenGen_zero_iff] at hm
    exact hm.resolve_left huv
  by_cases hAk : k < 2 * A.card
  · exact ⟨x, y, A, B, hne, hnadj, hA, hB, hlt, hAk, hAB⟩
  · refine ⟨y, x, G.neighborFinset y \ B, G.neighborFinset x \ A, hne.symm,
      fun h ↦ hnadj h.symm, Finset.sdiff_subset, Finset.sdiff_subset, ?_, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hA, Finset.card_sdiff_of_subset hB,
        G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree,
        hG.regular x, hG.regular y]
      have hAc : A.card ≤ k := (Finset.card_le_card hA).trans_eq
        (by rw [G.card_neighborFinset_eq_degree, hG.regular x])
      omega
    · rw [Finset.card_sdiff_of_subset hB, G.card_neighborFinset_eq_degree, hG.regular y]
      omega
    · intro v hv u hu hvu
      have huA : u ∈ A := by
        rw [Finset.sdiff_sdiff_eq_self hA] at hu
        exact hu
      exact (hAB u huA v hv hvu.symm).symm

/-- **Theorem 8.10 (integer form)**: on any finite, connected, non-complete strongly regular graph
with `(2 * max ℓ μ ≤ k) ∨ (2 * ℓ < k)`, the forbidden-state closure stabilizes at generation `0`
(`F = F₀`). -/
theorem forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith_nat
    (hG : G.IsSRGWith n k ℓ μ) (hconn : G.Connected) (hntop : G ≠ ⊤)
    (hpar : 2 * max ℓ μ ≤ k ∨ 2 * ℓ < k) :
    forbiddenClosure G = forbiddenGen G 0 := by
  classical
  obtain ⟨hμ, hkn, hk, hlk, hμk, hk2⟩ :=
    isSRGWith_param_bounds_of_connected_of_ne_top hG hconn hntop
  rw [forbiddenClosure_eq_forbiddenGen_zero_iff]
  intro x' y' hx'y' hnx'y'
  by_contra hfail
  obtain ⟨x, y, A, B, hne, hnadj, hA, hB, hBA, hAk, hAB⟩ :=
    exists_large_stepFail_of_not_hasAllowedStepCoupling hG hk hx'y' hnx'y' hfail
  let C := G.neighborFinset y \ B
  have hC_card : C.card = k - B.card := by
    rw [Finset.card_sdiff_of_subset hB, G.card_neighborFinset_eq_degree, hG.regular y]
  have hAc_le : A.card ≤ k := (Finset.card_le_card hA).trans_eq
    (by rw [G.card_neighborFinset_eq_degree, hG.regular x])
  have hC_pos : 1 ≤ C.card := by omega
  by_cases hC1 : C.card = 1
  · have hBk : B.card = k - 1 := by omega
    have hAk_eq : A.card = k := by omega
    have hA_eq : A = G.neighborFinset x := Finset.eq_of_subset_of_card_le hA
      (by rw [G.card_neighborFinset_eq_degree, hG.regular x, hAk_eq])
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hC1
    have hvC : v ∈ C := hv_eq ▸ Finset.mem_singleton_self v
    have hvy : v ∈ G.neighborFinset y := (Finset.mem_sdiff.mp hvC).1
    by_cases hvx : v ∈ G.neighborFinset x
    · have hsub : (G.neighborFinset x).erase v ⊆ G.neighborFinset x ∩ G.neighborFinset v :=
        fun u hu ↦ Finset.mem_inter.mpr
          ⟨(Finset.mem_erase.mp hu).2, (G.mem_neighborFinset v u).mpr
            (hAB u (hA_eq ▸ (Finset.mem_erase.mp hu).2) v hvC (Finset.mem_erase.mp hu).1).symm⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvx, G.card_neighborFinset_eq_degree, hG.regular x,
        card_neighborFinset_inter_eq_card_commonNeighbors G,
        hG.of_adj x v ((G.mem_neighborFinset x v).mp hvx)] at hle
      omega
    · obtain ⟨hvne, hvnadj, hle⟩ := commonNeighbors_left_card_ge_of_notMem hnadj hA hAB hvC hvx
      rw [hG.of_not_adj hvne.symm hvnadj, hAk_eq] at hle
      have hμ_eq : μ = k := le_antisymm hμk hle
      have hxy_sub : G.neighborFinset x ∩ G.neighborFinset y = G.neighborFinset y :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [card_neighborFinset_inter_eq_card_commonNeighbors G, hG.of_not_adj hne hnadj,
            G.card_neighborFinset_eq_degree, hG.regular y, hμ_eq])
      exact hvx (Finset.inter_subset_left (hxy_sub ▸ hvy))
  · have hC2 : 2 ≤ C.card := by omega
    have hdich := isSRGWith_stepFail_dichotomy hG hne hnadj hA hBA hAk hAB
    rcases hpar with hmax | hlt
    · obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ := Finset.one_lt_card.mp hC2
      by_cases hadj : G.Adj v₁ v₂
      · have hle := (hdich.1 ⟨v₁, hv₁, v₂, hv₂, hv₁₂, hadj⟩).1
        omega
      · have hle := (hdich.2.2 ⟨v₁, hv₁, v₂, hv₂, hv₁₂, hadj⟩).1
        omega
    · have hC_nadj : ∀ v₁ ∈ C, ∀ v₂ ∈ C, v₁ ≠ v₂ → ¬ G.Adj v₁ v₂ :=
        fun v₁ hv₁ v₂ hv₂ hv₁₂ hadj ↦ by
          have hle := (hdich.1 ⟨v₁, hv₁, v₂, hv₂, hv₁₂, hadj⟩).1
          omega
      let I := C ∩ G.neighborFinset x
      have hI_sub_A : I ⊆ A := fun v hv ↦ by
        rcases Finset.mem_inter.mp hv with ⟨hvC, hvx⟩
        by_contra hvA
        have hsub : A ⊆ G.neighborFinset x ∩ G.neighborFinset v := fun u hu ↦
          Finset.mem_inter.mpr ⟨hA hu, (G.mem_neighborFinset v u).mpr
            (hAB u hu v hvC (fun he ↦ hvA (he ▸ hu))).symm⟩
        have hle := Finset.card_le_card hsub
        rw [card_neighborFinset_inter_eq_card_commonNeighbors G,
          hG.of_adj x v ((G.mem_neighborFinset x v).mp hvx)] at hle
        omega
      have hI_bound : ∀ v ∈ I, A.card - 1 ≤ ℓ := fun v hv ↦ by
        have hvx : v ∈ G.neighborFinset x := (Finset.mem_inter.mp hv).2
        have hvC : v ∈ C := (Finset.mem_inter.mp hv).1
        have hsub : A.erase v ⊆ G.neighborFinset x ∩ G.neighborFinset v := fun u hu ↦
          Finset.mem_inter.mpr ⟨hA (Finset.erase_subset _ _ hu),
            (G.mem_neighborFinset v u).mpr
              (hAB u (Finset.erase_subset _ _ hu) v hvC (Finset.mem_erase.mp hu).1).symm⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (hI_sub_A hv),
          card_neighborFinset_inter_eq_card_commonNeighbors G,
          hG.of_adj x v ((G.mem_neighborFinset x v).mp hvx)] at hle
        exact hle
      have hI_le_one : I.card ≤ 1 := by
        by_contra hgt
        obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
        exact hC_nadj v₁ (Finset.inter_subset_left hv₁) v₂ (Finset.inter_subset_left hv₂) hv₁₂
          (hAB v₁ (hI_sub_A hv₁) v₂ (Finset.inter_subset_left hv₂) hv₁₂)
      have hxy_inter_card : (G.neighborFinset x ∩ G.neighborFinset y).card = μ := by
        rw [card_neighborFinset_inter_eq_card_commonNeighbors G, hG.of_not_adj hne hnadj]
      have hdiff_card :
          (G.neighborFinset y \ (G.neighborFinset x ∩ G.neighborFinset y)).card = k - μ := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
          G.card_neighborFinset_eq_degree, hG.regular y, hxy_inter_card]
      by_cases hI0 : I.card = 0
      · obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
        have hv₁x : v₁ ∉ G.neighborFinset x := fun hx ↦
          Finset.notMem_empty v₁ ((Finset.card_eq_zero.mp hI0) ▸ Finset.mem_inter.mpr ⟨hv₁, hx⟩)
        have hA_le_μ := (hdich.2.1 ⟨v₁, hv₁, hv₁x⟩).1
        have hC_sub : C ⊆ G.neighborFinset y \ (G.neighborFinset x ∩ G.neighborFinset y) :=
          fun w hw ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1, fun hix ↦
            Finset.notMem_empty w ((Finset.card_eq_zero.mp hI0) ▸
              Finset.mem_inter.mpr ⟨hw, (Finset.mem_inter.mp hix).1⟩)⟩
        have hCle := (Finset.card_le_card hC_sub).trans_eq hdiff_card
        omega
      · have hI1 : I.card = 1 := by omega
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
        have hAl := hI_bound v₀ hv₀
        have hk_odd : k = 2 * ℓ + 1 := by omega
        have hA_eq_ℓ : A.card = ℓ + 1 := by omega
        have hℓ_pos : 1 ≤ ℓ := by omega
        have hCI_card : (C \ I).card = C.card - 1 := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hI1]
        have hCI_ge : ℓ ≤ (C \ I).card := by omega
        obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < (C \ I).card)
        have hv₁C : v₁ ∈ C := (Finset.mem_sdiff.mp hv₁).1
        have hv₁x : v₁ ∉ G.neighborFinset x := fun hx ↦
          (Finset.mem_sdiff.mp hv₁).2 (Finset.mem_inter.mpr ⟨hv₁C, hx⟩)
        have hA_le_μ := (hdich.2.1 ⟨v₁, hv₁C, hv₁x⟩).1
        have hCI_sub : C \ I ⊆ G.neighborFinset y \ (G.neighborFinset x ∩ G.neighborFinset y) :=
          fun w hw ↦ Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1,
             fun hix ↦ (Finset.mem_sdiff.mp hw).2
               (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hw).1, (Finset.mem_inter.mp hix).1⟩)⟩
        have hCI_le := (Finset.card_le_card hCI_sub).trans_eq hdiff_card
        have hμ_eq : μ = ℓ + 1 := by omega
        have heven : Even (k * ℓ) := isSRGWith_even_valency_mul hG (by omega)
        rw [hk_odd] at heven
        have hℓ_even : Even ℓ := by
          rcases heven with ⟨r, hr⟩
          rw [add_mul, one_mul, mul_assoc] at hr
          exact ⟨r - ℓ * ℓ, by omega⟩
        rcases hℓ_even with ⟨t, ht⟩
        have hℓ_eq : ℓ = 2 * t := by omega
        have ht_pos : 1 ≤ t := by omega
        have hpar_eq := IsSRGWith.param_eq G hG (by omega : 0 < n)
        have hk_eq : k = 4 * t + 1 := by omega
        have hμ_eq' : μ = 2 * t + 1 := by omega
        rw [hk_eq, hℓ_eq, hμ_eq', show 4 * t + 1 - 2 * t - 1 = 2 * t by omega] at hpar_eq
        have hdvd : 2 * t + 1 ∣ (4 * t + 1) * (2 * t) :=
          ⟨n - k - 1, by rw [hk_eq, hpar_eq, mul_comm]⟩
        have hsplit : (2 * t + 1) * (4 * t - 1) + 1 = (4 * t + 1) * (2 * t) := by
          zify [show 1 ≤ 4 * t by omega]
          ring
        have hdvd1 : 2 * t + 1 ∣ 1 :=
          (Nat.dvd_add_right ⟨4 * t - 1, rfl⟩).mp (hsplit ▸ hdvd)
        have hle1 := Nat.le_of_dvd Nat.one_pos hdvd1
        omega

/-- **Theorem 8.10**: on any finite, connected, non-complete strongly regular graph satisfying
`((max ℓ μ : ℝ) ≤ (k : ℝ) / 2) ∨ ((ℓ : ℝ) < (k : ℝ) / 2)`, the forbidden-state closure
stabilizes at generation `0` (`F = F₀`). -/
theorem forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith
    (hG : G.IsSRGWith n k ℓ μ) (hconn : G.Connected) (hntop : G ≠ ⊤)
    (hpar : ((max ℓ μ : ℝ) ≤ (k : ℝ) / 2) ∨ ((ℓ : ℝ) < (k : ℝ) / 2)) :
    forbiddenClosure G = forbiddenGen G 0 := by
  refine forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith_nat hG hconn hntop ?_
  rcases hpar with hmax | hlt
  · left
    have hmax' : ((max ℓ μ : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by simpa [Nat.cast_max] using hmax
    exact_mod_cast (by linarith : (2 : ℝ) * ((max ℓ μ : ℕ) : ℝ) ≤ (k : ℝ))
  · right
    exact_mod_cast (by linarith : (2 : ℝ) * (ℓ : ℝ) < (k : ℝ))

private theorem card_filter_nonadj_srg [DecidableEq V]
    (hG : G.IsSRGWith n k ℓ μ) (hmu : μ = ℓ + 1) {x y u : V}
    (hnadj : ¬ G.Adj x y) (hux : u ∈ G.neighborFinset x) :
    ((G.neighborFinset y).filter fun v ↦ u ≠ v ∧ ¬ G.Adj u v).card = k - μ := by
  classical
  let Sbad := (G.neighborFinset y).filter fun v ↦ ¬ (u ≠ v ∧ ¬ G.Adj u v)
  have hsum := Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset y) (fun v ↦ u ≠ v ∧ ¬ G.Adj u v)
  have hcardy : (G.neighborFinset y).card = k := by
    rw [G.card_neighborFinset_eq_degree, hG.regular y]
  have hSbad : Sbad.card = μ := by
    by_cases huy : G.Adj y u
    · have hSbad_eq : Sbad = insert u (G.neighborFinset u ∩ G.neighborFinset y) := by
        ext v
        simp only [Sbad, Finset.mem_filter, Finset.mem_insert, Finset.mem_inter,
          G.mem_neighborFinset]
        constructor
        · rintro ⟨hvy, h⟩
          by_cases huv : u = v
          · exact Or.inl huv.symm
          · exact Or.inr ⟨by tauto, hvy⟩
        · rintro (rfl | ⟨huv, hvy⟩)
          · exact ⟨huy, fun h ↦ h.1 rfl⟩
          · exact ⟨hvy, fun h ↦ h.2 huv⟩
      have hu_nmem : u ∉ G.neighborFinset u ∩ G.neighborFinset y :=
        fun h ↦ G.notMem_neighborFinset_self u (Finset.inter_subset_left h)
      rw [hSbad_eq, Finset.card_insert_of_notMem hu_nmem,
        card_neighborFinset_inter_eq_card_commonNeighbors G, hG.of_adj u y huy.symm]
      omega
    · have huy_ne : u ≠ y := fun h ↦ hnadj (h ▸ (G.mem_neighborFinset x u).mp hux)
      have hSbad_eq : Sbad = G.neighborFinset u ∩ G.neighborFinset y := by
        ext v
        simp only [Sbad, Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
        constructor
        · rintro ⟨hvy, h⟩
          have hne : u ≠ v := fun heq ↦ huy (heq ▸ hvy)
          exact ⟨by tauto, hvy⟩
        · rintro ⟨huv, hvy⟩
          exact ⟨hvy, fun h ↦ h.2 huv⟩
      rw [hSbad_eq, card_neighborFinset_inter_eq_card_commonNeighbors G,
        hG.of_not_adj huy_ne (fun h ↦ huy h.symm)]
  dsimp only [Sbad] at hSbad
  omega

/-- **Section 8.2 (`uac2.tex:866`, `μ = λ + 1`)**: on any finite, connected, non-complete
strongly regular graph with `μ = ℓ + 1`, the complement bipartite graph between `N(x)` and `N(y)`
is `(k - μ)`-regular with `k - μ ≥ 1`, so `forbiddenClosure G = forbiddenGen G 0`. -/
theorem forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith_mu_eq_add_one
    (hG : G.IsSRGWith n k ℓ μ) (hconn : G.Connected) (hntop : G ≠ ⊤) (hmu : μ = ℓ + 1) :
    forbiddenClosure G = forbiddenGen G 0 := by
  classical
  obtain ⟨_, _, hk, hlk, _, _⟩ := isSRGWith_param_bounds_of_connected_of_ne_top hG hconn hntop
  rw [forbiddenClosure_eq_forbiddenGen_zero_iff]
  intro x y hne hnadj
  by_contra hfail
  rw [hasAllowedStepCoupling_iff_forall_finset_le, not_and, not_and] at hfail
  have hdx : 0 < G.degree x := by rw [hG.regular x]; exact hk
  have hdy : 0 < G.degree y := by rw [hG.regular y]; exact hk
  have hnot := hfail hdx hdy
  push Not at hnot
  rcases hnot with ⟨A, hA, B, hB, hAB0, hlt⟩
  rw [hG.regular x, hG.regular y, Nat.mul_lt_mul_right hk] at hlt
  have hAB : ∀ u ∈ A, ∀ v ∈ G.neighborFinset y \ B, ¬ (u ≠ v ∧ ¬ G.Adj u v) :=
    fun u hu v hv ⟨huv, hn⟩ ↦ by
      rcases Finset.mem_sdiff.mp hv with ⟨hvy, hvB⟩
      have hm : (u, v) ∈ forbiddenGen G 0 := by_contra fun hnm ↦ hvB (hAB0 u hu v hvy hnm)
      rw [mem_forbiddenGen_zero_iff] at hm
      exact hm.elim huv hn
  have hlhs : ∑ u ∈ A, ∑ v ∈ G.neighborFinset y, (if u ≠ v ∧ ¬ G.Adj u v then 1 else 0) =
      A.card * (k - μ) := by
    trans ∑ u ∈ A, (k - μ)
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.card_filter, card_filter_nonadj_srg hG hmu hnadj (hA hu)]
    · rw [Finset.sum_const, smul_eq_mul]
  have hrhs_le : ∑ u ∈ A, ∑ v ∈ G.neighborFinset y, (if u ≠ v ∧ ¬ G.Adj u v then 1 else 0) ≤
      B.card * (k - μ) := by
    calc ∑ u ∈ A, ∑ v ∈ G.neighborFinset y, (if u ≠ v ∧ ¬ G.Adj u v then 1 else 0)
        = ∑ u ∈ A, ∑ v ∈ B, (if u ≠ v ∧ ¬ G.Adj u v then 1 else 0) := by
          refine Finset.sum_congr rfl fun u hu ↦ (Finset.sum_subset hB ?_).symm
          intro v hv hvB
          simp [hAB u hu v (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)]
      _ ≤ ∑ u ∈ G.neighborFinset x, ∑ v ∈ B, (if u ≠ v ∧ ¬ G.Adj u v then 1 else 0) :=
          Finset.sum_le_sum_of_subset hA
      _ = ∑ v ∈ B, ∑ u ∈ G.neighborFinset x, (if v ≠ u ∧ ¬ G.Adj v u then 1 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [ne_comm, G.adj_comm]
      _ = ∑ v ∈ B, (k - μ) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [← Finset.card_filter,
            card_filter_nonadj_srg hG hmu (fun h ↦ hnadj h.symm) (hB hv)]
      _ = B.card * (k - μ) := by rw [Finset.sum_const, smul_eq_mul]
  have hle_ab : A.card * (k - μ) ≤ B.card * (k - μ) := hlhs ▸ hrhs_le
  have hkm : 0 < k - μ := by omega
  have hle_card : A.card ≤ B.card := Nat.le_of_mul_le_mul_right hle_ab hkm
  omega

end SRGForbiddenZero

section BipartiteMatchingAndCorollaries

/-- Bipartite-matching step PMF for a family of neighbor-set bijections
`e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2`: at `q ∈ S`, the first walk moves to a
uniformly chosen neighbor `u` of `q.1`, and the second walk moves to `e q hq u`. -/
noncomputable def bipartiteMatchingPMF {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {S : Set (V × V)} (e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2)
    (q : V × V) : PMF (V × V) := by
  classical
  exact if hq : q ∈ S then
    let _ : Nonempty (G.neighborSet q.1) := (G.degree_pos_iff_nonempty.mp (hdeg q.1)).to_subtype
    (PMF.uniformFintype (G.neighborSet q.1)).map fun u ↦ (u.1, (e q hq u).1)
  else PMF.pure q

theorem bipartiteMatchingPMF_def {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {S : Set (V × V)} (e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2) (q : V × V) :
    bipartiteMatchingPMF G hdeg e q = by
      classical
      exact if hq : q ∈ S then
        let _ : Nonempty (G.neighborSet q.1) :=
          (G.degree_pos_iff_nonempty.mp (hdeg q.1)).to_subtype
        (PMF.uniformFintype (G.neighborSet q.1)).map fun u ↦ (u.1, (e q hq u).1)
      else PMF.pure q := by rfl

theorem bipartiteMatchingPMF_eq_map_of_mem {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {S : Set (V × V)} (e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2)
    {q : V × V} (hq : q ∈ S) :
    let _ : Nonempty (G.neighborSet q.1) :=
      (G.degree_pos_iff_nonempty.mp (hdeg q.1)).to_subtype
    bipartiteMatchingPMF G hdeg e q =
      (PMF.uniformFintype (G.neighborSet q.1)).map fun u ↦ (u.1, (e q hq u).1) := by
  classical
  dsimp only [bipartiteMatchingPMF]
  split_ifs
  rfl

@[simp]
theorem bipartiteMatchingPMF_apply_pair_of_mem {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] [DecidableRel G.Adj] [DecidableEq V]
    (hdeg : ∀ v, 0 < G.degree v)
    {S : Set (V × V)} (e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2)
    {q : V × V} (hq : q ∈ S) (x' y' : V) :
    bipartiteMatchingPMF G hdeg e q (x', y') =
      if hx' : G.Adj q.1 x' then
        if (e q hq ⟨x', hx'⟩).1 = y' then (G.degree q.1 : ℝ≥0∞)⁻¹ else 0
      else 0 := by
  have _ : Nonempty (G.neighborSet q.1) := (G.degree_pos_iff_nonempty.mp (hdeg q.1)).to_subtype
  rw [bipartiteMatchingPMF_eq_map_of_mem G hdeg e hq, PMF.map_apply]
  split_ifs with hx' hy'
  · rw [tsum_eq_single ⟨x', hx'⟩]
    · simp [PMF.uniformFintype_apply, G.card_neighborSet_eq_degree, hy']
    · intro u hu
      split_ifs with h
      · exact absurd (Subtype.ext (Prod.mk.inj h).1.symm) hu
      · rfl
  · refine tsum_eq_zero_iff.mpr fun u ↦ ?_
    split_ifs with h
    · rcases Prod.mk.inj h with ⟨h1, h2⟩
      have hu : u = ⟨x', hx'⟩ := Subtype.ext h1.symm
      rw [hu] at h2
      exact absurd h2.symm hy'
    · rfl
  · refine tsum_eq_zero_iff.mpr fun u ↦ ?_
    split_ifs with h
    · exact absurd ((Prod.mk.inj h).1 ▸ u.2) hx'
    · rfl

theorem bipartiteMatchingPMF_eq_pure_of_notMem {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {S : Set (V × V)} (e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2)
    {q : V × V} (hq : q ∉ S) :
    bipartiteMatchingPMF G hdeg e q = PMF.pure q := by
  classical
  dsimp only [bipartiteMatchingPMF]
  split_ifs
  rfl

theorem bipartiteMatchingPMF_mem_of_ne_zero {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {S : Set (V × V)} (e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2)
    (hclosed : ∀ q (hq : q ∈ S) (u : G.neighborSet q.1), (u.1, (e q hq u).1) ∈ S)
    {q q' : V × V} (hq : q ∈ S) (hne : bipartiteMatchingPMF G hdeg e q q' ≠ 0) :
    q' ∈ S := by
  classical
  rcases q' with ⟨x', y'⟩
  rw [bipartiteMatchingPMF_apply_pair_of_mem G hdeg e hq] at hne
  split_ifs at hne with hx' hy'
  · exact hy' ▸ hclosed q hq ⟨x', hx'⟩
  · exact absurd rfl hne
  · exact absurd rfl hne

private theorem map_uniformFintype_neighborSet_eq_srwPMF {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v) (x : V) :
    let _ : Nonempty (G.neighborSet x) := (G.degree_pos_iff_nonempty.mp (hdeg x)).to_subtype
    (PMF.uniformFintype (G.neighborSet x)).map (fun u : G.neighborSet x ↦ u.1) =
      G.srwPMF hdeg x := by
  classical
  have _ : Nonempty (G.neighborSet x) := (G.degree_pos_iff_nonempty.mp (hdeg x)).to_subtype
  ext y
  rw [PMF.map_apply, G.srwPMF_apply]
  split_ifs with hy
  · rw [tsum_eq_single ⟨y, hy⟩]
    · simp [PMF.uniformFintype_apply, G.card_neighborSet_eq_degree]
    · intro u hu
      exact ite_eq_right_iff.mpr fun heq ↦ absurd (Subtype.ext heq.symm) hu
  · exact tsum_eq_zero_iff.mpr fun u ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ u.2) hy

theorem bipartiteMatchingPMF_map_fst {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {S : Set (V × V)} (e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2)
    {q : V × V} (hq : q ∈ S) :
    (bipartiteMatchingPMF G hdeg e q).map Prod.fst = G.srwPMF hdeg q.1 := by
  have _ : Nonempty (G.neighborSet q.1) := (G.degree_pos_iff_nonempty.mp (hdeg q.1)).to_subtype
  rw [bipartiteMatchingPMF_eq_map_of_mem G hdeg e hq, PMF.map_comp]
  exact map_uniformFintype_neighborSet_eq_srwPMF G hdeg q.1

theorem bipartiteMatchingPMF_map_snd {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {S : Set (V × V)} (e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2)
    {q : V × V} (hq : q ∈ S) :
    (bipartiteMatchingPMF G hdeg e q).map Prod.snd = G.srwPMF hdeg q.2 := by
  classical
  have _ : Nonempty (G.neighborSet q.1) := (G.degree_pos_iff_nonempty.mp (hdeg q.1)).to_subtype
  have _ : Nonempty (G.neighborSet q.2) := (G.degree_pos_iff_nonempty.mp (hdeg q.2)).to_subtype
  rw [bipartiteMatchingPMF_eq_map_of_mem G hdeg e hq, PMF.map_comp]
  have hcomp : (Prod.snd ∘ fun u : G.neighborSet q.1 ↦ (u.1, (e q hq u).1)) =
      Subtype.val ∘ (e q hq) := rfl
  rw [hcomp, ← PMF.map_comp]
  have hunif : (PMF.uniformFintype (G.neighborSet q.1)).map (e q hq) =
      PMF.uniformFintype (G.neighborSet q.2) := by
    ext v
    rw [PMF.map_apply, tsum_eq_single ((e q hq).symm v)]
    · simp [PMF.uniformFintype_apply, Fintype.card_congr (e q hq)]
    · intro u hu
      split_ifs with heq
      · exact absurd ((e q hq).symm_apply_eq.mpr heq).symm hu
      · rfl
  rw [hunif]
  exact map_uniformFintype_neighborSet_eq_srwPMF G hdeg q.2

/-- The transition Shannon entropy of `bipartiteMatchingPMF` at any `q ∈ S` equals
`Real.log (G.degree q.1)`. -/
theorem shannonEntropyReal_bipartiteMatchingPMF {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {S : Set (V × V)} (e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2)
    {q : V × V} (hq : q ∈ S) :
    shannonEntropyReal (Kernel.ofPMF (bipartiteMatchingPMF G hdeg e) q) =
      Real.log (G.degree q.1) := by
  have _ : Nonempty (G.neighborSet q.1) := (G.degree_pos_iff_nonempty.mp (hdeg q.1)).to_subtype
  rw [Kernel.ofPMF_apply, shannonEntropyReal_toMeasure,
    bipartiteMatchingPMF_eq_map_of_mem G hdeg e hq,
    pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).1),
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (G.neighborSet q.1))).mpr rfl,
    G.card_neighborSet_eq_degree]

/-- Any invariant probability measure `s` supported in a set `S` of distinct non-adjacent
equal-degree pairs together with an `S`-preserving family of neighbor-set matchings `e` defines a
minimum-entropy uniform avoidance coupling of simple random walks. -/
theorem isMinEntropyUniformSRWAvoidanceCoupling_of_bipartiteMatching
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {S : Set (V × V)} (hdistinct : ∀ q ∈ S, q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2)
    (hregS : ∀ q ∈ S, G.degree q.1 = G.degree q.2)
    (e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2)
    (s : Measure (V × V)) (hsprob : IsProbabilityMeasure s)
    (hinv : (Kernel.ofPMF (bipartiteMatchingPMF G hdeg e)).Invariant s)
    (hsupp : ∀ q : V × V, s {q} ≠ 0 → q ∈ S) :
    IsMinEntropyUniformSRWAvoidanceCoupling G hdeg s
      (Kernel.ofPMF (bipartiteMatchingPMF G hdeg e)) := by
  classical
  rw [isMinEntropyUniformSRWAvoidanceCoupling_iff]
  refine ⟨?_, fun x y hxy ↦ ?_⟩
  · rw [isUniformSRWAvoidanceCoupling_iff, isUniformAvoidanceCoupling_iff,
      isMarkovianAvoidanceProcess_iff]
    refine ⟨⟨hsprob, hinv, fun x ↦ by
        by_contra hx
        exact (hdistinct (x, x) (hsupp (x, x) hx)).1 rfl, fun x y z hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩
    · have hqS := hsupp (x, y) hxy
      rw [Kernel.ofPMF_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        bipartiteMatchingPMF_apply_pair_of_mem G hdeg e hqS]
      split_ifs with h1 <;> first | exact absurd h1 (hdistinct (x, y) hqS).2 | rfl
    · have hqS := hsupp (x, y) hxy
      rw [Kernel.ofPMF_apply, PMF.toMeasure_map Prod.fst _ measurable_fst,
        PMF.toMeasure_map Prod.snd _ measurable_snd, G.srwKernel_def, Kernel.ofPMF_apply,
        Kernel.ofPMF_apply, bipartiteMatchingPMF_map_fst G hdeg e hqS,
        bipartiteMatchingPMF_map_snd G hdeg e hqS]
      exact ⟨rfl, rfl⟩
  · have hqS := hsupp (x, y) hxy
    rw [shannonEntropyReal_bipartiteMatchingPMF G hdeg e hqS, hregS (x, y) hqS, max_self]

/-- Existence of a minimum-entropy uniform avoidance coupling from any nonempty set `S` of distinct
non-adjacent equal-degree pairs closed under a family of neighbor-set matchings `e`. -/
theorem exists_isMinEntropyUniformSRWAvoidanceCoupling_of_bipartiteMatching
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {S : Set (V × V)} (hS : S.Nonempty)
    (hdistinct : ∀ q ∈ S, q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2)
    (hregS : ∀ q ∈ S, G.degree q.1 = G.degree q.2)
    (e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2)
    (hclosed : ∀ q (hq : q ∈ S) (u : G.neighborSet q.1), (u.1, (e q hq u).1) ∈ S) :
    ∃ s : Measure (V × V),
      IsMinEntropyUniformSRWAvoidanceCoupling G hdeg s
        (Kernel.ofPMF (bipartiteMatchingPMF G hdeg e)) ∧
        ∀ q : V × V, s {q} ≠ 0 → q ∈ S := by
  have _ : Nonempty V := ⟨hS.some.1⟩
  obtain ⟨s, hu, hsupp⟩ := exists_isUniformSRWAvoidanceCoupling_of_closedSet G hdeg hS hdistinct
    (bipartiteMatchingPMF G hdeg e)
    (fun _ hq _ hne ↦ bipartiteMatchingPMF_mem_of_ne_zero hdeg e hclosed hq hne)
    (fun _ hq ↦ bipartiteMatchingPMF_map_fst G hdeg e hq)
    (fun _ hq ↦ bipartiteMatchingPMF_map_snd G hdeg e hq)
  refine ⟨s, (isMinEntropyUniformSRWAvoidanceCoupling_iff G hdeg s _).mpr ⟨hu, fun x y hxy ↦ ?_⟩,
    hsupp⟩
  have hqS := hsupp (x, y) hxy
  rw [shannonEntropyReal_bipartiteMatchingPMF G hdeg e hqS, hregS (x, y) hqS, max_self]

/-- Every non-complete finite regular graph of positive degree with `F = F₀` admits a
minimum-entropy uniform avoidance coupling realized by bipartite matchings between
neighborhoods. -/
theorem admitsMinEntropyUniformSRWAvoidanceCoupling_of_bipartiteMatching_forbiddenGen_zero
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 0 < k)
    (hntop : G ≠ ⊤) (hF : forbiddenClosure G = forbiddenGen G 0) :
    AdmitsMinEntropyUniformSRWAvoidanceCoupling G := by
  classical
  have hdeg : ∀ v, 0 < G.degree v := fun v ↦ by rw [hreg v]; exact hk
  obtain ⟨x₀, y₀, hx₀y₀, hnx₀y₀⟩ := exists_nonadj_of_ne_top hntop
  have _ : Nonempty V := ⟨x₀⟩
  let S : Set (V × V) := (forbiddenGen G 0)ᶜ
  have hS : S.Nonempty := ⟨(x₀, y₀), by simp [S, hx₀y₀, hnx₀y₀]⟩
  have hex : ∀ q ∈ S, ∃ eq : G.neighborSet q.1 ≃ G.neighborSet q.2,
      ∀ u : G.neighborSet q.1, (u.1, (eq u).1) ∈ S := fun q hq ↦ by
    have hqF : q ∉ forbiddenClosure G := by rwa [hF]
    have hstep := hasAllowedStepCoupling_of_notMem_forbiddenClosure hqF
    rw [hasAllowedStepCoupling_iff_exists_neighborSet_equiv _ (by rw [hreg q.1, hreg q.2])
      (hdeg q.1)] at hstep
    rcases hstep with ⟨eq, heq⟩
    exact ⟨eq, fun u hu ↦ heq u (hF ▸ hu)⟩
  let e : ∀ q ∈ S, G.neighborSet q.1 ≃ G.neighborSet q.2 := fun q hq ↦ (hex q hq).choose
  obtain ⟨s, hs, _⟩ :=
    exists_isMinEntropyUniformSRWAvoidanceCoupling_of_bipartiteMatching G hdeg hS
      (fun q hq ↦ by simpa [S, mem_forbiddenGen_zero_iff, not_or] using hq)
      (fun q _ ↦ by rw [hreg q.1, hreg q.2]) e (fun q hq u ↦ (hex q hq).choose_spec u)
  exact (admitsMinEntropyUniformSRWAvoidanceCoupling_iff G).mpr ⟨hdeg, s, _, inferInstance, hs⟩

/-- **Corollary 8.11 (uniform avoidance coupling)**: any finite, connected, non-complete strongly
regular graph with `((max ℓ μ : ℝ) ≤ (k : ℝ) / 2) ∨ ((ℓ : ℝ) < (k : ℝ) / 2)` admits a uniform
avoidance coupling of simple random walks. -/
theorem admitsUniformSRWAvoidanceCoupling_of_isSRGWith
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (hG : G.IsSRGWith n k ℓ μ) (hconn : G.Connected) (hntop : G ≠ ⊤)
    (hpar : ((max ℓ μ : ℝ) ≤ (k : ℝ) / 2) ∨ ((ℓ : ℝ) < (k : ℝ) / 2)) :
    AdmitsUniformSRWAvoidanceCoupling G := by
  obtain ⟨_, _, hk, _, _, _⟩ := isSRGWith_param_bounds_of_connected_of_ne_top hG hconn hntop
  have hF := forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith hG hconn hntop hpar
  obtain ⟨x, y, hxy, hnxy⟩ := exists_nonadj_of_ne_top hntop
  have hne : forbiddenClosure G ≠ Set.univ := fun huniv ↦ by
    have hm : (x, y) ∈ forbiddenGen G 0 := by
      rw [← hF, huniv]; exact Set.mem_univ _
    exact ((mem_forbiddenGen_zero_iff G (x, y)).mp hm).elim hxy hnxy
  exact admitsUniformSRWAvoidanceCoupling_of_forbiddenClosure_ne_univ hne
    fun v ↦ by rw [hG.regular v]; exact hk

/-- **Corollary 8.11 (minimum-entropy uniform avoidance coupling)**: any finite, connected,
non-complete strongly regular graph with `((max ℓ μ : ℝ) ≤ (k : ℝ) / 2) ∨ ((ℓ : ℝ) < (k : ℝ) / 2)`
admits a minimum-entropy uniform avoidance coupling of simple random walks. -/
theorem admitsMinEntropyUniformSRWAvoidanceCoupling_of_isSRGWith
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (hG : G.IsSRGWith n k ℓ μ) (hconn : G.Connected) (hntop : G ≠ ⊤)
    (hpar : ((max ℓ μ : ℝ) ≤ (k : ℝ) / 2) ∨ ((ℓ : ℝ) < (k : ℝ) / 2)) :
    AdmitsMinEntropyUniformSRWAvoidanceCoupling G := by
  obtain ⟨_, _, hk, _, _, _⟩ := isSRGWith_param_bounds_of_connected_of_ne_top hG hconn hntop
  exact admitsMinEntropyUniformSRWAvoidanceCoupling_of_bipartiteMatching_forbiddenGen_zero
    G hG.regular hk hntop
    (forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith hG hconn hntop hpar)

/-- **Section 8.2 (`uac2.tex:866`, `μ = λ + 1`, uniform avoidance coupling)**: any finite,
connected, non-complete strongly regular graph with `μ = ℓ + 1` admits a uniform avoidance
coupling of simple random walks. -/
theorem admitsUniformSRWAvoidanceCoupling_of_isSRGWith_mu_eq_add_one
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (hG : G.IsSRGWith n k ℓ μ) (hconn : G.Connected) (hntop : G ≠ ⊤) (hmu : μ = ℓ + 1) :
    AdmitsUniformSRWAvoidanceCoupling G := by
  obtain ⟨_, _, hk, _, _, _⟩ := isSRGWith_param_bounds_of_connected_of_ne_top hG hconn hntop
  have hF := forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith_mu_eq_add_one hG hconn hntop hmu
  obtain ⟨x, y, hxy, hnxy⟩ := exists_nonadj_of_ne_top hntop
  have hne : forbiddenClosure G ≠ Set.univ := fun huniv ↦ by
    have hm : (x, y) ∈ forbiddenGen G 0 := by
      rw [← hF, huniv]; exact Set.mem_univ _
    exact ((mem_forbiddenGen_zero_iff G (x, y)).mp hm).elim hxy hnxy
  exact admitsUniformSRWAvoidanceCoupling_of_forbiddenClosure_ne_univ hne
    fun v ↦ by rw [hG.regular v]; exact hk

/-- **Section 8.2 (`uac2.tex:866`, `μ = λ + 1`, minimum-entropy uniform avoidance coupling)**:
any finite, connected, non-complete strongly regular graph with `μ = ℓ + 1` admits a
minimum-entropy uniform avoidance coupling of simple random walks. -/
theorem admitsMinEntropyUniformSRWAvoidanceCoupling_of_isSRGWith_mu_eq_add_one
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (hG : G.IsSRGWith n k ℓ μ) (hconn : G.Connected) (hntop : G ≠ ⊤) (hmu : μ = ℓ + 1) :
    AdmitsMinEntropyUniformSRWAvoidanceCoupling G := by
  obtain ⟨_, _, hk, _, _, _⟩ := isSRGWith_param_bounds_of_connected_of_ne_top hG hconn hntop
  exact admitsMinEntropyUniformSRWAvoidanceCoupling_of_bipartiteMatching_forbiddenGen_zero
    G hG.regular hk hntop
    (forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith_mu_eq_add_one hG hconn hntop hmu)

/-- **Remark 8.12 (Conference graphs)**: every conference strongly regular graph with parameters
`(4 * t + 1, 2 * t, t - 1, t)` (`1 ≤ t`) is connected and non-complete. -/
theorem isSRGWith_conference_connected_and_ne_top
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (ht : 1 ≤ t) (hG : G.IsSRGWith (4 * t + 1) (2 * t) (t - 1) t) :
    G.Connected ∧ G ≠ ⊤ :=
  ⟨hG.connected (by omega) (by omega), hG.ne_top (by omega)⟩

/-- **Remark 8.12**: every conference strongly regular graph `(4 * t + 1, 2 * t, t - 1, t)`
(`1 ≤ t`) satisfies `forbiddenClosure G = forbiddenGen G 0`. -/
theorem forbiddenClosure_eq_forbiddenGen_zero_of_conference
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (ht : 1 ≤ t) (hG : G.IsSRGWith (4 * t + 1) (2 * t) (t - 1) t) :
    forbiddenClosure G = forbiddenGen G 0 := by
  obtain ⟨hconn, hntop⟩ := isSRGWith_conference_connected_and_ne_top ht hG
  exact forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith_nat hG hconn hntop
    (Or.inl (by rw [max_eq_right (by omega : t - 1 ≤ t)]))

/-- **Remark 8.12**: every conference strongly regular graph `(4 * t + 1, 2 * t, t - 1, t)`
(`1 ≤ t`) admits a uniform avoidance coupling of simple random walks. -/
theorem admitsUniformSRWAvoidanceCoupling_of_conference
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (ht : 1 ≤ t) (hG : G.IsSRGWith (4 * t + 1) (2 * t) (t - 1) t) :
    AdmitsUniformSRWAvoidanceCoupling G := by
  obtain ⟨hconn, hntop⟩ := isSRGWith_conference_connected_and_ne_top ht hG
  exact admitsUniformSRWAvoidanceCoupling_of_isSRGWith hG hconn hntop
    (Or.inl (max_le (by rw [Nat.cast_sub ht]; push_cast; linarith) (by push_cast; linarith)))

/-- **Remark 8.12**: every conference strongly regular graph `(4 * t + 1, 2 * t, t - 1, t)`
(`1 ≤ t`) admits a minimum-entropy uniform avoidance coupling of simple random walks. -/
theorem admitsMinEntropyUniformSRWAvoidanceCoupling_of_conference
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (ht : 1 ≤ t) (hG : G.IsSRGWith (4 * t + 1) (2 * t) (t - 1) t) :
    AdmitsMinEntropyUniformSRWAvoidanceCoupling G := by
  obtain ⟨hconn, hntop⟩ := isSRGWith_conference_connected_and_ne_top ht hG
  exact admitsMinEntropyUniformSRWAvoidanceCoupling_of_isSRGWith hG hconn hntop
    (Or.inl (max_le (by rw [Nat.cast_sub ht]; push_cast; linarith) (by push_cast; linarith)))

/-- Concrete conference graph witness (`t = 1`): `cycleGraph 5` satisfies `F = F₀`. -/
theorem forbiddenClosure_cycleGraph_five :
    forbiddenClosure (cycleGraph 5) = forbiddenGen (cycleGraph 5) 0 :=
  forbiddenClosure_eq_forbiddenGen_zero_of_conference (le_refl 1) isSRGWith_cycleGraph_five

/-- Concrete conference graph witness (`t = 1`): `cycleGraph 5` admits a uniform avoidance
coupling. -/
theorem admitsUniformSRWAvoidanceCoupling_cycleGraph_five :
    AdmitsUniformSRWAvoidanceCoupling (cycleGraph 5) :=
  admitsUniformSRWAvoidanceCoupling_of_conference (le_refl 1) isSRGWith_cycleGraph_five

/-- Concrete conference graph witness (`t = 1`): `cycleGraph 5` admits a minimum-entropy uniform
avoidance coupling. -/
theorem admitsMinEntropyUniformSRWAvoidanceCoupling_cycleGraph_five :
    AdmitsMinEntropyUniformSRWAvoidanceCoupling (cycleGraph 5) :=
  admitsMinEntropyUniformSRWAvoidanceCoupling_of_conference (le_refl 1) isSRGWith_cycleGraph_five

end BipartiteMatchingAndCorollaries

section Remark814Counterexample

/-- Decidable adjacency instance for `K_{3,3} = completeBipartiteGraph (Fin 3) (Fin 3)`. -/
local instance instDecidableRelK33Adj :
    DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj :=
  fun u v ↦ decidable_of_iff (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft)
    (Iff.of_eq (completeBipartiteGraph_adj (Fin 3) (Fin 3) u v)).symm

local instance instMeasurableSingletonClassK33 :
    MeasurableSingletonClass (Fin 3 ⊕ Fin 3) where
  measurableSet_singleton x := by rcases x with a | b <;> simp [measurableSet_sum_iff]

/-- `K_{3,3} = completeBipartiteGraph (Fin 3) (Fin 3)` is strongly regular with parameters
`(6, 3, 0, 3)` (exhibiting `ℓ < k / 2` while `max ℓ μ = 3 > k / 2`). -/
theorem isSRGWith_completeBipartiteFin3 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsSRGWith 6 3 0 3 where
  card := by decide
  regular v := by fin_cases v <;> decide
  of_adj u v huv := by
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors _]
    revert u v huv; decide
  of_not_adj u v hne hnadj := by
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors _]
    revert u v hne hnadj; decide

/-- `K_{3,3}` is connected, non-complete, and satisfies `F = F₀`. -/
theorem forbiddenClosure_completeBipartiteFin3 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)) ≠ ⊤ ∧
      forbiddenClosure (completeBipartiteGraph (Fin 3) (Fin 3)) =
        forbiddenGen (completeBipartiteGraph (Fin 3) (Fin 3)) 0 := by
  have hG := isSRGWith_completeBipartiteFin3
  have hconn := hG.connected (by decide) (by decide)
  have hntop := hG.ne_top (by decide)
  exact ⟨hconn, hntop, forbiddenClosure_eq_forbiddenGen_zero_of_isSRGWith_nat hG hconn hntop
    (Or.inr (by decide))⟩

/-- Every vertex of `K_{3,3}` has positive degree (`3`). -/
theorem k33_degree_pos (v : Fin 3 ⊕ Fin 3) :
    0 < (completeBipartiteGraph (Fin 3) (Fin 3)).degree v := by
  rw [isSRGWith_completeBipartiteFin3.regular v]; exact by decide

/-- Neighbor-matching map for the `K_{3,3}` bipartite-matching coupling: on `Sum.inl i` it
shifts `Sum.inr c` by `+ 1` (`i = 0`) or `+ 2` (`i ≠ 0`), and symmetrically on `Sum.inr a`. -/
def k33Partner (x x' : Fin 3 ⊕ Fin 3) : Fin 3 ⊕ Fin 3 :=
  match x, x' with
  | Sum.inl i, Sum.inr c => if i = 0 then Sum.inr (c + 1) else Sum.inr (c + 2)
  | Sum.inr a, Sum.inl c => if a = 0 then Sum.inl (c + 2) else Sum.inl (c + 1)
  | _, _ => x'

theorem k33Partner_def :
    k33Partner = fun x x' : Fin 3 ⊕ Fin 3 ↦ match x, x' with
      | Sum.inl i, Sum.inr c => if i = 0 then Sum.inr (c + 1) else Sum.inr (c + 2)
      | Sum.inr a, Sum.inl c => if a = 0 then Sum.inl (c + 2) else Sum.inl (c + 1)
      | _, _ => x' := by rfl

private def k33PartnerInv (x y' : Fin 3 ⊕ Fin 3) : Fin 3 ⊕ Fin 3 :=
  match x, y' with
  | Sum.inl i, Sum.inr c => if i = 0 then Sum.inr (c - 1) else Sum.inr (c - 2)
  | Sum.inr a, Sum.inl c => if a = 0 then Sum.inl (c - 2) else Sum.inl (c - 1)
  | _, _ => y'

private theorem k33Partner_mem {q : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)}
    (hq : q ∈ (forbiddenGen (completeBipartiteGraph (Fin 3) (Fin 3)) 0)ᶜ)
    {x' : Fin 3 ⊕ Fin 3} (hx' : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj q.1 x') :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Adj q.2 (k33Partner q.1 x') := by
  rcases q with ⟨x, y⟩
  rw [Set.mem_compl_iff, mem_forbiddenGen_zero_iff, not_or] at hq
  rcases hq with ⟨hne, hnadj⟩
  revert x y x' hne hnadj hx'; decide

private theorem k33PartnerInv_mem {q : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)}
    (hq : q ∈ (forbiddenGen (completeBipartiteGraph (Fin 3) (Fin 3)) 0)ᶜ)
    {y' : Fin 3 ⊕ Fin 3} (hy' : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj q.2 y') :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Adj q.1 (k33PartnerInv q.1 y') := by
  rcases q with ⟨x, y⟩
  rw [Set.mem_compl_iff, mem_forbiddenGen_zero_iff, not_or] at hq
  rcases hq with ⟨hne, hnadj⟩
  revert x y y' hne hnadj hy'; decide

private theorem k33Partner_left_inv (x x' : Fin 3 ⊕ Fin 3) :
    k33PartnerInv x (k33Partner x x') = x' := by
  revert x x'; decide

private theorem k33Partner_right_inv (x y' : Fin 3 ⊕ Fin 3) :
    k33Partner x (k33PartnerInv x y') = y' := by
  revert x y'; decide

/-- Neighbor-set equivalence `N(q.1) ≃ N(q.2)` on `K_{3,3}` for `q ∉ F₀`, induced by
`k33Partner`. -/
def k33Match (q : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3))
    (hq : q ∈ (forbiddenGen (completeBipartiteGraph (Fin 3) (Fin 3)) 0)ᶜ) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet q.1 ≃
      (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet q.2 where
  toFun u := ⟨k33Partner q.1 u.1, k33Partner_mem hq u.2⟩
  invFun v := ⟨k33PartnerInv q.1 v.1, k33PartnerInv_mem hq v.2⟩
  left_inv u := Subtype.ext (k33Partner_left_inv q.1 u.1)
  right_inv v := Subtype.ext (k33Partner_right_inv q.1 v.1)

@[simp]
theorem k33Match_apply (q : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3))
    (hq : q ∈ (forbiddenGen (completeBipartiteGraph (Fin 3) (Fin 3)) 0)ᶜ)
    (u : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet q.1) :
    (k33Match q hq u).1 = k33Partner q.1 u.1 := by rfl

/-- Unnormalized stationary weights (scaled by `18`) on `(Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)` for
the `K_{3,3}` bipartite-matching coupling. -/
def k33StatNum (p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) : ℕ :=
  match p with
  | (Sum.inl i, Sum.inl j) => if j = i + 1 then 2 else if j = i + 2 then 1 else 0
  | (Sum.inr a, Sum.inr b) => if b = a + 2 then 2 else if b = a + 1 then 1 else 0
  | _ => 0

theorem k33StatNum_def :
    k33StatNum = fun p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) ↦ match p with
      | (Sum.inl i, Sum.inl j) => if j = i + 1 then 2 else if j = i + 2 then 1 else 0
      | (Sum.inr a, Sum.inr b) => if b = a + 2 then 2 else if b = a + 1 then 1 else 0
      | _ => 0 := by rfl

theorem k33StatNum_sum :
    ∑ q : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3), k33StatNum q = 18 := by decide

private def k33StepNum (p q : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) : ℕ :=
  if (completeBipartiteGraph (Fin 3) (Fin 3)).Adj p.1 q.1 ∧ q.2 = k33Partner p.1 q.1 then 1
  else 0

/-- Stationary probability mass function on `(Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)` for the
`K_{3,3}` bipartite-matching coupling (`1/9` on forward left / backward right cycles, `1/18` on
backward left / forward right cycles). -/
noncomputable def k33MatchingPMF : PMF ((Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) :=
  PMF.ofFintype (fun q ↦ (k33StatNum q : ℝ≥0∞) * ((18 : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [← Finset.sum_mul, ← Nat.cast_sum, k33StatNum_sum,
      ENNReal.mul_inv_cancel (by norm_num) (ENNReal.natCast_ne_top _)])

theorem k33MatchingPMF_def :
    k33MatchingPMF =
      PMF.ofFintype (fun q ↦ (k33StatNum q : ℝ≥0∞) * ((18 : ℕ) : ℝ≥0∞)⁻¹) (by
        rw [← Finset.sum_mul, ← Nat.cast_sum, k33StatNum_sum,
          ENNReal.mul_inv_cancel (by norm_num) (ENNReal.natCast_ne_top _)]) := by rfl

@[simp]
theorem k33MatchingPMF_apply (q : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) :
    k33MatchingPMF q = (k33StatNum q : ℝ≥0∞) * ((18 : ℕ) : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ q

/-- Stationary probability measure on `(Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)` for the `K_{3,3}`
bipartite-matching coupling (`1/9` on forward left / backward right cycles, `1/18` on backward
left / forward right cycles). -/
noncomputable def k33MatchingMeasure : Measure ((Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) :=
  k33MatchingPMF.toMeasure

theorem k33MatchingMeasure_def :
    k33MatchingMeasure = k33MatchingPMF.toMeasure := by rfl

instance instIsProbabilityMeasureK33MatchingMeasure :
    IsProbabilityMeasure k33MatchingMeasure := by
  rw [k33MatchingMeasure_def]; infer_instance

/-- Bipartite-matching transition kernel on `K_{3,3}` whose choice of derangement on `N(y)`
varies with `x` (`c + 1` at `inl 0`, `c + 2` at `inl 1`). -/
noncomputable def k33MatchingKernel :
    Kernel ((Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) ((Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) :=
  Kernel.ofPMF
    (bipartiteMatchingPMF (completeBipartiteGraph (Fin 3) (Fin 3)) k33_degree_pos k33Match)

theorem k33MatchingKernel_def :
    k33MatchingKernel =
      Kernel.ofPMF
        (bipartiteMatchingPMF (completeBipartiteGraph (Fin 3) (Fin 3)) k33_degree_pos
          k33Match) := by rfl

instance instIsMarkovKernelK33MatchingKernel : IsMarkovKernel k33MatchingKernel := by
  rw [k33MatchingKernel_def]; infer_instance

private theorem k33MatchingMeasure_singleton (q : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) :
    k33MatchingMeasure {q} = (k33StatNum q : ℝ≥0∞) * ((18 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [k33MatchingMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q),
    k33MatchingPMF_apply]

private theorem k33MatchingKernel_singleton {p q : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)}
    (hp : p ∈ (forbiddenGen (completeBipartiteGraph (Fin 3) (Fin 3)) 0)ᶜ) :
    k33MatchingKernel p {q} = (k33StepNum p q : ℝ≥0∞) * ((3 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [k33MatchingKernel_def, Kernel.ofPMF_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q),
    bipartiteMatchingPMF_apply_pair_of_mem _ k33_degree_pos k33Match hp q.1 q.2]
  dsimp only [k33StepNum]
  simp only [k33Match_apply]
  by_cases hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj p.1 q.1
  · rw [dite_eq_left_of_eq_true (eq_true hadj)]
    by_cases hy : k33Partner p.1 q.1 = q.2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hadj, hy.symm⟩ h,
        isSRGWith_completeBipartiteFin3.regular p.1]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hy]
      simp
  · rw [dite_eq_right_of_eq_false (eq_false hadj),
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hadj]
    simp

/-- **Remark 8.14 (minimum-entropy matching UAC on `K_{3,3}`)**: `(k33MatchingMeasure,
k33MatchingKernel)` is a minimum-entropy uniform avoidance coupling of simple random walks on
`K_{3,3}`. -/
theorem isMinEntropyUniformSRWAvoidanceCoupling_k33Matching :
    IsMinEntropyUniformSRWAvoidanceCoupling (completeBipartiteGraph (Fin 3) (Fin 3))
      k33_degree_pos k33MatchingMeasure k33MatchingKernel := by
  let S : Set ((Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) :=
    (forbiddenGen (completeBipartiteGraph (Fin 3) (Fin 3)) 0)ᶜ
  have hp_mem : ∀ x y : Fin 3 ⊕ Fin 3, k33StatNum (x, y) ≠ 0 →
      x ≠ y ∧ ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y := by decide
  have hsum : ∀ q : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3),
      ∑ p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3), k33StatNum p * k33StepNum p q =
        3 * k33StatNum q := by decide
  have hsupp : ∀ q, k33MatchingMeasure {q} ≠ 0 → q ∈ S := fun q hq ↦ by
    rw [k33MatchingMeasure_singleton] at hq
    have hnum : k33StatNum q ≠ 0 := fun h0 ↦ hq (by simp [h0])
    rcases q with ⟨x, y⟩
    rw [Set.mem_compl_iff, mem_forbiddenGen_zero_iff, not_or]
    exact hp_mem x y hnum
  have hinv : k33MatchingKernel.Invariant k33MatchingMeasure := by
    rw [Kernel.invariant_iff_singleton]
    intro q
    rw [tsum_fintype, k33MatchingMeasure_singleton]
    have hterm : ∀ p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3),
        k33MatchingMeasure {p} * k33MatchingKernel p {q} =
          ((k33StatNum p * k33StepNum p q : ℕ) : ℝ≥0∞) * ((18 * 3 : ℕ) : ℝ≥0∞)⁻¹ := fun p ↦ by
      by_cases hp : p ∈ S
      · rw [k33MatchingMeasure_singleton, k33MatchingKernel_singleton hp, Nat.cast_mul,
          Nat.cast_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        ring
      · have hp0 : k33StatNum p = 0 := by
          by_contra hnz
          rcases p with ⟨x, y⟩
          apply hp; rw [Set.mem_compl_iff, mem_forbiddenGen_zero_iff, not_or]
          exact hp_mem x y hnz
        rw [k33MatchingMeasure_singleton, hp0]; simp
    simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum]
    rw [hsum q, Nat.cast_mul, Nat.cast_ofNat,
      show ((18 * 3 : ℕ) : ℝ≥0∞) = (3 : ℝ≥0∞) * (18 : ℝ≥0∞) by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_comm (3 : ℝ≥0∞) (k33StatNum q : ℝ≥0∞), mul_assoc, ← mul_assoc (3 : ℝ≥0∞),
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    simp
  exact isMinEntropyUniformSRWAvoidanceCoupling_of_bipartiteMatching
    (completeBipartiteGraph (Fin 3) (Fin 3)) k33_degree_pos
    (fun q hq ↦ by simpa [S, mem_forbiddenGen_zero_iff, not_or] using hq)
    (fun q _ ↦ by
      rw [isSRGWith_completeBipartiteFin3.regular q.1,
        isSRGWith_completeBipartiteFin3.regular q.2])
    k33Match k33MatchingMeasure inferInstance hinv hsupp

/-- **Remark 8.14 (non-super-Markovian matching UAC)**: the bipartite-matching coupling
`(k33MatchingMeasure, k33MatchingKernel)` on `K_{3,3}` is not a super-Markovian avoidance
coupling for any turn-based step kernels `f, g`. -/
theorem not_isSRWSuperMarkovianAvoidanceCoupling_k33Matching
    (f g : Kernel ((Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) (Fin 3 ⊕ Fin 3))
    [IsMarkovKernel g] :
    ¬ IsSRWSuperMarkovianAvoidanceCoupling (completeBipartiteGraph (Fin 3) (Fin 3)) k33_degree_pos
        (markovChainLaw k33MatchingMeasure k33MatchingKernel) f g fstCoord sndCoord := by
  intro hsm
  rw [isSRWSuperMarkovianAvoidanceCoupling_iff, isSuperMarkovianAvoidanceCoupling_iff,
    isSuperMarkovianCoupling_def] at hsm
  have hpair_eq := hsm.1.2.2 0
  let P := markovChainLaw k33MatchingMeasure k33MatchingKernel
  let w02 : Fin 1 → (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) := fun _ ↦ (Sum.inl 0, Sum.inl 2)
  let w12 : Fin 1 → (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) := fun _ ↦ (Sum.inl 1, Sum.inl 2)
  have hmem02 : (Sum.inl 0, Sum.inl 2) ∈
      (forbiddenGen (completeBipartiteGraph (Fin 3) (Fin 3)) 0)ᶜ := by
    rw [Set.mem_compl_iff, mem_forbiddenGen_zero_iff, not_or]; decide
  have hmem12 : (Sum.inl 1, Sum.inl 2) ∈
      (forbiddenGen (completeBipartiteGraph (Fin 3) (Fin 3)) 0)ᶜ := by
    rw [Set.mem_compl_iff, mem_forbiddenGen_zero_iff, not_or]; decide
  have hlhs_eval : ∀ (w : Fin 1 → (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3))
      (x' y' : Fin 3 ⊕ Fin 3),
      (P.map fun ω ↦ (((fun i : Fin 1 ↦ (fstCoord i ω, sndCoord i ω)), fstCoord 1 ω),
          sndCoord 1 ω)) {((w, x'), y')} =
        k33MatchingMeasure {w 0} * k33MatchingKernel (w 0) {(x', y')} := fun w x' y' ↦ by
    have hpre : P.map (fun ω ↦ (((fun i : Fin 1 ↦ (fstCoord i ω, sndCoord i ω)), fstCoord 1 ω),
          sndCoord 1 ω)) {((w, x'), y')} =
        P.map (fun ω ↦ ((fun i : Fin 1 ↦ ω i), ω 1)) {(w, (x', y'))} := by
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
        Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
      congr 1; ext ω; simp [Prod.ext_iff, and_assoc, fstCoord_apply, sndCoord_apply]
    rw [hpre]
    dsimp only [P]
    rw [markovChainLaw_map_prefix_succ_eq_compProd k33MatchingMeasure k33MatchingKernel 0,
      show ({(w, (x', y'))} : Set ((Fin 1 → _) × _)) = {w} ×ˢ {(x', y')} by
        ext p; simp [Prod.ext_iff],
      Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_singleton, Kernel.comap_apply, Fin.last_zero, mul_comm]
    have hpref : (markovChainLaw k33MatchingMeasure k33MatchingKernel).map
        (fun ω (i : Fin 1) ↦ ω i) {w} = k33MatchingMeasure {w 0} := by
      rw [markovChainLaw_map_prefix_apply_singleton k33MatchingMeasure k33MatchingKernel 0 w]
      simp
    rw [hpref]
  have hrhs_eval : ∀ (w : Fin 1 → (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3))
      (x' y' : Fin 3 ⊕ Fin 3),
      (P.map (fun ω ↦ ((fun i : Fin 1 ↦ (fstCoord i ω, sndCoord i ω)), fstCoord 1 ω)) ⊗ₘ
          g.comap (fun q : (Fin 1 → _) × _ ↦ (q.2, (q.1 (Fin.last 0)).2)) (by fun_prop))
          {((w, x'), y')} =
        P.map (fun ω ↦ ((fun i : Fin 1 ↦ (fstCoord i ω, sndCoord i ω)), fstCoord 1 ω))
          {(w, x')} * g (x', (w 0).2) {y'} := fun w x' y' ↦ by
    rw [show ({((w, x'), y')} : Set (((Fin 1 → _) × _) × _)) = {(w, x')} ×ˢ {y'} by
        ext p; simp [Prod.ext_iff],
      Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_singleton, Kernel.comap_apply, Fin.last_zero, mul_comm]
  have hg_nz : g (Sum.inr 0, Sum.inl 2) {Sum.inr 1} ≠ 0 := by
    have h02 := congrArg (fun m : Measure _ ↦ m {((w02, Sum.inr 0), Sum.inr 1)}) hpair_eq
    rw [hlhs_eval, hrhs_eval] at h02
    have hnz : k33MatchingMeasure {w02 0} *
        k33MatchingKernel (w02 0) {(Sum.inr 0, Sum.inr 1)} ≠ 0 := by
      rw [show w02 0 = (Sum.inl 0, Sum.inl 2) from rfl, k33MatchingMeasure_singleton,
        k33MatchingKernel_singleton hmem02]
      have hst : k33StatNum (Sum.inl 0, Sum.inl 2) = 1 := by decide
      have hsp : k33StepNum (Sum.inl 0, Sum.inl 2) (Sum.inr 0, Sum.inr 1) = 1 := by decide
      rw [hst, hsp]; simp
    rw [h02] at hnz
    exact (mul_ne_zero_iff.mp hnz).2
  have h12_eq := congrArg (fun m : Measure _ ↦ m {((w12, Sum.inr 0), Sum.inr 1)}) hpair_eq
  rw [hlhs_eval, hrhs_eval] at h12_eq
  have hlhs_zero : k33MatchingMeasure {w12 0} *
      k33MatchingKernel (w12 0) {(Sum.inr 0, Sum.inr 1)} = 0 := by
    rw [show w12 0 = (Sum.inl 1, Sum.inl 2) from rfl, k33MatchingKernel_singleton hmem12,
      show k33StepNum (Sum.inl 1, Sum.inl 2) (Sum.inr 0, Sum.inr 1) = 0 by decide]
    simp
  have hle_fst : k33MatchingMeasure {w12 0} *
      k33MatchingKernel (w12 0) {(Sum.inr 0, Sum.inr 2)} ≤
      P.map (fun ω ↦ ((fun i : Fin 1 ↦ (fstCoord i ω, sndCoord i ω)), fstCoord 1 ω))
        {(w12, Sum.inr 0)} := by
    rw [← hlhs_eval w12 (Sum.inr 0) (Sum.inr 2),
      Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff] at hω ⊢
    exact ⟨hω.1.1, hω.1.2⟩
  have hfst_nz :
      P.map (fun ω ↦ ((fun i : Fin 1 ↦ (fstCoord i ω, sndCoord i ω)), fstCoord 1 ω))
        {(w12, Sum.inr 0)} ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr ?_) hle_fst)
    rw [show w12 0 = (Sum.inl 1, Sum.inl 2) from rfl, k33MatchingMeasure_singleton,
      k33MatchingKernel_singleton hmem12,
      show k33StatNum (Sum.inl 1, Sum.inl 2) = 2 by decide,
      show k33StepNum (Sum.inl 1, Sum.inl 2) (Sum.inr 0, Sum.inr 2) = 1 by decide]
    simp
  rw [hlhs_zero, eq_comm, mul_eq_zero] at h12_eq
  exact h12_eq.elim hfst_nz hg_nz

end Remark814Counterexample

end Papers.arxiv_1610_03418
