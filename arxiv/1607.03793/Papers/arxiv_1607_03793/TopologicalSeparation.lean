module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, "Emergence of the giant
   weak-component in directed random graphs with arbitrary degree distributions",
   arXiv:1607.03793, https://arxiv.org/abs/1607.03793v1, DOI:
   https://doi.org/10.1103/PhysRevE.94.012315. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_1607_03793.WeakComponent

/-!
# Topological Separation Between Directed Weak Components and Undirected Components

Formalization under standard Lean axioms of the Figure 1 topological separation example
(`GWC.tex`, lines 112-121, `fig:ex1`) of Ivan Kryven, *Emergence of the giant
weak-component in directed random graphs with arbitrary degree distributions*
(`arXiv:1607.03793v1`, Physical Review E 94, 012315, 2016).

Every finite directed graph realizing the edge-balanced degree distribution
`u(1, 0) = 2 / 3`, `u(0, 2) = 1 / 3` decomposes exclusively into weak components of size
`3` (and hence has `W(z) = z ^ 3` and `giantWeakFraction = 0`), whereas finite undirected
graphs realizing the induced total-degree distribution `d(1) = 2 / 3`, `d(2) = 1 / 3` can
contain connected components of arbitrarily large cardinality.

## Main declarations

- `Papers.arxiv_1607_03793.fig1DirectedPMF`, `hasSecondMoments_fig1DirectedPMF`,
  `meanDegree_fig1DirectedPMF`, `isEdgeBalanced_fig1DirectedPMF`: bivariate degree
  distribution supported on `(1, 0)` and `(0, 2)` and its exact moment parameters.
- `Papers.arxiv_1607_03793.weakInPGF_fig1DirectedPMF`,
  `weakOutPGF_fig1DirectedPMF`, `weakPGF_fig1DirectedPMF`,
  `giantWeakFraction_fig1DirectedPMF`: exact closed-form weak-component generating
  functions `W_in(z) = z`, `W_out(z) = z ^ 2`, `W(z) = z ^ 3` on `[0, 1]`.
- `Papers.arxiv_1607_03793.fig1Digraph`, `digraphDegreePMF_fig1Digraph`,
  `wcc_card_eq_three_of_fig1_degrees`: explicit 3-vertex directed graph realization and
  proof that every weak component in any finite realization has cardinality `3`.
- `Papers.arxiv_1607_03793.undirectedDegreePMF_fig1DirectedPMF_one`,
  `undirectedDegreePMF_fig1DirectedPMF_two`, `fig1UndirectedGraph`,
  `fig1UndirectedGraph_spec`, `exists_simpleGraph_fig1_unbounded_component`: induced
  total-degree distribution `(2 / 3, 1 / 3)` and explicit undirected realizations on
  `6 * m` vertices with a connected component of cardinality `2 * m + 2`.

## Source correspondence

- `GWC.tex` lines 112-121 (`fig:ex1`): contrast between directed graphs with degree
  distribution `u(1, 0) = 2 / 3`, `u(0, 2) = 1 / 3` and undirected graphs with induced
  degree distribution `d(1) = 2 / 3`, `d(2) = 1 / 3`.
-/

public section

namespace Papers.arxiv_1607_03793

open scoped ENNReal NNReal

/-! ### Bivariate Degree Distribution of Figure 1 -/

/-- Bivariate degree distribution supported on `(1, 0)` with mass `2 / 3` and `(0, 2)`
with mass `1 / 3`. -/
noncomputable def fig1DirectedPMF : PMF (ℕ × ℕ) :=
  twoPointPMF (1, 0) (0, 2) (by decide) (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)

theorem probMass_fig1DirectedPMF_one_zero : probMass fig1DirectedPMF 1 0 = 2 / 3 := by
  simp [fig1DirectedPMF, probMass_twoPointPMF]

theorem probMass_fig1DirectedPMF_zero_two : probMass fig1DirectedPMF 0 2 = 1 / 3 := by
  simp [fig1DirectedPMF, probMass_twoPointPMF]

theorem probMass_fig1DirectedPMF_of_ne {n k : ℕ} (h1 : (n, k) ≠ (1, 0))
    (h2 : (n, k) ≠ (0, 2)) : probMass fig1DirectedPMF n k = 0 := by
  simp [fig1DirectedPMF, probMass_twoPointPMF, h1, h2]

theorem hasSecondMoments_fig1DirectedPMF : HasSecondMoments fig1DirectedPMF :=
  hasSecondMoments_of_finite_support (twoPointPMF_support_finite _ _ _ _ _ _ _ _)

theorem meanDegree_fig1DirectedPMF : meanDegree fig1DirectedPMF = 2 / 3 := by
  rw [meanDegree_def, fig1DirectedPMF, moment_twoPointPMF]
  norm_num

theorem isEdgeBalanced_fig1DirectedPMF : IsEdgeBalanced fig1DirectedPMF := by
  have h2 := hasSecondMoments_fig1DirectedPMF
  rw [isEdgeBalanced_iff]
  refine ⟨h2.one_zero, h2.zero_one, ?_⟩
  simp only [fig1DirectedPMF, moment_twoPointPMF]
  norm_num

theorem moment_fig1DirectedPMF_two_zero : moment fig1DirectedPMF 2 0 = 2 / 3 := by
  rw [fig1DirectedPMF, moment_twoPointPMF]
  norm_num

theorem moment_fig1DirectedPMF_zero_two : moment fig1DirectedPMF 0 2 = 4 / 3 := by
  rw [fig1DirectedPMF, moment_twoPointPMF]
  norm_num

theorem moment_fig1DirectedPMF_one_one : moment fig1DirectedPMF 1 1 = 0 := by
  rw [fig1DirectedPMF, moment_twoPointPMF]
  norm_num

theorem weakCriterionParam_fig1DirectedPMF : weakCriterionParam fig1DirectedPMF = -4 / 9 := by
  rw [weakCriterionParam_def, meanDegree_fig1DirectedPMF, moment_fig1DirectedPMF_one_one,
    moment_fig1DirectedPMF_zero_two, moment_fig1DirectedPMF_two_zero]
  norm_num

theorem weakNumeratorOut_fig1DirectedPMF : weakNumeratorOut fig1DirectedPMF = 8 / 9 := by
  rw [weakNumeratorOut_def, isEdgeBalanced_fig1DirectedPMF.moment_zero_one_eq,
    ← meanDegree_def, meanDegree_fig1DirectedPMF, moment_fig1DirectedPMF_one_one,
    moment_fig1DirectedPMF_zero_two]
  norm_num

theorem weakNumeratorIn_fig1DirectedPMF : weakNumeratorIn fig1DirectedPMF = 4 / 9 := by
  rw [weakNumeratorIn_def, isEdgeBalanced_fig1DirectedPMF.moment_zero_one_eq,
    ← meanDegree_def, meanDegree_fig1DirectedPMF, moment_fig1DirectedPMF_one_one,
    moment_fig1DirectedPMF_two_zero]
  norm_num

theorem branchingSpectralRadius_fig1DirectedPMF :
    branchingSpectralRadius fig1DirectedPMF = 0 := by
  rw [branchingSpectralRadius_def, meanDegree_fig1DirectedPMF, moment_fig1DirectedPMF_one_one,
    moment_fig1DirectedPMF_zero_two, moment_fig1DirectedPMF_two_zero]
  norm_num

/-- Exact bivariate generating function `U(z, w) = 2 / 3 * z + 1 / 3 * w ^ 2` for Figure 1. -/
theorem bivariatePGF_fig1DirectedPMF (z w : ℝ) :
    bivariatePGF fig1DirectedPMF z w = 2 / 3 * z + 1 / 3 * w ^ 2 := by
  rw [fig1DirectedPMF, bivariatePGF_twoPointPMF]
  ring

/-- Excess in-degree generating function `U_in(z, w) = 1` for Figure 1. -/
theorem inBiasedPGF_fig1DirectedPMF (z w : ℝ) :
    inBiasedPGF fig1DirectedPMF z w = 1 := by
  rw [inBiasedPGF_apply]
  have h0 : ∀ p : ℕ × ℕ, p ≠ (0, 0) →
      ((p.1 + 1 : ℕ) : ℝ) * probMass fig1DirectedPMF (p.1 + 1) p.2 * z ^ p.1 * w ^ p.2 = 0 := by
    rintro ⟨n, k⟩ hp
    have hne1 : (n + 1, k) ≠ (1, 0) := by intro h; exact hp (by simpa using h)
    have hne2 : (n + 1, k) ≠ (0, 2) := by simp
    rw [probMass_fig1DirectedPMF_of_ne hne1 hne2]
    ring
  rw [tsum_eq_single (0, 0) h0, ← meanDegree_def, meanDegree_fig1DirectedPMF,
    probMass_fig1DirectedPMF_one_zero]
  norm_num

/-- Excess out-degree generating function `U_out(z, w) = w` for Figure 1. -/
theorem outBiasedPGF_fig1DirectedPMF (z w : ℝ) :
    outBiasedPGF fig1DirectedPMF z w = w := by
  rw [outBiasedPGF_apply]
  have h0 : ∀ p : ℕ × ℕ, p ≠ (0, 1) →
      ((p.2 + 1 : ℕ) : ℝ) * probMass fig1DirectedPMF p.1 (p.2 + 1) * z ^ p.1 * w ^ p.2 = 0 := by
    rintro ⟨n, k⟩ hp
    have hne1 : (n, k + 1) ≠ (1, 0) := by simp
    have hne2 : (n, k + 1) ≠ (0, 2) := by intro h; exact hp (by simpa using h)
    rw [probMass_fig1DirectedPMF_of_ne hne1 hne2]
    ring
  rw [tsum_eq_single (0, 1) h0, isEdgeBalanced_fig1DirectedPMF.moment_zero_one_eq,
    meanDegree_fig1DirectedPMF, probMass_fig1DirectedPMF_zero_two]
  simp only [pow_zero, pow_one]
  ring

theorem weakInPGF_fig1DirectedPMF {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    weakInPGF fig1DirectedPMF z = z := by
  have hd : ∀ d : ℕ, weakInPGFDepth fig1DirectedPMF (d + 1) z = z := fun d ↦ by
    rw [weakInPGFDepth_succ, inBiasedPGF_fig1DirectedPMF, mul_one]
  have hbdd : BddAbove (Set.range fun d ↦ weakInPGFDepth fig1DirectedPMF d z) := by
    refine ⟨z, ?_⟩
    rintro _ ⟨_ | d, rfl⟩
    · dsimp only; rw [weakInPGFDepth_zero]; exact hz.1
    · dsimp only; rw [hd d]
  rw [weakInPGF_apply]
  refine le_antisymm (ciSup_le fun d ↦ ?_) ?_
  · cases d with
    | zero => rw [weakInPGFDepth_zero]; exact hz.1
    | succ d => rw [hd d]
  · have h1 : weakInPGFDepth fig1DirectedPMF 1 z = z := hd 0
    conv_lhs => rw [← h1]
    exact le_ciSup hbdd 1

theorem weakOutPGF_fig1DirectedPMF (z : ℝ) :
    weakOutPGF fig1DirectedPMF z = z ^ 2 := by
  have hd1 : weakOutPGFDepth fig1DirectedPMF 1 z = 0 := by
    rw [weakOutPGFDepth_succ, outBiasedPGF_fig1DirectedPMF, weakInPGFDepth_zero, mul_zero]
  have hd2 : ∀ d : ℕ, weakOutPGFDepth fig1DirectedPMF (d + 2) z = z ^ 2 := fun d ↦ by
    rw [weakOutPGFDepth_succ, outBiasedPGF_fig1DirectedPMF, weakInPGFDepth_succ,
      inBiasedPGF_fig1DirectedPMF, mul_one, sq]
  have hle : ∀ d : ℕ, weakOutPGFDepth fig1DirectedPMF d z ≤ z ^ 2 := by
    rintro (_ | _ | d)
    · rw [weakOutPGFDepth_zero]; exact sq_nonneg z
    · rw [hd1]; exact sq_nonneg z
    · rw [hd2]
  rw [weakOutPGF_apply]
  refine le_antisymm (ciSup_le hle) ?_
  have h2 : weakOutPGFDepth fig1DirectedPMF 2 z = z ^ 2 := hd2 0
  conv_lhs => rw [← h2]
  exact le_ciSup ⟨z ^ 2, by rintro _ ⟨d, rfl⟩; exact hle d⟩ 2

theorem weakPGF_fig1DirectedPMF {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    weakPGF fig1DirectedPMF z = z ^ 3 := by
  rw [weakPGF_apply, bivariatePGF_fig1DirectedPMF, weakOutPGF_fig1DirectedPMF z,
    weakInPGF_fig1DirectedPMF hz]
  ring

theorem giantWeakFraction_fig1DirectedPMF : giantWeakFraction fig1DirectedPMF = 0 := by
  rw [giantWeakFraction_def, weakPGF_fig1DirectedPMF ⟨zero_le_one, le_rfl⟩]
  norm_num

/-! ### Bounded Weak Components in Directed Realizations -/

/-- Explicit 3-vertex directed graph `0 → 1, 0 → 2` realizing `fig1DirectedPMF`. -/
def fig1Digraph : Digraph (Fin 3) :=
  ⟨fun u v ↦ u = 0 ∧ (v = 1 ∨ v = 2)⟩

/-- The empirical bivariate degree law of `fig1Digraph` equals `fig1DirectedPMF`. -/
theorem digraphDegreePMF_fig1Digraph : digraphDegreePMF fig1Digraph = fig1DirectedPMF := by
  refine pmf_ext_probMass fun n k ↦ ?_
  have hin0 : fig1Digraph.inDegree 0 = 0 :=
    Digraph.inDegree_eq_zero_iff.mpr fun u hu ↦ by
      rcases hu.2 with h | h <;> exact absurd h (by decide)
  have hin1 : fig1Digraph.inDegree 1 = 1 := by
    have hs : fig1Digraph.inNeighborSet 1 = {0} := by
      ext u
      rw [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
      dsimp [fig1Digraph]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Or.inl rfl⟩⟩
    rw [Digraph.inDegree_eq_ncard, hs, Set.ncard_singleton]
  have hin2 : fig1Digraph.inDegree 2 = 1 := by
    have hs : fig1Digraph.inNeighborSet 2 = {0} := by
      ext u
      rw [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
      dsimp [fig1Digraph]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Or.inr rfl⟩⟩
    rw [Digraph.inDegree_eq_ncard, hs, Set.ncard_singleton]
  have hout0 : fig1Digraph.outDegree 0 = 2 := by
    have hs : fig1Digraph.outNeighborSet 0 = {1, 2} := by
      ext v
      rw [Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      dsimp [fig1Digraph]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩
    rw [Digraph.outDegree_eq_ncard, hs, Set.ncard_pair (by decide)]
  have hout1 : fig1Digraph.outDegree 1 = 0 :=
    Digraph.outDegree_eq_zero_iff.mpr fun w hw ↦ absurd hw.1 (by decide)
  have hout2 : fig1Digraph.outDegree 2 = 0 :=
    Digraph.outDegree_eq_zero_iff.mpr fun w hw ↦ absurd hw.1 (by decide)
  rw [probMass_digraphDegreePMF, Fin.sum_univ_three, hin0, hin1, hin2, hout0, hout1, hout2,
    fig1DirectedPMF, probMass_twoPointPMF, Fintype.card_fin]
  rcases eq_or_ne (n, k) (1, 0) with h1 | h1
  · cases h1; norm_num
  · rcases eq_or_ne (n, k) (0, 2) with h2 | h2
    · cases h2; norm_num
    · have h1' : ¬ (1 = n ∧ 0 = k) := fun ⟨ha, hb⟩ ↦ h1 (Prod.ext ha.symm hb.symm)
      have h2' : ¬ (0 = n ∧ 2 = k) := fun ⟨ha, hb⟩ ↦ h2 (Prod.ext ha.symm hb.symm)
      simp [h1, h2, h1', h2']

/-- In any finite directed graph whose vertices all have degree pair `(1, 0)` or `(0, 2)`,
every weak component has cardinality `3`. -/
theorem wcc_card_eq_three_of_fig1_degrees {V : Type*} [Fintype V] {D : Digraph V}
    (hdeg : ∀ v : V,
      (D.inDegree v = 1 ∧ D.outDegree v = 0) ∨ (D.inDegree v = 0 ∧ D.outDegree v = 2))
    (C : D.WCC) : C.finset.card = 3 := by
  classical
  have hsource : ∀ u : V, D.inDegree u = 0 ∧ D.outDegree u = 2 → (D.toWCC u).finset.card = 3 := by
    intro u ⟨hu_in, hu_out⟩
    have hcard : (D.outNeighborSet u).toFinset.card = 2 := by
      rw [← Set.ncard_eq_toFinset_card', ← Digraph.outDegree_eq_ncard, hu_out]
    rcases Finset.card_eq_two.mp hcard with ⟨w₁, w₂, hw_ne, hw_eq⟩
    have hadj_iff : ∀ x, D.Adj u x ↔ x = w₁ ∨ x = w₂ := fun x ↦ by
      have hx : x ∈ (D.outNeighborSet u).toFinset ↔ x ∈ ({w₁, w₂} : Finset V) := by rw [hw_eq]
      simpa only [Set.mem_toFinset, Digraph.mem_outNeighborSet_iff, Finset.mem_insert,
        Finset.mem_singleton] using hx
    have hw₁_adj : D.Adj u w₁ := (hadj_iff w₁).mpr (Or.inl rfl)
    have hw₂_adj : D.Adj u w₂ := (hadj_iff w₂).mpr (Or.inr rfl)
    have hw₁_deg : D.inDegree w₁ = 1 ∧ D.outDegree w₁ = 0 := by
      rcases hdeg w₁ with h | h
      · exact h
      · exact False.elim (by linarith [Digraph.inDegree_pos_iff.mpr ⟨u, hw₁_adj⟩, h.1])
    have hw₂_deg : D.inDegree w₂ = 1 ∧ D.outDegree w₂ = 0 := by
      rcases hdeg w₂ with h | h
      · exact h
      · exact False.elim (by linarith [Digraph.inDegree_pos_iff.mpr ⟨u, hw₂_adj⟩, h.1])
    have hin_uniq : ∀ w, D.inDegree w = 1 → D.Adj u w → ∀ y, D.Adj y w → y = u := by
      intro w hwin huw y hyw
      have hc : (D.inNeighborSet w).toFinset.card = 1 := by
        rw [← Set.ncard_eq_toFinset_card', ← Digraph.inDegree_eq_ncard, hwin]
      rcases Finset.card_eq_one.mp hc with ⟨z, hz⟩
      have hu_mem : u ∈ ({z} : Finset V) := hz ▸ Set.mem_toFinset.mpr huw
      have hy_mem : y ∈ ({z} : Finset V) := hz ▸ Set.mem_toFinset.mpr hyw
      simp only [Finset.mem_singleton] at hu_mem hy_mem
      exact hy_mem.trans hu_mem.symm
    have hu_ne_w₁ : u ≠ w₁ := fun h ↦ by subst h; linarith [hw₁_deg.1]
    have hu_ne_w₂ : u ≠ w₂ := fun h ↦ by subst h; linarith [hw₂_deg.1]
    let S : Finset V := {u, w₁, w₂}
    have hclosed : ∀ a ∈ S, ∀ b, D.toSimpleGraphInclusive.Adj a b → b ∈ S := by
      intro a ha b hab
      have hab' : D.Adj a b ∨ D.Adj b a :=
        ((SimpleGraph.fromRel_adj D.Adj a b).mp hab).2
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases hab' with hdir | hrev
      · rcases ha with h | h | h
        · rw [h] at hdir; exact Or.inr ((hadj_iff b).mp hdir)
        · rw [h] at hdir; exact False.elim (Digraph.outDegree_eq_zero_iff.mp hw₁_deg.2 b hdir)
        · rw [h] at hdir; exact False.elim (Digraph.outDegree_eq_zero_iff.mp hw₂_deg.2 b hdir)
      · rcases ha with h | h | h
        · rw [h] at hrev; exact False.elim (Digraph.inDegree_eq_zero_iff.mp hu_in b hrev)
        · rw [h] at hrev; exact Or.inl (hin_uniq w₁ hw₁_deg.1 hw₁_adj b hrev)
        · rw [h] at hrev; exact Or.inl (hin_uniq w₂ hw₂_deg.1 hw₂_adj b hrev)
    have hreach_closed : ∀ {a b : V}, D.toSimpleGraphInclusive.Reachable a b →
        a ∈ S → b ∈ S := by
      intro a b hab
      rcases hab with ⟨p⟩
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun ha ↦ ih (hclosed _ ha _ h)
    have hfin_eq : (D.toWCC u).finset = S := by
      ext x
      rw [Digraph.WCC.mem_finset, eq_comm, Digraph.toWCC_eq_iff_reachable]
      constructor
      · intro hreach
        exact hreach_closed hreach (by simp [S])
      · simp only [S, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h)
        · rw [h]
        · rw [h]; exact Digraph.toWCC_eq_iff_reachable.mp (Digraph.toWCC_eq_of_adj hw₁_adj)
        · rw [h]; exact Digraph.toWCC_eq_iff_reachable.mp (Digraph.toWCC_eq_of_adj hw₂_adj)
    rw [hfin_eq, Finset.card_insert_of_notMem (by simp [hu_ne_w₁, hu_ne_w₂]),
      Finset.card_pair hw_ne]
  rcases D.toWCC_surjective C with ⟨v, rfl⟩
  rcases hdeg v with hv | hv
  · rcases Digraph.inDegree_pos_iff.mp (by omega : 0 < D.inDegree v) with ⟨u, huv⟩
    rw [← Digraph.toWCC_eq_of_adj huv]
    refine hsource u ?_
    rcases hdeg u with hu | hu
    · exact False.elim (Digraph.outDegree_eq_zero_iff.mp hu.2 v huv)
    · exact hu
  · exact hsource v hv

/-! ### Unbounded Connected Components in Induced Undirected Realizations -/

/-- Induced total-degree mass at degree `1` for `fig1DirectedPMF` equals `2 / 3`. -/
theorem undirectedDegreePMF_fig1DirectedPMF_one :
    (undirectedDegreePMF fig1DirectedPMF 1).toReal = 2 / 3 := by
  rw [undirectedDegreePMF_def, PMF.map_apply,
    tsum_eq_single (1, 0) fun p hp ↦ by
      split_ifs with h
      · have hne2 : p ≠ (0, 2) := by
          intro heq
          rw [heq] at h
          omega
        have h0 : probMass fig1DirectedPMF p.1 p.2 = 0 :=
          probMass_fig1DirectedPMF_of_ne hp hne2
        rw [probMass_apply] at h0
        exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right
          (fig1DirectedPMF.apply_ne_top _)
      · rfl]
  simp only [Nat.reduceAdd, ↓reduceIte, ← probMass_apply, probMass_fig1DirectedPMF_one_zero]

/-- Induced total-degree mass at degree `2` for `fig1DirectedPMF` equals `1 / 3`. -/
theorem undirectedDegreePMF_fig1DirectedPMF_two :
    (undirectedDegreePMF fig1DirectedPMF 2).toReal = 1 / 3 := by
  rw [undirectedDegreePMF_def, PMF.map_apply,
    tsum_eq_single (0, 2) fun p hp ↦ by
      split_ifs with h
      · have hne1 : p ≠ (1, 0) := by
          intro heq
          rw [heq] at h
          omega
        have h0 : probMass fig1DirectedPMF p.1 p.2 = 0 :=
          probMass_fig1DirectedPMF_of_ne hne1 hp
        rw [probMass_apply] at h0
        exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right
          (fig1DirectedPMF.apply_ne_top _)
      · rfl]
  simp only [Nat.reduceAdd, ↓reduceIte, ← probMass_apply, probMass_fig1DirectedPMF_zero_two]

/-- Explicit undirected graph on `Fin (6 * m)` consisting of a path on `2 * m + 2` vertices
and `2 * m - 1` disjoint edges, realizing degree fractions `2 / 3` at degree `1` and `1 / 3`
at degree `2` with a connected component of size `2 * m + 2`. -/
def fig1UndirectedGraph (m : ℕ) : SimpleGraph (Fin (6 * m)) where
  Adj i j :=
    (i.1 ≤ 2 * m + 1 ∧ j.1 ≤ 2 * m + 1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      (2 * m + 2 ≤ i.1 ∧ 2 * m + 2 ≤ j.1 ∧ i.1 / 2 = j.1 / 2 ∧ i ≠ j)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h2, h1, h3.symm, h4.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, h3⟩ | ⟨_, _, _, h4⟩
    · omega
    · exact h4 rfl⟩

private lemma degree_fig1UndirectedGraph {m : ℕ} (hm : 1 ≤ m)
    [DecidableRel (fig1UndirectedGraph m).Adj] (v : Fin (6 * m)) :
    (fig1UndirectedGraph m).degree v = if 1 ≤ v.1 ∧ v.1 ≤ 2 * m then 2 else 1 := by
  rw [SimpleGraph.degree]
  by_cases hv : 1 ≤ v.1 ∧ v.1 ≤ 2 * m
  · simp only [hv, and_self, ↓reduceIte]
    let u₁ : Fin (6 * m) := ⟨v.1 - 1, by omega⟩
    let u₂ : Fin (6 * m) := ⟨v.1 + 1, by omega⟩
    have hset : (fig1UndirectedGraph m).neighborFinset v = {u₁, u₂} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      simp only [fig1UndirectedGraph, Fin.ext_iff, ne_eq]
      dsimp only [u₁, u₂]
      omega
    rw [hset, Finset.card_pair (by simp [Fin.ext_iff, u₁, u₂])]
  · simp only [hv, ↓reduceIte]
    by_cases hv0 : v.1 = 0
    · let u : Fin (6 * m) := ⟨1, by omega⟩
      have hset : (fig1UndirectedGraph m).neighborFinset v = {u} := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        simp only [fig1UndirectedGraph, Fin.ext_iff, ne_eq]
        dsimp only [u]
        omega
      rw [hset, Finset.card_singleton]
    · by_cases hv1 : v.1 = 2 * m + 1
      · let u : Fin (6 * m) := ⟨2 * m, by omega⟩
        have hset : (fig1UndirectedGraph m).neighborFinset v = {u} := by
          ext w
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          simp only [fig1UndirectedGraph, Fin.ext_iff, ne_eq]
          dsimp only [u]
          omega
        rw [hset, Finset.card_singleton]
      · let u : Fin (6 * m) := ⟨if v.1 % 2 = 0 then v.1 + 1 else v.1 - 1, by
          have := v.2; split_ifs <;> omega⟩
        have hset : (fig1UndirectedGraph m).neighborFinset v = {u} := by
          ext w
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          simp only [fig1UndirectedGraph, Fin.ext_iff, ne_eq]
          dsimp only [u]
          have := v.2
          have := w.2
          split_ifs <;> omega
        rw [hset, Finset.card_singleton]

/-- For every `m ≥ 1`, `fig1UndirectedGraph m` has `4 * m` vertices of degree `1`, `2 * m`
vertices of degree `2`, and a connected component of cardinality `2 * m + 2`. -/
theorem fig1UndirectedGraph_spec {m : ℕ} (hm : 1 ≤ m)
    [DecidableRel (fig1UndirectedGraph m).Adj] :
    (Finset.univ.filter fun v : Fin (6 * m) ↦ (fig1UndirectedGraph m).degree v = 1).card =
        4 * m ∧
      (Finset.univ.filter fun v : Fin (6 * m) ↦ (fig1UndirectedGraph m).degree v = 2).card =
        2 * m ∧
      ∃ C : (fig1UndirectedGraph m).ConnectedComponent, C.supp.ncard = 2 * m + 2 := by
  have hdeg2 : (Finset.univ.filter fun v : Fin (6 * m) ↦
      (fig1UndirectedGraph m).degree v = 2) =
      Finset.univ.image (fun i : Fin (2 * m) ↦ (⟨i.1 + 1, by omega⟩ : Fin (6 * m))) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, degree_fig1UndirectedGraph hm,
      Finset.mem_image, Fin.ext_iff]
    split_ifs with hv
    · simp only [true_iff]
      refine ⟨⟨v.1 - 1, by omega⟩, ?_⟩
      dsimp only
      omega
    · simp only [Nat.reduceEqDiff, false_iff, not_exists]
      rintro ⟨i, hi⟩ h
      dsimp only at h
      exact hv ⟨by omega, by omega⟩
  have hcard2 : (Finset.univ.filter fun v : Fin (6 * m) ↦
      (fig1UndirectedGraph m).degree v = 2).card = 2 * m := by
    rw [hdeg2, Finset.card_image_of_injective _ (fun a b h ↦ by
      simp only [Fin.ext_iff] at h ⊢; omega), Finset.card_fin]
  have hpart : (Finset.univ.filter fun v : Fin (6 * m) ↦
      (fig1UndirectedGraph m).degree v = 1).card +
      (Finset.univ.filter fun v : Fin (6 * m) ↦
        (fig1UndirectedGraph m).degree v = 2).card = 6 * m := by
    have hcompl : (Finset.univ.filter fun v : Fin (6 * m) ↦
        (fig1UndirectedGraph m).degree v = 1) =
        Finset.univ \ Finset.univ.filter fun v : Fin (6 * m) ↦
          (fig1UndirectedGraph m).degree v = 2 := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        degree_fig1UndirectedGraph hm]
      split_ifs <;> simp
    rw [hcompl, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_fin]
  refine ⟨by omega, hcard2, ?_⟩
  let v₀ : Fin (6 * m) := ⟨0, by omega⟩
  refine ⟨(fig1UndirectedGraph m).connectedComponentMk v₀, ?_⟩
  have hreach_le : ∀ {a b : Fin (6 * m)}, (fig1UndirectedGraph m).Reachable a b →
      a.1 ≤ 2 * m + 1 → b.1 ≤ 2 * m + 1 := by
    intro a b hab
    rcases hab with ⟨p⟩
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro ha
      refine ih ?_
      rcases h with ⟨_, h2, _⟩ | ⟨h1, _, _, _⟩ <;> omega
  have hsupp : ((fig1UndirectedGraph m).connectedComponentMk v₀).supp =
      Set.range (fun i : Fin (2 * m + 2) ↦ (⟨i.1, by omega⟩ : Fin (6 * m))) := by
    ext w
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, eq_comm,
      SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hreach
      have hw : w.1 ≤ 2 * m + 1 := hreach_le hreach (by simp [v₀])
      exact ⟨⟨w.1, by omega⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩
      dsimp only
      induction k with
      | zero => exact SimpleGraph.Reachable.refl v₀
      | succ k ih =>
        have hstep : (fig1UndirectedGraph m).Adj
            (⟨k, by omega⟩ : Fin (6 * m)) ⟨k + 1, by omega⟩ :=
          Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inl rfl⟩
        exact (ih (by omega)).trans hstep.reachable
  rw [hsupp, Set.ncard_range_of_injective (fun a b h ↦ by
    simp only [Fin.ext_iff] at h ⊢; exact h), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Arbitrarily large connected components occur in finite undirected graphs matching the
induced `(2 / 3, 1 / 3)` degree distribution of `fig1DirectedPMF`. -/
theorem exists_simpleGraph_fig1_unbounded_component (m : ℕ) (hm : 1 ≤ m) :
    ∃ (G : SimpleGraph (Fin (6 * m))) (_ : DecidableRel G.Adj),
      (Finset.univ.filter fun v : Fin (6 * m) ↦ G.degree v = 1).card = 4 * m ∧
        (Finset.univ.filter fun v : Fin (6 * m) ↦ G.degree v = 2).card = 2 * m ∧
        ∃ C : G.ConnectedComponent, C.supp.ncard = 2 * m + 2 := by
  classical
  exact ⟨fig1UndirectedGraph m, inferInstance, fig1UndirectedGraph_spec hm⟩

end Papers.arxiv_1607_03793
