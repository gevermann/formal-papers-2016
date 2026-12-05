module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Saptarshi Bej, "Coloring Sums of
   Extensions of Certain Graphs", arXiv:1602.03735 (v1), https://arxiv.org/abs/1602.03735.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Degree-Extensions and Chromatic Sums

This module defines complete and incomplete degree-extensions of finite simple graphs, the
$\chi'$-chromatic sum and $\chi^+$-chromatic sum, and their extremal values over complete
degree-extensions, together with equivalence, matching, bipartition, and lower-bound lemmas.

## Main declarations

- `Papers.arxiv_1602_03735.IsCompleteDegreeExtension`,
  `Papers.arxiv_1602_03735.HasCompleteDegreeExtension`: complete degree-extension $G^x_c = G + M$
  for even order $n \ge 2$ and a perfect matching $M$ in $G^c$.
- `Papers.arxiv_1602_03735.IsIncompleteDegreeExtension`,
  `Papers.arxiv_1602_03735.HasIncompleteDegreeExtension`: incomplete degree-extension $G^x_{ic}$
  for odd order $n \ge 3$ and a perfect matching in $(G - u)^c$ where $d_G(u) = \Delta(G)$.
- `Papers.arxiv_1602_03735.coloringSum`, `Papers.arxiv_1602_03735.minChromaticSum`,
  `Papers.arxiv_1602_03735.maxChromaticSum`: color sum $\omega(\mathcal{S})$,
  $\chi'(G)$, and $\chi^+(G)$.
- `Papers.arxiv_1602_03735.extMinChromaticSum`,
  `Papers.arxiv_1602_03735.extMaxChromaticSum`: $\chi'(G^x_c)$ and $\chi^+(G^x_c)$.
- `Papers.arxiv_1602_03735.three_mul_card_div_two_le_extMinChromaticSum`: universal lower bound
  $\chi'(G^x_c) \ge 3n/2$ via $1$-factor independent-set bounds.

## Source correspondence

- `main.tex` (`arXiv:1602.03735v1`):
  - Definition 2.1 (`main.tex:56-59`)
  - Definitions 3.1 and 3.2 (`main.tex:94-99`)
  - Definitions 3.3 and 3.4 (`main.tex:134-139`)
-/

namespace Papers.arxiv_1602_03735

open SimpleGraph

public section

/-- A graph `H` is a complete degree-extension (`G^x_c`) of `G` when `V` has even cardinality
at least `2` and `H = G ⊔ M.spanningCoe` for some perfect matching `M` of the complement `Gᶜ`. -/
def IsCompleteDegreeExtension {V : Type*} [Fintype V] (G H : SimpleGraph V) : Prop :=
  2 ≤ Fintype.card V ∧ Even (Fintype.card V) ∧
    ∃ M : (Gᶜ).Subgraph, M.IsPerfectMatching ∧ H = G ⊔ M.spanningCoe

/-- A graph `G` admits at least one complete degree-extension. -/
def HasCompleteDegreeExtension {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, IsCompleteDegreeExtension G H

/-- A graph `H` is an incomplete degree-extension (`G^x_ic`) of `G` when `V` has odd cardinality
at least `3`, `u` achieves maximum degree in `G`, and `H` is obtained by adding to `G` a perfect
matching `M` of `(G.induce ({u}ᶜ))ᶜ`. -/
def IsIncompleteDegreeExtension {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  3 ≤ Fintype.card V ∧ Odd (Fintype.card V) ∧
    ∃ u : V, G.degree u = G.maxDegree ∧
      ∃ M : ((G.induce ({u}ᶜ : Set V))ᶜ).Subgraph, M.IsPerfectMatching ∧
        H = G ⊔ M.spanningCoe.map (Function.Embedding.subtype (· ∈ ({u}ᶜ : Set V)))

/-- A graph `G` admits at least one incomplete degree-extension. -/
def HasIncompleteDegreeExtension {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ H : SimpleGraph V, IsIncompleteDegreeExtension G H

/-- The `1`-indexed color sum of a proper `k`-coloring `c : G.Coloring (Fin k)`. -/
def coloringSum {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin k)) : ℕ :=
  ∑ v : V, ((c v).val + 1)

/-- The `χ'`-chromatic sum of `G`: minimum color sum over all minimum proper colorings of `G`. -/
noncomputable def minChromaticSum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {s : ℕ | ∃ c : G.Coloring (Fin G.chromaticNumber.toNat), coloringSum c = s}

/-- The `χ^+`-chromatic sum of `G`: maximum color sum over all minimum proper colorings of `G`. -/
noncomputable def maxChromaticSum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {s : ℕ | ∃ c : G.Coloring (Fin G.chromaticNumber.toNat), coloringSum c = s}

/-- The minimum `χ'`-chromatic sum `χ'(G^x_c)` over all complete degree-extensions of `G`. -/
noncomputable def extMinChromaticSum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {s : ℕ | ∃ H : SimpleGraph V, IsCompleteDegreeExtension G H ∧ minChromaticSum H = s}

/-- The maximum `χ^+`-chromatic sum `χ^+(G^x_c)` over all complete degree-extensions of `G`. -/
noncomputable def extMaxChromaticSum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {s : ℕ | ∃ H : SimpleGraph V, IsCompleteDegreeExtension G H ∧ maxChromaticSum H = s}

/-! ### API lemmas for degree-extensions -/

theorem isCompleteDegreeExtension_def {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    IsCompleteDegreeExtension G H = (2 ≤ Fintype.card V ∧ Even (Fintype.card V) ∧
      ∃ M : (Gᶜ).Subgraph, M.IsPerfectMatching ∧ H = G ⊔ M.spanningCoe) := by
  delta IsCompleteDegreeExtension
  rfl

@[simp]
theorem isCompleteDegreeExtension_iff {V : Type*} [Fintype V] {G H : SimpleGraph V} :
    IsCompleteDegreeExtension G H ↔ 2 ≤ Fintype.card V ∧ Even (Fintype.card V) ∧
      ∃ M : (Gᶜ).Subgraph, M.IsPerfectMatching ∧ H = G ⊔ M.spanningCoe := by
  delta IsCompleteDegreeExtension
  rfl

theorem hasCompleteDegreeExtension_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasCompleteDegreeExtension G = ∃ H : SimpleGraph V, IsCompleteDegreeExtension G H := by
  delta HasCompleteDegreeExtension
  rfl

@[simp]
theorem hasCompleteDegreeExtension_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    HasCompleteDegreeExtension G ↔
      2 ≤ Fintype.card V ∧ Even (Fintype.card V) ∧
        ∃ M : (Gᶜ).Subgraph, M.IsPerfectMatching := by
  rw [hasCompleteDegreeExtension_def]
  constructor
  · rintro ⟨H, h⟩
    rcases isCompleteDegreeExtension_iff.mp h with ⟨hcard, heven, M, hM, _⟩
    exact ⟨hcard, heven, M, hM⟩
  · rintro ⟨hcard, heven, M, hM⟩
    exact ⟨G ⊔ M.spanningCoe, isCompleteDegreeExtension_iff.mpr ⟨hcard, heven, M, hM, rfl⟩⟩

theorem IsCompleteDegreeExtension.two_le_card {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (h : IsCompleteDegreeExtension G H) : 2 ≤ Fintype.card V :=
  (isCompleteDegreeExtension_iff.mp h).1

theorem IsCompleteDegreeExtension.even_card {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (h : IsCompleteDegreeExtension G H) : Even (Fintype.card V) :=
  (isCompleteDegreeExtension_iff.mp h).2.1

theorem IsCompleteDegreeExtension.le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (h : IsCompleteDegreeExtension G H) : G ≤ H := by
  rcases isCompleteDegreeExtension_iff.mp h with ⟨_, _, M, _, rfl⟩
  exact le_sup_left

theorem IsCompleteDegreeExtension.exists_perfectMatching {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (h : IsCompleteDegreeExtension G H) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  rcases isCompleteDegreeExtension_iff.mp h with ⟨_, _, M, hM, rfl⟩
  have hle : M.spanningCoe ≤ G ⊔ M.spanningCoe := le_sup_right
  exact ⟨(G ⊔ M.spanningCoe).toSubgraph M.spanningCoe hle,
    (SimpleGraph.Subgraph.IsPerfectMatching.toSubgraph_iff hle).mpr hM⟩

theorem IsCompleteDegreeExtension.two_le_chromaticNumber {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (h : IsCompleteDegreeExtension G H) : 2 ≤ H.chromaticNumber := by
  obtain ⟨M, hM⟩ := h.exists_perfectMatching
  have hcard : 2 ≤ Fintype.card V := h.two_le_card
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  obtain ⟨w, hw, _⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM) v
  exact SimpleGraph.two_le_chromaticNumber_of_adj (M.adj_sub hw)

theorem IsCompleteDegreeExtension.disjoint_matching {V : Type*}
    {G : SimpleGraph V} (M : (Gᶜ).Subgraph) : Disjoint G M.spanningCoe := by
  rw [disjoint_iff]
  ext v w
  simp only [inf_adj, bot_adj, iff_false, not_and]
  intro hG hM
  exact (M.adj_sub hM).2 hG

theorem isIncompleteDegreeExtension_def {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] :
    IsIncompleteDegreeExtension G H = (3 ≤ Fintype.card V ∧ Odd (Fintype.card V) ∧
      ∃ u : V, G.degree u = G.maxDegree ∧
        ∃ M : ((G.induce ({u}ᶜ : Set V))ᶜ).Subgraph, M.IsPerfectMatching ∧
          H = G ⊔ M.spanningCoe.map (Function.Embedding.subtype (· ∈ ({u}ᶜ : Set V)))) := by
  delta IsIncompleteDegreeExtension
  rfl

@[simp]
theorem isIncompleteDegreeExtension_iff {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] :
    IsIncompleteDegreeExtension G H ↔ 3 ≤ Fintype.card V ∧ Odd (Fintype.card V) ∧
      ∃ u : V, G.degree u = G.maxDegree ∧
        ∃ M : ((G.induce ({u}ᶜ : Set V))ᶜ).Subgraph, M.IsPerfectMatching ∧
          H = G ⊔ M.spanningCoe.map (Function.Embedding.subtype (· ∈ ({u}ᶜ : Set V))) := by
  delta IsIncompleteDegreeExtension
  rfl

theorem hasIncompleteDegreeExtension_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasIncompleteDegreeExtension G = ∃ H : SimpleGraph V, IsIncompleteDegreeExtension G H := by
  delta HasIncompleteDegreeExtension
  rfl

@[simp]
theorem hasIncompleteDegreeExtension_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    HasIncompleteDegreeExtension G ↔ 3 ≤ Fintype.card V ∧ Odd (Fintype.card V) ∧
      ∃ u : V, G.degree u = G.maxDegree ∧
        ∃ M : ((G.induce ({u}ᶜ : Set V))ᶜ).Subgraph, M.IsPerfectMatching := by
  rw [hasIncompleteDegreeExtension_def]
  constructor
  · rintro ⟨H, h⟩
    rcases isIncompleteDegreeExtension_iff.mp h with ⟨hcard, hodd, u, hu, M, hM, _⟩
    exact ⟨hcard, hodd, u, hu, M, hM⟩
  · rintro ⟨hcard, hodd, u, hu, M, hM⟩
    exact ⟨_, isIncompleteDegreeExtension_iff.mpr ⟨hcard, hodd, u, hu, M, hM, rfl⟩⟩

theorem IsIncompleteDegreeExtension.le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] (h : IsIncompleteDegreeExtension G H) : G ≤ H := by
  rcases isIncompleteDegreeExtension_iff.mp h with ⟨_, _, _, _, _, _, rfl⟩
  exact le_sup_left

theorem isCompleteDegreeExtension_congr {V W : Type*} [Fintype V] [Fintype W]
    {G₁ H₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    IsCompleteDegreeExtension G₁ H₁ ↔
      IsCompleteDegreeExtension G₂ (H₁.map e.toEquiv.toEmbedding) := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  simp only [isCompleteDegreeExtension_iff]
  constructor
  · rintro ⟨hc, hev, M, hM, rfl⟩
    refine ⟨hcard ▸ hc, hcard ▸ hev, ?_⟩
    let ec : G₁ᶜ ≃g G₂ᶜ :=
      { toEquiv := e.toEquiv
        map_rel_iff' := by
          intro v w
          simp [SimpleGraph.compl_adj, e.map_adj_iff] }
    refine ⟨M.map ec.toHom, ⟨(SimpleGraph.Subgraph.Iso.isMatching_map ec).mpr hM.1, ?_⟩, ?_⟩
    · intro w
      exact ⟨e.symm w, hM.2 (e.symm w), by simp [ec]⟩
    · rw [← SimpleGraph.comap_symm]
      ext w₁ w₂
      simp only [SimpleGraph.comap_adj, Equiv.coe_toEmbedding,
        SimpleGraph.sup_adj, SimpleGraph.Subgraph.spanningCoe_adj, SimpleGraph.Subgraph.map_adj]
      constructor
      · rintro (h | hM')
        · exact .inl (e.symm.map_adj_iff.mp h)
        · exact .inr ⟨e.symm w₁, e.symm w₂, hM', by simp [ec], by simp [ec]⟩
      · rintro (h | ⟨v₁, v₂, hM', hw₁, hw₂⟩)
        · exact .inl (e.symm.map_adj_iff.mpr h)
        · have hv₁ : v₁ = e.symm w₁ := by
            have := congrArg e.symm hw₁
            simpa [ec] using this
          have hv₂ : v₂ = e.symm w₂ := by
            have := congrArg e.symm hw₂
            simpa [ec] using this
          subst hv₁ hv₂
          exact .inr hM'
  · rintro ⟨hc, hev, M, hM, hEq⟩
    refine ⟨hcard ▸ hc, hcard ▸ hev, ?_⟩
    let ec : G₂ᶜ ≃g G₁ᶜ :=
      { toEquiv := e.symm.toEquiv
        map_rel_iff' := by
          intro w₁ w₂
          simp [SimpleGraph.compl_adj, e.symm.map_adj_iff] }
    refine ⟨M.map ec.toHom, ⟨(SimpleGraph.Subgraph.Iso.isMatching_map ec).mpr hM.1, ?_⟩, ?_⟩
    · intro v
      exact ⟨e v, hM.2 (e v), by simp [ec]⟩
    · have hEq' : H₁ = (G₂ ⊔ M.spanningCoe).comap e.toEquiv.toEmbedding := by
        have h1 : (H₁.map e.toEquiv.toEmbedding).comap e.toEquiv.toEmbedding = H₁ :=
          SimpleGraph.comap_map_eq _ H₁
        rw [hEq] at h1
        exact h1.symm
      rw [hEq']
      ext v₁ v₂
      simp only [SimpleGraph.comap_adj, SimpleGraph.sup_adj, SimpleGraph.Subgraph.spanningCoe_adj,
        SimpleGraph.Subgraph.map_adj, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      constructor
      · rintro (h | hM')
        · exact .inl (e.map_adj_iff.mp h)
        · exact .inr ⟨e v₁, e v₂, hM', by simp [ec], by simp [ec]⟩
      · rintro (h | ⟨w₁, w₂, hM', hw₁, hw₂⟩)
        · exact .inl (e.map_adj_iff.mpr h)
        · have h₁ : w₁ = e v₁ := by
            have := congrArg e (show ec.toHom w₁ = v₁ from hw₁)
            simpa [ec] using this
          have h₂ : w₂ = e v₂ := by
            have := congrArg e (show ec.toHom w₂ = v₂ from hw₂)
            simpa [ec] using this
          subst h₁ h₂
          exact .inr hM'

theorem hasCompleteDegreeExtension_congr {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    HasCompleteDegreeExtension G₁ ↔ HasCompleteDegreeExtension G₂ := by
  rw [hasCompleteDegreeExtension_def, hasCompleteDegreeExtension_def]
  constructor
  · rintro ⟨H₁, h₁⟩
    exact ⟨H₁.map e.toEquiv.toEmbedding, (isCompleteDegreeExtension_congr e).mp h₁⟩
  · rintro ⟨H₂, h₂⟩
    exact ⟨H₂.map e.symm.toEquiv.toEmbedding, (isCompleteDegreeExtension_congr e.symm).mp h₂⟩

/-! ### API lemmas for coloring sums and extremal sums -/

theorem coloringSum_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin k)) : coloringSum c = ∑ v : V, ((c v).val + 1) := by
  delta coloringSum
  rfl

theorem coloringSum_eq_sum_colorClass {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin k)) :
    coloringSum c =
      ∑ i : Fin k, (i.val + 1) * (Finset.univ.filter (fun v : V ↦ c v = i)).card := by
  classical
  rw [coloringSum_def]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset (Fin k))) (g := fun v ↦ c v) (f := fun v ↦ (c v).val + 1)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun v : V ↦ c v = i), ((c x).val + 1) =
      ∑ _ ∈ Finset.univ.filter (fun v : V ↦ c v = i), (i.val + 1) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hx]
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]

theorem card_le_coloringSum {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin k)) : Fintype.card V ≤ coloringSum c := by
  rw [coloringSum_def]
  calc
    Fintype.card V = ∑ _ : V, 1 := by simp
    _ ≤ ∑ v : V, ((c v).val + 1) := Finset.sum_le_sum fun _ _ ↦ by omega

theorem coloringSum_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin k)) : coloringSum c ≤ Fintype.card V * k := by
  rw [coloringSum_def]
  calc
    ∑ v : V, ((c v).val + 1) ≤ ∑ _ : V, k := Finset.sum_le_sum fun v _ ↦ (c v).isLt
    _ = Fintype.card V * k := by simp

theorem coloringSum_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : G ≃g H) (c : H.Coloring (Fin k)) :
    coloringSum (c.comap e.toHom) = coloringSum c := by
  simp only [coloringSum_def]
  exact Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl

private theorem coloringSumSet_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    {s : ℕ | ∃ c : G.Coloring (Fin G.chromaticNumber.toNat), coloringSum c = s}.Nonempty := by
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  exact ⟨coloringSum c, c, rfl⟩

private theorem coloringSumSet_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove {s : ℕ | ∃ c : G.Coloring (Fin G.chromaticNumber.toNat), coloringSum c = s} := by
  refine ⟨Fintype.card V * G.chromaticNumber.toNat, ?_⟩
  rintro s ⟨c, rfl⟩
  exact coloringSum_le c

theorem minChromaticSum_le_of_coloring {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin G.chromaticNumber.toNat)) : minChromaticSum G ≤ coloringSum c := by
  delta minChromaticSum
  exact Nat.sInf_le ⟨c, rfl⟩

theorem exists_coloring_eq_minChromaticSum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ c : G.Coloring (Fin G.chromaticNumber.toNat), coloringSum c = minChromaticSum G := by
  delta minChromaticSum
  exact Nat.sInf_mem (coloringSumSet_nonempty G)

theorem le_maxChromaticSum_of_coloring {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin G.chromaticNumber.toNat)) : coloringSum c ≤ maxChromaticSum G := by
  delta maxChromaticSum
  exact le_csSup (coloringSumSet_bddAbove G) ⟨c, rfl⟩

theorem exists_coloring_eq_maxChromaticSum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ c : G.Coloring (Fin G.chromaticNumber.toNat), coloringSum c = maxChromaticSum G := by
  delta maxChromaticSum
  exact Nat.sSup_mem (coloringSumSet_nonempty G) (coloringSumSet_bddAbove G)

theorem minChromaticSum_le_maxChromaticSum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    minChromaticSum G ≤ maxChromaticSum G := by
  obtain ⟨c, hc⟩ := exists_coloring_eq_minChromaticSum G
  rw [← hc]
  exact le_maxChromaticSum_of_coloring c

private def transportColoring {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m n : ℕ} (e : G ≃g H) (hmn : m = n) (c : G.Coloring (Fin m)) : H.Coloring (Fin n) :=
  SimpleGraph.Coloring.mk (fun w ↦ Fin.cast hmn (c (e.symm w))) fun hadj hEq ↦ by
    have hadj' : G.Adj (e.symm _) (e.symm _) := e.symm.map_adj_iff.mpr hadj
    exact c.valid hadj' (Fin.cast_injective hmn hEq)

private theorem coloringSum_transportColoring {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {m n : ℕ}
    (e : G ≃g H) (hmn : m = n) (c : G.Coloring (Fin m)) :
    coloringSum (transportColoring e hmn c) = coloringSum c := by
  simp only [coloringSum_def]
  refine (Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_).symm
  have hv : ((transportColoring e hmn c) (e.toEquiv v)).val = (c v).val := by
    change (Fin.cast hmn (c (e.symm (e.toEquiv v)))).val = (c v).val
    simp
  exact congrArg (· + 1) hv.symm

theorem minChromaticSum_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    minChromaticSum G = minChromaticSum H := by
  have hchi : G.chromaticNumber = H.chromaticNumber :=
    le_antisymm (chromaticNumber_mono_of_hom e.toHom) (chromaticNumber_mono_of_hom e.symm.toHom)
  have hchiNat : G.chromaticNumber.toNat = H.chromaticNumber.toNat := congrArg ENat.toNat hchi
  refine le_antisymm ?_ ?_
  · obtain ⟨cH, hcH⟩ := exists_coloring_eq_minChromaticSum H
    let cG := transportColoring e.symm hchiNat.symm cH
    rw [← hcH, ← coloringSum_transportColoring e.symm hchiNat.symm cH]
    exact minChromaticSum_le_of_coloring cG
  · obtain ⟨cG, hcG⟩ := exists_coloring_eq_minChromaticSum G
    let cH := transportColoring e hchiNat cG
    rw [← hcG, ← coloringSum_transportColoring e hchiNat cG]
    exact minChromaticSum_le_of_coloring cH

theorem maxChromaticSum_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxChromaticSum G = maxChromaticSum H := by
  have hchi : G.chromaticNumber = H.chromaticNumber :=
    le_antisymm (chromaticNumber_mono_of_hom e.toHom) (chromaticNumber_mono_of_hom e.symm.toHom)
  have hchiNat : G.chromaticNumber.toNat = H.chromaticNumber.toNat := congrArg ENat.toNat hchi
  refine le_antisymm ?_ ?_
  · obtain ⟨cG, hcG⟩ := exists_coloring_eq_maxChromaticSum G
    let cH := transportColoring e hchiNat cG
    rw [← hcG, ← coloringSum_transportColoring e hchiNat cG]
    exact le_maxChromaticSum_of_coloring cH
  · obtain ⟨cH, hcH⟩ := exists_coloring_eq_maxChromaticSum H
    let cG := transportColoring e.symm hchiNat.symm cH
    rw [← hcH, ← coloringSum_transportColoring e.symm hchiNat.symm cH]
    exact le_maxChromaticSum_of_coloring cG

private theorem extMaxChromaticSumSet_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove
      {s : ℕ | ∃ H : SimpleGraph V, IsCompleteDegreeExtension G H ∧ maxChromaticSum H = s} := by
  refine ⟨Fintype.card V * Fintype.card V, ?_⟩
  rintro s ⟨H, _, rfl⟩
  obtain ⟨c, hc⟩ := exists_coloring_eq_maxChromaticSum H
  rw [← hc]
  have hchi : H.chromaticNumber.toNat ≤ Fintype.card V := by
    have hle : H.chromaticNumber ≤ (Fintype.card V : ℕ∞) := H.chromaticNumber_le_card
    exact ENat.toNat_le_of_le_natCast hle
  exact le_trans (coloringSum_le c) (Nat.mul_le_mul_left _ hchi)

theorem extMinChromaticSum_le {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (h : IsCompleteDegreeExtension G H) : extMinChromaticSum G ≤ minChromaticSum H := by
  delta extMinChromaticSum
  exact Nat.sInf_le ⟨H, h, rfl⟩

theorem exists_ext_eq_extMinChromaticSum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : HasCompleteDegreeExtension G) :
    ∃ H : SimpleGraph V, IsCompleteDegreeExtension G H ∧
      minChromaticSum H = extMinChromaticSum G := by
  obtain ⟨H₀, hH₀⟩ := h
  let S : Set ℕ :=
    {s : ℕ | ∃ H : SimpleGraph V, IsCompleteDegreeExtension G H ∧ minChromaticSum H = s}
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨minChromaticSum H₀, H₀, hH₀, rfl⟩
  delta extMinChromaticSum
  exact hmem

theorem le_extMaxChromaticSum {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (h : IsCompleteDegreeExtension G H) : maxChromaticSum H ≤ extMaxChromaticSum G := by
  delta extMaxChromaticSum
  exact le_csSup (extMaxChromaticSumSet_bddAbove G) ⟨H, h, rfl⟩

theorem exists_ext_eq_extMaxChromaticSum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : HasCompleteDegreeExtension G) :
    ∃ H : SimpleGraph V, IsCompleteDegreeExtension G H ∧
      maxChromaticSum H = extMaxChromaticSum G := by
  obtain ⟨H₀, hH₀⟩ := h
  let S : Set ℕ :=
    {s : ℕ | ∃ H : SimpleGraph V, IsCompleteDegreeExtension G H ∧ maxChromaticSum H = s}
  have hmem : sSup S ∈ S :=
    Nat.sSup_mem ⟨maxChromaticSum H₀, H₀, hH₀, rfl⟩ (extMaxChromaticSumSet_bddAbove G)
  delta extMaxChromaticSum
  exact hmem

theorem extMinChromaticSum_le_extMaxChromaticSum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : HasCompleteDegreeExtension G) : extMinChromaticSum G ≤ extMaxChromaticSum G := by
  obtain ⟨H, hH, hmin⟩ := exists_ext_eq_extMinChromaticSum h
  calc
    extMinChromaticSum G = minChromaticSum H := hmin.symm
    _ ≤ maxChromaticSum H := minChromaticSum_le_maxChromaticSum H
    _ ≤ extMaxChromaticSum G := le_extMaxChromaticSum hH

private def mapGraphIso {V W : Type*} (H : SimpleGraph V) (e : V ≃ W) :
    H ≃g H.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    rw [SimpleGraph.map_adj]
    exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ by
      have hx' : x = a := e.injective hx
      have hy' : y = b := e.injective hy
      subst hx' hy'
      exact hxy, fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩

theorem extMinChromaticSum_congr {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    extMinChromaticSum G₁ = extMinChromaticSum G₂ := by
  by_cases h₁ : HasCompleteDegreeExtension G₁
  · have h₂ : HasCompleteDegreeExtension G₂ := (hasCompleteDegreeExtension_congr e).mp h₁
    refine le_antisymm ?_ ?_
    · obtain ⟨H₂, hH₂, hmin₂⟩ := exists_ext_eq_extMinChromaticSum h₂
      let H₁ := H₂.map e.symm.toEquiv.toEmbedding
      have hH₁ : IsCompleteDegreeExtension G₁ H₁ :=
        (isCompleteDegreeExtension_congr e.symm).mp hH₂
      have iso : H₂ ≃g H₁ := mapGraphIso H₂ e.symm.toEquiv
      rw [← hmin₂, minChromaticSum_congr iso]
      exact extMinChromaticSum_le hH₁
    · obtain ⟨H₁, hH₁, hmin₁⟩ := exists_ext_eq_extMinChromaticSum h₁
      let H₂ := H₁.map e.toEquiv.toEmbedding
      have hH₂ : IsCompleteDegreeExtension G₂ H₂ :=
        (isCompleteDegreeExtension_congr e).mp hH₁
      have iso : H₁ ≃g H₂ := mapGraphIso H₁ e.toEquiv
      rw [← hmin₁, minChromaticSum_congr iso]
      exact extMinChromaticSum_le hH₂
  · have h₂ : ¬ HasCompleteDegreeExtension G₂ :=
      fun h ↦ h₁ ((hasCompleteDegreeExtension_congr e).mpr h)
    have hemp₁ :
        {s : ℕ | ∃ H : SimpleGraph V, IsCompleteDegreeExtension G₁ H ∧
          minChromaticSum H = s} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨H, hH, _⟩
      exact h₁ ⟨H, hH⟩
    have hemp₂ :
        {s : ℕ | ∃ H : SimpleGraph W, IsCompleteDegreeExtension G₂ H ∧
          minChromaticSum H = s} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨H, hH, _⟩
      exact h₂ ⟨H, hH⟩
    delta extMinChromaticSum
    rw [hemp₁, hemp₂]

theorem extMaxChromaticSum_congr {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    extMaxChromaticSum G₁ = extMaxChromaticSum G₂ := by
  by_cases h₁ : HasCompleteDegreeExtension G₁
  · have h₂ : HasCompleteDegreeExtension G₂ := (hasCompleteDegreeExtension_congr e).mp h₁
    refine le_antisymm ?_ ?_
    · obtain ⟨H₁, hH₁, hmax₁⟩ := exists_ext_eq_extMaxChromaticSum h₁
      let H₂ := H₁.map e.toEquiv.toEmbedding
      have hH₂ : IsCompleteDegreeExtension G₂ H₂ :=
        (isCompleteDegreeExtension_congr e).mp hH₁
      have iso : H₁ ≃g H₂ := mapGraphIso H₁ e.toEquiv
      rw [← hmax₁, maxChromaticSum_congr iso]
      exact le_extMaxChromaticSum hH₂
    · obtain ⟨H₂, hH₂, hmax₂⟩ := exists_ext_eq_extMaxChromaticSum h₂
      let H₁ := H₂.map e.symm.toEquiv.toEmbedding
      have hH₁ : IsCompleteDegreeExtension G₁ H₁ :=
        (isCompleteDegreeExtension_congr e.symm).mp hH₂
      have iso : H₂ ≃g H₁ := mapGraphIso H₂ e.symm.toEquiv
      rw [← hmax₂, maxChromaticSum_congr iso]
      exact le_extMaxChromaticSum hH₁
  · have h₂ : ¬ HasCompleteDegreeExtension G₂ :=
      fun h ↦ h₁ ((hasCompleteDegreeExtension_congr e).mpr h)
    have hemp₁ :
        {s : ℕ | ∃ H : SimpleGraph V, IsCompleteDegreeExtension G₁ H ∧
          maxChromaticSum H = s} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨H, hH, _⟩
      exact h₁ ⟨H, hH⟩
    have hemp₂ :
        {s : ℕ | ∃ H : SimpleGraph W, IsCompleteDegreeExtension G₂ H ∧
          maxChromaticSum H = s} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨H, hH, _⟩
      exact h₂ ⟨H, hH⟩
    delta extMaxChromaticSum
    rw [hemp₁, hemp₂]

/-! ### Independent set bounds from perfect matchings and 2-coloring rigidity -/

/-- Any independent set in a graph admitting a perfect matching has size at most half the order. -/
theorem two_mul_card_le_of_isPerfectMatching {V : Type*} [Fintype V]
    {H : SimpleGraph V} {M : H.Subgraph} (hM : M.IsPerfectMatching)
    {S : Finset V} (hS : H.IsIndepSet (S : Set V)) :
    2 * S.card ≤ Fintype.card V := by
  classical
  have hm : ∀ v : V, ∃! w : V, M.Adj v w :=
    SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let f : V → V := fun v ↦ Classical.choose (hm v).exists
  have hf_adj : ∀ v : V, M.Adj v (f v) := fun v ↦ Classical.choose_spec (hm v).exists
  have hf_inv : ∀ v : V, f (f v) = v := fun v ↦
    ((hm (f v)).unique (hf_adj (f v)) (M.adj_symm (hf_adj v)))
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have := congrArg f hab
    simpa [hf_inv] using this
  have hdisj : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro x hx hxim
    rcases Finset.mem_image.mp hxim with ⟨y, hy, rfl⟩
    have hadj : H.Adj y (f y) := M.adj_sub (hf_adj y)
    have hne : y ≠ f y := hadj.ne
    exact hS hy hx hne hadj
  have hcard : S.card + (S.image f).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  rw [Finset.card_image_of_injective S hf_inj] at hcard
  omega

/-- Every proper `Fin k`-coloring of a graph with a perfect matching has color sum at least
`3 * Fintype.card V / 2`. -/
theorem three_mul_card_div_two_le_coloringSum_of_isPerfectMatching {V : Type*} [Fintype V]
    {H : SimpleGraph V} {M : H.Subgraph} (hM : M.IsPerfectMatching)
    {k : ℕ} (c : H.Coloring (Fin k)) :
    3 * Fintype.card V / 2 ≤ coloringSum c := by
  classical
  have heven : Even (Fintype.card V) := hM.even_card
  rcases heven with ⟨t, ht⟩
  have hcard_eq : Fintype.card V = 2 * t := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hV : IsEmpty V := by
      refine ⟨fun v ↦ ?_⟩
      exact Fin.elim0 (c v)
    simp [Fintype.card_eq_zero]
  · let z : Fin k := ⟨0, hk⟩
    let S : Finset V := Finset.univ.filter fun v ↦ c v = z
    have hS : H.IsIndepSet (S : Set V) := by
      intro v hv w hw _ hadj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S] at hv hw
      exact c.valid hadj (hv.trans hw.symm)
    have hle : 2 * S.card ≤ Fintype.card V := two_mul_card_le_of_isPerfectMatching hM hS
    have hS_le : S.card ≤ t := by omega
    have hsum : 2 * Fintype.card V - S.card ≤ coloringSum c := by
      have hterm : ∀ v : V,
          (if v ∈ S then 1 else 2) ≤ ((c v).val + 1) := by
        intro v
        by_cases hv : v ∈ S
        · simp [hv]
        · simp only [hv, ↓reduceIte]
          have hne : c v ≠ z := by simpa [S] using hv
          have hpos : 0 < (c v).val := by
            by_contra h0
            have hz : (c v).val = 0 := by omega
            exact hne (Fin.ext hz)
          omega
      rw [coloringSum_def]
      calc
        2 * Fintype.card V - S.card
            = ∑ v : V, (if v ∈ S then 1 else 2) := by
              have hsplit : (∑ v : V, if v ∈ S then 1 else 2) =
                  S.card + 2 * (Finset.univ \ S).card := by
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
                  mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  Finset.filter_notMem_eq_sdiff, mul_comm]
              have hsub : (Finset.univ \ S).card + S.card = Fintype.card V := by
                have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) S
                simpa [Finset.univ_inter, Finset.card_univ] using this
              omega
        _ ≤ ∑ v : V, ((c v).val + 1) := Finset.sum_le_sum fun v _ ↦ hterm v
    omega

/-- Any complete degree-extension `H` of `G` satisfies
`3 * Fintype.card V / 2 ≤ minChromaticSum H`. -/
theorem three_mul_card_div_two_le_minChromaticSum_of_isCompleteDegreeExtension
    {V : Type*} [Fintype V] {G H : SimpleGraph V} (h : IsCompleteDegreeExtension G H) :
    3 * Fintype.card V / 2 ≤ minChromaticSum H := by
  obtain ⟨M, hM⟩ := h.exists_perfectMatching
  obtain ⟨c, hc⟩ := exists_coloring_eq_minChromaticSum H
  rw [← hc]
  exact three_mul_card_div_two_le_coloringSum_of_isPerfectMatching hM c

/-- Whenever `G` has a complete degree-extension,
`3 * Fintype.card V / 2 ≤ extMinChromaticSum G`. -/
theorem three_mul_card_div_two_le_extMinChromaticSum {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : HasCompleteDegreeExtension G) :
    3 * Fintype.card V / 2 ≤ extMinChromaticSum G := by
  obtain ⟨H, hH, hmin⟩ := exists_ext_eq_extMinChromaticSum h
  rw [← hmin]
  exact three_mul_card_div_two_le_minChromaticSum_of_isCompleteDegreeExtension hH

/-- In a connected bipartite graph with bipartition `(X, Y)`, every proper `2`-coloring assigns
constant colors to `X` and `Y` (opposite to each other). -/
theorem coloring_two_eq_iff_mem_of_isBipartiteWith {V : Type*} {G : SimpleGraph V}
    {X Y : Set V} (hconn : G.Connected) (hXY : G.IsBipartiteWith X Y)
    (c : G.Coloring (Fin 2)) (u v : V) :
    c u = c v ↔ (u ∈ X ↔ v ∈ X) := by
  have hwalk : ∀ {a b : V} (w : G.Walk a b), c a = c b ↔ (a ∈ X ↔ b ∈ X) := by
    intro a b w
    induction w with
    | nil => simp
    | @cons a x b hadj _ ih =>
      have hca : c a ≠ c x := c.valid hadj
      have hmem : (a ∈ X ∧ x ∈ Y) ∨ (a ∈ Y ∧ x ∈ X) := hXY.mem_of_adj hadj
      have hdisj : Disjoint X Y := hXY.disjoint
      have hx_iff : ¬(a ∈ X ↔ x ∈ X) := by
        rcases hmem with ⟨ha, hx⟩ | ⟨ha, hx⟩
        · exact fun h ↦ hdisj.le_bot ⟨h.mp ha, hx⟩
        · exact fun h ↦ hdisj.le_bot ⟨h.mpr hx, ha⟩
      have hfin : ∀ i j : Fin 2, i ≠ j → ∀ k : Fin 2, (i = k ↔ ¬(j = k)) := by
        intro i j hij k
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij ⊢
      have hk := hfin (c a) (c x) hca (c b)
      tauto
  obtain ⟨w⟩ := hconn.preconnected u v
  exact hwalk w

end

end Papers.arxiv_1602_03735
