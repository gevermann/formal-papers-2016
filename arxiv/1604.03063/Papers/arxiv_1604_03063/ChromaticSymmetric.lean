module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Generalized Whitney
   formulas for broken circuits in ambigraphs and matroids", arXiv:1604.03063v3,
   https://arxiv.org/abs/1604.03063v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1604_03063.GraphBrokenCircuits
public import Papers.arxiv_1604_03063.SymmetricFunctionBridge
public import Papers.arxiv_1604_03063.SymmetricPowerSums

import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Chromatic Symmetric Functions and Generalized Broken-Circuit Formulas

This module formalizes chromatic symmetric functions, connected-component partitions, the
monochromatic-component power-sum identity, and the weighted broken-circuit expansion formulas
from Darij Grinberg, *Generalized Whitney formulas for broken circuits in ambigraphs and matroids*
(`arXiv:1604.03063v3`), both in bounded-degree formal power series `MvPowerSeries ℕ+ k` and in
canonical `TauCeti.SymmetricFunction k` / `TauCeti.stableSymmetricSubmodule k (Nat.card V)`, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_03063.coloringMonomial`, `Papers.arxiv_1604_03063.chromSym`:
  the coloring monomial $\mathbf{x}_f = \prod_{v \in V} x_{f(v)}$ and Stanley's chromatic symmetric
  function $X_G \in \mathbf{k}[[x_1, x_2, \ldots]]$, together with `coloringMonomial_eq_monomial`,
  `isCoeffFinite_coloringMonomial`, topological `HasSum`/`tsum` convergence (`hasSum_chromSym`,
  `tsum_coloringMonomial_eq_chromSym`), ring-homomorphism functoriality (`map_chromSym`), and
  graph-isomorphism invariance (`SimpleGraph.Iso.chromSym_eq`).
- `Papers.arxiv_1604_03063.compSizesMultiset`, `Papers.arxiv_1604_03063.compPartition`,
  `Papers.arxiv_1604_03063.compNatPartition`:
  the connected-component size partition $\lambda(G)$ as a `SeqPartition` and as a canonical
  `(Nat.card V).Partition`, with `sum_compSizesMultiset`,
  `seqPartitionEquivSigmaNatPartition_compPartition`,
  `seqPartitionEquivSigmaNatPartition_symm_compNatPartition`, `toPosDescList_compPartition`,
  `length_toPosDescList_compPartition`, `compPartition_eq_ofDescList_of_antitone`,
  `powerSumSeq_compPartition_eq_finprod`, and `powerSumSeq_compPartition_eq_prod_equiv`.
- `Papers.arxiv_1604_03063.compMapEquiv`, `Papers.arxiv_1604_03063.compColoringEquiv`,
  `Papers.arxiv_1604_03063.coloringMonomial_compColoringEquiv`,
  `Papers.arxiv_1604_03063.formalSum_coloringMonomial_edgeSet_subset_eqs`,
  `Papers.arxiv_1604_03063.lem_eqs_sum`: the bijection between component assignments and
  colorings constant along edges, and the resulting identity $\sum_{B \subseteq \mathrm{Eqs}\,f}
  \mathbf{x}_f = p_{\lambda(V, B)}$.
- `Papers.arxiv_1604_03063.thm_chromsym_varis`,
  `Papers.arxiv_1604_03063.thm_chromsym_varis_mul`,
  `Papers.arxiv_1604_03063.thm_chromsym_varis_mem_powerset`: the general weighted broken-circuit
  formula for $X_G$.
- `Papers.arxiv_1604_03063.cor_chromsym_K_free`,
  `Papers.arxiv_1604_03063.cor_chromsym_NBC`,
  `Papers.arxiv_1604_03063.thm_chromsym_empty`,
  `Papers.arxiv_1604_03063.chromSym_mem_symmetricFunctions`,
  `Papers.arxiv_1604_03063.chromSym_int_ne_zero`,
  `Papers.arxiv_1604_03063.chromSym_varis_nonvacuous_completeGraph_fin3`: the $\mathfrak{K}$-free,
  non-broken-circuit, and full-subset specializations, membership $X_G \in \Lambda$, nonvanishing
  over $\mathbb{Z}$, and an explicit non-vacuity witness on $K_3$.
- `Papers.arxiv_1604_03063.chromSymFunc`, `Papers.arxiv_1604_03063.chromSymStable`,
  `Papers.arxiv_1604_03063.chromSymFunc_eq_of_chromSymStable`,
  `Papers.arxiv_1604_03063.thm_chromsym_varis_symmetricFunction`,
  `Papers.arxiv_1604_03063.cor_chromsym_K_free_symmetricFunction`,
  `Papers.arxiv_1604_03063.cor_chromsym_NBC_symmetricFunction`,
  `Papers.arxiv_1604_03063.thm_chromsym_empty_symmetricFunction`,
  `Papers.arxiv_1604_03063.thm_chromsym_varis_stable`,
  `Papers.arxiv_1604_03063.cor_chromsym_K_free_stable`,
  `Papers.arxiv_1604_03063.cor_chromsym_NBC_stable`,
  `Papers.arxiv_1604_03063.thm_chromsym_empty_stable`: canonical avatars of $X_G$ in
  `TauCeti.SymmetricFunction k` and `TauCeti.stableSymmetricSubmodule k (Nat.card V)`, and the
  corresponding `TauCeti.stablePsumPartBases` expansions.

## Source correspondence

In `chromatic.tex` (Sections 1 and 2):

- Definition 1.5 (`def.chromsym`, `chromatic.tex:398–418`): `coloringMonomial`,
  `coloringMonomial_eq_monomial`, `isCoeffFinite_coloringMonomial`, `chromSym`,
  `hasSum_chromSym`, `tsum_coloringMonomial_eq_chromSym`, `map_chromSym`,
  `SimpleGraph.Iso.chromSym_eq`, `chromSymFunc`, `chromSymStable`.
- Definition 1.7 (b) (`def.connectedness`, `chromatic.tex:753–770`): `compSizesMultiset`,
  `card_compSizesMultiset`, `sum_compSizesMultiset`, `compPartition`, `compNatPartition`,
  `seqPartitionEquivSigmaNatPartition_compPartition`,
  `seqPartitionEquivSigmaNatPartition_symm_compNatPartition`, `toPosDescList_compPartition`,
  `length_toPosDescList_compPartition`, `compPartition_eq_ofDescList_of_antitone`,
  `powerSumSeq_compPartition_eq_finprod`.
- Theorem 1.8 (`thm.chromsym.empty`, `chromatic.tex:772–785`):
  `thm_chromsym_empty`, `thm_chromsym_empty_mem_powerset`,
  `thm_chromsym_empty_symmetricFunction`, `thm_chromsym_empty_stable`.
- Theorem 1.12 (`thm.chromsym.varis`, `chromatic.tex:917–934`):
  `thm_chromsym_varis`, `thm_chromsym_varis_mul`, `thm_chromsym_varis_mem_powerset`,
  `thm_chromsym_varis_symmetricFunction`, `thm_chromsym_varis_stable`.
- Corollary 1.14 (`cor.chromsym.K-free`, `chromatic.tex:950–961`):
  `cor_chromsym_K_free`, `cor_chromsym_K_free_symmetricFunction`, `cor_chromsym_K_free_stable`.
- Corollary 1.15 (`cor.chromsym.NBC`, `chromatic.tex:963–975`):
  `cor_chromsym_NBC`, `cor_chromsym_NBC_symmetricFunction`, `cor_chromsym_NBC_stable`.
- Lemma 2.5 (`lem.Eqs.sum`, `chromatic.tex:2098–2108`):
  `compMapEquiv`, `compColoringEquiv`, `coloringMonomial_compColoringEquiv`,
  `formalSum_coloringMonomial_edgeSet_subset_eqs`, `lem_eqs_sum`.
-/

public section

namespace Papers.arxiv_1604_03063

/-! ### 1. Coloring Monomials and the Chromatic Symmetric Function -/

/-- The coloring monomial $\mathbf{x}_f = \prod_{v \in V} x_{f(v)}$ in `MvPowerSeries ℕ+ k`
associated to a vertex coloring $f : V \to \mathbb{N}_+$ of a finite vertex type `V`. -/
noncomputable def coloringMonomial (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (f : V → ℕ+) : MvPowerSeries ℕ+ k :=
  let _ : Fintype V := Fintype.ofFinite V
  ∏ v : V, MvPowerSeries.X (f v)

/-- Unfolding lemma expressing `coloringMonomial` as an unordered `finprod`. -/
theorem coloringMonomial_def (k : Type*) [CommRing k] {V : Type*} [Finite V] (f : V → ℕ+) :
    coloringMonomial k f = ∏ᶠ v : V, MvPowerSeries.X (f v) := by
  let _ : Fintype V := Fintype.ofFinite V
  exact (finprod_eq_prod_of_fintype _).symm

private theorem finset_prod_X_eq_monomial {k V : Type*} [CommRing k]
    (s : Finset V) (f : V → ℕ+) :
    (∏ v ∈ s, (MvPowerSeries.X (f v) : MvPowerSeries ℕ+ k)) =
      MvPowerSeries.monomial (∑ v ∈ s, Finsupp.single (f v) 1) (1 : k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [MvPowerSeries.monomial_zero_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPowerSeries.X_def,
      MvPowerSeries.monomial_mul_monomial, mul_one]

/-- Expresses `coloringMonomial k f` as the single-term formal power series
`MvPowerSeries.monomial (∑ᶠ v : V, Finsupp.single (f v) 1) 1`. -/
theorem coloringMonomial_eq_monomial (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (f : V → ℕ+) :
    coloringMonomial k f =
      MvPowerSeries.monomial (∑ᶠ v : V, Finsupp.single (f v) 1) (1 : k) := by
  cases nonempty_fintype V
  rw [coloringMonomial_def, finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype]
  exact finset_prod_X_eq_monomial Finset.univ f

/-- Coefficient formula for `coloringMonomial k f`: the `m`-th coefficient equals `1` when
`m = ∑ᶠ v : V, Finsupp.single (f v) 1` and `0` otherwise. -/
theorem coeff_coloringMonomial (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (f : V → ℕ+) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (coloringMonomial k f) =
      if m = ∑ᶠ v : V, Finsupp.single (f v) 1 then 1 else 0 := by
  rw [coloringMonomial_eq_monomial, MvPowerSeries.coeff_monomial]

/-- For a finite vertex set `V`, the family `f ↦ coloringMonomial k f` indexed by all colorings
`V → ℕ+` is coefficientwise finitely supported. -/
theorem isCoeffFinite_coloringMonomial (k : Type*) [CommRing k] {V : Type*} [Finite V] :
    IsCoeffFinite (fun f : V → ℕ+ ↦ coloringMonomial k f) := by
  cases nonempty_fintype V
  rw [isCoeffFinite_iff]
  intro m
  let g : (V → m.support) → (V → ℕ+) := fun h v ↦ (h v : ℕ+)
  refine (Set.finite_range g).subset fun f hf ↦ ?_
  simp only [Function.mem_support, coeff_coloringMonomial, ne_eq] at hf
  split_ifs at hf with hm
  · rw [finsum_eq_sum_of_fintype] at hm
    have hmem : ∀ v : V, f v ∈ m.support := by
      intro v
      rw [Finsupp.mem_support_iff, hm, Finset.sum_apply']
      have hpos : 0 < ∑ w : V, (Finsupp.single (f w) 1 : ℕ+ →₀ ℕ) (f v) :=
        lt_of_lt_of_le (by simp)
          (Finset.single_le_sum (fun w _ ↦ Nat.zero_le _) (Finset.mem_univ v))
      exact Nat.ne_of_gt hpos
    exact ⟨fun v ↦ ⟨f v, hmem v⟩, rfl⟩
  · exact (hf rfl).elim

/-- Reindexing `coloringMonomial k` along a bijection on vertices leaves the monomial unchanged. -/
theorem coloringMonomial_comp_equiv (k : Type*) [CommRing k] {V W : Type*} [Finite V] [Finite W]
    (e : W ≃ V) (f : V → ℕ+) :
    coloringMonomial k (f ∘ e) = coloringMonomial k f := by
  rw [coloringMonomial_def, coloringMonomial_def]
  exact finprod_eq_of_bijective e e.bijective fun _ ↦ rfl

/-- Ring-homomorphism functoriality of `coloringMonomial`. -/
@[simp]
theorem map_coloringMonomial {k k' : Type*} [CommRing k] [CommRing k'] (φ : k →+* k')
    {V : Type*} [Finite V] (f : V → ℕ+) :
    MvPowerSeries.map φ (coloringMonomial k f) = coloringMonomial k' f := by
  cases nonempty_fintype V
  simp [coloringMonomial_def, finprod_eq_prod_of_fintype]

/-- The chromatic symmetric function $X_G = \sum_f \mathbf{x}_f \in \mathbf{k}[[x_1, x_2, \ldots]]$
of a finite simple graph `G`, summed over all proper `ℕ+`-colorings of `G`. -/
noncomputable def chromSym (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) : MvPowerSeries ℕ+ k :=
  formalSum (fun f : { f : V → ℕ+ // IsProperColoring G f } ↦ coloringMonomial k f.1)

/-- Unfolding lemma for `chromSym`. -/
theorem chromSym_def (k : Type*) [CommRing k] {V : Type*} [Finite V] (G : SimpleGraph V) :
    chromSym k G =
      formalSum (fun f : { f : V → ℕ+ // IsProperColoring G f } ↦ coloringMonomial k f.1) := by
  rfl

/-- The family of coloring monomials indexed by proper `ℕ+`-colorings of a finite simple graph `G`
is coefficientwise finitely supported. -/
theorem isCoeffFinite_properColoring_coloringMonomial (k : Type*) [CommRing k]
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsCoeffFinite (fun f : { f : V → ℕ+ // IsProperColoring G f } ↦ coloringMonomial k f.1) :=
  isCoeffFinite_subtype (IsProperColoring G) (isCoeffFinite_coloringMonomial k)

section ChromSymTopology

open scoped MvPowerSeries.WithPiTopology

/-- In `MvPowerSeries.WithPiTopology`, the family of coloring monomials of proper `ℕ+`-colorings
of `G` converges unconditionally to `chromSym k G`. -/
theorem hasSum_chromSym (k : Type*) [CommRing k] [TopologicalSpace k]
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasSum (fun f : { f : V → ℕ+ // IsProperColoring G f } ↦ coloringMonomial k f.1)
      (chromSym k G) :=
  (isCoeffFinite_properColoring_coloringMonomial k G).hasSum_formalSum

/-- Over a discrete base ring `k`, the topological infinite sum of coloring monomials over proper
`ℕ+`-colorings of `G` equals `chromSym k G`. -/
theorem tsum_coloringMonomial_eq_chromSym (k : Type*) [CommRing k] [TopologicalSpace k]
    [DiscreteTopology k] {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∑' f : { f : V → ℕ+ // IsProperColoring G f }, coloringMonomial k f.1) =
      chromSym k G :=
  (isCoeffFinite_properColoring_coloringMonomial k G).tsum_eq_formalSum

end ChromSymTopology

private theorem map_formalSum {ι k k' : Type*} [CommRing k] [CommRing k'] (φ : k →+* k')
    {F : ι → MvPowerSeries ℕ+ k} (hF : IsCoeffFinite F) :
    MvPowerSeries.map φ (formalSum F) = formalSum (fun i ↦ MvPowerSeries.map φ (F i)) := by
  classical
  ext m
  have hm : (Function.support fun i ↦ MvPowerSeries.coeff m (F i)).Finite :=
    isCoeffFinite_iff.mp hF m
  rw [MvPowerSeries.coeff_map, coeff_formalSum, coeff_formalSum, finsum_eq_sum _ hm, map_sum]
  symm
  refine finsum_eq_sum_of_support_subset _ (fun i hi ↦ ?_)
  simp only [Function.mem_support, MvPowerSeries.coeff_map, ne_eq] at hi
  rw [Finset.mem_coe, hm.mem_toFinset, Function.mem_support]
  exact fun h0 ↦ hi (by rw [h0, map_zero])

/-- Ring-homomorphism functoriality of `chromSym`. -/
@[simp]
theorem map_chromSym {k k' : Type*} [CommRing k] [CommRing k'] (φ : k →+* k')
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    MvPowerSeries.map φ (chromSym k G) = chromSym k' G := by
  rw [chromSym_def, chromSym_def,
    map_formalSum φ (isCoeffFinite_properColoring_coloringMonomial k G)]
  exact formalSum_congr fun f ↦ map_coloringMonomial φ f.1

/-- Graph-isomorphism invariance of the chromatic symmetric function. -/
theorem SimpleGraph.Iso.chromSym_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') (k : Type*) [CommRing k] :
    chromSym k G = chromSym k G' := by
  let eCol : { f : V → ℕ+ // IsProperColoring G f } ≃ { g : W → ℕ+ // IsProperColoring G' g } :=
    { toFun := fun f ↦ ⟨f.1 ∘ φ.symm, isProperColoring_iff.mpr fun _ _ hadj ↦
        isProperColoring_iff.mp f.2 (φ.symm.map_adj_iff.mpr hadj)⟩
      invFun := fun g ↦ ⟨g.1 ∘ φ, isProperColoring_iff.mpr fun _ _ hadj ↦
        isProperColoring_iff.mp g.2 (φ.map_adj_iff.mpr hadj)⟩
      left_inv := fun f ↦ Subtype.ext (funext fun v ↦ by simp)
      right_inv := fun g ↦ Subtype.ext (funext fun w ↦ by simp) }
  rw [chromSym_def, chromSym_def, ← formalSum_equiv eCol]
  exact formalSum_congr fun f ↦ (coloringMonomial_comp_equiv k φ.symm.toEquiv f.1).symm

/-! ### 2. Connected-Component Size Partition `compPartition` -/

/-- Every connected component of a finite simple graph has positive cardinality. -/
theorem natCard_connectedComponent_pos {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) : 0 < Nat.card c := by
  have : Nonempty c := c.nonempty_supp.to_subtype
  exact Nat.card_pos

/-- The multiset of connected-component cardinalities `Nat.card c` across all connected components
`c : G.ConnectedComponent` of a finite simple graph `G`. -/
noncomputable def compSizesMultiset {V : Type*} [Finite V] (G : SimpleGraph V) : Multiset ℕ :=
  (@Finset.univ G.ConnectedComponent (Fintype.ofFinite _)).val.map
    fun c : G.ConnectedComponent ↦ Nat.card c

/-- Unfolding lemma for `compSizesMultiset`. -/
theorem compSizesMultiset_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    compSizesMultiset G =
      (@Finset.univ G.ConnectedComponent (Fintype.ofFinite _)).val.map
        fun c : G.ConnectedComponent ↦ Nat.card c := by
  rfl

/-- `compSizesMultiset G` agrees with `Finset.univ.val.map (fun c ↦ Nat.card c)` for any
`Fintype G.ConnectedComponent` instance. -/
theorem compSizesMultiset_eq_univ_map {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    compSizesMultiset G = Finset.univ.val.map fun c : G.ConnectedComponent ↦ Nat.card c := by
  rw [compSizesMultiset_def]
  have h : Fintype.ofFinite G.ConnectedComponent = ‹Fintype G.ConnectedComponent› :=
    Subsingleton.elim _ _
  rw [h]

/-- Every entry of `compSizesMultiset G` is strictly positive. -/
theorem pos_of_mem_compSizesMultiset {V : Type*} [Finite V] {G : SimpleGraph V} {x : ℕ}
    (hx : x ∈ compSizesMultiset G) : 0 < x := by
  rw [compSizesMultiset_def, Multiset.mem_map] at hx
  obtain ⟨c, _, rfl⟩ := hx
  exact natCard_connectedComponent_pos c

/-- The partition $\lambda(G)$ of connected-component sizes of a finite simple graph `G`, listed in
weakly decreasing order. -/
noncomputable def compPartition {V : Type*} [Finite V] (G : SimpleGraph V) : SeqPartition :=
  SeqPartition.ofDescList ((compSizesMultiset G).sort (· ≥ ·))
    (Multiset.pairwise_sort (compSizesMultiset G) (· ≥ ·))

/-- Unfolding lemma for `compPartition`. -/
theorem compPartition_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    compPartition G =
      SeqPartition.ofDescList ((compSizesMultiset G).sort (· ≥ ·))
        (Multiset.pairwise_sort (compSizesMultiset G) (· ≥ ·)) := by
  rfl

/-- Because every connected component is nonempty, the positive-parts list of `compPartition G` is
`Multiset.sort (compSizesMultiset G) (· ≥ ·)` with no zero entries discarded. -/
@[simp]
theorem toPosDescList_compPartition {V : Type*} [Finite V] (G : SimpleGraph V) :
    (compPartition G).toPosDescList = (compSizesMultiset G).sort (· ≥ ·) := by
  rw [compPartition_def]
  exact SeqPartition.toPosDescList_ofDescList_of_pos _ _ fun x hx ↦
    pos_of_mem_compSizesMultiset ((Multiset.mem_sort (· ≥ ·)).mp hx)

/-- The cardinality of `compSizesMultiset G` equals the connected-component count `connCount G`. -/
@[simp]
theorem card_compSizesMultiset {V : Type*} [Finite V] (G : SimpleGraph V) :
    (compSizesMultiset G).card = connCount G := by
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [compSizesMultiset_eq_univ_map, Multiset.card_map, Finset.card_val, Finset.card_univ,
    connCount_eq_fintype_card]

/-- The number of positive parts in `compPartition G` equals the connected-component count
`connCount G`. -/
theorem length_toPosDescList_compPartition {V : Type*} [Finite V] (G : SimpleGraph V) :
    (compPartition G).toPosDescList.length = connCount G := by
  simp

/-- If `e : Fin r ≃ G.ConnectedComponent` enumerates the connected components of `G` in weakly
decreasing order of cardinality, then `compPartition G` is represented by
`List.ofFn (fun i ↦ Nat.card (e i))`. -/
theorem compPartition_eq_ofDescList_of_antitone {V : Type*} [Finite V] (G : SimpleGraph V)
    {r : ℕ} (e : Fin r ≃ G.ConnectedComponent)
    (he : Antitone (fun i : Fin r ↦ Nat.card (e i)))
    (hl : (List.ofFn fun i : Fin r ↦ Nat.card (e i)).Pairwise (· ≥ ·) :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦ he hij.le) :
    compPartition G =
      SeqPartition.ofDescList (List.ofFn fun i : Fin r ↦ Nat.card (e i)) hl := by
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hms : (↑(List.ofFn fun i : Fin r ↦ Nat.card (e i)) : Multiset ℕ) = compSizesMultiset G := by
    rw [compSizesMultiset_eq_univ_map, ← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
    have huniv : (Finset.univ : Finset (Fin r)).val = ↑(List.finRange r) := by
      rw [Fin.univ_def]
    rw [huniv, Multiset.map_coe, List.ofFn_eq_map]
    rfl
  have hsort : (compSizesMultiset G).sort (· ≥ ·) = List.ofFn fun i : Fin r ↦ Nat.card (e i) := by
    rw [← hms, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≥ ·) hl
  have hcongr : ∀ (l₁ l₂ : List ℕ) (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·)),
      l₁ = l₂ → SeqPartition.ofDescList l₁ h₁ = SeqPartition.ofDescList l₂ h₂ := by
    rintro l _ _ _ rfl
    rfl
  rw [compPartition_def]
  exact hcongr _ _ _ hl hsort

/-- The partition power-sum series $p_{\lambda(G)}$ equals the unordered finite product
$\prod_c p_{|c|}$ over all connected components $c$ of $G$. -/
theorem powerSumSeq_compPartition_eq_finprod (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    powerSumSeq k (compPartition G) = ∏ᶠ c : G.ConnectedComponent, powerSum k (Nat.card c) := by
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [compPartition_def, powerSumSeq_ofDescList, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.sort_eq, compSizesMultiset_eq_univ_map, Multiset.map_map, finprod_eq_prod_of_fintype]
  rfl

/-- For any equivalence `e : Fin r ≃ G.ConnectedComponent` (regardless of ordering),
$p_{\lambda(G)} = \prod_{i=1}^r p_{|e(i)|}$. -/
theorem powerSumSeq_compPartition_eq_prod_equiv (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) {r : ℕ} (e : Fin r ≃ G.ConnectedComponent) :
    powerSumSeq k (compPartition G) = ∏ i : Fin r, powerSum k (Nat.card (e i)) := by
  rw [powerSumSeq_compPartition_eq_finprod, ← finprod_eq_of_bijective e e.bijective (fun _ ↦ rfl),
    finprod_eq_prod_of_fintype]

/-- The sum of connected-component cardinalities of a finite simple graph `G` on `V` equals
`Nat.card V`. -/
@[simp]
theorem sum_compSizesMultiset {V : Type*} [Finite V] (G : SimpleGraph V) :
    (compSizesMultiset G).sum = Nat.card V := by
  cases nonempty_fintype V
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  classical
  rw [compSizesMultiset_eq_univ_map]
  change (∑ c : G.ConnectedComponent, Nat.card c) = Nat.card V
  have hcard : ∀ c : G.ConnectedComponent,
      Nat.card c = Fintype.card { v : V // G.connectedComponentMk v = c } := fun c ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ (c.mem_supp_iff v).symm)).symm
  simp_rw [hcard, ← Finset.card_univ, Finset.card_eq_sum_ones]
  rw [Fintype.sum_fiberwise' G.connectedComponentMk (fun _ ↦ (1 : ℕ)),
    ← Finset.card_eq_sum_ones, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The partition $\lambda(G) \vdash |V|$ of connected-component sizes of a finite simple graph
`G` as a canonical `(Nat.card V).Partition`. -/
noncomputable def compNatPartition {V : Type*} [Finite V]
    (G : SimpleGraph V) : (Nat.card V).Partition where
  parts := compSizesMultiset G
  parts_pos {_} hx := pos_of_mem_compSizesMultiset hx
  parts_sum := sum_compSizesMultiset G

/-- Unfolding lemma for `compNatPartition`. -/
theorem compNatPartition_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    compNatPartition G =
      ⟨compSizesMultiset G, fun hx ↦ pos_of_mem_compSizesMultiset hx,
        sum_compSizesMultiset G⟩ := by
  rfl

@[simp, grind =]
theorem compNatPartition_parts {V : Type*} [Finite V] (G : SimpleGraph V) :
    (compNatPartition G).parts = compSizesMultiset G := by
  rfl

/-- `seqPartitionEquivSigmaNatPartition.symm` sends `⟨Nat.card V, compNatPartition G⟩` to
`compPartition G`. -/
theorem seqPartitionEquivSigmaNatPartition_symm_compNatPartition {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    seqPartitionEquivSigmaNatPartition.symm ⟨Nat.card V, compNatPartition G⟩ =
      compPartition G := by
  rw [seqPartitionEquivSigmaNatPartition_symm_apply, compNatPartition_parts, compPartition_def]

/-- `seqPartitionEquivSigmaNatPartition` sends `compPartition G` to
`⟨Nat.card V, compNatPartition G⟩`. -/
@[simp]
theorem seqPartitionEquivSigmaNatPartition_compPartition {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    seqPartitionEquivSigmaNatPartition (compPartition G) =
      ⟨Nat.card V, compNatPartition G⟩ := by
  rw [← seqPartitionEquivSigmaNatPartition_symm_compNatPartition G, Equiv.apply_symm_apply]

/-! ### 3. Component-Constant Colorings and the Monochromatic Power-Sum Identity -/

private theorem walk_apply_eq_of_edgeSet_subset_eqs {V Y : Type*} {G : SimpleGraph V}
    {f : V → Y} (hf : G.edgeSet ⊆ eqs f) :
    ∀ {u v : V}, G.Walk u v → f u = f v
  | _, _, .nil => rfl
  | _, _, .cons hadj p => by
    have heqs : s(_, _) ∈ eqs f := hf (G.mem_edgeSet.mpr hadj)
    exact (s_mem_eqs_iff.mp heqs).2.trans (walk_apply_eq_of_edgeSet_subset_eqs hf p)

/-- Equivalence between assignments `G.ConnectedComponent → Y` on the connected components of `G`
and vertex maps `f : V → Y` satisfying `G.edgeSet ⊆ eqs f` (constant along every edge of `G`). -/
def compMapEquiv {V Y : Type*} (G : SimpleGraph V) :
    (G.ConnectedComponent → Y) ≃ { f : V → Y // G.edgeSet ⊆ eqs f } where
  toFun s :=
    ⟨fun v ↦ s (G.connectedComponentMk v), by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeSet.mp he
        rw [s_mem_eqs_iff]
        exact ⟨G.ne_of_adj hadj,
          congrArg s (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)⟩⟩
  invFun f :=
    SimpleGraph.ConnectedComponent.lift f.1 fun _ _ p _ ↦
      walk_apply_eq_of_edgeSet_subset_eqs f.2 p
  left_inv s :=
    funext fun c ↦ SimpleGraph.ConnectedComponent.ind
      (fun _ ↦ SimpleGraph.ConnectedComponent.lift_mk (G := G)) c
  right_inv f := by
    ext v
    dsimp only
    exact SimpleGraph.ConnectedComponent.lift_mk (G := G)

@[simp, grind =]
theorem compMapEquiv_apply {V Y : Type*} (G : SimpleGraph V) (s : G.ConnectedComponent → Y)
    (v : V) :
    (compMapEquiv G s).1 v = s (G.connectedComponentMk v) := by
  rfl

@[simp, grind =]
theorem compMapEquiv_symm_apply {V Y : Type*} (G : SimpleGraph V)
    (f : { f : V → Y // G.edgeSet ⊆ eqs f }) (v : V) :
    (compMapEquiv G).symm f (G.connectedComponentMk v) = f.1 v := by
  dsimp only [compMapEquiv, Equiv.coe_fn_symm_mk]
  exact SimpleGraph.ConnectedComponent.lift_mk (G := G)

/-- Bijection between `ℕ+`-assignments on the connected components of `G` and `ℕ+`-colorings
`f : V → ℕ+` satisfying `G.edgeSet ⊆ eqs f`. -/
def compColoringEquiv {V : Type*} (G : SimpleGraph V) :
    (G.ConnectedComponent → ℕ+) ≃ { f : V → ℕ+ // G.edgeSet ⊆ eqs f } :=
  compMapEquiv G

@[simp, grind =]
theorem compColoringEquiv_apply {V : Type*} (G : SimpleGraph V) (s : G.ConnectedComponent → ℕ+)
    (v : V) :
    (compColoringEquiv G s).1 v = s (G.connectedComponentMk v) := by
  rfl

@[simp, grind =]
theorem compColoringEquiv_symm_apply {V : Type*} (G : SimpleGraph V)
    (f : { f : V → ℕ+ // G.edgeSet ⊆ eqs f }) (v : V) :
    (compColoringEquiv G).symm f (G.connectedComponentMk v) = f.1 v := by
  exact compMapEquiv_symm_apply G f v

/-- For any component coloring `s : G.ConnectedComponent → ℕ+`, the coloring monomial of
`compColoringEquiv G s` factors across connected components as $\prod_c x_{s(c)}^{|c|}$. -/
theorem coloringMonomial_compColoringEquiv (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) (s : G.ConnectedComponent → ℕ+) :
    coloringMonomial k (compColoringEquiv G s).1 =
      ∏ᶠ c : G.ConnectedComponent, (MvPowerSeries.X (s c) : MvPowerSeries ℕ+ k) ^ Nat.card c := by
  cases nonempty_fintype V
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  classical
  rw [coloringMonomial_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  simp only [compColoringEquiv_apply]
  rw [← Fintype.prod_fiberwise' G.connectedComponentMk
    (fun c : G.ConnectedComponent ↦ (MvPowerSeries.X (s c) : MvPowerSeries ℕ+ k))]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [Finset.prod_const, Finset.card_univ]
  have heq_card : Fintype.card { v : V // G.connectedComponentMk v = c } = Nat.card c := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ (c.mem_supp_iff v).symm)
  rw [heq_card]

/-- Summing `coloringMonomial k f` over all `f : V → ℕ+` constant along every edge of a finite
simple graph `H` yields the partition power-sum series `powerSumSeq k (compPartition H)`. -/
theorem formalSum_coloringMonomial_edgeSet_subset_eqs (k : Type*) [CommRing k]
    {V : Type*} [Finite V] (H : SimpleGraph V) :
    formalSum (fun f : { f : V → ℕ+ // H.edgeSet ⊆ eqs f } ↦ coloringMonomial k f.1) =
      powerSumSeq k (compPartition H) := by
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let r : ℕ := Fintype.card H.ConnectedComponent
  let e : Fin r ≃ H.ConnectedComponent := (Fintype.equivFin H.ConnectedComponent).symm
  let eArr : (Fin r → ℕ+) ≃ (H.ConnectedComponent → ℕ+) :=
    Equiv.arrowCongr e (Equiv.refl ℕ+)
  rw [← formalSum_equiv (compColoringEquiv H),
    formalSum_congr (coloringMonomial_compColoringEquiv k H), ← formalSum_equiv eArr]
  have hterm : ∀ t : Fin r → ℕ+,
      (∏ᶠ c : H.ConnectedComponent,
          (MvPowerSeries.X (eArr t c) : MvPowerSeries ℕ+ k) ^ Nat.card c) =
        ∏ i : Fin r, (MvPowerSeries.X (t i) : MvPowerSeries ℕ+ k) ^ Nat.card (e i) := by
    intro t
    rw [← finprod_eq_of_bijective e e.bijective (fun _ ↦ rfl), finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have happ : eArr t (e i) = t i := by
      simp [eArr, Equiv.arrowCongr_apply]
    rw [happ]
  rw [formalSum_congr hterm,
    ← prod_fin_formalSum (F := fun (i : Fin r) (j : ℕ+) ↦
      (MvPowerSeries.X j : MvPowerSeries ℕ+ k) ^ Nat.card (e i))
      (fun i ↦ isCoeffFinite_X_pow (natCard_connectedComponent_pos (e i))),
    powerSumSeq_compPartition_eq_prod_equiv k H e]
  exact Finset.prod_congr rfl fun i _ ↦
    (powerSum_of_pos (natCard_connectedComponent_pos (e i))).symm

private theorem edgeSet_fromEdgeSet_of_subset_offDiagSym2 {V : Type*} {B : Set (Sym2 V)}
    (hB : B ⊆ offDiagSym2 V) : (SimpleGraph.fromEdgeSet B).edgeSet = B := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Sym2.mem_diagSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_offDiagSym2_iff.mp (hB h)⟩⟩

/-- For any finite vertex type `V` and any edge subset `B ⊆ offDiagSym2 V`, summing
`coloringMonomial k f` over all `f : V → ℕ+` satisfying `B ⊆ eqs f` equals
`powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet B))`. -/
theorem lem_eqs_sum (k : Type*) [CommRing k] {V : Type*} [Finite V] {B : Set (Sym2 V)}
    (hB : B ⊆ offDiagSym2 V) :
    formalSum (fun f : { f : V → ℕ+ // B ⊆ eqs f } ↦ coloringMonomial k f.1) =
      powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet B)) := by
  have heq : B = (SimpleGraph.fromEdgeSet B).edgeSet :=
    (edgeSet_fromEdgeSet_of_subset_offDiagSym2 hB).symm
  conv_lhs => rw [heq]
  exact formalSum_coloringMonomial_edgeSet_subset_eqs k (SimpleGraph.fromEdgeSet B)

/-! ### 4. Generalized Weighted Broken-Circuit Formula for `chromSym` -/

/-- Generalized weighted broken-circuit formula for the chromatic symmetric function: for any
finite simple graph `G`, any edge labeling `ℓ : G.edgeSet → X` into a linear order, any set `𝔉`
of broken circuits of `G`, and any weights `a : 𝔉 → k`,
$$X_G = \sum_{F \subseteq E} (-1)^{|F|} \left(\prod_{K \in \mathfrak{K},\, K \subseteq F}
a_K\right) p_{\lambda(V, F)}.$$ -/
theorem thm_chromsym_varis {V X k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → k) :
    chromSym k G =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : k) ^ (F : Set (Sym2 V)).ncard •
          ((∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) •
            powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))))) := by
  classical
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet } := (Set.toFinite G.edgeSet).powerset
  let w : { F : Set (Sym2 V) // F ⊆ G.edgeSet } → k := fun F ↦
    (-1 : k) ^ (F : Set (Sym2 V)).ncard *
      ∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1
  have hstep1 : ∀ f : V → ℕ+,
      (if IsProperColoring G f then coloringMonomial k f else 0) =
        ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
          if (F : Set (Sym2 V)) ⊆ eqs f then w F • coloringMonomial k f else 0 := by
    intro f
    have hprop : (if IsProperColoring G f then coloringMonomial k f else 0) =
        ((iverson (G.edgeSet ∩ eqs f = ∅) : ℤ) : k) • coloringMonomial k f := by
      rw [isProperColoring_iff_edgeSet_inter_eqs_eq_empty, intCast_iverson]
      split_ifs <;> simp
    rw [hprop, ← lem_NBCm_moeb G ℓ h𝔉 a f]
    let eInter : { F : { F : Set (Sym2 V) // F ⊆ G.edgeSet } // (F : Set (Sym2 V)) ⊆ eqs f } ≃
        { B : Set (Sym2 V) // B ⊆ G.edgeSet ∩ eqs f } :=
      { toFun := fun F ↦ ⟨F.1.1, Set.subset_inter F.1.2 F.2⟩
        invFun := fun B ↦ ⟨⟨B.1, fun _ hx ↦ (B.2 hx).1⟩, fun _ hx ↦ (B.2 hx).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hreidx :
        (∑ᶠ B : { B : Set (Sym2 V) // B ⊆ G.edgeSet ∩ eqs f },
          (-1 : k) ^ (B : Set (Sym2 V)).ncard *
            ∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (B : Set (Sym2 V)) }, a K.1) =
          ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
            if (F : Set (Sym2 V)) ⊆ eqs f then w F else 0 := by
      rw [← finsum_eq_of_bijective eInter eInter.bijective (f := fun F ↦ w F.1) (fun _ ↦ rfl),
        finsum_subtype_eq_finsum_cond (p := fun F : { F : Set (Sym2 V) // F ⊆ G.edgeSet } ↦
          (F : Set (Sym2 V)) ⊆ eqs f) (f := w)]
      exact finsum_congr fun F ↦ finsum_eq_if
    rw [hreidx]
    cases nonempty_fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet }
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_smul]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    split_ifs <;> simp
  have hcf : ∀ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
      IsCoeffFinite (fun f : V → ℕ+ ↦
        if (F : Set (Sym2 V)) ⊆ eqs f then w F • coloringMonomial k f else 0) := by
    intro F
    refine isCoeffFinite_subtype_ite (fun f : V → ℕ+ ↦ (F : Set (Sym2 V)) ⊆ eqs f) ?_
    have hmul := isCoeffFinite_mul_left (isCoeffFinite_coloringMonomial k (V := V))
      (MvPowerSeries.C (w F))
    simpa only [MvPowerSeries.smul_eq_C_mul] using hmul
  rw [chromSym_def, formalSum_subtype_ite (IsProperColoring G) (coloringMonomial k),
    formalSum_congr hstep1, ← formalSum_finsum_comm _ hcf]
  refine finsum_congr fun F ↦ ?_
  have hF_off : (F : Set (Sym2 V)) ⊆ offDiagSym2 V :=
    F.2.trans fun _ he ↦ mem_offDiagSym2_iff.mpr (G.not_isDiag_of_mem_edgeSet he)
  rw [← formalSum_subtype_ite (fun f : V → ℕ+ ↦ (F : Set (Sym2 V)) ⊆ eqs f)
      (fun f : V → ℕ+ ↦ w F • coloringMonomial k f),
    ← formalSum_smul_left
      (isCoeffFinite_subtype (fun f : V → ℕ+ ↦ (F : Set (Sym2 V)) ⊆ eqs f)
        (isCoeffFinite_coloringMonomial k)) (w F),
    lem_eqs_sum k hF_off]
  exact mul_smul ((-1 : k) ^ (F : Set (Sym2 V)).ncard)
    (∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) _

private theorem neg_one_pow_smul_smul_eq_mul {k : Type*} [CommRing k] (n : ℕ) (r : k)
    (P : MvPowerSeries ℕ+ k) :
    (-1 : k) ^ n • (r • P) =
      (-1 : MvPowerSeries ℕ+ k) ^ n * MvPowerSeries.C r * P := by
  rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_pow, map_neg, map_one,
    mul_assoc]

/-- Ring-multiplication variant of `thm_chromsym_varis` over the subtype
`{ F : Set (Sym2 V) // F ⊆ G.edgeSet }`. -/
theorem thm_chromsym_varis_mul {V X k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → k) :
    chromSym k G =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : MvPowerSeries ℕ+ k) ^ (F : Set (Sym2 V)).ncard *
          MvPowerSeries.C (∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) *
          powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))) := by
  rw [thm_chromsym_varis G ℓ h𝔉 a]
  exact finsum_congr fun F ↦ neg_one_pow_smul_smul_eq_mul _ _ _

/-- Powerset (`∑ᶠ F ∈ 𝒫 G.edgeSet`) variant of `thm_chromsym_varis`. -/
theorem thm_chromsym_varis_mem_powerset {V X k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → k) :
    chromSym k G =
      ∑ᶠ F ∈ 𝒫 G.edgeSet,
        (-1 : MvPowerSeries ℕ+ k) ^ F.ncard *
          MvPowerSeries.C (∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ F }, a K.1) *
          powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet F)) := by
  rw [thm_chromsym_varis_mul G ℓ h𝔉 a]
  exact finsum_set_coe_eq_finsum_mem (𝒫 G.edgeSet)
    (f := fun F : Set (Sym2 V) ↦
      (-1 : MvPowerSeries ℕ+ k) ^ F.ncard *
        MvPowerSeries.C (∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ F }, a K.1) *
        powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet F)))

/-! ### 5. Specializations (`𝔉`-Free, NBC, Unfiltered), Symmetry, and Non-Vacuity on $K_3$ -/

/-- $\mathfrak{K}$-free alternating-sum formula for `chromSym k G`, deduced from
`thm_chromsym_varis` by setting all broken-circuit weights to `0`. -/
theorem cor_chromsym_K_free {V X k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) :
    chromSym k G =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F },
        (-1 : MvPowerSeries ℕ+ k) ^ (F : Set (Sym2 V)).ncard *
          powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))) := by
  classical
  rw [thm_chromsym_varis_mul G ℓ h𝔉 (fun _ ↦ (0 : k))]
  let term : Set (Sym2 V) → MvPowerSeries ℕ+ k := fun F ↦
    (-1 : MvPowerSeries ℕ+ k) ^ F.ncard * powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet F))
  have hzero : ∀ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
      (-1 : MvPowerSeries ℕ+ k) ^ (F : Set (Sym2 V)).ncard *
          MvPowerSeries.C
            (∏ᶠ _ : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, (0 : k)) *
          powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))) =
        if IsKFree 𝔉 (F : Set (Sym2 V)) then term F.1 else 0 := by
    intro F
    rw [finprod_zero_eq_ite_isKFree_of_finite 𝔉 (Set.toFinite (F : Set (Sym2 V)))]
    split_ifs <;> simp [term]
  rw [finsum_congr hzero]
  let eFree : { F : { F : Set (Sym2 V) // F ⊆ G.edgeSet } // IsKFree 𝔉 F.1 } ≃
      { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F } :=
    { toFun := fun F ↦ ⟨F.1.1, F.1.2, F.2⟩
      invFun := fun F ↦ ⟨⟨F.1, F.2.1⟩, F.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← finsum_eq_of_bijective eFree eFree.bijective (f := fun F ↦ term F.1.1) (fun _ ↦ rfl),
    finsum_subtype_eq_finsum_cond (p := fun F : { F : Set (Sym2 V) // F ⊆ G.edgeSet } ↦
      IsKFree 𝔉 F.1) (f := fun F ↦ term F.1)]
  exact finsum_congr fun _ ↦ finsum_eq_if.symm

/-- Non-broken-circuit (Stanley) formula for `chromSym k G` under an arbitrary edge labeling
`ℓ : G.edgeSet → X` into a linear order, deduced from `cor_chromsym_K_free` by taking `𝔉` to be
the set of all broken circuits of `G`. -/
theorem cor_chromsym_NBC {V X k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (ℓ : G.edgeSet → X) :
    chromSym k G =
      ∑ᶠ F : { F : Set (Sym2 V) //
          F ⊆ G.edgeSet ∧ IsKFree { K | IsGraphBrokenCircuit G ℓ K } F },
        (-1 : MvPowerSeries ℕ+ k) ^ (F : Set (Sym2 V)).ncard *
          powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))) :=
  cor_chromsym_K_free G ℓ fun _ hK ↦ hK

/-- Unfiltered subset-expansion formula for `chromSym k G`:
$$X_G = \sum_{F \subseteq E} (-1)^{|F|} p_{\lambda(V, F)},$$
deduced from `thm_chromsym_varis` with `X = PUnit` and `𝔉 = ∅`. -/
theorem thm_chromsym_empty {V k : Type*} [Finite V] [CommRing k] (G : SimpleGraph V) :
    chromSym k G =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : MvPowerSeries ℕ+ k) ^ (F : Set (Sym2 V)).ncard *
          powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))) := by
  rw [thm_chromsym_varis_mul G (fun _ : G.edgeSet ↦ PUnit.unit.{1})
    (𝔉 := (∅ : Set (Set (Sym2 V)))) (fun _ hK ↦ False.elim hK) (fun x ↦ False.elim x.2)]
  refine finsum_congr fun F ↦ ?_
  have hempty : IsEmpty { K : (∅ : Set (Set (Sym2 V))) // (K : Set (Sym2 V)) ⊆ F.1 } :=
    ⟨fun x ↦ x.1.2⟩
  rw [finprod_of_isEmpty, map_one, mul_one]

/-- Powerset (`∑ᶠ F ∈ 𝒫 G.edgeSet`) variant of `thm_chromsym_empty`. -/
theorem thm_chromsym_empty_mem_powerset {V k : Type*} [Finite V] [CommRing k]
    (G : SimpleGraph V) :
    chromSym k G =
      ∑ᶠ F ∈ 𝒫 G.edgeSet,
        (-1 : MvPowerSeries ℕ+ k) ^ F.ncard *
          powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet F)) := by
  rw [thm_chromsym_empty G]
  exact finsum_set_coe_eq_finsum_mem (𝒫 G.edgeSet)
    (f := fun F : Set (Sym2 V) ↦
      (-1 : MvPowerSeries ℕ+ k) ^ F.ncard *
        powerSumSeq k (compPartition (SimpleGraph.fromEdgeSet F)))

/-- For every finite simple graph `G`, the chromatic symmetric function `chromSym k G` belongs to
the subalgebra `symmetricFunctions k` of symmetric bounded-degree formal power series. -/
theorem chromSym_mem_symmetricFunctions (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    chromSym k G ∈ symmetricFunctions k := by
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet } := (Set.toFinite G.edgeSet).powerset
  cases nonempty_fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet }
  rw [thm_chromsym_empty G, finsum_eq_sum_of_fintype]
  refine (symmetricFunctions k).sum_mem fun F _ ↦ (symmetricFunctions k).mul_mem ?_
    (powerSumSeq_mem_symmetricFunctions k _)
  exact (symmetricFunctions k).pow_mem ((symmetricFunctions k).neg_mem
    (symmetricFunctions k).one_mem) _

/-- Over $\mathbb{Z}$, the chromatic symmetric function of every finite simple graph is nonzero
(witnessed by any injective `ℕ+`-coloring of the finite vertex set). -/
theorem chromSym_int_ne_zero {V : Type*} [Finite V] (G : SimpleGraph V) :
    chromSym ℤ G ≠ 0 := by
  cases nonempty_fintype V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f₀ : { f : V → ℕ+ // IsProperColoring G f } :=
    ⟨fun v ↦ (e v).1.succPNat, isProperColoring_iff.mpr fun _ _ hadj heq ↦
      G.ne_of_adj hadj (e.injective (Fin.ext
        (by simpa [Nat.succPNat_coe] using congrArg PNat.val heq)))⟩
  let m₀ : ℕ+ →₀ ℕ := ∑ᶠ v : V, Finsupp.single (f₀.1 v) 1
  intro hzero
  have hc0 : MvPowerSeries.coeff m₀ (chromSym ℤ G) = 0 := by
    rw [hzero, map_zero]
  classical
  have hm_fin : (Function.support fun f : { f : V → ℕ+ // IsProperColoring G f } ↦
      MvPowerSeries.coeff m₀ (coloringMonomial ℤ f.1)).Finite :=
    isCoeffFinite_iff.mp (isCoeffFinite_properColoring_coloringMonomial ℤ G) m₀
  have hf₀_coeff : MvPowerSeries.coeff m₀ (coloringMonomial ℤ f₀.1) = 1 := by
    rw [coeff_coloringMonomial, ite_eq_left rfl]
  have hf₀_mem : f₀ ∈ hm_fin.toFinset := by
    rw [hm_fin.mem_toFinset, Function.mem_support, hf₀_coeff]
    exact one_ne_zero
  have hle : (1 : ℤ) ≤ MvPowerSeries.coeff m₀ (chromSym ℤ G) := by
    rw [chromSym_def, coeff_formalSum, finsum_eq_sum _ hm_fin, ← hf₀_coeff]
    refine Finset.single_le_sum
      (f := fun f : { f : V → ℕ+ // IsProperColoring G f } ↦
        MvPowerSeries.coeff m₀ (coloringMonomial ℤ f.1))
      (fun f _ ↦ ?_) hf₀_mem
    rw [coeff_coloringMonomial]
    split_ifs <;> omega
  omega

/-- Explicit injective edge labeling on `K₃ = (⊤ : SimpleGraph (Fin 3))` sending unordered vertex
pairs `{a, b}` to `2 ^ a + 2 ^ b` (`s(0, 1) ↦ 3`, `s(0, 2) ↦ 5`, `s(1, 2) ↦ 6`). -/
def k3EdgeLabeling (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) : ℕ :=
  Sym2.lift ⟨fun a b : Fin 3 ↦ 2 ^ a.1 + 2 ^ b.1, fun _ _ ↦ Nat.add_comm _ _⟩ e.1

/-- Unfolding lemma for `k3EdgeLabeling`. -/
theorem k3EdgeLabeling_def (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    k3EdgeLabeling e =
      Sym2.lift ⟨fun a b : Fin 3 ↦ 2 ^ a.1 + 2 ^ b.1, fun _ _ ↦ Nat.add_comm _ _⟩ e.1 := by
  rfl

@[simp, grind =]
theorem k3EdgeLabeling_mk (a b : Fin 3) (h : s(a, b) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    k3EdgeLabeling ⟨s(a, b), h⟩ = 2 ^ a.1 + 2 ^ b.1 := by
  rfl

/-- Non-vacuity witness on the triangle graph `K₃ = (⊤ : SimpleGraph (Fin 3))` over `ℤ`:
`k3EdgeLabeling` is injective, the broken circuit `K₀ = {s(0, 1), s(0, 2)}` formed by deleting the
maximum-label edge `s(1, 2)` from the `3`-cycle `[0, 1, 2, 0]` is nonempty, the singleton family
`𝔉 = {K₀}` satisfies all hypotheses of `thm_chromsym_varis`, and `chromSym ℤ K₃ ≠ 0`. -/
theorem chromSym_varis_nonvacuous_completeGraph_fin3 :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    let K₀ : Set (Sym2 (Fin 3)) := {s(0, 1), s(0, 2)}
    let 𝔉 : Set (Set (Sym2 (Fin 3))) := {K₀}
    Function.Injective k3EdgeLabeling ∧
      𝔉.Nonempty ∧
      (∀ K ∈ 𝔉, IsGraphBrokenCircuit K₃ k3EdgeLabeling K ∧ K.Nonempty) ∧
      chromSym ℤ K₃ ≠ 0 ∧
      ∀ a : 𝔉 → ℤ,
        chromSym ℤ K₃ =
          ∑ᶠ F : { F : Set (Sym2 (Fin 3)) // F ⊆ K₃.edgeSet },
            (-1 : ℤ) ^ (F : Set (Sym2 (Fin 3))).ncard •
              ((∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 (Fin 3))) ⊆ (F : Set (Sym2 (Fin 3))) }, a K.1) •
                powerSumSeq ℤ (compPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin 3)))))) :=
  by
    dsimp only
    have hinj : Function.Injective k3EdgeLabeling := by
      rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
      ext : 1
      induction p₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction p₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hne₁ : a₁ ≠ b₁ := by simpa using hp₁
          have hne₂ : a₂ ≠ b₂ := by simpa using hp₂
          change 2 ^ a₁.1 + 2 ^ b₁.1 = 2 ^ a₂.1 + 2 ^ b₂.1 at heq
          fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
            simp_all
    let C₃ : Set (Sym2 (Fin 3)) := {s(0, 1), s(1, 2), s(0, 2)}
    have hcyc : IsGraphCycle (⊤ : SimpleGraph (Fin 3)) [0, 1, 2, 0] := by
      rw [isGraphCycle_iff]
      refine ⟨by decide, rfl, by decide, fun i hi ↦ ?_⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
        simp only [List.length_cons, List.length_nil] at hi
        omega
      rcases hi3 with rfl | rfl | rfl <;> simp
    have hcedges : cycleEdgeSet ([0, 1, 2, 0] : List (Fin 3)) = C₃ := by
      ext e
      simp only [mem_cycleEdgeSet_iff, List.length_cons, List.length_nil, C₃,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi3 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr Sym2.eq_swap)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, Sym2.eq_swap⟩
    have hcirc : IsGraphCircuit (⊤ : SimpleGraph (Fin 3)) C₃ :=
      isGraphCircuit_iff.mpr ⟨[0, 1, 2, 0], hcyc, hcedges⟩
    have hbc : IsGraphBrokenCircuit (⊤ : SimpleGraph (Fin 3)) k3EdgeLabeling
        {s(0, 1), s(0, 2)} := by
      rw [isGraphBrokenCircuit_iff]
      refine ⟨C₃, hcirc, ⟨s(1, 2), by simp⟩, by simp [C₃], ?_, ?_⟩
      · rintro ⟨e', he'_edge⟩ he'C hle
        ext : 1
        simp only [C₃, Set.mem_insert_iff, Set.mem_singleton_iff] at he'C
        rcases he'C with rfl | rfl | rfl
        · simp at hle
        · rfl
        · simp at hle
      · ext e
        simp only [C₃, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
        constructor
        · rintro (rfl | rfl) <;> refine ⟨?_, by decide⟩ <;> simp
        · rintro ⟨rfl | rfl | rfl, hne⟩
          · exact Or.inl rfl
          · exact False.elim (hne rfl)
          · exact Or.inr rfl
    have h𝔉 : ∀ K ∈ ({({s(0, 1), s(0, 2)} : Set (Sym2 (Fin 3)))} : Set (Set (Sym2 (Fin 3)))),
        IsGraphBrokenCircuit (⊤ : SimpleGraph (Fin 3)) k3EdgeLabeling K := by
      rintro K rfl
      exact hbc
    refine ⟨hinj, Set.singleton_nonempty _, ?_, chromSym_int_ne_zero _, fun a ↦
      thm_chromsym_varis _ k3EdgeLabeling h𝔉 a⟩
    rintro K rfl
    exact ⟨hbc, hbc.nonempty⟩

/-! ### 6. Canonical `TauCeti.SymmetricFunction` and Homogeneous Stable Avatars -/

/-- The chromatic symmetric function $X_G \in \Lambda_{\mathbf{k}}$ of a finite simple graph `G`
as an element of `TauCeti.SymmetricFunction k`. -/
noncomputable def chromSymFunc (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) : TauCeti.SymmetricFunction k :=
  (symmetricFunctionsAlgEquiv k).symm ⟨chromSym k G, chromSym_mem_symmetricFunctions k G⟩

/-- Unfolding lemma for `chromSymFunc`. -/
theorem chromSymFunc_def (k : Type*) [CommRing k] {V : Type*} [Finite V] (G : SimpleGraph V) :
    chromSymFunc k G =
      (symmetricFunctionsAlgEquiv k).symm
        ⟨chromSym k G, chromSym_mem_symmetricFunctions k G⟩ := by
  rfl

theorem symmetricFunctionsAlgEquiv_chromSymFunc (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    symmetricFunctionsAlgEquiv k (chromSymFunc k G) =
      ⟨chromSym k G, chromSym_mem_symmetricFunctions k G⟩ := by
  rw [chromSymFunc_def, AlgEquiv.apply_symm_apply]

@[simp, grind =]
theorem coe_symmetricFunctionsAlgEquiv_chromSymFunc (k : Type*) [CommRing k] {V : Type*}
    [Finite V] (G : SimpleGraph V) :
    (symmetricFunctionsAlgEquiv k (chromSymFunc k G) : MvPowerSeries ℕ+ k) = chromSym k G :=
  congrArg Subtype.val (symmetricFunctionsAlgEquiv_chromSymFunc k G)

private theorem ext_seriesOfSymmetricFunctionAlgHom {k : Type*} [CommRing k]
    {x y : TauCeti.SymmetricFunction k}
    (h : seriesOfSymmetricFunctionAlgHom k x = seriesOfSymmetricFunctionAlgHom k y) :
    x = y := by
  apply (symmetricFunctionsAlgEquiv k).injective
  apply Subtype.ext
  rwa [coe_symmetricFunctionsAlgEquiv, coe_symmetricFunctionsAlgEquiv,
    ← seriesOfSymmetricFunctionAlgHom_apply, ← seriesOfSymmetricFunctionAlgHom_apply]

private theorem seriesOfSymmetricFunctionAlgHom_chromSymFunc (k : Type*) [CommRing k]
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    seriesOfSymmetricFunctionAlgHom k (chromSymFunc k G) = chromSym k G := by
  rw [seriesOfSymmetricFunctionAlgHom_apply, ← coe_symmetricFunctionsAlgEquiv,
    coe_symmetricFunctionsAlgEquiv_chromSymFunc]

private theorem seriesOfSymmetricFunctionAlgHom_of_compNatPartition (k : Type*) [CommRing k]
    {V : Type*} [Finite V] (H : SimpleGraph V) :
    seriesOfSymmetricFunctionAlgHom k
        (DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (Nat.card V)
          (TauCeti.stablePsumPartBases k (compNatPartition H))) =
      powerSumSeq k (compPartition H) := by
  rw [seriesOfSymmetricFunctionAlgHom_apply, ← coe_symmetricFunctionsAlgEquiv,
    coe_symmetricFunctionsAlgEquiv_of_stablePsumPart,
    seqPartitionEquivSigmaNatPartition_symm_compNatPartition]

/-- Generalized weighted broken-circuit formula for `chromSymFunc k G` in
`TauCeti.SymmetricFunction k` in terms of `TauCeti.stablePsumPartBases` and `compNatPartition`. -/
theorem thm_chromsym_varis_symmetricFunction {V X k : Type*} [Finite V] [LinearOrder X]
    [CommRing k] (G : SimpleGraph V) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → k) :
    chromSymFunc k G =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : k) ^ (F : Set (Sym2 V)).ncard •
          ((∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) •
            DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (Nat.card V)
              (TauCeti.stablePsumPartBases k
                (compNatPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))))) := by
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet } := (Set.toFinite G.edgeSet).powerset
  cases nonempty_fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet }
  apply ext_seriesOfSymmetricFunctionAlgHom
  rw [seriesOfSymmetricFunctionAlgHom_chromSymFunc, thm_chromsym_varis G ℓ h𝔉 a,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [map_smul, map_smul, seriesOfSymmetricFunctionAlgHom_of_compNatPartition]

/-- $\mathfrak{K}$-free alternating-sum formula for `chromSymFunc k G` in
`TauCeti.SymmetricFunction k`. -/
theorem cor_chromsym_K_free_symmetricFunction {V X k : Type*} [Finite V] [LinearOrder X]
    [CommRing k] (G : SimpleGraph V) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) :
    chromSymFunc k G =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F },
        (-1 : TauCeti.SymmetricFunction k) ^ (F : Set (Sym2 V)).ncard *
          DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (Nat.card V)
            (TauCeti.stablePsumPartBases k
              (compNatPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))))) := by
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet } := (Set.toFinite G.edgeSet).powerset
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F } :=
    Finite.of_injective (fun F : { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F } ↦
      (⟨F.1, F.2.1⟩ : { F : Set (Sym2 V) // F ⊆ G.edgeSet }))
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val :
        { F : Set (Sym2 V) // F ⊆ G.edgeSet } → Set (Sym2 V)) h))
  cases nonempty_fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F }
  apply ext_seriesOfSymmetricFunctionAlgHom
  rw [seriesOfSymmetricFunctionAlgHom_chromSymFunc, cor_chromsym_K_free G ℓ h𝔉,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one, seriesOfSymmetricFunctionAlgHom_of_compNatPartition]

/-- Non-broken-circuit (Stanley) formula for `chromSymFunc k G` in
`TauCeti.SymmetricFunction k`. -/
theorem cor_chromsym_NBC_symmetricFunction {V X k : Type*} [Finite V] [LinearOrder X]
    [CommRing k] (G : SimpleGraph V) (ℓ : G.edgeSet → X) :
    chromSymFunc k G =
      ∑ᶠ F : { F : Set (Sym2 V) //
          F ⊆ G.edgeSet ∧ IsKFree { K | IsGraphBrokenCircuit G ℓ K } F },
        (-1 : TauCeti.SymmetricFunction k) ^ (F : Set (Sym2 V)).ncard *
          DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (Nat.card V)
            (TauCeti.stablePsumPartBases k
              (compNatPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))))) :=
  cor_chromsym_K_free_symmetricFunction G ℓ fun _ hK ↦ hK

/-- Unfiltered subset-expansion formula for `chromSymFunc k G` in `TauCeti.SymmetricFunction k`. -/
theorem thm_chromsym_empty_symmetricFunction {V k : Type*} [Finite V] [CommRing k]
    (G : SimpleGraph V) :
    chromSymFunc k G =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : TauCeti.SymmetricFunction k) ^ (F : Set (Sym2 V)).ncard *
          DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (Nat.card V)
            (TauCeti.stablePsumPartBases k
              (compNatPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))))) := by
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet } := (Set.toFinite G.edgeSet).powerset
  cases nonempty_fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet }
  apply ext_seriesOfSymmetricFunctionAlgHom
  rw [seriesOfSymmetricFunctionAlgHom_chromSymFunc, thm_chromsym_empty G,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one, seriesOfSymmetricFunctionAlgHom_of_compNatPartition]

/-- Homogeneous degree-`Nat.card V` stable symmetric polynomial avatar of the chromatic symmetric
function $X_G \in \Lambda_{\mathbf{k}}^{|V|}$. -/
noncomputable def chromSymStable (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) : TauCeti.stableSymmetricSubmodule k (Nat.card V) :=
  chromSymFunc k G (Nat.card V)

/-- Unfolding lemma for `chromSymStable`. -/
theorem chromSymStable_def (k : Type*) [CommRing k] {V : Type*} [Finite V] (G : SimpleGraph V) :
    chromSymStable k G = chromSymFunc k G (Nat.card V) := by
  rfl

private theorem smul_directSum_of {k : Type*} [CommRing k] (r : k) (n : ℕ)
    (u : TauCeti.stableSymmetricSubmodule k n) :
    r • DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m) n u =
      DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule k m) n (r • u) := by
  rw [← DirectSum.lof_eq_of k ℕ (fun m ↦ TauCeti.stableSymmetricSubmodule k m) n u,
    ← DirectSum.lof_eq_of k ℕ (fun m ↦ TauCeti.stableSymmetricSubmodule k m) n (r • u),
    map_smul]

private theorem neg_one_pow_mul_directSum_of {k : Type*} [CommRing k] (m n : ℕ)
    (u : TauCeti.stableSymmetricSubmodule k n) :
    (-1 : TauCeti.SymmetricFunction k) ^ m *
        DirectSum.of (fun r ↦ TauCeti.stableSymmetricSubmodule k r) n u =
      DirectSum.of (fun r ↦ TauCeti.stableSymmetricSubmodule k r) n ((-1 : k) ^ m • u) := by
  have halg : (-1 : TauCeti.SymmetricFunction k) ^ m = algebraMap k _ ((-1 : k) ^ m) := by
    rw [map_pow, map_neg, map_one]
  rw [halg, ← Algebra.smul_def, smul_directSum_of]

/-- Unfiltered subset-expansion formula for the homogeneous chromatic symmetric function
`chromSymStable k G` in `TauCeti.stableSymmetricSubmodule k (Nat.card V)`. -/
theorem thm_chromsym_empty_stable {V k : Type*} [Finite V] [CommRing k] (G : SimpleGraph V) :
    chromSymStable k G =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : k) ^ (F : Set (Sym2 V)).ncard •
          TauCeti.stablePsumPartBases k
            (compNatPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))) := by
  classical
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet } := (Set.toFinite G.edgeSet).powerset
  cases nonempty_fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet }
  rw [chromSymStable_def, thm_chromsym_empty_symmetricFunction G,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [neg_one_pow_mul_directSum_of, ← DirectSum.lof_eq_of k]
  rw [← map_sum, DirectSum.lof_eq_of, DirectSum.of_eq_same]

/-- `chromSymFunc k G` is concentrated in homogeneous degree `Nat.card V`, where it equals
`DirectSum.of _ (Nat.card V) (chromSymStable k G)`. -/
theorem chromSymFunc_eq_of_chromSymStable (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    chromSymFunc k G =
      DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (Nat.card V)
        (chromSymStable k G) := by
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet } := (Set.toFinite G.edgeSet).powerset
  cases nonempty_fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet }
  rw [thm_chromsym_empty_symmetricFunction G, thm_chromsym_empty_stable G,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [neg_one_pow_mul_directSum_of, ← DirectSum.lof_eq_of k]
  rw [map_sum]

/-- Generalized weighted broken-circuit formula for the homogeneous chromatic symmetric function
`chromSymStable k G` in `TauCeti.stableSymmetricSubmodule k (Nat.card V)`. -/
theorem thm_chromsym_varis_stable {V X k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → k) :
    chromSymStable k G =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : k) ^ (F : Set (Sym2 V)).ncard •
          ((∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) •
            TauCeti.stablePsumPartBases k
              (compNatPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))))) := by
  classical
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet } := (Set.toFinite G.edgeSet).powerset
  cases nonempty_fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet }
  rw [chromSymStable_def, thm_chromsym_varis_symmetricFunction G ℓ h𝔉 a,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [smul_directSum_of, ← DirectSum.lof_eq_of k]
  rw [← map_sum, DirectSum.lof_eq_of, DirectSum.of_eq_same]

/-- $\mathfrak{K}$-free alternating-sum formula for the homogeneous chromatic symmetric function
`chromSymStable k G` in `TauCeti.stableSymmetricSubmodule k (Nat.card V)`. -/
theorem cor_chromsym_K_free_stable {V X k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) :
    chromSymStable k G =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F },
        (-1 : k) ^ (F : Set (Sym2 V)).ncard •
          TauCeti.stablePsumPartBases k
            (compNatPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))) := by
  classical
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet } := (Set.toFinite G.edgeSet).powerset
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F } :=
    Finite.of_injective (fun F : { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F } ↦
      (⟨F.1, F.2.1⟩ : { F : Set (Sym2 V) // F ⊆ G.edgeSet }))
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val :
        { F : Set (Sym2 V) // F ⊆ G.edgeSet } → Set (Sym2 V)) h))
  cases nonempty_fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F }
  rw [chromSymStable_def, cor_chromsym_K_free_symmetricFunction G ℓ h𝔉,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [neg_one_pow_mul_directSum_of, ← DirectSum.lof_eq_of k]
  rw [← map_sum, DirectSum.lof_eq_of, DirectSum.of_eq_same]

/-- Non-broken-circuit (Stanley) formula for the homogeneous chromatic symmetric function
`chromSymStable k G` in `TauCeti.stableSymmetricSubmodule k (Nat.card V)`. -/
theorem cor_chromsym_NBC_stable {V X k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (ℓ : G.edgeSet → X) :
    chromSymStable k G =
      ∑ᶠ F : { F : Set (Sym2 V) //
          F ⊆ G.edgeSet ∧ IsKFree { K | IsGraphBrokenCircuit G ℓ K } F },
        (-1 : k) ^ (F : Set (Sym2 V)).ncard •
          TauCeti.stablePsumPartBases k
            (compNatPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))) :=
  cor_chromsym_K_free_stable G ℓ fun _ hK ↦ hK

end Papers.arxiv_1604_03063
