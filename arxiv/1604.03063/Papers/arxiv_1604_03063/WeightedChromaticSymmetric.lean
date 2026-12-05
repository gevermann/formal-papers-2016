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

public import Papers.arxiv_1604_03063.Ambigraphs

import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Weighted Chromatic Symmetric Functions of Graphs and Ambigraphs

This module formalizes Sections 6.1 and 6.2 (*Weighted graphs and their chromatic symmetric
functions* and *Ambigraphs redux*) of Darij Grinberg, *Generalized Whitney formulas for broken
circuits in ambigraphs and matroids* (`arXiv:1604.03063v3`), under standard Lean axioms.

Given a positive-integer vertex weight function $w : V \to \mathbb{N}_+$, we define the weighted
coloring monomial $\mathbf{x}_{f,w} = \prod_{v \in V} x_{f(v)}^{w(v)}$, the weighted chromatic
symmetric functions $X_{G,w}$ of finite simple graphs and finite ambigraphs (both in
`MvPowerSeries ℕ+ k` and in canonical `TauCeti.SymmetricFunction k`), subset weights $w(S)$,
the weighted connected-component partition $\lambda(G, w)$, the weighted monochromatic-component
power-sum identity (`lem_wEqs_sum`), and the generalized Whitney formulas (Theorems 6.7, 6.8, 6.13,
6.14 and Corollaries 6.9, 6.10, 6.15, 6.16).

## Main declarations

- `Papers.arxiv_1604_03063.weightedColoringMonomial`,
  `Papers.arxiv_1604_03063.isCoeffFinite_weightedColoringMonomial`,
  `Papers.arxiv_1604_03063.weightedChromSym`,
  `Papers.arxiv_1604_03063.weightedChromSymFunc`: weighted coloring monomials and weighted
  chromatic symmetric functions of finite simple graphs (and recovery of `chromSym` when `w ≡ 1`).
- `Papers.arxiv_1604_03063.subsetWeight`, `Papers.arxiv_1604_03063.weightedCompWeightsMultiset`,
  `Papers.arxiv_1604_03063.weightedCompPartition`,
  `Papers.arxiv_1604_03063.weightedCompNatPartition`: subset weights and weighted
  connected-component partitions.
- `Papers.arxiv_1604_03063.lem_wEqs_sum`: weighted monochromatic power-sum identity
  $\sum_{B \subseteq \mathrm{Eqs}\,f} \mathbf{x}_{f,w} = p_{\lambda((V, B), w)}$.
- `Papers.arxiv_1604_03063.thm_wchromsym_varis`, `Papers.arxiv_1604_03063.thm_wchromsym_empty`,
  `Papers.arxiv_1604_03063.cor_wchromsym_K_free`, `Papers.arxiv_1604_03063.cor_wchromsym_NBC`:
  generalized Whitney formulas for weighted graphs (and their `TauCeti.SymmetricFunction` avatars).
- `Papers.arxiv_1604_03063.weightedAmbiChromSym`,
  `Papers.arxiv_1604_03063.weightedAmbiChromSymFunc`,
  `Papers.arxiv_1604_03063.thm_wambichromsym_varis`,
  `Papers.arxiv_1604_03063.thm_wambichromsym_empty`,
  `Papers.arxiv_1604_03063.cor_wambichromsym_K_free`,
  `Papers.arxiv_1604_03063.cor_wambichromsym_NBC`: weighted chromatic symmetric functions of
  ambigraphs and their generalized Whitney formulas.

## Source correspondence

In `chromatic.tex` (Sections 6.1 and 6.2):

- Definition 6.1 (`def.weight`, `chromatic.tex:8700–8705`): weight functions `w : V → ℕ+`.
- Definition 6.2 (`def.wchromsym`, `chromatic.tex:8712–8731`): `weightedColoringMonomial`,
  `weightedChromSym`, `weightedChromSymFunc`.
- Example 6.3 (`exa.wchromsym.w=1`, `chromatic.tex:8738–8762`):
  `weightedColoringMonomial_const_one`, `weightedChromSym_const_one`.
- Definition 6.4 (`def.weight-of-subset`, `chromatic.tex:8773–8778`): `subsetWeight`.
- Definition 6.5 (`def.wlambda`, `chromatic.tex:8792–8800`): `weightedCompWeightsMultiset`,
  `weightedCompPartition`, `weightedCompNatPartition`.
- Theorem 6.7 (`thm.wchromsym.empty`, `chromatic.tex:8830–8840`): `thm_wchromsym_empty`,
  `thm_wchromsym_empty_symmetricFunction`.
- Theorem 6.8 (`thm.wchromsym.varis`, `chromatic.tex:8842–8857`): `thm_wchromsym_varis`,
  `thm_wchromsym_varis_mul`, `thm_wchromsym_varis_symmetricFunction`.
- Corollary 6.9 (`cor.wchromsym.K-free`, `chromatic.tex:8859–8871`): `cor_wchromsym_K_free`,
  `cor_wchromsym_K_free_symmetricFunction`.
- Corollary 6.10 (`cor.wchromsym.NBC`, `chromatic.tex:8873–8883`): `cor_wchromsym_NBC`,
  `cor_wchromsym_NBC_symmetricFunction`.
- Lemma 6.11 (`lem.wEqs.sum`, `chromatic.tex:8896–8906`): `lem_wEqs_sum`.
- Definition 6.12 (`def.wambichromsym`, `chromatic.tex:9364–9383`): `weightedAmbiChromSym`,
  `weightedAmbiChromSymFunc`.
- Theorem 6.13 (`thm.wambichromsym.empty`, `chromatic.tex:9389–9401`): `thm_wambichromsym_empty`,
  `thm_wambichromsym_empty_symmetricFunction`.
- Theorem 6.14 (`thm.wambichromsym.varis`, `chromatic.tex:9403–9419`): `thm_wambichromsym_varis`,
  `thm_wambichromsym_varis_mul`, `thm_wambichromsym_varis_symmetricFunction`.
- Corollary 6.15 (`cor.wambichromsym.K-free`, `chromatic.tex:9421–9433`):
  `cor_wambichromsym_K_free`, `cor_wambichromsym_K_free_symmetricFunction`.
- Corollary 6.16 (`cor.wambichromsym.NBC`, `chromatic.tex:9435–9447`):
  `cor_wambichromsym_NBC`, `cor_wambichromsym_NBC_symmetricFunction`.
-/

public section

open Set

namespace Papers.arxiv_1604_03063

/-! ### 1. Weighted Coloring Monomials, Subset Weights, and Component Partitions -/

/-- The weighted coloring monomial $\mathbf{x}_{f,w} = \prod_{v \in V} x_{f(v)}^{w(v)}$ in
`MvPowerSeries ℕ+ k` (Definition 6.2 (a)). -/
noncomputable def weightedColoringMonomial (k : Type*) [CommRing k] {V : Type*}
    (w : V → ℕ+) (f : V → ℕ+) : MvPowerSeries ℕ+ k :=
  ∏ᶠ v : V, (MvPowerSeries.X (f v) : MvPowerSeries ℕ+ k) ^ (w v : ℕ)

/-- Unfolding lemma for `weightedColoringMonomial`. -/
theorem weightedColoringMonomial_def (k : Type*) [CommRing k] {V : Type*}
    (w : V → ℕ+) (f : V → ℕ+) :
    weightedColoringMonomial k w f =
      ∏ᶠ v : V, (MvPowerSeries.X (f v) : MvPowerSeries ℕ+ k) ^ (w v : ℕ) := by
  rfl

/-- Constant weight `1` recovers `coloringMonomial` (Example 6.3). -/
@[simp]
theorem weightedColoringMonomial_const_one (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (f : V → ℕ+) :
    weightedColoringMonomial k (fun _ : V ↦ (1 : ℕ+)) f = coloringMonomial k f := by
  rw [weightedColoringMonomial_def, coloringMonomial_def]
  refine finprod_congr fun v ↦ ?_
  simp

private theorem mvPowerSeries_X_pow_eq_monomial {k : Type*} [CommRing k] (a : ℕ+) (n : ℕ) :
    (MvPowerSeries.X a : MvPowerSeries ℕ+ k) ^ n =
      MvPowerSeries.monomial (Finsupp.single a n) (1 : k) := by
  induction n with
  | zero => simp [MvPowerSeries.monomial_zero_one]
  | succ n ih =>
    rw [pow_succ, ih, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one,
      ← Finsupp.single_add]

private theorem finset_prod_X_pow_eq_monomial {k V : Type*} [CommRing k]
    (s : Finset V) (w : V → ℕ+) (f : V → ℕ+) :
    (∏ v ∈ s, (MvPowerSeries.X (f v) : MvPowerSeries ℕ+ k) ^ (w v : ℕ)) =
      MvPowerSeries.monomial (∑ v ∈ s, Finsupp.single (f v) (w v : ℕ)) (1 : k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [MvPowerSeries.monomial_zero_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, mvPowerSeries_X_pow_eq_monomial,
      MvPowerSeries.monomial_mul_monomial, mul_one]

/-- Expresses `weightedColoringMonomial k w f` as a single monomial in `MvPowerSeries ℕ+ k`. -/
theorem weightedColoringMonomial_eq_monomial (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (w : V → ℕ+) (f : V → ℕ+) :
    weightedColoringMonomial k w f =
      MvPowerSeries.monomial (∑ᶠ v : V, Finsupp.single (f v) (w v : ℕ)) (1 : k) := by
  cases nonempty_fintype V
  rw [weightedColoringMonomial_def, finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype]
  exact finset_prod_X_pow_eq_monomial Finset.univ w f

/-- Coefficient formula for `weightedColoringMonomial k w f`. -/
theorem coeff_weightedColoringMonomial (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (w : V → ℕ+) (f : V → ℕ+) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (weightedColoringMonomial k w f) =
      if m = ∑ᶠ v : V, Finsupp.single (f v) (w v : ℕ) then 1 else 0 := by
  rw [weightedColoringMonomial_eq_monomial, MvPowerSeries.coeff_monomial]

/-- For finite `V` and positive weights `w : V → ℕ+`, the family
`f ↦ weightedColoringMonomial k w f` is coefficientwise finitely supported. -/
theorem isCoeffFinite_weightedColoringMonomial (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (w : V → ℕ+) :
    IsCoeffFinite (fun f : V → ℕ+ ↦ weightedColoringMonomial k w f) := by
  cases nonempty_fintype V
  rw [isCoeffFinite_iff]
  intro m
  let g : (V → m.support) → (V → ℕ+) := fun h v ↦ (h v : ℕ+)
  refine (Set.finite_range g).subset fun f hf ↦ ?_
  simp only [Function.mem_support, coeff_weightedColoringMonomial, ne_eq] at hf
  split_ifs at hf with hm
  · rw [finsum_eq_sum_of_fintype] at hm
    have hmem : ∀ v : V, f v ∈ m.support := by
      intro v
      rw [Finsupp.mem_support_iff, hm, Finset.sum_apply']
      have hwpos : 0 < (w v : ℕ) := (w v).2
      have hpos : 0 < ∑ u : V, (Finsupp.single (f u) (w u : ℕ) : ℕ+ →₀ ℕ) (f v) :=
        lt_of_lt_of_le (by simp)
          (Finset.single_le_sum (fun u _ ↦ Nat.zero_le _) (Finset.mem_univ v))
      exact Nat.ne_of_gt hpos
    exact ⟨fun v ↦ ⟨f v, hmem v⟩, rfl⟩
  · exact (hf rfl).elim

/-- The weight `w(S) = ∑_{v ∈ S} w(v)` of a subset `S : Set V` (Definition 6.4). -/
noncomputable def subsetWeight {V : Type*} (w : V → ℕ+) (S : Set V) : ℕ :=
  ∑ᶠ v : S, (w v.1 : ℕ)

/-- Unfolding lemma for `subsetWeight`. -/
theorem subsetWeight_def {V : Type*} (w : V → ℕ+) (S : Set V) :
    subsetWeight w S = ∑ᶠ v : S, (w v.1 : ℕ) := by
  rfl

/-- Every nonempty subset has strictly positive weight. -/
theorem subsetWeight_pos_of_nonempty {V : Type*} [Finite V] (w : V → ℕ+) {S : Set V}
    (hS : S.Nonempty) : 0 < subsetWeight w S := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [subsetWeight_def, finsum_eq_sum_of_fintype]
  obtain ⟨v, hv⟩ := hS
  exact lt_of_lt_of_le (w v).2
    (Finset.single_le_sum (f := fun u : S ↦ (w u.1 : ℕ))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨v, hv⟩ : S)))

/-- The multiset of weights `w(c.supp)` of all connected components `c` of a finite graph `G`. -/
noncomputable def weightedCompWeightsMultiset {V : Type*} [Finite V] (G : SimpleGraph V)
    (w : V → ℕ+) : Multiset ℕ :=
  (@Finset.univ G.ConnectedComponent (Fintype.ofFinite _)).val.map
    fun c : G.ConnectedComponent ↦ subsetWeight w c.supp

/-- Unfolding lemma for `weightedCompWeightsMultiset`. -/
theorem weightedCompWeightsMultiset_def {V : Type*} [Finite V] (G : SimpleGraph V) (w : V → ℕ+) :
    weightedCompWeightsMultiset G w =
      (@Finset.univ G.ConnectedComponent (Fintype.ofFinite _)).val.map
        fun c : G.ConnectedComponent ↦ subsetWeight w c.supp := by
  rfl

theorem weightedCompWeightsMultiset_eq_univ_map {V : Type*} [Finite V] (G : SimpleGraph V)
    (w : V → ℕ+) [Fintype G.ConnectedComponent] :
    weightedCompWeightsMultiset G w =
      Finset.univ.val.map fun c : G.ConnectedComponent ↦ subsetWeight w c.supp := by
  rw [weightedCompWeightsMultiset_def]
  have h : Fintype.ofFinite G.ConnectedComponent = ‹Fintype G.ConnectedComponent› :=
    Subsingleton.elim _ _
  rw [h]

/-- Every entry of `weightedCompWeightsMultiset G w` is strictly positive. -/
theorem pos_of_mem_weightedCompWeightsMultiset {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V → ℕ+} {x : ℕ} (hx : x ∈ weightedCompWeightsMultiset G w) : 0 < x := by
  rw [weightedCompWeightsMultiset_def, Multiset.mem_map] at hx
  obtain ⟨c, _, rfl⟩ := hx
  exact subsetWeight_pos_of_nonempty w c.nonempty_supp

/-- The sum of component weights equals the total vertex weight `subsetWeight w Set.univ`. -/
@[simp]
theorem sum_weightedCompWeightsMultiset {V : Type*} [Finite V] (G : SimpleGraph V) (w : V → ℕ+) :
    (weightedCompWeightsMultiset G w).sum = subsetWeight w Set.univ := by
  cases nonempty_fintype V
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  classical
  rw [weightedCompWeightsMultiset_eq_univ_map]
  change (∑ c : G.ConnectedComponent, subsetWeight w c.supp) = subsetWeight w Set.univ
  have hc : ∀ c : G.ConnectedComponent,
      subsetWeight w c.supp = ∑ v : { v : V // G.connectedComponentMk v = c }, (w v.1 : ℕ) := by
    intro c
    let _ : Fintype c.supp := Fintype.ofFinite _
    rw [subsetWeight_def, finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ c.mem_supp_iff v) _ _ fun _ ↦ rfl
  simp_rw [hc]
  rw [Fintype.sum_fiberwise G.connectedComponentMk (fun v : V ↦ (w v : ℕ))]
  let _ : Fintype (Set.univ : Set V) := Fintype.ofFinite _
  rw [subsetWeight_def, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv (Equiv.Set.univ V) _ _ fun _ ↦ rfl).symm

/-- The weighted connected-component partition `λ(G, w)` as a `SeqPartition` (Definition 6.5). -/
noncomputable def weightedCompPartition {V : Type*} [Finite V] (G : SimpleGraph V) (w : V → ℕ+) :
    SeqPartition :=
  SeqPartition.ofDescList ((weightedCompWeightsMultiset G w).sort (· ≥ ·))
    (Multiset.pairwise_sort (weightedCompWeightsMultiset G w) (· ≥ ·))

/-- Unfolding lemma for `weightedCompPartition`. -/
theorem weightedCompPartition_def {V : Type*} [Finite V] (G : SimpleGraph V) (w : V → ℕ+) :
    weightedCompPartition G w =
      SeqPartition.ofDescList ((weightedCompWeightsMultiset G w).sort (· ≥ ·))
        (Multiset.pairwise_sort (weightedCompWeightsMultiset G w) (· ≥ ·)) := by
  rfl

/-- Canonical `(subsetWeight w Set.univ).Partition` avatar of `λ(G, w)`. -/
noncomputable def weightedCompNatPartition {V : Type*} [Finite V] (G : SimpleGraph V) (w : V → ℕ+) :
    (subsetWeight w Set.univ).Partition where
  parts := weightedCompWeightsMultiset G w
  parts_pos {_} hx := pos_of_mem_weightedCompWeightsMultiset hx
  parts_sum := sum_weightedCompWeightsMultiset G w

theorem seqPartitionEquivSigmaNatPartition_symm_weightedCompNatPartition {V : Type*} [Finite V]
    (G : SimpleGraph V) (w : V → ℕ+) :
    seqPartitionEquivSigmaNatPartition.symm
        ⟨subsetWeight w Set.univ, weightedCompNatPartition G w⟩ =
      weightedCompPartition G w := by
  rw [seqPartitionEquivSigmaNatPartition_symm_apply, weightedCompPartition_def]
  rfl

theorem powerSumSeq_weightedCompPartition_eq_finprod (k : Type*) [CommRing k] {V : Type*}
    [Finite V] (G : SimpleGraph V) (w : V → ℕ+) :
    powerSumSeq k (weightedCompPartition G w) =
      ∏ᶠ c : G.ConnectedComponent, powerSum k (subsetWeight w c.supp) := by
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [weightedCompPartition_def, powerSumSeq_ofDescList, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.sort_eq, weightedCompWeightsMultiset_eq_univ_map, Multiset.map_map,
    finprod_eq_prod_of_fintype]
  rfl

theorem powerSumSeq_weightedCompPartition_eq_prod_equiv (k : Type*) [CommRing k] {V : Type*}
    [Finite V] (G : SimpleGraph V) (w : V → ℕ+) {r : ℕ} (e : Fin r ≃ G.ConnectedComponent) :
    powerSumSeq k (weightedCompPartition G w) =
      ∏ i : Fin r, powerSum k (subsetWeight w (e i).supp) := by
  rw [powerSumSeq_weightedCompPartition_eq_finprod,
    ← finprod_eq_of_bijective e e.bijective (fun _ ↦ rfl), finprod_eq_prod_of_fintype]

/-! ### 2. Weighted Monochromatic Power-Sum Identity (Lemma 6.11) -/

/-- Factoring `weightedColoringMonomial k w (compColoringEquiv G s).1` across connected
components as `∏_c x_{s(c)}^{w(c)}`. -/
theorem weightedColoringMonomial_compColoringEquiv (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) (w : V → ℕ+) (s : G.ConnectedComponent → ℕ+) :
    weightedColoringMonomial k w (compColoringEquiv G s).1 =
      ∏ᶠ c : G.ConnectedComponent,
        (MvPowerSeries.X (s c) : MvPowerSeries ℕ+ k) ^ subsetWeight w c.supp := by
  cases nonempty_fintype V
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  classical
  rw [weightedColoringMonomial_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  simp only [compColoringEquiv_apply]
  rw [← Fintype.prod_fiberwise G.connectedComponentMk
    (fun v : V ↦ (MvPowerSeries.X (s (G.connectedComponentMk v)) : MvPowerSeries ℕ+ k) ^ (w v : ℕ))]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  have hterm :
      (∏ v : { v : V // G.connectedComponentMk v = c },
        (MvPowerSeries.X (s (G.connectedComponentMk v.1)) : MvPowerSeries ℕ+ k) ^ (w v.1 : ℕ)) =
      ∏ v : { v : V // G.connectedComponentMk v = c },
        (MvPowerSeries.X (s c) : MvPowerSeries ℕ+ k) ^ (w v.1 : ℕ) :=
    Finset.prod_congr rfl fun v _ ↦ by rw [v.2]
  rw [hterm, Finset.prod_pow_eq_pow_sum]
  congr 1
  let _ : Fintype c.supp := Fintype.ofFinite _
  rw [subsetWeight_def, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ c.mem_supp_iff v) _ _ fun _ ↦ rfl).symm

/-- Summing `weightedColoringMonomial k w f` over colorings constant on edges of `H` gives
`powerSumSeq k (weightedCompPartition H w)`. -/
theorem formalSum_weightedColoringMonomial_edgeSet_subset_eqs (k : Type*) [CommRing k]
    {V : Type*} [Finite V] (H : SimpleGraph V) (w : V → ℕ+) :
    formalSum (fun f : { f : V → ℕ+ // H.edgeSet ⊆ eqs f } ↦ weightedColoringMonomial k w f.1) =
      powerSumSeq k (weightedCompPartition H w) := by
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let r : ℕ := Fintype.card H.ConnectedComponent
  let e : Fin r ≃ H.ConnectedComponent := (Fintype.equivFin H.ConnectedComponent).symm
  let eArr : (Fin r → ℕ+) ≃ (H.ConnectedComponent → ℕ+) :=
    Equiv.arrowCongr e (Equiv.refl ℕ+)
  rw [← formalSum_equiv (compColoringEquiv H),
    formalSum_congr (weightedColoringMonomial_compColoringEquiv k H w), ← formalSum_equiv eArr]
  have hterm : ∀ t : Fin r → ℕ+,
      (∏ᶠ c : H.ConnectedComponent,
          (MvPowerSeries.X (eArr t c) : MvPowerSeries ℕ+ k) ^ subsetWeight w c.supp) =
        ∏ i : Fin r, (MvPowerSeries.X (t i) : MvPowerSeries ℕ+ k) ^ subsetWeight w (e i).supp := by
    intro t
    rw [← finprod_eq_of_bijective e e.bijective (fun _ ↦ rfl), finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have happ : eArr t (e i) = t i := by simp [eArr, Equiv.arrowCongr_apply]
    rw [happ]
  rw [formalSum_congr hterm,
    ← prod_fin_formalSum (F := fun (i : Fin r) (j : ℕ+) ↦
      (MvPowerSeries.X j : MvPowerSeries ℕ+ k) ^ subsetWeight w (e i).supp)
      (fun i ↦ isCoeffFinite_X_pow (subsetWeight_pos_of_nonempty w (e i).nonempty_supp)),
    powerSumSeq_weightedCompPartition_eq_prod_equiv k H w e]
  exact Finset.prod_congr rfl fun i _ ↦
    (powerSum_of_pos (subsetWeight_pos_of_nonempty w (e i).nonempty_supp)).symm

/-- Weighted monochromatic power-sum identity (Lemma 6.11 of `arXiv:1604.03063v3`):
for finite `V`, `B ⊆ offDiagSym2 V`, and vertex weights `w : V → ℕ+`,
$$\sum_{f : V \to \mathbb{N}_+,\; B \subseteq \mathrm{Eqs}\,f} \mathbf{x}_{f,w}
  = p_{\lambda((V, B), w)}.$$ -/
theorem lem_wEqs_sum (k : Type*) [CommRing k] {V : Type*} [Finite V] {B : Set (Sym2 V)}
    (hB : B ⊆ offDiagSym2 V) (w : V → ℕ+) :
    formalSum (fun f : { f : V → ℕ+ // B ⊆ eqs f } ↦ weightedColoringMonomial k w f.1) =
      powerSumSeq k (weightedCompPartition (SimpleGraph.fromEdgeSet B) w) := by
  have heq : B = (SimpleGraph.fromEdgeSet B).edgeSet :=
    (edgeSet_fromEdgeSet_of_subset_offDiagSym2 hB).symm
  conv_lhs => rw [heq]
  exact formalSum_weightedColoringMonomial_edgeSet_subset_eqs k (SimpleGraph.fromEdgeSet B) w

/-! ### 3. Weighted Graphs: Chromatic Symmetric Functions (Theorems 6.7–6.8, Cor. 6.9–6.10) -/

/-- The weighted chromatic symmetric function `X_{G,w}` of a finite simple graph `G`
(Definition 6.2 (b)). -/
noncomputable def weightedChromSym (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) (w : V → ℕ+) : MvPowerSeries ℕ+ k :=
  formalSum (fun f : { f : V → ℕ+ // IsProperColoring G f } ↦ weightedColoringMonomial k w f.1)

/-- Unfolding lemma for `weightedChromSym`. -/
theorem weightedChromSym_def (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) (w : V → ℕ+) :
    weightedChromSym k G w =
      formalSum (fun f : { f : V → ℕ+ // IsProperColoring G f } ↦
        weightedColoringMonomial k w f.1) := by
  rfl

/-- Constant weight `1` recovers `chromSym k G` (Example 6.3). -/
@[simp]
theorem weightedChromSym_const_one (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    weightedChromSym k G (fun _ : V ↦ (1 : ℕ+)) = chromSym k G := by
  rw [weightedChromSym_def, chromSym_def]
  exact formalSum_congr fun f ↦ weightedColoringMonomial_const_one k f.1

/-- Generalized weighted broken-circuit formula for weighted graphs (Theorem 6.8 of
`arXiv:1604.03063v3`). -/
theorem thm_wchromsym_varis {V X k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (w : V → ℕ+) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → k) :
    weightedChromSym k G w =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : k) ^ (F : Set (Sym2 V)).ncard •
          ((∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) •
            powerSumSeq k
              (weightedCompPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) w)) := by
  classical
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet } := (Set.toFinite G.edgeSet).powerset
  let wt : { F : Set (Sym2 V) // F ⊆ G.edgeSet } → k := fun F ↦
    (-1 : k) ^ (F : Set (Sym2 V)).ncard *
      ∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1
  have hstep1 : ∀ f : V → ℕ+,
      (if IsProperColoring G f then weightedColoringMonomial k w f else 0) =
        ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
          if (F : Set (Sym2 V)) ⊆ eqs f then wt F • weightedColoringMonomial k w f else 0 := by
    intro f
    have hprop : (if IsProperColoring G f then weightedColoringMonomial k w f else 0) =
        ((iverson (G.edgeSet ∩ eqs f = ∅) : ℤ) : k) • weightedColoringMonomial k w f := by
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
            if (F : Set (Sym2 V)) ⊆ eqs f then wt F else 0 := by
      rw [← finsum_eq_of_bijective eInter eInter.bijective (f := fun F ↦ wt F.1) (fun _ ↦ rfl),
        finsum_subtype_eq_finsum_cond (p := fun F : { F : Set (Sym2 V) // F ⊆ G.edgeSet } ↦
          (F : Set (Sym2 V)) ⊆ eqs f) (f := wt)]
      exact finsum_congr fun F ↦ finsum_eq_if
    rw [hreidx]
    cases nonempty_fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet }
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_smul]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    split_ifs <;> simp
  have hcf : ∀ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
      IsCoeffFinite (fun f : V → ℕ+ ↦
        if (F : Set (Sym2 V)) ⊆ eqs f then wt F • weightedColoringMonomial k w f else 0) := by
    intro F
    refine isCoeffFinite_subtype_ite (fun f : V → ℕ+ ↦ (F : Set (Sym2 V)) ⊆ eqs f) ?_
    have hmul := isCoeffFinite_mul_left (isCoeffFinite_weightedColoringMonomial k w)
      (MvPowerSeries.C (wt F))
    simpa only [MvPowerSeries.smul_eq_C_mul] using hmul
  rw [weightedChromSym_def,
    formalSum_subtype_ite (IsProperColoring G) (weightedColoringMonomial k w),
    formalSum_congr hstep1, ← formalSum_finsum_comm _ hcf]
  refine finsum_congr fun F ↦ ?_
  have hF_off : (F : Set (Sym2 V)) ⊆ offDiagSym2 V :=
    F.2.trans fun _ he ↦ mem_offDiagSym2_iff.mpr (G.not_isDiag_of_mem_edgeSet he)
  rw [← formalSum_subtype_ite (fun f : V → ℕ+ ↦ (F : Set (Sym2 V)) ⊆ eqs f)
      (fun f : V → ℕ+ ↦ wt F • weightedColoringMonomial k w f),
    ← formalSum_smul_left
      (isCoeffFinite_subtype (fun f : V → ℕ+ ↦ (F : Set (Sym2 V)) ⊆ eqs f)
        (isCoeffFinite_weightedColoringMonomial k w)) (wt F),
    lem_wEqs_sum k hF_off w]
  exact mul_smul ((-1 : k) ^ (F : Set (Sym2 V)).ncard)
    (∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) _

/-- Ring-multiplication variant of `thm_wchromsym_varis`. -/
theorem thm_wchromsym_varis_mul {V X k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (w : V → ℕ+) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → k) :
    weightedChromSym k G w =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : MvPowerSeries ℕ+ k) ^ (F : Set (Sym2 V)).ncard *
          MvPowerSeries.C (∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) *
          powerSumSeq k (weightedCompPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) w) := by
  rw [thm_wchromsym_varis G w ℓ h𝔉 a]
  refine finsum_congr fun F ↦ ?_
  rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_pow, map_neg, map_one,
    mul_assoc]

/-- `𝔉`-free expansion for weighted graphs (Corollary 6.9). -/
theorem cor_wchromsym_K_free {V X k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (w : V → ℕ+) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) :
    weightedChromSym k G w =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ IsKFree 𝔉 F },
        (-1 : MvPowerSeries ℕ+ k) ^ (F : Set (Sym2 V)).ncard *
          powerSumSeq k (weightedCompPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) w) := by
  classical
  rw [thm_wchromsym_varis_mul G w ℓ h𝔉 (fun _ ↦ (0 : k))]
  let term : Set (Sym2 V) → MvPowerSeries ℕ+ k := fun F ↦
    (-1 : MvPowerSeries ℕ+ k) ^ F.ncard *
      powerSumSeq k (weightedCompPartition (SimpleGraph.fromEdgeSet F) w)
  have hzero : ∀ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
      (-1 : MvPowerSeries ℕ+ k) ^ (F : Set (Sym2 V)).ncard *
          MvPowerSeries.C (∏ᶠ _ : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, (0 : k)) *
          powerSumSeq k (weightedCompPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) w) =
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

/-- Non-broken-circuit expansion for weighted graphs (Corollary 6.10). -/
theorem cor_wchromsym_NBC {V X k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (w : V → ℕ+) (ℓ : G.edgeSet → X) :
    weightedChromSym k G w =
      ∑ᶠ F : { F : Set (Sym2 V) //
          F ⊆ G.edgeSet ∧ IsKFree { K | IsGraphBrokenCircuit G ℓ K } F },
        (-1 : MvPowerSeries ℕ+ k) ^ (F : Set (Sym2 V)).ncard *
          powerSumSeq k (weightedCompPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) w) :=
  cor_wchromsym_K_free G w ℓ fun _ hK ↦ hK

/-- Crew–Spirkl subset expansion for weighted graphs (Theorem 6.7). -/
theorem thm_wchromsym_empty {V k : Type*} [Finite V] [CommRing k]
    (G : SimpleGraph V) (w : V → ℕ+) :
    weightedChromSym k G w =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : MvPowerSeries ℕ+ k) ^ (F : Set (Sym2 V)).ncard *
          powerSumSeq k (weightedCompPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) w) := by
  rw [thm_wchromsym_varis_mul G w (fun _ : G.edgeSet ↦ PUnit.unit.{1})
    (𝔉 := (∅ : Set (Set (Sym2 V)))) (fun _ hK ↦ False.elim hK) (fun x ↦ False.elim x.2)]
  refine finsum_congr fun F ↦ ?_
  have hempty : IsEmpty { K : (∅ : Set (Set (Sym2 V))) // (K : Set (Sym2 V)) ⊆ F.1 } :=
    ⟨fun x ↦ x.1.2⟩
  rw [finprod_of_isEmpty, map_one, mul_one]

/-- `weightedChromSym k G w` lies in `symmetricFunctions k`. -/
theorem weightedChromSym_mem_symmetricFunctions (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) (w : V → ℕ+) : weightedChromSym k G w ∈ symmetricFunctions k := by
  rw [thm_wchromsym_empty G w]
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet } := (Set.toFinite G.edgeSet).powerset
  let _ : Fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet } := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  refine Subalgebra.sum_mem _ fun F _ ↦
    Subalgebra.mul_mem _ ?_ (powerSumSeq_mem_symmetricFunctions k _)
  have hneg : (-1 : MvPowerSeries ℕ+ k) ^ (F : Set (Sym2 V)).ncard =
      MvPowerSeries.C ((-1 : k) ^ (F : Set (Sym2 V)).ncard) := by simp
  rw [hneg]
  exact Subalgebra.algebraMap_mem _ _

/-- Canonical avatar of `weightedChromSym k G w` in `TauCeti.SymmetricFunction k`. -/
noncomputable def weightedChromSymFunc (k : Type*) [CommRing k] {V : Type*} [Finite V]
    (G : SimpleGraph V) (w : V → ℕ+) : TauCeti.SymmetricFunction k :=
  (symmetricFunctionsAlgEquiv k).symm
    ⟨weightedChromSym k G w, weightedChromSym_mem_symmetricFunctions k G w⟩

private theorem w_ext_seriesOfSymmetricFunctionAlgHom {k : Type*} [CommRing k]
    {x y : TauCeti.SymmetricFunction k}
    (h : seriesOfSymmetricFunctionAlgHom k x = seriesOfSymmetricFunctionAlgHom k y) :
    x = y := by
  apply (symmetricFunctionsAlgEquiv k).injective
  apply Subtype.ext
  rwa [coe_symmetricFunctionsAlgEquiv, coe_symmetricFunctionsAlgEquiv,
    ← seriesOfSymmetricFunctionAlgHom_apply, ← seriesOfSymmetricFunctionAlgHom_apply]

/-- `TauCeti.SymmetricFunction` form of Theorem 6.8 (`thm.wchromsym.varis`). -/
theorem thm_wchromsym_varis_symmetricFunction {V X k : Type*} [Finite V] [LinearOrder X]
    [CommRing k] (G : SimpleGraph V) (w : V → ℕ+) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → k) :
    weightedChromSymFunc k G w =
      ∑ᶠ F : { F : Set (Sym2 V) // F ⊆ G.edgeSet },
        (-1 : k) ^ (F : Set (Sym2 V)).ncard •
          ((∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) }, a K.1) •
            DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (subsetWeight w Set.univ)
              (TauCeti.stablePsumPartBases k
                (weightedCompNatPartition (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) w))) := by
  have : Finite { F : Set (Sym2 V) // F ⊆ G.edgeSet } := (Set.toFinite G.edgeSet).powerset
  let _ : Fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet } := Fintype.ofFinite _
  apply w_ext_seriesOfSymmetricFunctionAlgHom
  have hL : seriesOfSymmetricFunctionAlgHom k (weightedChromSymFunc k G w) =
      weightedChromSym k G w := by
    rw [seriesOfSymmetricFunctionAlgHom_apply, ← coe_symmetricFunctionsAlgEquiv,
      weightedChromSymFunc, AlgEquiv.apply_symm_apply]
  rw [hL, thm_wchromsym_varis G w ℓ h𝔉 a, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [map_smul, map_smul, seriesOfSymmetricFunctionAlgHom_apply, ← coe_symmetricFunctionsAlgEquiv,
    coe_symmetricFunctionsAlgEquiv_of_stablePsumPart,
    seqPartitionEquivSigmaNatPartition_symm_weightedCompNatPartition]

/-! ### 4. Weighted Ambigraphs (Theorems 6.13–6.14, Corollaries 6.15–6.16) -/

/-- The weighted chromatic symmetric function `X_{G,w}` of a finite ambigraph `G`
(Definition 6.12). -/
noncomputable def weightedAmbiChromSym (k : Type*) [CommRing k] {V E : Type*} [Finite V]
    (G : Ambigraph V E) (w : V → ℕ+) : MvPowerSeries ℕ+ k :=
  formalSum (fun f : { f : V → ℕ+ // G.IsProperColoring f } ↦ weightedColoringMonomial k w f.1)

/-- Unfolding lemma for `weightedAmbiChromSym`. -/
theorem weightedAmbiChromSym_def (k : Type*) [CommRing k] {V E : Type*} [Finite V]
    (G : Ambigraph V E) (w : V → ℕ+) :
    weightedAmbiChromSym k G w =
      formalSum (fun f : { f : V → ℕ+ // G.IsProperColoring f } ↦
        weightedColoringMonomial k w f.1) := by
  rfl

/-- Generalized weighted broken-circuit formula for weighted ambigraphs (Theorem 6.14 of
`arXiv:1604.03063v3`). -/
theorem thm_wambichromsym_varis {V E X k : Type*} [Finite V] [Finite E] [LinearOrder X]
    [CommRing k] (G : Ambigraph V E) (w : V → ℕ+) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) (a : 𝔉 → k) :
    weightedAmbiChromSym k G w =
      ∑ᶠ F : Set E,
        (-1 : k) ^ F.ncard •
          ((∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1) •
            powerSumSeq k (weightedCompPartition (G.unionGraph F) w)) := by
  classical
  let wt : Set E → k := fun F ↦
    (-1 : k) ^ F.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1
  have hstep1 : ∀ f : V → ℕ+,
      (if G.IsProperColoring f then weightedColoringMonomial k w f else 0) =
        ∑ᶠ F : Set E, if F ⊆ G.eqsSet f then wt F • weightedColoringMonomial k w f else 0 := by
    intro f
    have hprop : (if G.IsProperColoring f then weightedColoringMonomial k w f else 0) =
        ((iverson (G.eqsSet f = ∅) : ℤ) : k) • weightedColoringMonomial k w f := by
      rw [lem_ambiEqs_proper, intCast_iverson]
      split_ifs <;> simp
    rw [hprop, ← lem_ambiNBCm_moeb G ℓ h𝔉 a f]
    have hreidx :
        (∑ᶠ B : { B : Set E // B ⊆ G.eqsSet f },
          (-1 : k) ^ (B : Set E).ncard *
            ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ (B : Set E) }, a K.1) =
          ∑ᶠ F : Set E, if F ⊆ G.eqsSet f then wt F else 0 := by
      rw [finsum_subtype_eq_finsum_cond (p := fun F : Set E ↦ F ⊆ G.eqsSet f) (f := wt)]
      exact finsum_congr fun F ↦ finsum_eq_if
    rw [hreidx]
    let _ : Fintype (Set E) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_smul]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    split_ifs <;> simp
  have hcf : ∀ F : Set E,
      IsCoeffFinite (fun f : V → ℕ+ ↦
        if F ⊆ G.eqsSet f then wt F • weightedColoringMonomial k w f else 0) := by
    intro F
    refine isCoeffFinite_subtype_ite (fun f : V → ℕ+ ↦ F ⊆ G.eqsSet f) ?_
    have hmul := isCoeffFinite_mul_left (isCoeffFinite_weightedColoringMonomial k w)
      (MvPowerSeries.C (wt F))
    simpa only [MvPowerSeries.smul_eq_C_mul] using hmul
  rw [weightedAmbiChromSym_def,
    formalSum_subtype_ite G.IsProperColoring (weightedColoringMonomial k w),
    formalSum_congr hstep1, ← formalSum_finsum_comm _ hcf]
  refine finsum_congr fun F ↦ ?_
  have hcongr_ite :
      (fun f : V → ℕ+ ↦ if F ⊆ G.eqsSet f then wt F • weightedColoringMonomial k w f else 0) =
        (fun f : V → ℕ+ ↦
          if G.unionEdges F ⊆ eqs f then wt F • weightedColoringMonomial k w f else 0) := by
    funext f
    simp [lem_ambiEqs_union G f F]
  rw [hcongr_ite,
    ← formalSum_subtype_ite (fun f : V → ℕ+ ↦ G.unionEdges F ⊆ eqs f)
      (fun f : V → ℕ+ ↦ wt F • weightedColoringMonomial k w f),
    ← formalSum_smul_left
      (isCoeffFinite_subtype (fun f : V → ℕ+ ↦ G.unionEdges F ⊆ eqs f)
        (isCoeffFinite_weightedColoringMonomial k w)) (wt F),
    lem_wEqs_sum k (G.unionEdges_subset_offDiag F) w]
  rw [mul_smul, ← Ambigraph.unionGraph_def]

/-- Ring-multiplication variant of `thm_wambichromsym_varis`. -/
theorem thm_wambichromsym_varis_mul {V E X k : Type*} [Finite V] [Finite E] [LinearOrder X]
    [CommRing k] (G : Ambigraph V E) (w : V → ℕ+) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) (a : 𝔉 → k) :
    weightedAmbiChromSym k G w =
      ∑ᶠ F : Set E,
        (-1 : MvPowerSeries ℕ+ k) ^ F.ncard *
          MvPowerSeries.C (∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1) *
          powerSumSeq k (weightedCompPartition (G.unionGraph F) w) := by
  rw [thm_wambichromsym_varis G w ℓ h𝔉 a]
  refine finsum_congr fun F ↦ ?_
  rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_pow, map_neg, map_one,
    mul_assoc]

/-- `𝔉`-free expansion for weighted ambigraphs (Corollary 6.15). -/
theorem cor_wambichromsym_K_free {V E X k : Type*} [Finite V] [Finite E] [LinearOrder X]
    [CommRing k] (G : Ambigraph V E) (w : V → ℕ+) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) :
    weightedAmbiChromSym k G w =
      ∑ᶠ F : { F : Set E // IsKFree 𝔉 F },
        (-1 : MvPowerSeries ℕ+ k) ^ (F : Set E).ncard *
          powerSumSeq k (weightedCompPartition (G.unionGraph F.1) w) := by
  classical
  rw [thm_wambichromsym_varis_mul G w ℓ h𝔉 (fun _ ↦ (0 : k))]
  let term : Set E → MvPowerSeries ℕ+ k := fun F ↦
    (-1 : MvPowerSeries ℕ+ k) ^ F.ncard * powerSumSeq k (weightedCompPartition (G.unionGraph F) w)
  have hzero : ∀ F : Set E,
      (-1 : MvPowerSeries ℕ+ k) ^ F.ncard *
          MvPowerSeries.C (∏ᶠ _ : { K : 𝔉 // (K : Set E) ⊆ F }, (0 : k)) *
          powerSumSeq k (weightedCompPartition (G.unionGraph F) w) =
        if IsKFree 𝔉 F then term F else 0 := by
    intro F
    rw [finprod_zero_eq_ite_isKFree_of_finite 𝔉 (Set.toFinite F)]
    split_ifs <;> simp [term]
  rw [finsum_congr hzero, finsum_subtype_eq_finsum_cond (p := IsKFree 𝔉) (f := term)]
  exact finsum_congr fun _ ↦ finsum_eq_if.symm

/-- Non-broken-circuit expansion for weighted ambigraphs (Corollary 6.16). -/
theorem cor_wambichromsym_NBC {V E X k : Type*} [Finite V] [Finite E] [LinearOrder X] [CommRing k]
    (G : Ambigraph V E) (w : V → ℕ+) (ℓ : E → X) :
    weightedAmbiChromSym k G w =
      ∑ᶠ F : { F : Set E // IsKFree { K | G.IsBrokenCircuit ℓ K } F },
        (-1 : MvPowerSeries ℕ+ k) ^ (F : Set E).ncard *
          powerSumSeq k (weightedCompPartition (G.unionGraph F.1) w) :=
  cor_wambichromsym_K_free G w ℓ fun _ hK ↦ hK

/-- Unfiltered subset expansion for weighted ambigraphs (Theorem 6.13). -/
theorem thm_wambichromsym_empty {V E k : Type*} [Finite V] [Finite E] [CommRing k]
    (G : Ambigraph V E) (w : V → ℕ+) :
    weightedAmbiChromSym k G w =
      ∑ᶠ F : Set E,
        (-1 : MvPowerSeries ℕ+ k) ^ F.ncard *
          powerSumSeq k (weightedCompPartition (G.unionGraph F) w) := by
  rw [thm_wambichromsym_varis_mul G w (fun _ : E ↦ PUnit.unit.{1})
    (𝔉 := (∅ : Set (Set E))) (fun _ hK ↦ False.elim hK) (fun x ↦ False.elim x.2)]
  refine finsum_congr fun F ↦ ?_
  have hempty : IsEmpty { K : (∅ : Set (Set E)) // (K : Set E) ⊆ F } := ⟨fun x ↦ x.1.2⟩
  rw [finprod_of_isEmpty, map_one, mul_one]

/-- `weightedAmbiChromSym k G w` lies in `symmetricFunctions k`. -/
theorem weightedAmbiChromSym_mem_symmetricFunctions (k : Type*) [CommRing k] {V E : Type*}
    [Finite V] [Finite E] (G : Ambigraph V E) (w : V → ℕ+) :
    weightedAmbiChromSym k G w ∈ symmetricFunctions k := by
  rw [thm_wambichromsym_empty G w]
  let _ : Fintype (Set E) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  refine Subalgebra.sum_mem _ fun F _ ↦
    Subalgebra.mul_mem _ ?_ (powerSumSeq_mem_symmetricFunctions k _)
  have hneg : (-1 : MvPowerSeries ℕ+ k) ^ F.ncard = MvPowerSeries.C ((-1 : k) ^ F.ncard) := by simp
  rw [hneg]
  exact Subalgebra.algebraMap_mem _ _

/-- Canonical avatar of `weightedAmbiChromSym k G w` in `TauCeti.SymmetricFunction k`. -/
noncomputable def weightedAmbiChromSymFunc (k : Type*) [CommRing k] {V E : Type*} [Finite V]
    [Finite E] (G : Ambigraph V E) (w : V → ℕ+) : TauCeti.SymmetricFunction k :=
  (symmetricFunctionsAlgEquiv k).symm
    ⟨weightedAmbiChromSym k G w, weightedAmbiChromSym_mem_symmetricFunctions k G w⟩

/-- `TauCeti.SymmetricFunction` form of Theorem 6.14 (`thm.wambichromsym.varis`). -/
theorem thm_wambichromsym_varis_symmetricFunction {V E X k : Type*} [Finite V] [Finite E]
    [LinearOrder X] [CommRing k] (G : Ambigraph V E) (w : V → ℕ+) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) (a : 𝔉 → k) :
    weightedAmbiChromSymFunc k G w =
      ∑ᶠ F : Set E,
        (-1 : k) ^ F.ncard •
          ((∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1) •
            DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule k n) (subsetWeight w Set.univ)
              (TauCeti.stablePsumPartBases k (weightedCompNatPartition (G.unionGraph F) w))) := by
  let _ : Fintype (Set E) := Fintype.ofFinite _
  apply w_ext_seriesOfSymmetricFunctionAlgHom
  have hL : seriesOfSymmetricFunctionAlgHom k (weightedAmbiChromSymFunc k G w) =
      weightedAmbiChromSym k G w := by
    rw [seriesOfSymmetricFunctionAlgHom_apply, ← coe_symmetricFunctionsAlgEquiv,
      weightedAmbiChromSymFunc, AlgEquiv.apply_symm_apply]
  rw [hL, thm_wambichromsym_varis G w ℓ h𝔉 a, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [map_smul, map_smul, seriesOfSymmetricFunctionAlgHom_apply, ← coe_symmetricFunctionsAlgEquiv,
    coe_symmetricFunctionsAlgEquiv_of_stablePsumPart,
    seqPartitionEquivSigmaNatPartition_symm_weightedCompNatPartition]

end Papers.arxiv_1604_03063
