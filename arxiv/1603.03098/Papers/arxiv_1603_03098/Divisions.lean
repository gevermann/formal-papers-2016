module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, Kent Quanrud, "Notes on
   Approximation Algorithms for Polynomial-Expansion and Low-Density Graphs", arXiv:1603.03098,
   https://arxiv.org/abs/1603.03098. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1603_03098.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Papers.arxiv_1603_03098.ShallowMinorBFS
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 2: Hereditary Separators Imply Small Divisions

Formalization of Section 2 (`\seclab{proof:divisions:small:excess}`, `main.tex:1387-1552`) of
Sariel Har-Peled and Kent Quanrud, *Notes on Approximation Algorithms for Polynomial-Expansion
and Low-Density Graphs* (`arXiv:1603.03098`).

## Main definitions

* `Papers.arxiv_1603_03098.CompleteAryTreeVertex` and
  `Papers.arxiv_1603_03098.completeAryTree`: finite rooted complete `d`-ary tree of height `h`.

## Main results

* `Papers.arxiv_1603_03098.totalExcess_add_card_eq_sum_card`: double-counting identity linking
  total excess to the sum of cluster sizes.
* `Papers.arxiv_1603_03098.IsLambdaDivision.interior_component_closedNhd_subset_cluster`:
  weak-hyperfiniteness consequence (`main.tex:1419-1426`).
* `Papers.arxiv_1603_03098.not_strictLambdaDivision_pathGraph6_separatorTree` and
  `Papers.arxiv_1603_03098.not_exists_strictLambdaDivision_completeAryTree`: disproofs of
  literal Definition 2.1(i) (`IsStrictLambdaDivision`) and literal Lemma 2.2 (`main.tex:1400-1446`)
  via an explicit separator tree on `pathGraph 6` and complete `(λ+1)`-ary trees of height `λ`
  (which satisfy `HasHereditarySeparator _ 1 0 0` by `hasHereditarySeparator_of_isAcyclic`).
* `Papers.arxiv_1603_03098.hereditary_separator_exists_lambda_division`: repaired Lemma 2.2
  ([HKRS97], `main.tex:1436-1552`) under the standard edge-covering `λ`-division
  (`IsLambdaDivision`).
-/

public section

namespace Papers.arxiv_1603_03098

/-! ### Part 1: Cover Excess, Boundary Vertices, and Weak Hyperfiniteness -/

section CoverAPI

variable {V : Type*}

/-- In a vertex cover `𝒲` of a finite type `V`, `totalExcess 𝒲 + |V| = ∑ C ∈ 𝒲, |C|`
(`main.tex:1395-1398`). -/
theorem totalExcess_add_card_eq_sum_card [Fintype V] {𝒲 : Finset (Finset V)}
    (hcov : IsVertexCover 𝒲) :
    totalExcess 𝒲 + Fintype.card V = ∑ C ∈ 𝒲, C.card := by
  classical
  have h1 : ∀ v : V, vertexExcess 𝒲 v + 1 = (clustersContaining 𝒲 v).card := by
    intro v
    obtain ⟨C, hC, hvC⟩ := isVertexCover_iff.mp hcov v
    have hpos : 1 ≤ (clustersContaining 𝒲 v).card :=
      Finset.one_le_card.mpr ⟨C, mem_clustersContaining.mpr ⟨hC, hvC⟩⟩
    rw [vertexExcess_eq]
    omega
  have hsum : totalExcess 𝒲 + Fintype.card V = ∑ v : V, (clustersContaining 𝒲 v).card := by
    have hcard : Fintype.card V = ∑ _v : V, 1 := by simp
    rw [totalExcess_eq, hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ ↦ by simpa using h1 v)
  rw [hsum]
  have hcard_eq : ∀ v : V,
      (clustersContaining 𝒲 v).card = ∑ C ∈ 𝒲, (if v ∈ C then 1 else 0) := by
    intro v
    rw [← Finset.card_filter]
    congr 1
    ext C
    simp [mem_clustersContaining]
  simp_rw [hcard_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun C _ ↦ ?_)
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp

/-- In a vertex cover `𝒲`, `totalExcess 𝒲 = (∑ C ∈ 𝒲, |C|) - |V|`. -/
theorem totalExcess_eq_sum_card_sub_card [Fintype V] {𝒲 : Finset (Finset V)}
    (hcov : IsVertexCover 𝒲) :
    totalExcess 𝒲 = (∑ C ∈ 𝒲, C.card) - Fintype.card V := by
  have h := totalExcess_add_card_eq_sum_card hcov
  omega

/-- In a vertex cover `𝒲`, a vertex is a boundary vertex iff it is not an interior vertex
(`main.tex:1411-1414`). -/
theorem isBoundaryVertex_iff_not_isInteriorVertex {𝒲 : Finset (Finset V)}
    (hcov : IsVertexCover 𝒲) (v : V) :
    IsBoundaryVertex 𝒲 v ↔ ¬ IsInteriorVertex 𝒲 v := by
  obtain ⟨C, hC, hvC⟩ := isVertexCover_iff.mp hcov v
  have hpos : 1 ≤ (clustersContaining 𝒲 v).card :=
    Finset.one_le_card.mpr ⟨C, mem_clustersContaining.mpr ⟨hC, hvC⟩⟩
  rw [isBoundaryVertex_iff, isInteriorVertex_iff]
  omega

/-- The number of boundary vertices of a vertex cover is at most its total excess. -/
theorem card_boundaryVertices_le_totalExcess [Fintype V] {𝒲 : Finset (Finset V)} :
    ({v : V | IsBoundaryVertex 𝒲 v} : Set V).ncard ≤ totalExcess 𝒲 := by
  classical
  have hfin : ({v : V | IsBoundaryVertex 𝒲 v} : Set V).ncard =
      (Finset.univ.filter (fun v : V ↦ IsBoundaryVertex 𝒲 v)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  rw [hfin, totalExcess_eq]
  have hle : (Finset.univ.filter (fun v : V ↦ IsBoundaryVertex 𝒲 v)).card ≤
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ IsBoundaryVertex 𝒲 v), vertexExcess 𝒲 v := by
    calc (Finset.univ.filter (fun v : V ↦ IsBoundaryVertex 𝒲 v)).card
        = ∑ _v ∈ Finset.univ.filter (fun v : V ↦ IsBoundaryVertex 𝒲 v), 1 := by simp
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : V ↦ IsBoundaryVertex 𝒲 v), vertexExcess 𝒲 v := by
          refine Finset.sum_le_sum (fun v hv ↦ ?_)
          have hb : 2 ≤ (clustersContaining 𝒲 v).card :=
            isBoundaryVertex_iff.mp (Finset.mem_filter.mp hv).2
          rw [vertexExcess_eq]
          omega
  exact hle.trans (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _))

/-- Weak-hyperfiniteness property of `λ`-divisions (`main.tex:1419-1426`): after removing all
boundary vertices, every connected component of interior vertices together with its full
`G`-neighborhood is contained in a single cluster `C ∈ 𝒲` of size at most `λ`. -/
theorem IsLambdaDivision.interior_component_closedNhd_subset_cluster {G : SimpleGraph V}
    {lam : ℕ} {𝒲 : Finset (Finset V)} (hdiv : IsLambdaDivision G lam 𝒲)
    {u : V} (hu : IsInteriorVertex 𝒲 u) :
    ∃ C ∈ 𝒲, C.card ≤ lam ∧
      ∀ ⦃w : V⦄ (hw : IsInteriorVertex 𝒲 w),
        (G.induce {v : V | IsInteriorVertex 𝒲 v}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ →
          w ∈ C ∧ ∀ z : V, G.Adj w z → z ∈ C := by
  obtain ⟨hcov, -, hcard⟩ := isLambdaDivision_iff.mp hdiv
  obtain ⟨C, hC, huC⟩ := isVertexCover_iff.mp hcov u
  refine ⟨C, hC, hcard C hC, ?_⟩
  intro w hw hreach
  obtain ⟨p⟩ := hreach
  have hwC : w ∈ C := by
    have hwalk : ∀ {a b : {v : V | IsInteriorVertex 𝒲 v}},
        (G.induce {v : V | IsInteriorVertex 𝒲 v}).Walk a b → a.1 ∈ C → b.1 ∈ C := by
      intro a b q
      induction q with
      | nil => intro ha; exact ha
      | @cons x y z hxy q' ih =>
        intro hx
        exact ih (hdiv.adj_mem_of_isInteriorVertex x.2 hC hx hxy)
    exact hwalk p huC
  exact ⟨hwC, fun z hadj ↦ hdiv.adj_mem_of_isInteriorVertex hw hC hwC hadj⟩

end CoverAPI

/-! ### Part 2: Disproof of Literal Definition 2.1(i) and Literal Lemma 2.2 -/

section LiteralDisproof

/-- Concrete separator-tree counterexample on `SimpleGraph.pathGraph 6` (`main.tex:1400-1410,
1448-1476`): the cover `{{0, 1, 2}, {2, 3}, {3, 4, 5}}` is a repaired `3`-division
(`IsLambdaDivision`), yet fails literal Definition 2.1(i) (`IsStrictLambdaDivision`) because
`{0, 1, 2} \ {3, 4, 5}` and `{3, 4, 5} \ {0, 1, 2}` are joined by the edge `2 - 3`. -/
theorem not_strictLambdaDivision_pathGraph6_separatorTree :
    let C₁ : Finset (Fin 6) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    let C₂ : Finset (Fin 6) := {⟨2, by omega⟩, ⟨3, by omega⟩}
    let C₃ : Finset (Fin 6) := {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩}
    let 𝒲 : Finset (Finset (Fin 6)) := {C₁, C₂, C₃}
    IsLambdaDivision (SimpleGraph.pathGraph 6) 3 𝒲 ∧
      ¬ IsStrictLambdaDivision (SimpleGraph.pathGraph 6) 3 𝒲 := by
  intro C₁ C₂ C₃ 𝒲
  constructor
  · rw [isLambdaDivision_iff]
    refine ⟨isVertexCover_iff.mpr ?_, ?_, ?_⟩
    · intro v
      fin_cases v
      · exact ⟨C₁, by simp [𝒲], by simp [C₁]⟩
      · exact ⟨C₁, by simp [𝒲], by simp [C₁]⟩
      · exact ⟨C₁, by simp [𝒲], by simp [C₁]⟩
      · exact ⟨C₃, by simp [𝒲], by simp [C₃]⟩
      · exact ⟨C₃, by simp [𝒲], by simp [C₃]⟩
      · exact ⟨C₃, by simp [𝒲], by simp [C₃]⟩
    · intro u v hadj
      rw [SimpleGraph.pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v
      all_goals first
        | exact ⟨C₁, by decide, by decide, by decide⟩
        | exact ⟨C₂, by decide, by decide, by decide⟩
        | exact ⟨C₃, by decide, by decide, by decide⟩
        | (exfalso; revert hadj; decide)
    · intro C hC
      simp only [𝒲, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl <;> decide
  · intro hstrict
    have hsep := (isStrictLambdaDivision_iff.mp hstrict).2.1 C₁ (by simp [𝒲]) C₃ (by simp [𝒲])
    have h2 : (⟨2, by omega⟩ : Fin 6) ∈ (C₁ : Set (Fin 6)) \ (C₃ : Set (Fin 6)) := by
      simp [C₁, C₃]
    have h3 : (⟨3, by omega⟩ : Fin 6) ∈ (C₃ : Set (Fin 6)) \ (C₁ : Set (Fin 6)) := by
      simp [C₁, C₃]
    have hadj : (SimpleGraph.pathGraph 6).Adj ⟨2, by omega⟩ ⟨3, by omega⟩ := by
      simp [SimpleGraph.pathGraph_adj]
    exact (areSeparate_iff.mp hsep).2 h2 h3 hadj

/-- Vertices of the rooted complete `d`-ary tree of height `h`: pairs `⟨depth, path⟩` where
`depth : Fin (h + 1)` and `path : Fin depth.1 → Fin d`. -/
abbrev CompleteAryTreeVertex (d h : ℕ) : Type :=
  Σ k : Fin (h + 1), Fin k.1 → Fin d

/-- Parent function on `CompleteAryTreeVertex d h`: `none` at the root (depth `0`), and
dropping the last coordinate at depth `k + 1`. -/
private def treeParent? {d h : ℕ} (v : CompleteAryTreeVertex d h) :
    Option (CompleteAryTreeVertex d h) :=
  if hk : v.1.1 = 0 then none
  else some ⟨⟨v.1.1 - 1, by have := v.1.isLt; omega⟩,
    fun i ↦ v.2 ⟨i.1, by have hi : i.1 < v.1.1 - 1 := i.isLt; omega⟩⟩

/-- Child `c : Fin d` of a vertex `v` of depth `< h`. -/
private def treeChild {d h : ℕ} (v : CompleteAryTreeVertex d h) (hv : v.1.1 < h) (c : Fin d) :
    CompleteAryTreeVertex d h :=
  ⟨⟨v.1.1 + 1, by omega⟩, fun i ↦ if hi : i.1 < v.1.1 then v.2 ⟨i.1, hi⟩ else c⟩

/-- The parent of `treeChild v hv c` is `some v`. -/
private theorem treeParent?_treeChild {d h : ℕ} (v : CompleteAryTreeVertex d h) (hv : v.1.1 < h)
    (c : Fin d) : treeParent? (treeChild v hv c) = some v := by
  unfold treeParent? treeChild
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
  congr 1
  rcases v with ⟨⟨k, hk⟩, f⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  simp

/-- The depth of a parent is strictly less than the depth of its child. -/
private theorem depth_eq_sub_one_of_treeParent? {d h : ℕ}
    {u v : CompleteAryTreeVertex d h} (hp : treeParent? u = some v) :
    u.1.1 = v.1.1 + 1 := by
  unfold treeParent? at hp
  by_cases hk : u.1.1 = 0
  · simp [hk] at hp
  · simp only [hk, ↓reduceDIte, Option.some.injEq] at hp
    subst hp
    change u.1.1 = u.1.1 - 1 + 1
    omega

/-- The rooted complete `d`-ary tree of height `h` as a simple graph. -/
def completeAryTree (d h : ℕ) : SimpleGraph (CompleteAryTreeVertex d h) where
  Adj u v := treeParent? u = some v ∨ treeParent? v = some u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h <;> (have := depth_eq_sub_one_of_treeParent? h; omega)⟩

/-- Adjacency characterization for `completeAryTree`. -/
private theorem completeAryTree_adj_iff {d h : ℕ} {u v : CompleteAryTreeVertex d h} :
    (completeAryTree d h).Adj u v ↔ treeParent? u = some v ∨ treeParent? v = some u :=
  Iff.rfl

/-- Every child of `v` is adjacent to `v` in `completeAryTree d h`. -/
private theorem completeAryTree_adj_child {d h : ℕ} (v : CompleteAryTreeVertex d h)
    (hv : v.1.1 < h) (c : Fin d) :
    (completeAryTree d h).Adj v (treeChild v hv c) :=
  Or.inr (treeParent?_treeChild v hv c)

/-- Distinct child labels yield distinct children. -/
private theorem treeChild_injective {d h : ℕ} (v : CompleteAryTreeVertex d h) (hv : v.1.1 < h) :
    Function.Injective (treeChild v hv) := by
  intro c₁ c₂ heq
  have h2 := eq_of_heq (Sigma.ext_iff.mp heq).2
  have hval := congrFun h2 ⟨v.1.1, Nat.lt_succ_self v.1.1⟩
  simpa [treeChild] using hval

/-- Every `completeAryTree d h` is acyclic. -/
theorem completeAryTree_isAcyclic (d h : ℕ) : (completeAryTree d h).IsAcyclic := by
  classical
  intro u c hc
  have hsupp_ne : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image c.support.toFinset (fun x ↦ x.1.1) hsupp_ne
  have hw : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hw).mpr hc
  have hc'_supp : ∀ x ∈ c'.support, x ∈ c.support := by
    intro x hx
    have hrot : c' = (c.dropUntil w hw).append (c.takeUntil w hw) := rfl
    rw [hrot, SimpleGraph.Walk.support_append, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact SimpleGraph.Walk.support_dropUntil_subset_support c hw hx1
    · exact SimpleGraph.Walk.support_takeUntil_subset_support c hw (List.mem_of_mem_tail hx2)
  have hlen3 : 3 ≤ c'.length := hc'.three_le_length
  cases hc'eq : c' with
  | nil =>
    rw [hc'eq] at hlen3
    simp at hlen3
  | @cons _ a _ hwa p =>
    have hplen : 2 ≤ p.length := by
      rw [hc'eq] at hlen3
      simp only [SimpleGraph.Walk.length_cons] at hlen3
      omega
    have ha_supp : a ∈ c'.support := by
      rw [hc'eq]
      simp
    have ha_le : a.1.1 ≤ w.1.1 := hw_max a (List.mem_toFinset.mpr (hc'_supp a ha_supp))
    have hpa : treeParent? w = some a := by
      rcases completeAryTree_adj_iff.mp hwa with h1 | h2
      · exact h1
      · exfalso
        have := depth_eq_sub_one_of_treeParent? h2
        omega
    cases hrev : p.reverse with
    | nil =>
      have : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
      rw [hrev] at this
      simp at this
      omega
    | @cons _ b _ hwb q =>
      have hb_in_prev : b ∈ p.reverse.support := by
        rw [hrev]
        simp
      have hb_in_p : b ∈ p.support := by
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hb_in_prev
      have hb_supp : b ∈ c'.support := by
        rw [hc'eq]
        exact List.mem_cons_of_mem w hb_in_p
      have hb_le : b.1.1 ≤ w.1.1 := hw_max b (List.mem_toFinset.mpr (hc'_supp b hb_supp))
      have hpb : treeParent? w = some b := by
        rcases completeAryTree_adj_iff.mp hwb with h1 | h2
        · exact h1
        · exfalso
          have := depth_eq_sub_one_of_treeParent? h2
          omega
      have hab : a = b := Option.some.inj (hpa.symm.trans hpb)
      have hnodup : c'.edges.Nodup := hc'.isTrail.edges_nodup
      rw [hc'eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      have hedge_in_prev : s(w, b) ∈ p.reverse.edges := by
        rw [hrev]
        simp
      have hedge_in_p : s(w, b) ∈ p.edges := by
        rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hedge_in_prev
      exact hnodup.1 (hab ▸ hedge_in_p)

/-- Jordan centroid separator theorem: every finite acyclic graph has a balanced `(2/3)`-separator
of size at most `1`. -/
theorem acyclic_exists_balanced_separator_le_one {W : Type*} [Finite W] {H : SimpleGraph W}
    (hacyc : H.IsAcyclic) :
    ∃ Z : Set W, IsBalancedSeparator H Z ∧ Z.ncard ≤ 1 := by
  classical
  have : Fintype W := Fintype.ofFinite W
  rcases induce_giant_component_or_small_pieces H Finset.univ with
    ⟨C, -, hCbig, hCconn, hCsep⟩ | ⟨𝒬, hdisj, hsep, hcov, hsize⟩
  · -- Giant connected component `C`: find a Jordan centroid `v ∈ C`
    let compWithout (v w : W) : Finset W :=
      Finset.univ.filter (fun x ↦
        ∃ (hw : w ∈ ({v}ᶜ : Set W)) (hx : x ∈ ({v}ᶜ : Set W)),
          (H.induce ({v}ᶜ : Set W)).Reachable ⟨w, hw⟩ ⟨x, hx⟩)
    have hmem_cw : ∀ v w x, x ∈ compWithout v w ↔
        ∃ (hw : w ∈ ({v}ᶜ : Set W)) (hx : x ∈ ({v}ᶜ : Set W)),
          (H.induce ({v}ᶜ : Set W)).Reachable ⟨w, hw⟩ ⟨x, hx⟩ := by
      intro v w x
      simp [compWithout]
    let branchMax (v : W) : ℕ :=
      (Finset.univ.filter (fun w ↦ H.Adj v w)).sup (fun w ↦ (compWithout v w).card)
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvC, hv_min⟩ := Finset.exists_min_image C branchMax hCne
    -- Every edge in `H` is a bridge
    have hbridge : ∀ {a b : W}, H.Adj a b → H.IsBridge s(a, b) := fun hab ↦
      SimpleGraph.isAcyclic_iff_forall_isBridge.mp hacyc hab
    -- Key bridge walk lemma: a walk in `H.induce {z}ᶜ` lifts to a walk in `H` avoiding `z`
    have hwalk_avoid : ∀ {z a b : W} {ha : a ∈ ({z}ᶜ : Set W)} {hb : b ∈ ({z}ᶜ : Set W)},
        (H.induce ({z}ᶜ : Set W)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ →
          ∃ p : H.Walk a b, z ∉ p.support := by
      intro z a b ha hb ⟨q⟩
      have hlift : ∀ {u v : ({z}ᶜ : Set W)}, (H.induce ({z}ᶜ : Set W)).Walk u v →
          ∃ p : H.Walk u.1 v.1, z ∉ p.support := by
        intro u v r
        induction r with
        | @nil u₀ => exact ⟨.nil, fun h ↦ by simp at h; exact u₀.2 h.symm⟩
        | @cons x y w hxy r' ih =>
          obtain ⟨p', hp'⟩ := ih
          exact ⟨.cons hxy p', fun h ↦ (List.mem_cons.mp h).elim (fun h0 ↦ x.2 h0.symm) hp'⟩
      exact hlift q
    -- Show `2 * branchMax v ≤ Fintype.card W`
    have hbm_le : 2 * branchMax v ≤ Fintype.card W := by
      by_contra hgt
      push Not at hgt
      have hbm_pos : 0 < branchMax v := by omega
      have hnbr_ne : (Finset.univ.filter (fun w ↦ H.Adj v w)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [branchMax, hemp] at hbm_pos
      obtain ⟨w, hw_mem, hw_eq⟩ :=
        Finset.exists_mem_eq_sup _ hnbr_ne (fun w ↦ (compWithout v w).card)
      have hvw : H.Adj v w := (Finset.mem_filter.mp hw_mem).2
      have hwC : w ∈ C := by
        by_contra hwn
        exact hCsep v hvC w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwn⟩) hvw
      have hbm_eq : (compWithout v w).card = branchMax v := hw_eq.symm
      -- Show `branchMax w < branchMax v`
      have hbm_w_lt : branchMax w < branchMax v := by
        rw [← hbm_eq]
        unfold branchMax
        rw [Finset.sup_lt_iff (by omega : 0 < (compWithout v w).card)]
        intro u hu_mem
        have hwu : H.Adj w u := (Finset.mem_filter.mp hu_mem).2
        by_cases huv : u = v
        · -- `u = v`: `compWithout w v` and `compWithout v w` are disjoint
          subst huv
          have hdisj_wv : Disjoint (compWithout w u) (compWithout u w) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨_, _, hr1⟩ := (hmem_cw w u x).mp hx1
            obtain ⟨_, _, hr2⟩ := (hmem_cw u w x).mp hx2
            obtain ⟨p1, hp1⟩ := hwalk_avoid hr1
            obtain ⟨p2, hp2⟩ := hwalk_avoid hr2
            let hwalk_uw : H.Walk u w := p1.append p2.reverse
            have hedge_in :=
              (SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp (hbridge hvw)) hwalk_uw
            dsimp only [hwalk_uw] at hedge_in
            rw [SimpleGraph.Walk.edges_append, List.mem_append] at hedge_in
            rcases hedge_in with h1 | h2
            · exact hp1 (SimpleGraph.Walk.fst_mem_support_of_mem_edges p1
                (by rw [Sym2.eq_swap]; exact h1))
            · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h2
              exact hp2 (SimpleGraph.Walk.fst_mem_support_of_mem_edges p2 h2)
          have hcard_le : (compWithout w u).card + (compWithout u w).card ≤ Fintype.card W := by
            rw [← Finset.card_union_of_disjoint hdisj_wv]
            exact Finset.card_le_univ _
          omega
        · -- `u ≠ v`: `compWithout w u ⊂ compWithout v w`
          have hsub : compWithout w u ⊆ compWithout v w := by
            intro x hx
            obtain ⟨huw, hxw, hr⟩ := (hmem_cw w u x).mp hx
            obtain ⟨p, hp⟩ := hwalk_avoid hr
            have hv_not_p : v ∉ p.support := by
              intro hvp
              let p1 := p.takeUntil v hvp
              have hw_not_p1 : w ∉ p1.support := fun hw1 ↦
                hp (SimpleGraph.Walk.support_takeUntil_subset_support p hvp hw1)
              let hwalk_wv : H.Walk w v := SimpleGraph.Walk.cons hwu p1
              have hedge_in :=
                (SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp (hbridge hvw))
                  hwalk_wv.reverse
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hedge_in
              dsimp only [hwalk_wv] at hedge_in
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hedge_in
              rcases hedge_in with hEq | hIn
              · rw [Sym2.eq_iff] at hEq
                rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hvw.ne h1
                · exact huv h1.symm
              · exact hw_not_p1 (SimpleGraph.Walk.fst_mem_support_of_mem_edges p1
                  (by rw [Sym2.eq_swap]; exact hIn))
            have hxv : x ∈ ({v}ᶜ : Set W) := fun h ↦ hv_not_p (h ▸ p.end_mem_support)
            have hwv : w ∈ ({v}ᶜ : Set W) := hvw.ne.symm
            -- Lift `p` into `H.induce {v}ᶜ`
            have hlift : ∀ {a b : W} (q : H.Walk a b) (ha : a ∈ ({v}ᶜ : Set W))
                (hb : b ∈ ({v}ᶜ : Set W)), v ∉ q.support →
                (H.induce ({v}ᶜ : Set W)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
              intro a b q
              induction q with
              | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
              | @cons a₁ a₂ a₃ h₁₂ q' ih =>
                intro ha₁ ha₃ hnot
                have ha₂ : a₂ ∈ ({v}ᶜ : Set W) := fun h ↦
                  hnot (List.mem_cons_of_mem a₁ (h ▸ q'.start_mem_support))
                have hnot' : v ∉ q'.support := fun h ↦ hnot (List.mem_cons_of_mem a₁ h)
                have hadj' : (H.induce ({v}ᶜ : Set W)).Adj ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ := h₁₂
                exact hadj'.reachable.trans (ih ha₂ ha₃ hnot')
            have hr_ux := hlift p huv hxv hv_not_p
            have hadj_wu' : (H.induce ({v}ᶜ : Set W)).Adj ⟨w, hwv⟩ ⟨u, huv⟩ := hwu
            exact (hmem_cw v w x).mpr ⟨hwv, hxv, hadj_wu'.reachable.trans hr_ux⟩
          have hw_in : w ∈ compWithout v w :=
            (hmem_cw v w w).mpr ⟨hvw.ne.symm, hvw.ne.symm, SimpleGraph.Reachable.refl _⟩
          have hw_not : w ∉ compWithout w u := by
            intro h
            obtain ⟨-, hww, -⟩ := (hmem_cw w u w).mp h
            exact hww rfl
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun h ↦ hw_not (h ▸ hw_in)⟩)
      have := hv_min w hwC
      omega
    -- Now `{v}` is a balanced `(2/3)`-separator of `H`
    rcases induce_giant_component_or_small_pieces H ({v}ᶜ : Finset W) with
      ⟨D, hDsub, hDbig, hDconn, -⟩ | ⟨𝒬, hdisj, hsep, hcov, hsize⟩
    · exfalso
      have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀D⟩ := hDne
      have hx₀_ne : x₀ ≠ v := by
        have := hDsub hx₀D
        simpa using this
      -- `x₀ ∈ C` (otherwise `D ⊆ Cᶜ`, contradicting `2 * |W| < 3 * |D|` and `2 * |W| < 3 * |C|`)
      have hx₀C : x₀ ∈ C := by
        by_contra hx₀nC
        have hD_disj_C : Disjoint D C := by
          rw [Finset.disjoint_left]
          intro y hyD hyC
          obtain ⟨q⟩ := hDconn ⟨x₀, hx₀D⟩ ⟨y, hyD⟩
          have hstay : ∀ {a b : D}, (H.induce (D : Set W)).Walk a b → a.1 ∉ C → b.1 ∉ C := by
            intro a b q'
            induction q' with
            | nil => intro ha; exact ha
            | @cons a₁ a₂ a₃ h₁₂ q'' ih =>
              intro ha₁
              have ha₂ : a₂.1 ∉ C := fun h2 ↦
                hCsep a₂.1 h2 a₁.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha₁⟩) h₁₂.symm
              exact ih ha₂
          exact hstay q hx₀nC hyC
        have hle : D.card + C.card ≤ Fintype.card W := by
          rw [← Finset.card_union_of_disjoint hD_disj_C]
          exact Finset.card_le_univ _
        omega
      -- Take a path from `v` to `x₀` inside `C`; its first step gives a neighbor `w` of `v`
      obtain ⟨p₀⟩ := hCconn ⟨v, hvC⟩ ⟨x₀, hx₀C⟩
      let p := p₀.toPath
      have hp_nodup : p.1.support.Nodup := p.2.support_nodup
      cases hp_eq : p.1 with
      | nil => exact hx₀_ne rfl
      | @cons _ w₀ _ hvw₀ q =>
        have hv_not_q : (⟨v, hvC⟩ : C) ∉ q.support := by
          rw [hp_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp_nodup
          exact hp_nodup.1
        have hlift_q : ∀ {a b : C} (r : (H.induce (C : Set W)).Walk a b),
            (⟨v, hvC⟩ : C) ∉ r.support →
            ∃ (ha : a.1 ∈ ({v}ᶜ : Set W)) (hb : b.1 ∈ ({v}ᶜ : Set W)),
              (H.induce ({v}ᶜ : Set W)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b r
          induction r with
          | @nil a₀ =>
            intro hnot
            have ha : a₀.1 ∈ ({v}ᶜ : Set W) := by
              intro h
              have heq : a₀ = ⟨v, hvC⟩ := Subtype.ext (Set.mem_singleton_iff.mp h)
              exact hnot (by simp [heq])
            exact ⟨ha, ha, SimpleGraph.Reachable.refl _⟩
          | @cons a₁ a₂ a₃ h₁₂ r' ih =>
            intro hnot
            have ha₁ : a₁.1 ∈ ({v}ᶜ : Set W) := by
              intro h
              have heq : a₁ = ⟨v, hvC⟩ := Subtype.ext (Set.mem_singleton_iff.mp h)
              exact hnot (by simp [heq])
            have hnot' : (⟨v, hvC⟩ : C) ∉ r'.support := fun h ↦
              hnot (List.mem_cons_of_mem a₁ h)
            obtain ⟨ha₂, ha₃, hr'⟩ := ih hnot'
            have hadj' : (H.induce ({v}ᶜ : Set W)).Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ := h₁₂
            exact ⟨ha₁, ha₃, hadj'.reachable.trans hr'⟩
        obtain ⟨hw₀v, hx₀v, hr_w₀x₀⟩ := hlift_q q hv_not_q
        -- Every `y ∈ D` is reachable from `x₀` in `{v}ᶜ`, hence lies in `compWithout v w₀.1`
        have hD_sub_cw : D ⊆ compWithout v w₀.1 := by
          intro y hyD
          have hyv : y ∈ ({v}ᶜ : Set W) := by
            have := hDsub hyD
            simpa using this
          obtain ⟨r⟩ := hDconn ⟨x₀, hx₀D⟩ ⟨y, hyD⟩
          have hr_xy : (H.induce ({v}ᶜ : Set W)).Reachable ⟨x₀, hx₀v⟩ ⟨y, hyv⟩ := by
            have hliftD : ∀ {a b : D} (s : (H.induce (D : Set W)).Walk a b)
                (ha : a.1 ∈ ({v}ᶜ : Set W)) (hb : b.1 ∈ ({v}ᶜ : Set W)),
                (H.induce ({v}ᶜ : Set W)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
              intro a b s
              induction s with
              | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
              | @cons a₁ a₂ a₃ h₁₂ s' ih =>
                intro ha₁ ha₃
                have ha₂ : a₂.1 ∈ ({v}ᶜ : Set W) := by
                  have := hDsub a₂.2
                  simpa using this
                have hadj' : (H.induce ({v}ᶜ : Set W)).Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ := h₁₂
                exact hadj'.reachable.trans (ih ha₂ ha₃)
            exact hliftD r hx₀v hyv
          exact (hmem_cw v w₀.1 y).mpr ⟨hw₀v, hyv, hr_w₀x₀.trans hr_xy⟩
        have hD_le_bm : D.card ≤ branchMax v :=
          (Finset.card_le_card hD_sub_cw).trans
            (Finset.le_sup (f := fun w ↦ (compWithout v w).card)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw₀⟩))
        omega
    · refine ⟨({v} : Finset W), isBalancedSeparator_of_pieces {v} 𝒬 hdisj hsep hcov hsize, ?_⟩
      simp
  · refine ⟨(∅ : Finset W), isBalancedSeparator_of_pieces ∅ 𝒬 hdisj hsep (by simpa using hcov)
      hsize, by simp⟩

/-- Every finite acyclic graph satisfies `HasHereditarySeparator G 1 0 0`. -/
theorem hasHereditarySeparator_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) : HasHereditarySeparator G 1 0 0 := by
  rw [hasHereditarySeparator_iff]
  intro U _
  have hU_acyc : (G.induce (U : Set V)).IsAcyclic := by
    intro v c hc
    exact hacyc (c.map (SimpleGraph.Embedding.induce (G := G) (U : Set V)).toHom)
      (hc.map (SimpleGraph.Embedding.induce (G := G) (U : Set V)).injective)
  obtain ⟨Z, hZsep, hZcard⟩ := acyclic_exists_balanced_separator_le_one hU_acyc
  refine ⟨Z, hZsep, ?_⟩
  rw [Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
  exact_mod_cast hZcard

/-- Ancestor of a vertex `v : CompleteAryTreeVertex d h` at depth `i ≤ v.1.1`. -/
private def treeAncestor {d h : ℕ} (v : CompleteAryTreeVertex d h) (i : ℕ) (hi : i ≤ v.1.1) :
    CompleteAryTreeVertex d h :=
  ⟨⟨i, by have := v.1.isLt; omega⟩, fun j ↦ v.2 ⟨j.1, by have hj : j.1 < i := j.isLt; omega⟩⟩

/-- Disproof of literal Lemma 2.2 under literal Definition 2.1(i) (`main.tex:1400-1446`): for
every cluster-size bound `lam : ℕ`, the rooted complete `(lam + 1)`-ary tree of height `lam` is
acyclic — hence satisfies `HasHereditarySeparator _ 1 0 0` — yet admits **no** strict
`lam`-division `IsStrictLambdaDivision _ lam 𝒲` of any excess whatsoever. -/
theorem not_exists_strictLambdaDivision_completeAryTree (lam : ℕ) :
    HasHereditarySeparator (completeAryTree (lam + 1) lam) 1 0 0 ∧
      ¬ ∃ 𝒲 : Finset (Finset (CompleteAryTreeVertex (lam + 1) lam)),
          IsStrictLambdaDivision (completeAryTree (lam + 1) lam) lam 𝒲 := by
  refine ⟨hasHereditarySeparator_of_isAcyclic (completeAryTree_isAcyclic (lam + 1) lam), ?_⟩
  rintro ⟨𝒲, hdiv⟩
  obtain ⟨hdiv_cov, hdiv_sep, hdiv_card⟩ := isStrictLambdaDivision_iff.mp hdiv
  -- Build a root-to-depth-`k` vertex whose covering clusters contain all of its ancestors
  have hchain : ∀ k : ℕ, k ≤ lam →
      ∃ v : CompleteAryTreeVertex (lam + 1) lam,
        v.1.1 = k ∧
        ∀ C ∈ clustersContaining 𝒲 v,
          ∀ (i : ℕ) (hi : i ≤ v.1.1), treeAncestor v i hi ∈ C := by
    intro k
    induction k with
    | zero =>
      intro _
      let root : CompleteAryTreeVertex (lam + 1) lam := ⟨⟨0, by omega⟩, fun i ↦ Fin.elim0 i⟩
      refine ⟨root, rfl, ?_⟩
      intro C hC i hi
      have hi0 : i = 0 := by
        dsimp only [root] at hi
        omega
      subst hi0
      have heq : treeAncestor root 0 hi = root := by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext j
        exact Fin.elim0 j
      rw [heq]
      exact (mem_clustersContaining.mp hC).2
    | succ k ih =>
      intro hk
      obtain ⟨v, hv_depth, hv_anc⟩ := ih (by omega)
      have hv_lt : v.1.1 < lam := by omega
      obtain ⟨C₀, hC₀W, hvC₀⟩ := isVertexCover_iff.mp hdiv_cov v
      have hC₀_card : C₀.card ≤ lam := hdiv_card C₀ hC₀W
      -- Among the `lam + 1` distinct children of `v`, at least one is not in `C₀`
      have hex_child : ∃ c : Fin (lam + 1), treeChild v hv_lt c ∉ C₀ := by
        by_contra hall
        push Not at hall
        let chSet : Finset (CompleteAryTreeVertex (lam + 1) lam) :=
          Finset.univ.image (treeChild v hv_lt)
        have hsub : chSet ⊆ C₀ := by
          intro x hx
          obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
          exact hall c
        have hcard : chSet.card = lam + 1 := by
          rw [Finset.card_image_of_injective _ (treeChild_injective v hv_lt),
            Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_card hsub
        omega
      obtain ⟨c, hc_not⟩ := hex_child
      let v' := treeChild v hv_lt c
      have hv'_depth : v'.1.1 = k + 1 := by
        dsimp only [v', treeChild]
        omega
      refine ⟨v', hv'_depth, ?_⟩
      intro C hC i hi
      have hCW : C ∈ 𝒲 := (mem_clustersContaining.mp hC).1
      have hv'C : v' ∈ C := (mem_clustersContaining.mp hC).2
      -- First show `v ∈ C`, using `IsStrictLambdaDivision` on `C₀` and `C`
      have hvC : v ∈ C := by
        by_contra hvnC
        have hsep := hdiv_sep C₀ hC₀W C hCW
        exact (areSeparate_iff.mp hsep).2 ⟨hvC₀, hvnC⟩ ⟨hv'C, hc_not⟩
          (completeAryTree_adj_child v hv_lt c)
      by_cases hil : i = v'.1.1
      · have heq : treeAncestor v' i hi = v' := by
          rcases v' with ⟨⟨m, hm⟩, f⟩
          dsimp only at hil
          subst hil
          rfl
        rw [heq]
        exact hv'C
      · have hiv : i ≤ v.1.1 := by
          dsimp only [v', treeChild] at hi hil
          omega
        have hanc_eq : treeAncestor v' i hi = treeAncestor v i hiv := by
          refine Sigma.ext rfl (heq_of_eq ?_)
          funext j
          dsimp only [treeAncestor, v', treeChild]
          have hj : j.1 < v.1.1 := by have hj' : j.1 < i := j.isLt; omega
          simp [hj]
        rw [hanc_eq]
        exact hv_anc C (mem_clustersContaining.mpr ⟨hCW, hvC⟩) i hiv
  obtain ⟨v, hv_depth, hv_anc⟩ := hchain lam le_rfl
  obtain ⟨C, hCW, hvC⟩ := isVertexCover_iff.mp hdiv_cov v
  have hC_card : C.card ≤ lam := hdiv_card C hCW
  let ancMap : Fin (lam + 1) → CompleteAryTreeVertex (lam + 1) lam :=
    fun i ↦ treeAncestor v i.1 (by omega)
  have hanc_inj : Function.Injective ancMap := by
    intro i j hij
    have h1 : (ancMap i).1.1 = (ancMap j).1.1 := congrArg (fun x ↦ x.1.1) hij
    exact Fin.ext h1
  have hsub : Finset.univ.image ancMap ⊆ C := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hv_anc C (mem_clustersContaining.mpr ⟨hCW, hvC⟩) i.1 (by omega)
  have hcard : (Finset.univ.image ancMap).card = lam + 1 := by
    rw [Finset.card_image_of_injective _ hanc_inj, Finset.card_univ, Fintype.card_fin]
  have := Finset.card_le_card hsub
  omega

end LiteralDisproof

/-! ### Part 3: Proof of Repaired Lemma 2.2 (`main.tex:1436-1552`) -/

section RepairedLemma22

/-- Elementary bound `(log x)^β ≤ M₁ * x^(δ/2)` for all `x ≥ 1`, `δ > 0`, `β ≥ 0`. -/
private theorem log_rpow_le_const_mul_rpow_half {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) :
    ∀ x : ℝ, 1 ≤ x →
      (Real.log x) ^ β ≤ (2 * max β 1 / δ) ^ β * x ^ (δ / 2) := by
  intro x hx
  have hx_pos : 0 < x := by linarith
  by_cases hβ0 : β = 0
  · subst hβ0
    simp only [Real.rpow_zero, one_mul]
    exact Real.one_le_rpow hx (by positivity)
  · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    let r : ℝ := δ / (2 * β)
    have hr_pos : 0 < r := by positivity
    have hlog_le : Real.log x ≤ (1 / r) * x ^ r := by
      have h1 : Real.log (x ^ r) ≤ x ^ r :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos r)).trans (by linarith)
      rw [Real.log_rpow hx_pos] at h1
      have h2 : Real.log x = (1 / r) * (r * Real.log x) := by field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
    have hpow := Real.rpow_le_rpow hlog_nonneg hlog_le hβ
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le r),
      ← Real.rpow_mul hx_pos.le] at hpow
    have hrβ : r * β = δ / 2 := by
      dsimp only [r]
      field_simp
    rw [hrβ] at hpow
    have h1r : 1 / r ≤ 2 * max β 1 / δ := by
      dsimp only [r]
      rw [one_div_div]
      exact div_le_div_of_nonneg_right (by linarith [le_max_left β 1]) hδ.le
    exact hpow.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) h1r hβ) (Real.rpow_nonneg hx_pos.le _))

/-- Elementary bound `exp x ≤ 1 + 2 * x` for `0 ≤ x ≤ 1 / 2` (`main.tex:1533-1534`). -/
private theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have hneg : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have h1mx : 0 < 1 - x := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hprod : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right hneg hexp_pos.le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hquad : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  nlinarith

/-- Uniform geometric-series bound on the level-by-level separator growth sum
`∑ j ∈ range k, 2 * c * (log ((4/3)^(j+1) * b))^β / ((4/3)^j * b)^δ` for all `b ≥ 2`. -/
private theorem exists_level_sum_bound {c δ β : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hβ : 0 ≤ β) :
    ∃ C_sum : ℝ, 0 < C_sum ∧
      ∀ (b : ℕ), 2 ≤ b → ∀ k : ℕ,
        ∑ j ∈ Finset.range k,
          2 * c * (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β /
            ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ δ
        ≤ C_sum * ((Real.log (b : ℝ)) ^ β / (b : ℝ) ^ δ) := by
  let q : ℝ := (4 / 3 : ℝ) ^ (δ / 2)
  have hq_gt_one : 1 < q := Real.one_lt_rpow (by norm_num) (by positivity)
  have hq_pos : 0 < q := by linarith
  let r : ℝ := Real.log q
  have hr_pos : 0 < r := Real.log_pos hq_gt_one
  let m : ℕ := ⌈β⌉₊
  have hβ_le_m : β ≤ (m : ℝ) := Nat.le_ceil β
  let M₂ : ℝ := (r⁻¹) ^ m * (m.factorial : ℝ) * q ^ 2
  have hM₂_pos : 0 < M₂ := by positivity
  have hqinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt_one
  have h1mq_pos : 0 < 1 - q⁻¹ := by linarith
  let C_sum : ℝ := 2 * c * M₂ / (1 - q⁻¹)
  refine ⟨C_sum, by positivity, ?_⟩
  intro b hb k
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hlog43_le : Real.log (4 / 3 : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by norm_num) (by linarith)
  -- Termwise bound
  have hterm : ∀ j : ℕ,
      2 * c * (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β /
        ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ δ
      ≤ (2 * c * ((Real.log (b : ℝ)) ^ β / (b : ℝ) ^ δ)) * (M₂ * (q⁻¹) ^ j) := by
    intro j
    have h43_pos : (0 : ℝ) < (4 / 3 : ℝ) ^ (j + 1) := by positivity
    have h43j_pos : (0 : ℝ) < (4 / 3 : ℝ) ^ j := by positivity
    have hlog_bound : Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ)) ≤
        ((j + 2 : ℝ) * Real.log (b : ℝ)) := by
      rw [Real.log_mul h43_pos.ne' hb_pos.ne', Real.log_pow]
      push_cast
      nlinarith
    have hlog_nn : 0 ≤ Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ)) := by
      refine Real.log_nonneg ?_
      have h1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hnum_le : (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β ≤
        (j + 2 : ℝ) ^ β * (Real.log (b : ℝ)) ^ β := by
      calc (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β
          ≤ ((j + 2 : ℝ) * Real.log (b : ℝ)) ^ β := Real.rpow_le_rpow hlog_nn hlog_bound hβ
        _ = (j + 2 : ℝ) ^ β * (Real.log (b : ℝ)) ^ β :=
            Real.mul_rpow (by positivity) hlogb_pos.le
    have hdenom_eq : ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ δ = (q ^ j * q ^ j) * (b : ℝ) ^ δ := by
      rw [Real.mul_rpow h43j_pos.le hb_pos.le]
      congr 1
      have hq2 : q * q = (4 / 3 : ℝ) ^ δ := by
        dsimp only [q]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4 / 3)]
        ring_nf
      rw [← mul_pow, hq2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    -- Bound `(j + 2)^β ≤ M₂ * q^j`
    have hpoly_le : (j + 2 : ℝ) ^ β ≤ M₂ * q ^ j := by
      have hj2_ge1 : (1 : ℝ) ≤ (j + 2 : ℝ) := by linarith
      have h1 : (j + 2 : ℝ) ^ β ≤ (j + 2 : ℝ) ^ m := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hj2_ge1 hβ_le_m
      have hy_nn : 0 ≤ r * (j + 2 : ℝ) := by positivity
      have hexp_le := Real.pow_div_factorial_le_exp (r * (j + 2 : ℝ)) hy_nn m
      have hexp_eq : Real.exp (r * (j + 2 : ℝ)) = q ^ (j + 2) := by
        dsimp only [r]
        have hnat : (j + 2 : ℝ) = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hnat, mul_comm, Real.exp_nat_mul, Real.exp_log hq_pos]
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      have h2 : (r * (j + 2 : ℝ)) ^ m ≤ (m.factorial : ℝ) * q ^ (j + 2) := by
        rw [hexp_eq] at hexp_le
        linarith [(div_le_iff₀ hfac_pos).mp hexp_le]
      have h3 : (j + 2 : ℝ) ^ m = (r⁻¹) ^ m * (r * (j + 2 : ℝ)) ^ m := by
        rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, one_mul]
      calc (j + 2 : ℝ) ^ β ≤ (j + 2 : ℝ) ^ m := h1
        _ = (r⁻¹) ^ m * (r * (j + 2 : ℝ)) ^ m := h3
        _ ≤ (r⁻¹) ^ m * ((m.factorial : ℝ) * q ^ (j + 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = M₂ * q ^ j := by
            dsimp only [M₂]
            rw [pow_add]
            ring
    rw [hdenom_eq]
    have hqj_pos : 0 < q ^ j := pow_pos hq_pos j
    have hbδ_pos : 0 < (b : ℝ) ^ δ := Real.rpow_pos_of_pos hb_pos δ
    calc 2 * c * (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β /
          (q ^ j * q ^ j * (b : ℝ) ^ δ)
        ≤ 2 * c * ((j + 2 : ℝ) ^ β * (Real.log (b : ℝ)) ^ β) /
            (q ^ j * q ^ j * (b : ℝ) ^ δ) := by
          gcongr
      _ ≤ 2 * c * (M₂ * q ^ j * (Real.log (b : ℝ)) ^ β) /
            (q ^ j * q ^ j * (b : ℝ) ^ δ) := by
          gcongr
      _ = (2 * c * ((Real.log (b : ℝ)) ^ β / (b : ℝ) ^ δ)) * (M₂ * (q⁻¹) ^ j) := by
          rw [inv_pow]
          field_simp
  calc ∑ j ∈ Finset.range k,
        2 * c * (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β /
          ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ δ
      ≤ ∑ j ∈ Finset.range k,
          (2 * c * ((Real.log (b : ℝ)) ^ β / (b : ℝ) ^ δ)) * (M₂ * (q⁻¹) ^ j) :=
        Finset.sum_le_sum (fun j _ ↦ hterm j)
    _ = (2 * c * ((Real.log (b : ℝ)) ^ β / (b : ℝ) ^ δ)) *
          (M₂ * ∑ j ∈ Finset.range k, (q⁻¹) ^ j) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 * c * ((Real.log (b : ℝ)) ^ β / (b : ℝ) ^ δ)) * (M₂ * (1 / (1 - q⁻¹))) := by
        have hgeom : ∑ j ∈ Finset.range k, (q⁻¹) ^ j ≤ 1 / (1 - q⁻¹) := by
          rw [geom_sum_eq hqinv_lt.ne]
          have hnum : (q⁻¹) ^ k - 1 ≤ 0 := by
            have : (q⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) hqinv_lt.le
            linarith
          have hden : q⁻¹ - 1 < 0 := by linarith
          have hrew : ((q⁻¹) ^ k - 1) / (q⁻¹ - 1) = (1 - (q⁻¹) ^ k) / (1 - q⁻¹) := by
            rw [← neg_div_neg_eq]; ring_nf
          rw [hrew]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr hq_pos.le) k])
            h1mq_pos.le
        have hpre_nn : 0 ≤ 2 * c * ((Real.log (b : ℝ)) ^ β / (b : ℝ) ^ δ) := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom hM₂_pos.le) hpre_nn
    _ = C_sum * ((Real.log (b : ℝ)) ^ β / (b : ℝ) ^ δ) := by
        dsimp only [C_sum]
        ring

/-- Recursive separator-tree decomposition on any vertex subset `U` of size at most
`(4 / 3)^k * b` (`main.tex:1448-1531`). -/
private theorem recursive_division_of_card_le {V : Type*} {G : SimpleGraph V}
    {c α β : ℝ} (hc : 0 < c) (hα : α < 1) (hβ : 0 ≤ β)
    (hsep : HasHereditarySeparator G c α β)
    {b : ℕ} (hb2 : 2 ≤ b)
    (hsmall : ∀ ν : ℕ, b < ν →
      c * (ν : ℝ) ^ α * (Real.log (ν : ℝ)) ^ β ≤ (ν : ℝ) / 12) :
    ∀ k : ℕ, ∀ U : Finset V, (U.card : ℝ) ≤ (4 / 3 : ℝ) ^ k * (b : ℝ) →
      ∃ 𝒲 : Finset (Finset V),
        (∀ C ∈ 𝒲, C ⊆ U ∧ C.card ≤ b) ∧
        (∀ v ∈ U, ∃ C ∈ 𝒲, v ∈ C) ∧
        (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∃ C ∈ 𝒲, u ∈ C ∧ v ∈ C) ∧
        (∑ C ∈ 𝒲, C.card : ℝ) ≤
          (∏ j ∈ Finset.range k,
            (1 + 2 * c * (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β /
              ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ (1 - α))) * (U.card : ℝ) := by
  classical
  let δ : ℝ := 1 - α
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let γ : ℕ → ℝ := fun j ↦
    1 + 2 * c * (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β /
      ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ δ
  have hγ_ge_one : ∀ j : ℕ, 1 ≤ γ j := by
    intro j
    dsimp only [γ]
    have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    have hlog_nn : 0 ≤ Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ)) := by
      refine Real.log_nonneg ?_
      have h1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hden_pos : 0 < ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ δ := by positivity
    have hterm_nn : 0 ≤ 2 * c * (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β /
        ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ δ := by positivity
    linarith
  have hprod_nonneg : ∀ k : ℕ, 0 ≤ ∏ j ∈ Finset.range k, γ j := fun k ↦
    Finset.prod_nonneg (fun j _ ↦ by linarith [hγ_ge_one j])
  intro k
  induction k with
  | zero =>
    intro U hU
    simp only [pow_zero, one_mul] at hU
    have hUb : U.card ≤ b := by exact_mod_cast hU
    refine ⟨{U}, ?_, ?_, ?_, ?_⟩
    · intro C hC
      rw [Finset.mem_singleton.mp hC]
      exact ⟨Finset.Subset.refl U, hUb⟩
    · intro v hv
      exact ⟨U, Finset.mem_singleton_self U, hv⟩
    · intro u hu v hv _
      exact ⟨U, Finset.mem_singleton_self U, hu, hv⟩
    · simp
  | succ k ih =>
    intro U hU
    by_cases hle : (U.card : ℝ) ≤ (4 / 3 : ℝ) ^ k * (b : ℝ)
    · obtain ⟨𝒲, hsub, hcov, hedge, hsum⟩ := ih U hle
      refine ⟨𝒲, hsub, hcov, hedge, ?_⟩
      rw [Finset.prod_range_succ]
      have hle_prod : (∏ j ∈ Finset.range k, γ j) ≤ (∏ j ∈ Finset.range k, γ j) * γ k :=
        le_mul_of_one_le_right (hprod_nonneg k) (hγ_ge_one k)
      exact hsum.trans (mul_le_mul_of_nonneg_right hle_prod (Nat.cast_nonneg _))
    · push Not at hle
      have h43k_ge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hUb_gt : (b : ℝ) < (U.card : ℝ) := by
        have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        nlinarith
      have hUb_nat : b < U.card := by exact_mod_cast hUb_gt
      have hU2 : 2 ≤ U.card := by omega
      obtain ⟨Z, hZsep, hZcard⟩ := (hasHereditarySeparator_iff.mp hsep) U hU2
      rw [isBalancedSeparator_iff, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hZsep
      obtain ⟨X, Y, hXY_union, hXY_sep, hXcard, hYcard⟩ := hZsep
      have hXY_disj : Disjoint X Y := (areSeparate_iff.mp hXY_sep).1
      -- Lift `X, Y, Z : Set U` to `Finset V` subsets of `U`
      let Xf : Finset V := U.filter (fun v ↦ ∃ hv : v ∈ U, (⟨v, hv⟩ : U) ∈ X)
      let Yf : Finset V := U.filter (fun v ↦ ∃ hv : v ∈ U, (⟨v, hv⟩ : U) ∈ Y)
      let Zf : Finset V := U.filter (fun v ↦ ∃ hv : v ∈ U, (⟨v, hv⟩ : U) ∈ Z)
      have hcard_lift : ∀ (S : Set U),
          (U.filter (fun v ↦ ∃ hv : v ∈ U, (⟨v, hv⟩ : U) ∈ S)).card = S.ncard := by
        intro S
        let Sf : Finset U := S.toFinset
        have heq_f : U.filter (fun v ↦ ∃ hv : v ∈ U, (⟨v, hv⟩ : U) ∈ S) =
            Sf.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, Sf,
            Set.mem_toFinset]
          constructor
          · rintro ⟨hv, _, hS⟩
            exact ⟨⟨v, hv⟩, hS, rfl⟩
          · rintro ⟨⟨w, hw⟩, hS, rfl⟩
            exact ⟨hw, hw, hS⟩
        rw [heq_f, Finset.card_map, Set.ncard_eq_toFinset_card' S]
      have hXf_card : Xf.card = X.ncard := hcard_lift X
      have hYf_card : Yf.card = Y.ncard := hcard_lift Y
      have hZf_card : Zf.card = Z.ncard := hcard_lift Z
      let UL : Finset V := Xf ∪ Zf
      let UR : Finset V := Yf ∪ Zf
      have hUL_sub : UL ⊆ U := Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
      have hUR_sub : UR ⊆ U := Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
      -- Cardinality bounds on `UL` and `UR`
      have hZ_twelfth : (Zf.card : ℝ) ≤ (U.card : ℝ) / 12 := by
        rw [hZf_card]
        exact hZcard.trans (hsmall U.card hUb_nat)
      have hUL_le : (UL.card : ℝ) ≤ (4 / 3 : ℝ) ^ k * (b : ℝ) := by
        have h1 : UL.card ≤ Xf.card + Zf.card := Finset.card_union_le Xf Zf
        have h2 : (Xf.card : ℝ) ≤ 2 / 3 * (U.card : ℝ) := by
          have : 3 * Xf.card ≤ 2 * U.card := by omega
          have : (3 : ℝ) * (Xf.card : ℝ) ≤ 2 * (U.card : ℝ) := by exact_mod_cast this
          linarith
        have h3 : (UL.card : ℝ) ≤ (3 / 4 : ℝ) * (U.card : ℝ) := by
          have h1r : (UL.card : ℝ) ≤ (Xf.card : ℝ) + (Zf.card : ℝ) := by exact_mod_cast h1
          linarith
        calc (UL.card : ℝ) ≤ (3 / 4 : ℝ) * (U.card : ℝ) := h3
          _ ≤ (3 / 4 : ℝ) * ((4 / 3 : ℝ) ^ (k + 1) * (b : ℝ)) := by gcongr
          _ = (4 / 3 : ℝ) ^ k * (b : ℝ) := by rw [pow_succ]; ring
      have hUR_le : (UR.card : ℝ) ≤ (4 / 3 : ℝ) ^ k * (b : ℝ) := by
        have h1 : UR.card ≤ Yf.card + Zf.card := Finset.card_union_le Yf Zf
        have h2 : (Yf.card : ℝ) ≤ 2 / 3 * (U.card : ℝ) := by
          have : 3 * Yf.card ≤ 2 * U.card := by omega
          have : (3 : ℝ) * (Yf.card : ℝ) ≤ 2 * (U.card : ℝ) := by exact_mod_cast this
          linarith
        have h3 : (UR.card : ℝ) ≤ (3 / 4 : ℝ) * (U.card : ℝ) := by
          have h1r : (UR.card : ℝ) ≤ (Yf.card : ℝ) + (Zf.card : ℝ) := by exact_mod_cast h1
          linarith
        calc (UR.card : ℝ) ≤ (3 / 4 : ℝ) * (U.card : ℝ) := h3
          _ ≤ (3 / 4 : ℝ) * ((4 / 3 : ℝ) ^ (k + 1) * (b : ℝ)) := by gcongr
          _ = (4 / 3 : ℝ) ^ k * (b : ℝ) := by rw [pow_succ]; ring
      -- Sum of child sizes: `|UL| + |UR| ≤ |U| + |Z| ≤ γ k * |U|`
      have hpartition : Xf.card + Yf.card + Zf.card = U.card := by
        have hdisj_XY : Disjoint Xf Yf := by
          rw [Finset.disjoint_left]
          intro v hvX hvY
          obtain ⟨hvU, _, hX⟩ := Finset.mem_filter.mp hvX
          obtain ⟨_, _, hY⟩ := Finset.mem_filter.mp hvY
          exact Set.disjoint_left.mp hXY_disj hX hY
        have hdisj_XZ : Disjoint Xf Zf := by
          rw [Finset.disjoint_left]
          intro v hvX hvZ
          obtain ⟨hvU, _, hX⟩ := Finset.mem_filter.mp hvX
          obtain ⟨_, _, hZ⟩ := Finset.mem_filter.mp hvZ
          have : (⟨v, hvU⟩ : U) ∈ Zᶜ := hXY_union ▸ Or.inl hX
          exact this hZ
        have hdisj_YZ : Disjoint Yf Zf := by
          rw [Finset.disjoint_left]
          intro v hvY hvZ
          obtain ⟨hvU, _, hY⟩ := Finset.mem_filter.mp hvY
          obtain ⟨_, _, hZ⟩ := Finset.mem_filter.mp hvZ
          have : (⟨v, hvU⟩ : U) ∈ Zᶜ := hXY_union ▸ Or.inr hY
          exact this hZ
        have hunion_U : Xf ∪ Yf ∪ Zf = U := by
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Xf, Yf, Zf]
          constructor
          · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
          · intro hv
            by_cases hZ : (⟨v, hv⟩ : U) ∈ Z
            · exact Or.inr ⟨hv, hv, hZ⟩
            · have : (⟨v, hv⟩ : U) ∈ X ∪ Y := hXY_union.symm ▸ hZ
              rcases this with hX | hY
              · exact Or.inl (Or.inl ⟨hv, hv, hX⟩)
              · exact Or.inl (Or.inr ⟨hv, hv, hY⟩)
        rw [← hunion_U, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hdisj_XZ, hdisj_YZ⟩), Finset.card_union_of_disjoint hdisj_XY]
      have hsum_children_nat : UL.card + UR.card ≤ U.card + Zf.card := by
        have h1 : UL.card ≤ Xf.card + Zf.card := Finset.card_union_le Xf Zf
        have h2 : UR.card ≤ Yf.card + Zf.card := Finset.card_union_le Yf Zf
        omega
      have hsum_children : (UL.card : ℝ) + (UR.card : ℝ) ≤ γ k * (U.card : ℝ) := by
        have hU_pos : (0 : ℝ) < (U.card : ℝ) := by positivity
        have hU_gt1 : (1 : ℝ) < (U.card : ℝ) := by
          have : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU2
          linarith
        have hlogU_le : (Real.log (U.card : ℝ)) ^ β ≤
            (Real.log ((4 / 3 : ℝ) ^ (k + 1) * (b : ℝ))) ^ β :=
          Real.rpow_le_rpow (Real.log_nonneg hU_gt1.le) (Real.log_le_log hU_pos hU) hβ
        have hpowU_ge : ((4 / 3 : ℝ) ^ k * (b : ℝ)) ^ δ ≤ (U.card : ℝ) ^ δ :=
          Real.rpow_le_rpow (by positivity) hle.le hδ.le
        have hU_split : (U.card : ℝ) ^ α = (U.card : ℝ) / (U.card : ℝ) ^ δ := by
          rw [eq_div_iff (Real.rpow_pos_of_pos hU_pos δ).ne', ← Real.rpow_add hU_pos]
          have : α + δ = 1 := by dsimp only [δ]; ring
          rw [this, Real.rpow_one]
        have hZ_bound : (Zf.card : ℝ) ≤
            (2 * c * (Real.log ((4 / 3 : ℝ) ^ (k + 1) * (b : ℝ))) ^ β /
              ((4 / 3 : ℝ) ^ k * (b : ℝ)) ^ δ) * (U.card : ℝ) := by
          rw [hZf_card]
          calc (Z.ncard : ℝ) ≤ c * (U.card : ℝ) ^ α * (Real.log (U.card : ℝ)) ^ β := hZcard
            _ = (c * (Real.log (U.card : ℝ)) ^ β / (U.card : ℝ) ^ δ) * (U.card : ℝ) := by
                rw [hU_split]; ring
            _ ≤ (2 * c * (Real.log ((4 / 3 : ℝ) ^ (k + 1) * (b : ℝ))) ^ β /
                  ((4 / 3 : ℝ) ^ k * (b : ℝ)) ^ δ) * (U.card : ℝ) := by
                have hfrac : c * (Real.log (U.card : ℝ)) ^ β / (U.card : ℝ) ^ δ ≤
                    2 * c * (Real.log ((4 / 3 : ℝ) ^ (k + 1) * (b : ℝ))) ^ β /
                      ((4 / 3 : ℝ) ^ k * (b : ℝ)) ^ δ := by
                  have hlog_nn : 0 ≤ Real.log ((4 / 3 : ℝ) ^ (k + 1) * (b : ℝ)) :=
                    (Real.log_nonneg hU_gt1.le).trans (Real.log_le_log hU_pos hU)
                  have h1 : c * (Real.log (U.card : ℝ)) ^ β ≤
                      2 * c * (Real.log ((4 / 3 : ℝ) ^ (k + 1) * (b : ℝ))) ^ β := by
                    have hnn : 0 ≤ (Real.log (U.card : ℝ)) ^ β :=
                      Real.rpow_nonneg (Real.log_nonneg hU_gt1.le) β
                    nlinarith
                  have hnum_nn : 0 ≤ 2 * c * (Real.log ((4 / 3 : ℝ) ^ (k + 1) * (b : ℝ))) ^ β :=
                    by positivity
                  have hden_pos : 0 < ((4 / 3 : ℝ) ^ k * (b : ℝ)) ^ δ := by positivity
                  exact div_le_div₀ hnum_nn h1 hden_pos hpowU_ge
                exact mul_le_mul_of_nonneg_right hfrac hU_pos.le
        have hcast : (UL.card : ℝ) + (UR.card : ℝ) ≤ (U.card : ℝ) + (Zf.card : ℝ) := by
          exact_mod_cast hsum_children_nat
        dsimp only [γ]
        linarith
      -- Recurse on `UL` and `UR`
      obtain ⟨𝒲L, hLsub, hLcov, hLedge, hLsum⟩ := ih UL hUL_le
      obtain ⟨𝒲R, hRsub, hRcov, hRedge, hRsum⟩ := ih UR hUR_le
      refine ⟨𝒲L ∪ 𝒲R, ?_, ?_, ?_, ?_⟩
      · intro C hC
        rcases Finset.mem_union.mp hC with hL | hR
        · exact ⟨(hLsub C hL).1.trans hUL_sub, (hLsub C hL).2⟩
        · exact ⟨(hRsub C hR).1.trans hUR_sub, (hRsub C hR).2⟩
      · intro v hv
        by_cases hZ : (⟨v, hv⟩ : U) ∈ Z
        · have hvL : v ∈ UL := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hv, hZ⟩)
          obtain ⟨C, hC, hvC⟩ := hLcov v hvL
          exact ⟨C, Finset.mem_union_left _ hC, hvC⟩
        · have : (⟨v, hv⟩ : U) ∈ X ∪ Y := hXY_union.symm ▸ hZ
          rcases this with hX | hY
          · have hvL : v ∈ UL := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hv, hX⟩)
            obtain ⟨C, hC, hvC⟩ := hLcov v hvL
            exact ⟨C, Finset.mem_union_left _ hC, hvC⟩
          · have hvR : v ∈ UR := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hv, hY⟩)
            obtain ⟨C, hC, hvC⟩ := hRcov v hvR
            exact ⟨C, Finset.mem_union_right _ hC, hvC⟩
      · intro u hu v hv hadj
        by_cases huZ : (⟨u, hu⟩ : U) ∈ Z
        · by_cases hvY : (⟨v, hv⟩ : U) ∈ Y
          · have huR : u ∈ UR := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hu, huZ⟩)
            have hvR : v ∈ UR := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hv, hvY⟩)
            obtain ⟨C, hC, huC, hvC⟩ := hRedge u huR v hvR hadj
            exact ⟨C, Finset.mem_union_right _ hC, huC, hvC⟩
          · have hvL : v ∈ UL := by
              by_cases hvZ : (⟨v, hv⟩ : U) ∈ Z
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hv, hvZ⟩)
              · have : (⟨v, hv⟩ : U) ∈ X ∪ Y := hXY_union.symm ▸ hvZ
                exact Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨hv, hv, this.resolve_right hvY⟩)
            have huL : u ∈ UL := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hu, huZ⟩)
            obtain ⟨C, hC, huC, hvC⟩ := hLedge u huL v hvL hadj
            exact ⟨C, Finset.mem_union_left _ hC, huC, hvC⟩
        · have huXY : (⟨u, hu⟩ : U) ∈ X ∪ Y := hXY_union.symm ▸ huZ
          rcases huXY with huX | huY
          · have huL : u ∈ UL := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hu, huX⟩)
            have hvL : v ∈ UL := by
              by_cases hvZ : (⟨v, hv⟩ : U) ∈ Z
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hv, hvZ⟩)
              · have hvXY : (⟨v, hv⟩ : U) ∈ X ∪ Y := hXY_union.symm ▸ hvZ
                rcases hvXY with hvX | hvY
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hv, hvX⟩)
                · exfalso
                  exact (areSeparate_iff.mp hXY_sep).2 huX hvY hadj
            obtain ⟨C, hC, huC, hvC⟩ := hLedge u huL v hvL hadj
            exact ⟨C, Finset.mem_union_left _ hC, huC, hvC⟩
          · have huR : u ∈ UR := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hu, huY⟩)
            have hvR : v ∈ UR := by
              by_cases hvZ : (⟨v, hv⟩ : U) ∈ Z
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hv, hvZ⟩)
              · have hvXY : (⟨v, hv⟩ : U) ∈ X ∪ Y := hXY_union.symm ▸ hvZ
                rcases hvXY with hvX | hvY
                · exfalso
                  exact (areSeparate_iff.mp hXY_sep).2 hvX huY hadj.symm
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hv, hvY⟩)
            obtain ⟨C, hC, huC, hvC⟩ := hRedge u huR v hvR hadj
            exact ⟨C, Finset.mem_union_right _ hC, huC, hvC⟩
      · have hunion_sum : (∑ C ∈ 𝒲L ∪ 𝒲R, C.card : ℝ) ≤
            (∑ C ∈ 𝒲L, C.card : ℝ) + (∑ C ∈ 𝒲R, C.card : ℝ) := by
          have hnat : ∑ C ∈ 𝒲L ∪ 𝒲R, C.card ≤ (∑ C ∈ 𝒲L, C.card) + ∑ C ∈ 𝒲R, C.card := by
            have := Finset.sum_union_inter (s₁ := 𝒲L) (s₂ := 𝒲R) (f := fun C : Finset V ↦ C.card)
            omega
          exact_mod_cast hnat
        rw [Finset.prod_range_succ]
        calc (∑ C ∈ 𝒲L ∪ 𝒲R, C.card : ℝ)
            ≤ (∑ C ∈ 𝒲L, C.card : ℝ) + (∑ C ∈ 𝒲R, C.card : ℝ) := hunion_sum
          _ ≤ (∏ j ∈ Finset.range k, γ j) * (UL.card : ℝ) +
                (∏ j ∈ Finset.range k, γ j) * (UR.card : ℝ) := add_le_add hLsum hRsum
          _ = (∏ j ∈ Finset.range k, γ j) * ((UL.card : ℝ) + (UR.card : ℝ)) := by ring
          _ ≤ (∏ j ∈ Finset.range k, γ j) * (γ k * (U.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_children (hprod_nonneg k)
          _ = (∏ j ∈ Finset.range k, γ j) * γ k * (U.card : ℝ) := by ring

/-- **Repaired Lemma 2.2** ([HKRS97], `main.tex:1436-1552`): for any `c > 0`, `α < 1`, and
`β ≥ 0`, there exists a constant `K > 0` such that every finite graph `G` satisfying
`HasHereditarySeparator G c α β` admits, for every `ε ∈ (0, 1/2]`, a repaired edge-covering
`λ`-division `𝒲` (`IsLambdaDivision G lam 𝒲`) with cluster size bound
`λ = ⌈K * (ε⁻¹ * (log ε⁻¹)^β)^(1/(1-α))⌉₊` and `totalExcess 𝒲 ≤ ε * |V|`. -/
theorem hereditary_separator_exists_lambda_division {c α β : ℝ}
    (hc : 0 < c) (hα : α < 1) (hβ : 0 ≤ β) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        HasHereditarySeparator G c α β →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
          let lam : ℕ := ⌈K * (ε⁻¹ * (Real.log ε⁻¹) ^ β) ^ (1 / (1 - α))⌉₊
          ∃ 𝒲 : Finset (Finset V),
            IsLambdaDivision G lam 𝒲 ∧
            (totalExcess 𝒲 : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
  let δ : ℝ := 1 - α
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let M₁ : ℝ := (2 * max β 1 / δ) ^ β
  have hM₁_pos : 0 < M₁ := by positivity
  let b₀ : ℝ := max 2 ((12 * c * M₁) ^ (2 / δ))
  have hb₀_ge2 : 2 ≤ b₀ := le_max_left _ _
  obtain ⟨C_sum, hCsum_pos, hsum_bound⟩ := exists_level_sum_bound hc hδ hβ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let base₀ : ℝ := (2 * (Real.log 2) ^ β) ^ (1 / δ)
  have hbase₀_pos : 0 < base₀ := by positivity
  let D : ℝ := (1 + β) / δ + 1 / Real.log 2
  have hD_pos : 0 < D := by positivity
  let M₃ : ℝ := (2 * D) ^ β * M₁ * (2 : ℝ) ^ (δ / 2)
  have hM₃_pos : 0 < M₃ := by positivity
  let K : ℝ := max 2 (max (b₀ / base₀) ((2 * C_sum * M₃) ^ (2 / δ)))
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  refine ⟨K, hK_pos, ?_⟩
  intro V _ G hsep ε hε_pos hε_le
  classical
  let E : ℝ := ε⁻¹
  have hE_ge2 : 2 ≤ E := by
    dsimp only [E]
    rw [le_inv_comm₀ (by norm_num) hε_pos]
    linarith
  have hlogE_ge : Real.log 2 ≤ Real.log E := Real.log_le_log (by norm_num) hE_ge2
  have hlogE_pos : 0 < Real.log E := lt_of_lt_of_le hlog2_pos hlogE_ge
  let B : ℝ := K * (E * (Real.log E) ^ β) ^ (1 / δ)
  have hB_ge_b₀ : b₀ ≤ B := by
    have hbase_le : base₀ ≤ (E * (Real.log E) ^ β) ^ (1 / δ) := by
      dsimp only [base₀]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      exact mul_le_mul hE_ge2 (Real.rpow_le_rpow hlog2_pos.le hlogE_ge hβ) (by positivity)
        (by linarith)
    have hK_ge1 : b₀ / base₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    calc b₀ = (b₀ / base₀) * base₀ := by field_simp
      _ ≤ K * (E * (Real.log E) ^ β) ^ (1 / δ) :=
          mul_le_mul hK_ge1 hbase_le hbase₀_pos.le hK_pos.le
  have hB_ge2 : 2 ≤ B := hb₀_ge2.trans hB_ge_b₀
  let b : ℕ := ⌈B⌉₊
  have hb_ge_B : B ≤ (b : ℝ) := Nat.le_ceil B
  have hb_ge2_real : (2 : ℝ) ≤ (b : ℝ) := hB_ge2.trans hb_ge_B
  have hb2 : 2 ≤ b := by exact_mod_cast hb_ge2_real
  have hb_lt_2B : (b : ℝ) ≤ 2 * B := by
    have hlt : (b : ℝ) < B + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  -- Verify separator smallness `≤ ν / 12` for all `ν > b`
  have hsmall : ∀ ν : ℕ, b < ν →
      c * (ν : ℝ) ^ α * (Real.log (ν : ℝ)) ^ β ≤ (ν : ℝ) / 12 := by
    intro ν hν
    have hν_gt_b₀ : b₀ < (ν : ℝ) :=
      lt_of_le_of_lt (hB_ge_b₀.trans hb_ge_B) (by exact_mod_cast hν)
    have hν_ge1 : (1 : ℝ) ≤ (ν : ℝ) := by linarith
    have hν_pos : (0 : ℝ) < (ν : ℝ) := by linarith
    have hlog_bd := log_rpow_le_const_mul_rpow_half hδ hβ (ν : ℝ) hν_ge1
    have hν_ge_pow : (12 * c * M₁) ^ (2 / δ) ≤ (ν : ℝ) := (le_max_right _ _).trans hν_gt_b₀.le
    have hν_rpow : 12 * c * M₁ ≤ (ν : ℝ) ^ (δ / 2) := by
      have := Real.rpow_le_rpow (by positivity) hν_ge_pow (by positivity : 0 ≤ δ / 2)
      rw [← Real.rpow_mul (by positivity)] at this
      have hmul : (2 / δ) * (δ / 2) = 1 := by field_simp
      rw [hmul, Real.rpow_one] at this
      exact this
    have hν_split : (ν : ℝ) ^ α * (ν : ℝ) ^ (δ / 2) = (ν : ℝ) / (ν : ℝ) ^ (δ / 2) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hν_pos (δ / 2)).ne',
        mul_assoc, ← Real.rpow_add hν_pos, ← Real.rpow_add hν_pos]
      have : α + (δ / 2 + δ / 2) = 1 := by dsimp only [δ]; ring
      rw [this, Real.rpow_one]
    calc c * (ν : ℝ) ^ α * (Real.log (ν : ℝ)) ^ β
        ≤ c * (ν : ℝ) ^ α * (M₁ * (ν : ℝ) ^ (δ / 2)) := by gcongr
      _ = (c * M₁) * ((ν : ℝ) ^ α * (ν : ℝ) ^ (δ / 2)) := by ring
      _ = (c * M₁) * ((ν : ℝ) / (ν : ℝ) ^ (δ / 2)) := by rw [hν_split]
      _ ≤ (ν : ℝ) / 12 := by
          rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hν_pos _) (by norm_num)]
          nlinarith
  -- Choose `k = 3 * Fintype.card V` so `|V| ≤ (4 / 3)^k * b`
  let k : ℕ := 3 * Fintype.card V
  have hcard_le : ((Finset.univ : Finset V).card : ℝ) ≤ (4 / 3 : ℝ) ^ k * (b : ℝ) := by
    have hbern : 1 + (k : ℝ) * (1 / 3 : ℝ) ≤ (4 / 3 : ℝ) ^ k := by
      have h := one_add_mul_le_pow (a := (1 / 3 : ℝ)) (by norm_num) k
      have : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
      rw [this] at h
      linarith
    have hk_eq : (k : ℝ) * (1 / 3 : ℝ) = (Fintype.card V : ℝ) := by
      dsimp only [k]
      push_cast
      ring
    rw [Finset.card_univ]
    nlinarith
  obtain ⟨𝒲, hWsub, hWcov, hWedge, hWsum⟩ :=
    recursive_division_of_card_le hc hα hβ hsep hb2 hsmall k Finset.univ hcard_le
  -- Bound the product `∏ j ∈ range k, γ j ≤ 1 + ε`
  have hlog2K_ge1 : 1 ≤ Real.log (2 * K) := by
    have h4 : Real.exp 1 ≤ 2 * K := by
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        linarith [exp_le_one_add_two_mul (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
      have hexp1 : Real.exp 1 ≤ 4 := by
        have h1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        rw [h1]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * K) := Real.log_le_log (Real.exp_pos 1) h4
  have hlog2B_le : Real.log (2 * B) ≤ (2 * D * Real.log (2 * K)) * Real.log E := by
    have hlog2B_eq : Real.log (2 * B) =
        Real.log (2 * K) + (1 / δ) * (Real.log E + β * Real.log (Real.log E)) := by
      have hB_eq : 2 * B = (2 * K) * (E * (Real.log E) ^ β) ^ (1 / δ) := by
        dsimp only [B]; ring
      rw [hB_eq, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
      congr 2
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hlogE_pos]
    rw [hlog2B_eq]
    have hloglog : Real.log (Real.log E) ≤ Real.log E :=
      (Real.log_le_sub_one_of_pos hlogE_pos).trans (by linarith)
    have h1_le : 1 ≤ Real.log E / Real.log 2 := (one_le_div hlog2_pos).mpr hlogE_ge
    have hterm1 : Real.log (2 * K) ≤ (1 / Real.log 2) * Real.log (2 * K) * Real.log E := by
      have hnn : 0 ≤ Real.log (2 * K) := by linarith
      have h1 : Real.log (2 * K) * 1 ≤ Real.log (2 * K) * (Real.log E / Real.log 2) :=
        mul_le_mul_of_nonneg_left h1_le hnn
      have h2 : Real.log (2 * K) * (Real.log E / Real.log 2) =
          (1 / Real.log 2) * Real.log (2 * K) * Real.log E := by ring
      linarith
    have hterm2 : 1 / δ * (Real.log E + β * Real.log (Real.log E)) ≤
        ((1 + β) / δ) * Real.log E := by
      have h1 : Real.log E + β * Real.log (Real.log E) ≤ (1 + β) * Real.log E := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / δ)
      have h3 : 1 / δ * ((1 + β) * Real.log E) = ((1 + β) / δ) * Real.log E := by ring
      linarith
    have hterm2' : ((1 + β) / δ) * Real.log E ≤ ((1 + β) / δ) * Real.log (2 * K) * Real.log E := by
      have hnn : 0 ≤ ((1 + β) / δ) * Real.log E := by positivity
      nlinarith
    have hD_sum : (1 / Real.log 2 + (1 + β) / δ) * Real.log (2 * K) * Real.log E =
        D * Real.log (2 * K) * Real.log E := by
      dsimp only [D]; ring
    have hD_nn : 0 ≤ D * Real.log (2 * K) * Real.log E := by positivity
    linarith
  have hsum_le_half_eps : C_sum * ((Real.log (b : ℝ)) ^ β / (b : ℝ) ^ δ) ≤ ε / 2 := by
    have hlogb_le : Real.log (b : ℝ) ≤ (2 * D * Real.log (2 * K)) * Real.log E :=
      (Real.log_le_log (by positivity) hb_lt_2B).trans hlog2B_le
    have hB_pow : B ^ δ = K ^ δ * (E * (Real.log E) ^ β) := by
      dsimp only [B]
      rw [Real.mul_rpow hK_pos.le (by positivity), ← Real.rpow_mul (by positivity)]
      have : 1 / δ * δ = 1 := by field_simp
      rw [this, Real.rpow_one]
    have hratio_le : (Real.log (b : ℝ)) ^ β / (b : ℝ) ^ δ ≤
        ((2 * D * Real.log (2 * K)) ^ β / K ^ δ) * ε := by
      have hnum : (Real.log (b : ℝ)) ^ β ≤
          (2 * D * Real.log (2 * K)) ^ β * (Real.log E) ^ β := by
        calc (Real.log (b : ℝ)) ^ β
            ≤ ((2 * D * Real.log (2 * K)) * Real.log E) ^ β :=
              Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogb_le hβ
          _ = (2 * D * Real.log (2 * K)) ^ β * (Real.log E) ^ β :=
              Real.mul_rpow (by positivity) hlogE_pos.le
      have hden : B ^ δ ≤ (b : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hb_ge_B hδ.le
      calc (Real.log (b : ℝ)) ^ β / (b : ℝ) ^ δ
          ≤ ((2 * D * Real.log (2 * K)) ^ β * (Real.log E) ^ β) / B ^ δ :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = ((2 * D * Real.log (2 * K)) ^ β / K ^ δ) * ε := by
            rw [hB_pow]
            have h1 : (Real.log E) ^ β ≠ 0 := (Real.rpow_pos_of_pos hlogE_pos β).ne'
            have h2 : K ^ δ ≠ 0 := (Real.rpow_pos_of_pos hK_pos δ).ne'
            have hE_eq : E⁻¹ = ε := inv_inv ε
            calc ((2 * D * Real.log (2 * K)) ^ β * (Real.log E) ^ β) /
                  (K ^ δ * (E * (Real.log E) ^ β))
                = (2 * D * Real.log (2 * K)) ^ β / (K ^ δ * E) := by field_simp
              _ = ((2 * D * Real.log (2 * K)) ^ β / K ^ δ) * E⁻¹ := by
                  rw [div_mul_eq_div_div, div_eq_mul_inv]
              _ = ((2 * D * Real.log (2 * K)) ^ β / K ^ δ) * ε := by rw [hE_eq]
    have hK_ratio : (2 * D * Real.log (2 * K)) ^ β / K ^ δ ≤ M₃ / K ^ (δ / 2) := by
      have h2K_ge1 : (1 : ℝ) ≤ 2 * K := by linarith
      have hlog2K_bd := log_rpow_le_const_mul_rpow_half hδ hβ (2 * K) h2K_ge1
      have h2K_rpow : (2 * K) ^ (δ / 2) = (2 : ℝ) ^ (δ / 2) * K ^ (δ / 2) :=
        Real.mul_rpow (by norm_num) hK_pos.le
      have hK_split : K ^ δ = K ^ (δ / 2) * K ^ (δ / 2) := by
        rw [← Real.rpow_add hK_pos]; ring_nf
      have hnum : (2 * D * Real.log (2 * K)) ^ β ≤ M₃ * K ^ (δ / 2) := by
        calc (2 * D * Real.log (2 * K)) ^ β
            = (2 * D) ^ β * (Real.log (2 * K)) ^ β :=
              Real.mul_rpow (by positivity) (by linarith)
          _ ≤ (2 * D) ^ β * (M₁ * (2 * K) ^ (δ / 2)) := by gcongr
          _ = M₃ * K ^ (δ / 2) := by rw [h2K_rpow]; dsimp only [M₃]; ring
      rw [hK_split]
      calc (2 * D * Real.log (2 * K)) ^ β / (K ^ (δ / 2) * K ^ (δ / 2))
          ≤ (M₃ * K ^ (δ / 2)) / (K ^ (δ / 2) * K ^ (δ / 2)) := by gcongr
        _ = M₃ / K ^ (δ / 2) := by
            have : K ^ (δ / 2) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
            field_simp
    have hK_large : 2 * C_sum * M₃ ≤ K ^ (δ / 2) := by
      have hK_ge3 : (2 * C_sum * M₃) ^ (2 / δ) ≤ K :=
        (le_max_right _ _).trans (le_max_right _ _)
      have := Real.rpow_le_rpow (by positivity) hK_ge3 (by positivity : 0 ≤ δ / 2)
      rw [← Real.rpow_mul (by positivity)] at this
      have hmul : (2 / δ) * (δ / 2) = 1 := by field_simp
      rw [hmul, Real.rpow_one] at this
      exact this
    have hcoeff_le : C_sum * (M₃ / K ^ (δ / 2)) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hK_pos _) (by norm_num)]
      linarith
    calc C_sum * ((Real.log (b : ℝ)) ^ β / (b : ℝ) ^ δ)
        ≤ C_sum * (((2 * D * Real.log (2 * K)) ^ β / K ^ δ) * ε) :=
          mul_le_mul_of_nonneg_left hratio_le hCsum_pos.le
      _ ≤ C_sum * ((M₃ / K ^ (δ / 2)) * ε) := by gcongr
      _ = (C_sum * (M₃ / K ^ (δ / 2))) * ε := by ring
      _ ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right hcoeff_le hε_pos.le
      _ = ε / 2 := by ring
  have hprod_le : (∏ j ∈ Finset.range k,
      (1 + 2 * c * (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β /
        ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ δ)) ≤ 1 + ε := by
    calc ∏ j ∈ Finset.range k,
          (1 + 2 * c * (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β /
            ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ δ)
        ≤ ∏ j ∈ Finset.range k,
            Real.exp (2 * c * (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β /
              ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ δ) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
          · have hlog_nn : 0 ≤ Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ)) := by
              refine Real.log_nonneg ?_
              have h1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
              nlinarith
            positivity
          · linarith [Real.add_one_le_exp
              (2 * c * (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β /
                ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ δ)]
      _ = Real.exp (∑ j ∈ Finset.range k,
            2 * c * (Real.log ((4 / 3 : ℝ) ^ (j + 1) * (b : ℝ))) ^ β /
              ((4 / 3 : ℝ) ^ j * (b : ℝ)) ^ δ) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (ε / 2) :=
          Real.exp_le_exp.mpr ((hsum_bound b hb2 k).trans hsum_le_half_eps)
      _ ≤ 1 + 2 * (ε / 2) := exp_le_one_add_two_mul (by linarith) (by linarith)
      _ = 1 + ε := by ring
  have hcov_W : IsVertexCover 𝒲 := isVertexCover_iff.mpr (fun v ↦ hWcov v (Finset.mem_univ v))
  refine ⟨𝒲, isLambdaDivision_iff.mpr
    ⟨hcov_W, fun u v hadj ↦ hWedge u (Finset.mem_univ u) v (Finset.mem_univ v) hadj,
      fun C hC ↦ (hWsub C hC).2⟩, ?_⟩
  have hexcess : (totalExcess 𝒲 : ℝ) + (Fintype.card V : ℝ) = (∑ C ∈ 𝒲, C.card : ℝ) := by
    exact_mod_cast totalExcess_add_card_eq_sum_card hcov_W
  rw [Finset.card_univ] at hWsum
  have hsum_le : (∑ C ∈ 𝒲, C.card : ℝ) ≤ (1 + ε) * (Fintype.card V : ℝ) :=
    hWsum.trans (mul_le_mul_of_nonneg_right hprod_le (Nat.cast_nonneg _))
  linarith

/-- Corollary of repaired Lemma 2.2 valid for all `ε > 0` by clamping `ε` at `1 / 2`. -/
theorem hereditary_separator_exists_lambda_division_of_pos {c α β : ℝ}
    (hc : 0 < c) (hα : α < 1) (hβ : 0 ≤ β) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        HasHereditarySeparator G c α β →
        ∀ ε : ℝ, 0 < ε →
          let E : ℝ := max 2 ε⁻¹
          let lam : ℕ := ⌈K * (E * (Real.log E) ^ β) ^ (1 / (1 - α))⌉₊
          ∃ 𝒲 : Finset (Finset V),
            IsLambdaDivision G lam 𝒲 ∧
            (totalExcess 𝒲 : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
  obtain ⟨K, hK, hmain⟩ := hereditary_separator_exists_lambda_division hc hα hβ
  refine ⟨K, hK, fun G hsep ε hε ↦ ?_⟩
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 2 := min_le_right _ _
  have hE_eq : max 2 ε⁻¹ = ε'⁻¹ := by
    dsimp only [ε']
    by_cases h : ε ≤ 1 / 2
    · rw [min_eq_left h]
      have : 2 ≤ ε⁻¹ := by rw [le_inv_comm₀ (by norm_num) hε]; linarith
      exact max_eq_right this
    · push Not at h
      rw [min_eq_right h.le]
      have : ε⁻¹ ≤ 2 := by rw [inv_le_comm₀ hε (by norm_num)]; linarith
      rw [max_eq_left this]
      norm_num
  obtain ⟨𝒲, hdiv, hex⟩ := hmain G hsep ε' hε'_pos hε'_le
  refine ⟨𝒲, by simpa only [hE_eq] using hdiv, ?_⟩
  exact hex.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))

/-- Non-vacuity witness for repaired Lemma 2.2: `pathGraph 10` is a nontrivial (`≠ ⊥`, `≠ ⊤`)
graph satisfying `HasHereditarySeparator (SimpleGraph.pathGraph 10) 1 0 0`. -/
theorem hereditary_separator_nonvacuous :
    SimpleGraph.pathGraph 10 ≠ ⊥ ∧ SimpleGraph.pathGraph 10 ≠ ⊤ ∧
      HasHereditarySeparator (SimpleGraph.pathGraph 10) 1 0 0 := by
  have hne_bot : SimpleGraph.pathGraph 10 ≠ ⊥ := by
    intro h
    have hadj : (SimpleGraph.pathGraph 10).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp [SimpleGraph.pathGraph_adj]
    rw [h] at hadj
    exact hadj
  have hne_top : SimpleGraph.pathGraph 10 ≠ ⊤ := by
    intro h
    have hadj : (SimpleGraph.pathGraph 10).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
      rw [h]
      simp
    simp [SimpleGraph.pathGraph_adj] at hadj
  exact ⟨hne_bot, hne_top, hasHereditarySeparator_of_isAcyclic (SimpleGraph.isAcyclic_pathGraph 10)⟩

end RepairedLemma22

end Papers.arxiv_1603_03098
