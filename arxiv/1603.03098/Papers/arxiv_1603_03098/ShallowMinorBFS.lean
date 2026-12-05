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
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric

/-!
# Balanced Piece Partitions and Induced BFS Layer Infrastructure

Graph-theoretic building blocks supporting Section 1 (`PolyExpansionSeparator.lean`) of
Sariel Har-Peled and Kent Quanrud, *Notes on Approximation Algorithms for Polynomial-Expansion
and Low-Density Graphs* (`arXiv:1603.03098`, `main.tex:1280-1384`).

## Main definitions

* `Papers.arxiv_1603_03098.bfsLayer`, `Papers.arxiv_1603_03098.bfsBallLt`,
  `Papers.arxiv_1603_03098.bfsBallLe`, `Papers.arxiv_1603_03098.bfsOutside`: BFS distance
  layers, open/closed balls, and exteriors in an induced subgraph `G.induce C`.

## Main results

* `Papers.arxiv_1603_03098.isBalancedSeparator_of_pieces`: greedy balanced `(2/3)`-partition
  of separated pieces.
* `Papers.arxiv_1603_03098.induce_giant_component_or_small_pieces`: dichotomy between a
  unique giant connected component `> 2n/3` and a partition into pieces `≤ 2n/3`.
* `Papers.arxiv_1603_03098.exists_shallow_branch_set`: constructs a distance-preserving
  connected branch set of radius `≤ r` and size in `[ℓ, ℓ + |A| * r]` touching every branch
  set in `A`.
-/

public section

namespace Papers.arxiv_1603_03098

/-! ### Part 1: Balanced Partitions of Separated Pieces -/

section PiecePartition

variable {V : Type*}

/-- Given pairwise disjoint finsets each of size `< n / 3` whose union has size `≤ n`, we can
split the family into two complementary subfamilies each of union size `≤ 2n / 3`. -/
private theorem exists_balanced_subfamily [DecidableEq V] (n : ℕ) (ℱ : Finset (Finset V))
    (hdisj : (ℱ : Set (Finset V)).PairwiseDisjoint id)
    (hsmall : ∀ P ∈ ℱ, 3 * P.card < n)
    (htot : (ℱ.biUnion id).card ≤ n) :
    ∃ 𝒜 ⊆ ℱ,
      3 * (𝒜.biUnion id).card ≤ 2 * n ∧
      3 * ((ℱ \ 𝒜).biUnion id).card ≤ 2 * n := by
  induction ℱ using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | @insert P 𝒮 hP ih =>
    have hdisj_S : (𝒮 : Set (Finset V)).PairwiseDisjoint id :=
      hdisj.subset (by simp)
    have hPdisj : ∀ Q ∈ 𝒮, Disjoint P Q := fun Q hQ ↦
      hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self P 𝒮))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hQ)) (fun h ↦ hP (h ▸ hQ))
    have hPU : Disjoint P (𝒮.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      exact hPdisj
    have htot_eq : ((insert P 𝒮).biUnion id).card = P.card + (𝒮.biUnion id).card := by
      rw [Finset.biUnion_insert, id_eq, Finset.card_union_of_disjoint hPU]
    have htot_S : (𝒮.biUnion id).card ≤ n := by omega
    obtain ⟨𝒜, h𝒜S, h1, h2⟩ := ih hdisj_S (fun Q hQ ↦ hsmall Q (Finset.mem_insert_of_mem hQ)) htot_S
    have hsum_S : (𝒜.biUnion id).card + ((𝒮 \ 𝒜).biUnion id).card = (𝒮.biUnion id).card := by
      have hdisj_AB : Disjoint (𝒜.biUnion id) ((𝒮 \ 𝒜).biUnion id) := by
        rw [Finset.disjoint_biUnion_left]
        intro Q hQ
        rw [Finset.disjoint_biUnion_right]
        intro R hR
        exact hdisj_S (Finset.mem_coe.mpr (h𝒜S hQ))
          (Finset.mem_coe.mpr (Finset.sdiff_subset hR))
          (fun h ↦ (Finset.mem_sdiff.mp hR).2 (h ▸ hQ))
      have hunion_eq : 𝒜.biUnion id ∪ (𝒮 \ 𝒜).biUnion id = 𝒮.biUnion id := by
        rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset h𝒜S]
      rw [← Finset.card_union_of_disjoint hdisj_AB, hunion_eq]
    have hP_lt : 3 * P.card < n := hsmall P (Finset.mem_insert_self P 𝒮)
    have hPA : Disjoint P (𝒜.biUnion id) :=
      hPU.mono_right (Finset.biUnion_subset_biUnion_of_subset_left id h𝒜S)
    have hPB : Disjoint P ((𝒮 \ 𝒜).biUnion id) :=
      hPU.mono_right (Finset.biUnion_subset_biUnion_of_subset_left id Finset.sdiff_subset)
    by_cases hle : (𝒜.biUnion id).card ≤ ((𝒮 \ 𝒜).biUnion id).card
    · refine ⟨insert P 𝒜, Finset.insert_subset_insert P h𝒜S, ?_, ?_⟩
      · rw [Finset.biUnion_insert, id_eq, Finset.card_union_of_disjoint hPA]
        omega
      · have hsdiff : insert P 𝒮 \ insert P 𝒜 = 𝒮 \ 𝒜 := by
          ext Q
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hQ, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact ⟨hQ, fun hQA ↦ hnot (Or.inr hQA)⟩
          · rintro ⟨hQ, hQA⟩
            exact ⟨Or.inr hQ, fun h ↦ h.elim (fun h' ↦ hP (h' ▸ hQ)) hQA⟩
        rw [hsdiff]
        exact h2
    · refine ⟨𝒜, h𝒜S.trans (Finset.subset_insert P 𝒮), h1, ?_⟩
      have hsdiff : insert P 𝒮 \ 𝒜 = insert P (𝒮 \ 𝒜) := by
        ext Q
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hQ, hnot⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hQ, hnot⟩
        · rintro (rfl | ⟨hQ, hnot⟩)
          · exact ⟨Or.inl rfl, fun hPA' ↦ hP (h𝒜S hPA')⟩
          · exact ⟨Or.inr hQ, hnot⟩
      rw [hsdiff, Finset.biUnion_insert, id_eq, Finset.card_union_of_disjoint hPB]
      omega

/-- If `Zᶜ` is covered by pairwise disjoint, mutually non-adjacent pieces each of size
`≤ (2/3) |V|`, then `Z` is a balanced `(2/3)`-separator of `G`. -/
theorem isBalancedSeparator_of_pieces [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (Z : Finset V) (ℱ : Finset (Finset V))
    (hdisj : (ℱ : Set (Finset V)).PairwiseDisjoint id)
    (hsep : ∀ P ∈ ℱ, ∀ Q ∈ ℱ, P ≠ Q → ∀ x ∈ P, ∀ y ∈ Q, ¬ G.Adj x y)
    (hcov : ℱ.biUnion id = Zᶜ)
    (hsize : ∀ P ∈ ℱ, 3 * P.card ≤ 2 * Fintype.card V) :
    IsBalancedSeparator G (Z : Set V) := by
  rw [isBalancedSeparator_iff, Nat.card_eq_fintype_card]
  by_cases hbig : ∃ P ∈ ℱ, Fintype.card V ≤ 3 * P.card
  · obtain ⟨P, hP, hPlo⟩ := hbig
    refine ⟨(P : Set V), ((ℱ.erase P).biUnion id : Set V), ?_, areSeparate_iff.mpr ⟨?_, ?_⟩,
      ?_, ?_⟩
    · ext v
      simp only [Set.mem_union, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_erase, id_eq,
        Set.mem_compl_iff]
      have hmem : v ∈ Zᶜ ↔ v ∈ ℱ.biUnion id := by rw [hcov]
      simp only [Finset.mem_compl, Finset.mem_biUnion, id_eq] at hmem
      rw [hmem]
      constructor
      · rintro (hv | ⟨Q, ⟨_, hQ⟩, hv⟩)
        · exact ⟨P, hP, hv⟩
        · exact ⟨Q, hQ, hv⟩
      · rintro ⟨Q, hQ, hv⟩
        by_cases hQP : Q = P
        · exact Or.inl (hQP ▸ hv)
        · exact Or.inr ⟨Q, ⟨hQP, hQ⟩, hv⟩
    · rw [Set.disjoint_left]
      intro v hvP hvrest
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_erase, id_eq] at hvP hvrest
      obtain ⟨Q, ⟨hQP, hQ⟩, hvQ⟩ := hvrest
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_coe.mpr hP) (Finset.mem_coe.mpr hQ) hQP.symm) hvP hvQ
    · intro x hx y hy hadj
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_erase, id_eq] at hx hy
      obtain ⟨Q, ⟨hQP, hQ⟩, hyQ⟩ := hy
      exact hsep P hP Q hQ hQP.symm x hx y hyQ hadj
    · rw [Set.ncard_coe_finset]
      exact hsize P hP
    · rw [Set.ncard_coe_finset]
      have hdisj_P : Disjoint P ((ℱ.erase P).biUnion id) := by
        rw [Finset.disjoint_biUnion_right]
        intro Q hQ
        obtain ⟨hQP, hQ'⟩ := Finset.mem_erase.mp hQ
        exact hdisj (Finset.mem_coe.mpr hP) (Finset.mem_coe.mpr hQ') hQP.symm
      have hunion : P ∪ (ℱ.erase P).biUnion id = ℱ.biUnion id := by
        conv_rhs => rw [← Finset.insert_erase hP]
        rw [Finset.biUnion_insert, id_eq]
      have htot : P.card + ((ℱ.erase P).biUnion id).card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj_P, hunion]
        exact Finset.card_le_univ _
      omega
  · push Not at hbig
    have htot : (ℱ.biUnion id).card ≤ Fintype.card V := Finset.card_le_univ _
    obtain ⟨𝒜, h𝒜, h1, h2⟩ := exists_balanced_subfamily (Fintype.card V) ℱ hdisj hbig htot
    refine ⟨(𝒜.biUnion id : Set V), ((ℱ \ 𝒜).biUnion id : Set V), ?_,
      areSeparate_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · ext v
      have hmem : v ∈ Zᶜ ↔ v ∈ ℱ.biUnion id := by rw [hcov]
      simp only [Set.mem_union, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_sdiff, id_eq,
        Set.mem_compl_iff]
      simp only [Finset.mem_compl, Finset.mem_biUnion, id_eq] at hmem
      rw [hmem]
      constructor
      · rintro (⟨Q, hQ, hv⟩ | ⟨Q, ⟨hQ, _⟩, hv⟩)
        · exact ⟨Q, h𝒜 hQ, hv⟩
        · exact ⟨Q, hQ, hv⟩
      · rintro ⟨Q, hQ, hv⟩
        by_cases hQA : Q ∈ 𝒜
        · exact Or.inl ⟨Q, hQA, hv⟩
        · exact Or.inr ⟨Q, ⟨hQ, hQA⟩, hv⟩
    · rw [Set.disjoint_left]
      intro v hvA hvB
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_sdiff, id_eq] at hvA hvB
      obtain ⟨Q, hQ, hvQ⟩ := hvA
      obtain ⟨R, ⟨hR, hRnA⟩, hvR⟩ := hvB
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_coe.mpr (h𝒜 hQ)) (Finset.mem_coe.mpr hR)
          (fun h ↦ hRnA (h ▸ hQ))) hvQ hvR
    · intro x hx y hy hadj
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_sdiff, id_eq] at hx hy
      obtain ⟨Q, hQ, hxQ⟩ := hx
      obtain ⟨R, ⟨hR, hRnA⟩, hyR⟩ := hy
      exact hsep Q (h𝒜 hQ) R hR (fun h ↦ hRnA (h ▸ hQ)) x hxQ y hyR hadj
    · rw [Set.ncard_coe_finset]; exact h1
    · rw [Set.ncard_coe_finset]; exact h2

end PiecePartition

/-! ### Part 2: Connected Components of Induced Subgraphs -/

section InducedComponents

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Given a subset `C : Finset V`, extract either a giant connected component `C' ⊆ C` with
`2 * |V| < 3 * |C'|` (and no edges between `C'` and `C \ C'`), or a partition of `C` into
pairwise disjoint mutually non-adjacent finsets each of size `≤ (2/3) |V|`. -/
theorem induce_giant_component_or_small_pieces (G : SimpleGraph V) (C : Finset V) :
    (∃ C' : Finset V, C' ⊆ C ∧ 2 * Fintype.card V < 3 * C'.card ∧
        (G.induce (C' : Set V)).Connected ∧
        ∀ x ∈ C', ∀ y ∈ C \ C', ¬ G.Adj x y) ∨
      (∃ 𝒬 : Finset (Finset V),
        (𝒬 : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ P ∈ 𝒬, ∀ Q ∈ 𝒬, P ≠ Q → ∀ x ∈ P, ∀ y ∈ Q, ¬ G.Adj x y) ∧
        𝒬.biUnion id = C ∧
        ∀ P ∈ 𝒬, 3 * P.card ≤ 2 * Fintype.card V) := by
  classical
  let H := G.induce (C : Set V)
  let comp (c : H.ConnectedComponent) : Finset V :=
    C.filter (fun v ↦ ∃ hv : v ∈ C, H.connectedComponentMk ⟨v, hv⟩ = c)
  have hmem_comp : ∀ c v, v ∈ comp c ↔ ∃ hv : v ∈ C, H.connectedComponentMk ⟨v, hv⟩ = c := by
    intro c v
    simp only [comp, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  have hcomp_sub : ∀ c, comp c ⊆ C := fun c ↦ Finset.filter_subset _ _
  have hcomp_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (comp c₁) (comp c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨hv, h1⟩ := (hmem_comp c₁ v).mp hv1
    obtain ⟨_, h2⟩ := (hmem_comp c₂ v).mp hv2
    exact hne (h1.symm.trans h2)
  have hcomp_noadj : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ x ∈ comp c₁, ∀ y ∈ comp c₂, ¬ G.Adj x y := by
    intro c₁ c₂ hne x hx y hy hadj
    obtain ⟨hxC, h1⟩ := (hmem_comp c₁ x).mp hx
    obtain ⟨hyC, h2⟩ := (hmem_comp c₂ y).mp hy
    have hreach : H.Reachable ⟨x, hxC⟩ ⟨y, hyC⟩ := SimpleGraph.Adj.reachable hadj
    exact hne (h1.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans h2))
  have hcomp_conn : ∀ c, (comp c).Nonempty → (G.induce (comp c : Set V)).Connected := by
    intro c ⟨v₀, hv₀⟩
    have : Nonempty (comp c : Set V) := ⟨⟨v₀, hv₀⟩⟩
    refine ⟨?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨hxC, hxc⟩ := (hmem_comp c x).mp hx
    obtain ⟨hyC, hyc⟩ := (hmem_comp c y).mp hy
    have hreach : H.Reachable ⟨x, hxC⟩ ⟨y, hyC⟩ :=
      SimpleGraph.ConnectedComponent.eq.mp (hxc.trans hyc.symm)
    obtain ⟨p⟩ := hreach
    have hsupp : ∀ z : C, z ∈ p.support → z.1 ∈ comp c := by
      intro z hz
      rw [hmem_comp]
      refine ⟨z.2, ?_⟩
      have hrz : H.Reachable ⟨x, hxC⟩ z := ⟨p.takeUntil z hz⟩
      exact (SimpleGraph.ConnectedComponent.eq.mpr hrz.symm).trans hxc
    have hl : ∀ {a b : C} (q : H.Walk a b) (ha : a.1 ∈ comp c) (hb : b.1 ∈ comp c),
        (∀ z ∈ q.support, z.1 ∈ comp c) →
        (G.induce (comp c : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
      | @cons u v w huv q' ih =>
        intro hu hw hq
        have hv : v.1 ∈ comp c := hq v (by simp)
        have hstep : (G.induce (comp c : Set V)).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := huv
        exact hstep.reachable.trans (ih hv hw (fun z hz ↦ hq z (by simp [hz])))
    exact hl p hx hy hsupp
  by_cases hgiant : ∃ c : H.ConnectedComponent, 2 * Fintype.card V < 3 * (comp c).card
  · obtain ⟨c, hc⟩ := hgiant
    left
    have hne : (comp c).Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨comp c, hcomp_sub c, hc, hcomp_conn c hne, ?_⟩
    intro x hx y hy hadj
    obtain ⟨hyC, hynot⟩ := Finset.mem_sdiff.mp hy
    let cy := H.connectedComponentMk ⟨y, hyC⟩
    have hne_c : c ≠ cy := fun h ↦ hynot ((hmem_comp c y).mpr ⟨hyC, h.symm⟩)
    exact hcomp_noadj c cy hne_c x hx y ((hmem_comp cy y).mpr ⟨hyC, rfl⟩) hadj
  · push Not at hgiant
    right
    let 𝒬 : Finset (Finset V) := (Finset.univ.image comp).erase ∅
    have hmem_Q : ∀ P ∈ 𝒬, ∃ c : H.ConnectedComponent, comp c = P ∧ P.Nonempty := by
      intro P hP
      obtain ⟨hPne, hPimg⟩ := Finset.mem_erase.mp hP
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hPimg
      exact ⟨c, rfl, Finset.nonempty_iff_ne_empty.mpr hPne⟩
    refine ⟨𝒬, ?_, ?_, ?_, ?_⟩
    · intro P hP Q hQ hPQ
      obtain ⟨c₁, rfl, _⟩ := hmem_Q P (Finset.mem_coe.mp hP)
      obtain ⟨c₂, rfl, _⟩ := hmem_Q Q (Finset.mem_coe.mp hQ)
      exact hcomp_disj c₁ c₂ (fun h ↦ hPQ (congrArg comp h))
    · intro P hP Q hQ hPQ x hx y hy
      obtain ⟨c₁, rfl, _⟩ := hmem_Q P hP
      obtain ⟨c₂, rfl, _⟩ := hmem_Q Q hQ
      exact hcomp_noadj c₁ c₂ (fun h ↦ hPQ (congrArg comp h)) x hx y hy
    · ext v
      simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨P, hP, hvP⟩
        obtain ⟨c, rfl, _⟩ := hmem_Q P hP
        exact hcomp_sub c hvP
      · intro hvC
        let c := H.connectedComponentMk ⟨v, hvC⟩
        have hvc : v ∈ comp c := (hmem_comp c v).mpr ⟨hvC, rfl⟩
        refine ⟨comp c, ?_, hvc⟩
        exact Finset.mem_erase.mpr
          ⟨Finset.nonempty_iff_ne_empty.mp ⟨v, hvc⟩,
            Finset.mem_image_of_mem comp (Finset.mem_univ c)⟩
    · intro P hP
      obtain ⟨c, rfl, _⟩ := hmem_Q P hP
      exact hgiant c

/-- Combining two small separated pieces with a remaining set `C` whose components are all
`≤ (2/3) |V|` yields a balanced separator. -/
theorem isBalancedSeparator_of_small_and_comp (G : SimpleGraph V)
    (R₁ R₂ C Z : Finset V)
    (hpart : R₁ ∪ R₂ ∪ C ∪ Z = Finset.univ)
    (hd12 : Disjoint R₁ R₂) (hd1C : Disjoint R₁ C) (hd2C : Disjoint R₂ C)
    (hd1Z : Disjoint R₁ Z) (hd2Z : Disjoint R₂ Z) (hdCZ : Disjoint C Z)
    (he12 : ∀ x ∈ R₁, ∀ y ∈ R₂, ¬ G.Adj x y)
    (he1C : ∀ x ∈ R₁, ∀ y ∈ C, ¬ G.Adj x y)
    (he2C : ∀ x ∈ R₂, ∀ y ∈ C, ¬ G.Adj x y)
    (hs1 : 3 * R₁.card ≤ 2 * Fintype.card V)
    (hs2 : 3 * R₂.card ≤ 2 * Fintype.card V)
    (hC : ∃ 𝒬 : Finset (Finset V),
      (𝒬 : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ P ∈ 𝒬, ∀ Q ∈ 𝒬, P ≠ Q → ∀ x ∈ P, ∀ y ∈ Q, ¬ G.Adj x y) ∧
      𝒬.biUnion id = C ∧
      ∀ P ∈ 𝒬, 3 * P.card ≤ 2 * Fintype.card V) :
    IsBalancedSeparator G (Z : Set V) := by
  obtain ⟨𝒬, hQdisj, hQsep, hQcov, hQsize⟩ := hC
  let 𝒬' : Finset (Finset V) := 𝒬.erase ∅
  let ℱ : Finset (Finset V) := (insert R₁ (insert R₂ 𝒬')).erase ∅
  have hQ'_sub : ∀ P ∈ 𝒬', P ⊆ C := fun P hP ↦ by
    intro x hx
    rw [← hQcov]
    exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_of_mem_erase hP, hx⟩
  have hmem_P : ∀ P ∈ ℱ, P.Nonempty ∧ (P = R₁ ∨ P = R₂ ∨ P ∈ 𝒬') := by
    intro P hP
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hP
    refine ⟨Finset.nonempty_iff_ne_empty.mpr hne, ?_⟩
    simpa [Finset.mem_insert] using hmem
  have hPdisj : (ℱ : Set (Finset V)).PairwiseDisjoint id := by
    intro P hP Q hQ hPQ
    obtain ⟨_, hPt⟩ := hmem_P P (Finset.mem_coe.mp hP)
    obtain ⟨_, hQt⟩ := hmem_P Q (Finset.mem_coe.mp hQ)
    rcases hPt with rfl | rfl | hP' <;> rcases hQt with rfl | rfl | hQ'
    · exact absurd rfl hPQ
    · exact hd12
    · exact hd1C.mono_right (hQ'_sub Q hQ')
    · exact hd12.symm
    · exact absurd rfl hPQ
    · exact hd2C.mono_right (hQ'_sub Q hQ')
    · exact (hd1C.mono_right (hQ'_sub P hP')).symm
    · exact (hd2C.mono_right (hQ'_sub P hP')).symm
    · exact hQdisj (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hP'))
        (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hQ')) hPQ
  have hPsep : ∀ P ∈ ℱ, ∀ Q ∈ ℱ, P ≠ Q → ∀ x ∈ P, ∀ y ∈ Q, ¬ G.Adj x y := by
    intro P hP Q hQ hPQ x hx y hy
    obtain ⟨_, hPt⟩ := hmem_P P hP
    obtain ⟨_, hQt⟩ := hmem_P Q hQ
    rcases hPt with rfl | rfl | hP' <;> rcases hQt with rfl | rfl | hQ'
    · exact absurd rfl hPQ
    · exact he12 x hx y hy
    · exact he1C x hx y (hQ'_sub Q hQ' hy)
    · exact fun hadj ↦ he12 y hy x hx hadj.symm
    · exact absurd rfl hPQ
    · exact he2C x hx y (hQ'_sub Q hQ' hy)
    · exact fun hadj ↦ he1C y hy x (hQ'_sub P hP' hx) hadj.symm
    · exact fun hadj ↦ he2C y hy x (hQ'_sub P hP' hx) hadj.symm
    · exact hQsep P (Finset.mem_of_mem_erase hP') Q (Finset.mem_of_mem_erase hQ') hPQ x hx y hy
  have hPcov : ℱ.biUnion id = Zᶜ := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_compl]
    constructor
    · rintro ⟨P, hP, hvP⟩ hvZ
      obtain ⟨_, hPt⟩ := hmem_P P hP
      rcases hPt with rfl | rfl | hP'
      · exact Finset.disjoint_left.mp hd1Z hvP hvZ
      · exact Finset.disjoint_left.mp hd2Z hvP hvZ
      · exact Finset.disjoint_left.mp hdCZ (hQ'_sub P hP' hvP) hvZ
    · intro hvZ
      have hvU : v ∈ R₁ ∪ R₂ ∪ C ∪ Z := by rw [hpart]; exact Finset.mem_univ v
      simp only [Finset.mem_union] at hvU
      rcases hvU with ((hv1 | hv2) | hvC) | hvZ'
      · refine ⟨R₁, Finset.mem_erase.mpr
          ⟨Finset.nonempty_iff_ne_empty.mp ⟨v, hv1⟩, by simp⟩, hv1⟩
      · refine ⟨R₂, Finset.mem_erase.mpr
          ⟨Finset.nonempty_iff_ne_empty.mp ⟨v, hv2⟩, by simp⟩, hv2⟩
      · rw [← hQcov, Finset.mem_biUnion] at hvC
        obtain ⟨Q, hQ, hvQ⟩ := hvC
        have hQne : Q ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨v, hvQ⟩
        refine ⟨Q, Finset.mem_erase.mpr ⟨hQne, ?_⟩, hvQ⟩
        simp [𝒬', Finset.mem_erase, hQne, hQ]
      · exact absurd hvZ' hvZ
  have hPsize : ∀ P ∈ ℱ, 3 * P.card ≤ 2 * Fintype.card V := by
    intro P hP
    obtain ⟨_, hPt⟩ := hmem_P P hP
    rcases hPt with rfl | rfl | hP'
    · exact hs1
    · exact hs2
    · exact hQsize P (Finset.mem_of_mem_erase hP')
  exact isBalancedSeparator_of_pieces Z ℱ hPdisj hPsep hPcov hPsize

end InducedComponents

/-! ### Part 3: BFS Layers and Distance-Preserving Shallow Branch Sets -/

section BFSLayers

variable {V : Type*}

private theorem enat_lt_natCast_exists {e : ℕ∞} {t : ℕ} (h : e < (t : ℕ∞)) :
    ∃ d : ℕ, e = d ∧ d < t := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
  refine ⟨d, hd.symm, ?_⟩
  rw [← hd] at h
  exact_mod_cast h

/-- Distance layer `L_t = {u ∈ C | edist_{G[C]}(v, u) = t}`. -/
noncomputable def bfsLayer (G : SimpleGraph V) (C : Finset V) (v : C) (t : ℕ) : Finset V := by
  classical
  exact C.filter (fun u ↦ ∃ hu : u ∈ C, (G.induce (C : Set V)).edist v ⟨u, hu⟩ = t)

/-- Open BFS ball `L_{< t} = {u ∈ C | edist_{G[C]}(v, u) < t}`. -/
noncomputable def bfsBallLt (G : SimpleGraph V) (C : Finset V) (v : C) (t : ℕ) : Finset V := by
  classical
  exact C.filter (fun u ↦ ∃ hu : u ∈ C, (G.induce (C : Set V)).edist v ⟨u, hu⟩ < t)

/-- Closed BFS ball `L_{≤ t} = {u ∈ C | edist_{G[C]}(v, u) ≤ t}`. -/
noncomputable def bfsBallLe (G : SimpleGraph V) (C : Finset V) (v : C) (t : ℕ) : Finset V := by
  classical
  exact C.filter (fun u ↦ ∃ hu : u ∈ C, (G.induce (C : Set V)).edist v ⟨u, hu⟩ ≤ t)

/-- Exterior of closed BFS ball `W_t = C \ L_{≤ t}`. -/
noncomputable def bfsOutside [DecidableEq V] (G : SimpleGraph V) (C : Finset V) (v : C) (t : ℕ) :
    Finset V :=
  C \ bfsBallLe G C v t

/-- Membership in `bfsLayer`. -/
theorem mem_bfsLayer {G : SimpleGraph V} {C : Finset V} {v : C} {t : ℕ} {u : V} :
    u ∈ bfsLayer G C v t ↔ ∃ hu : u ∈ C, (G.induce (C : Set V)).edist v ⟨u, hu⟩ = t := by
  classical
  simp only [bfsLayer, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Membership in `bfsBallLt`. -/
theorem mem_bfsBallLt {G : SimpleGraph V} {C : Finset V} {v : C} {t : ℕ} {u : V} :
    u ∈ bfsBallLt G C v t ↔ ∃ hu : u ∈ C, (G.induce (C : Set V)).edist v ⟨u, hu⟩ < t := by
  classical
  simp only [bfsBallLt, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Membership in `bfsBallLe`. -/
theorem mem_bfsBallLe {G : SimpleGraph V} {C : Finset V} {v : C} {t : ℕ} {u : V} :
    u ∈ bfsBallLe G C v t ↔ ∃ hu : u ∈ C, (G.induce (C : Set V)).edist v ⟨u, hu⟩ ≤ t := by
  classical
  simp only [bfsBallLe, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- `bfsLayer` is a subset of `C`. -/
theorem bfsLayer_subset (G : SimpleGraph V) (C : Finset V) (v : C) (t : ℕ) :
    bfsLayer G C v t ⊆ C := fun _ hu ↦ (mem_bfsLayer.mp hu).1

/-- `bfsBallLt` is a subset of `C`. -/
theorem bfsBallLt_subset (G : SimpleGraph V) (C : Finset V) (v : C) (t : ℕ) :
    bfsBallLt G C v t ⊆ C := fun _ hu ↦ (mem_bfsBallLt.mp hu).1

/-- `bfsBallLe` is a subset of `C`. -/
theorem bfsBallLe_subset (G : SimpleGraph V) (C : Finset V) (v : C) (t : ℕ) :
    bfsBallLe G C v t ⊆ C := fun _ hu ↦ (mem_bfsBallLe.mp hu).1

/-- `bfsOutside` is a subset of `C`. -/
theorem bfsOutside_subset [DecidableEq V] (G : SimpleGraph V) (C : Finset V) (v : C) (t : ℕ) :
    bfsOutside G C v t ⊆ C := Finset.sdiff_subset

/-- Membership in `bfsOutside`. -/
theorem mem_bfsOutside [DecidableEq V] {G : SimpleGraph V} {C : Finset V} {v : C} {t : ℕ} {u : V} :
    u ∈ bfsOutside G C v t ↔ u ∈ C ∧ u ∉ bfsBallLe G C v t :=
  Finset.mem_sdiff

/-- `bfsBallLe ∪ bfsOutside = C`. -/
theorem bfsBallLe_union_bfsOutside [DecidableEq V] (G : SimpleGraph V) (C : Finset V) (v : C)
    (t : ℕ) : bfsBallLe G C v t ∪ bfsOutside G C v t = C :=
  Finset.union_sdiff_of_subset (bfsBallLe_subset G C v t)

/-- `bfsBallLe` and `bfsOutside` are disjoint. -/
theorem disjoint_bfsBallLe_bfsOutside [DecidableEq V] (G : SimpleGraph V) (C : Finset V) (v : C)
    (t : ℕ) : Disjoint (bfsBallLe G C v t) (bfsOutside G C v t) :=
  Finset.disjoint_sdiff

/-- Closed BFS ball of radius `0` is the singleton `{v}`. -/
theorem bfsBallLe_zero (G : SimpleGraph V) (C : Finset V) (v : C) :
    bfsBallLe G C v 0 = {v.1} := by
  ext u
  rw [mem_bfsBallLe, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, hle⟩
    have h0 : (G.induce (C : Set V)).edist v ⟨u, hu⟩ = 0 := nonpos_iff_eq_zero.mp hle
    exact congrArg Subtype.val ((SimpleGraph.edist_eq_zero_iff.mp h0).symm)
  · rintro rfl
    exact ⟨v.2, by simp⟩

/-- Open BFS ball of radius `t + 1` equals the closed BFS ball of radius `t`. -/
theorem bfsBallLt_succ (G : SimpleGraph V) (C : Finset V) (v : C) (t : ℕ) :
    bfsBallLt G C v (t + 1) = bfsBallLe G C v t := by
  ext u
  rw [mem_bfsBallLt, mem_bfsBallLe]
  constructor <;> rintro ⟨hu, h⟩ <;> refine ⟨hu, ?_⟩
  · have h' : (G.induce (C : Set V)).edist v ⟨u, hu⟩ < ((t + 1 : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_add, Nat.cast_one] using h
    obtain ⟨d, hd, hlt⟩ := enat_lt_natCast_exists h'
    rw [hd]
    exact_mod_cast Nat.lt_succ_iff.mp hlt
  · obtain ⟨d, hd, hle⟩ := ENat.le_natCast_iff.mp h
    rw [hd]
    exact_mod_cast Nat.lt_succ_of_le hle

/-- Disjoint union `L_{≤ t} = L_{< t} ∪ L_t`. -/
theorem bfsBallLe_eq_disj_union [DecidableEq V] (G : SimpleGraph V) (C : Finset V) (v : C)
    (t : ℕ) :
    bfsBallLe G C v t = bfsBallLt G C v t ∪ bfsLayer G C v t ∧
      Disjoint (bfsBallLt G C v t) (bfsLayer G C v t) := by
  constructor
  · ext u
    simp only [Finset.mem_union, mem_bfsBallLe, mem_bfsBallLt, mem_bfsLayer]
    constructor
    · rintro ⟨hu, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hu, hlt⟩
      · exact Or.inr ⟨hu, heq⟩
    · rintro (⟨hu, hlt⟩ | ⟨hu, heq⟩)
      · exact ⟨hu, hlt.le⟩
      · exact ⟨hu, heq.le⟩
  · rw [Finset.disjoint_left]
    intro u hlt heq
    obtain ⟨_, h1⟩ := mem_bfsBallLt.mp hlt
    obtain ⟨_, h2⟩ := mem_bfsLayer.mp heq
    exact ne_of_lt h1 h2

/-- Disjoint union `W_t = L_{t + 1} ∪ W_{t + 1}`. -/
theorem bfsOutside_eq_disj_union [DecidableEq V] (G : SimpleGraph V) (C : Finset V)
    (v : C) (t : ℕ) :
    bfsOutside G C v t = bfsLayer G C v (t + 1) ∪ bfsOutside G C v (t + 1) ∧
      Disjoint (bfsLayer G C v (t + 1)) (bfsOutside G C v (t + 1)) := by
  have hsub : bfsBallLe G C v t ⊆ bfsBallLe G C v (t + 1) := by
    intro u hu
    obtain ⟨huC, hle⟩ := mem_bfsBallLe.mp hu
    exact mem_bfsBallLe.mpr ⟨huC, hle.trans (by exact_mod_cast Nat.le_succ t)⟩
  constructor
  · ext u
    simp only [bfsOutside, Finset.mem_sdiff, Finset.mem_union, mem_bfsLayer, mem_bfsBallLe]
    constructor
    · rintro ⟨huC, hnot⟩
      have hgt : ((t : ℕ) : ℕ∞) < (G.induce (C : Set V)).edist v ⟨u, huC⟩ :=
        not_le.mp (fun h ↦ hnot ⟨huC, h⟩)
      by_cases hle1 : (G.induce (C : Set V)).edist v ⟨u, huC⟩ ≤ ((t + 1 : ℕ) : ℕ∞)
      · left
        obtain ⟨d, hd, hdle⟩ := ENat.le_natCast_iff.mp hle1
        rw [hd] at hgt
        have hdlt : t < d := by exact_mod_cast hgt
        exact ⟨huC, by rw [hd]; exact_mod_cast (show d = t + 1 by omega)⟩
      · right
        exact ⟨huC, fun ⟨_, h⟩ ↦ hle1 h⟩
    · rintro (⟨huC, heq⟩ | ⟨huC, hnot⟩)
      · refine ⟨huC, fun ⟨_, hle⟩ ↦ ?_⟩
        rw [heq] at hle
        have : t + 1 ≤ t := by exact_mod_cast hle
        omega
      · exact ⟨huC, fun h ↦ hnot (mem_bfsBallLe.mp (hsub (mem_bfsBallLe.mpr h)))⟩
  · rw [Finset.disjoint_left]
    intro u hL hO
    obtain ⟨huC, heq⟩ := mem_bfsLayer.mp hL
    exact (Finset.mem_sdiff.mp hO).2 (mem_bfsBallLe.mpr ⟨huC, heq.le⟩)

/-- No edge of `G` connects the open BFS ball `L_{< t}` to the exterior `W_t`. -/
theorem bfsBallLt_no_adj_outside [DecidableEq V] (G : SimpleGraph V) (C : Finset V)
    (v : C) (t : ℕ) :
    ∀ x ∈ bfsBallLt G C v t, ∀ y ∈ bfsOutside G C v t, ¬ G.Adj x y := by
  intro x hx y hy hadj
  obtain ⟨hxC, hxlt⟩ := mem_bfsBallLt.mp hx
  obtain ⟨hyC, hynot⟩ := Finset.mem_sdiff.mp hy
  have hadjH : (G.induce (C : Set V)).Adj ⟨x, hxC⟩ ⟨y, hyC⟩ := hadj
  have htri : (G.induce (C : Set V)).edist v ⟨y, hyC⟩ ≤
      (G.induce (C : Set V)).edist v ⟨x, hxC⟩ + 1 := by
    simpa only [SimpleGraph.edist_comm (u := v)] using hadjH.symm.edist_le_edist_add_one v
  obtain ⟨d, hd, hdlt⟩ := enat_lt_natCast_exists hxlt
  have hle : (G.induce (C : Set V)).edist v ⟨y, hyC⟩ ≤ t := by
    calc (G.induce (C : Set V)).edist v ⟨y, hyC⟩
        ≤ (d : ℕ∞) + 1 := hd ▸ htri
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (t : ℕ∞) := by exact_mod_cast Nat.succ_le_of_lt hdlt
  exact hynot (mem_bfsBallLe.mpr ⟨hyC, hle⟩)

/-- In a connected induced subgraph `G[C]`, if some vertex has distance `≥ t` from `v`, then
distance layer `L_t` is nonempty. -/
theorem bfsLayer_nonempty_of_exists_ge (G : SimpleGraph V) (C : Finset V) (v : C)
    (hconn : (G.induce (C : Set V)).Connected) {t : ℕ}
    (hex : ∃ u ∈ C, ∃ hu : u ∈ C, (t : ℕ∞) ≤ (G.induce (C : Set V)).edist v ⟨u, hu⟩) :
    (bfsLayer G C v t).Nonempty := by
  obtain ⟨u, _, huC, hge⟩ := hex
  have hfin : (G.induce (C : Set V)).edist v ⟨u, huC⟩ ≠ ⊤ :=
    SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn v ⟨u, huC⟩)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin
  have htd : t ≤ d := by
    rw [← hd] at hge
    exact_mod_cast hge
  have hstep : ∀ k : ℕ, ∀ w : C, (G.induce (C : Set V)).edist v w = ((t + k : ℕ) : ℕ∞) →
      ∃ z : C, (G.induce (C : Set V)).edist v z = t := by
    intro k
    induction k with
    | zero => intro w hw; exact ⟨w, by simpa using hw⟩
    | succ k ih =>
      intro w hw
      have hw' : (G.induce (C : Set V)).edist v w = ((t + k : ℕ) : ℕ∞) + 1 := by
        rw [hw, ← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
      obtain ⟨p, _, hp⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hw'
      exact ih p hp
  obtain ⟨z, hz⟩ := hstep (d - t) ⟨u, huC⟩ (by rw [← hd, Nat.add_sub_cancel' htd])
  exact ⟨z.1, mem_bfsLayer.mpr ⟨z.2, hz⟩⟩

/-- Lifting a walk in `G.induce C` whose support lies in `T ⊆ C` to `G.induce T`. -/
private theorem induce_edist_le_of_walk_support {G : SimpleGraph V} {C T : Finset V}
    {x y : C} (p : (G.induce (C : Set V)).Walk x y)
    (hx : x.1 ∈ T) (hy : y.1 ∈ T) (hsupp : ∀ z ∈ p.support, z.1 ∈ T) :
    (G.induce (T : Set V)).edist ⟨x.1, hx⟩ ⟨y.1, hy⟩ ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w huv q' ih =>
    have hv : v.1 ∈ T := hsupp v (by simp)
    have hadj : (G.induce (T : Set V)).Adj ⟨u.1, hx⟩ ⟨v.1, hv⟩ := huv
    have h1 : (G.induce (T : Set V)).edist ⟨u.1, hx⟩ ⟨v.1, hv⟩ = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    calc (G.induce (T : Set V)).edist ⟨u.1, hx⟩ ⟨w.1, hy⟩
        ≤ (G.induce (T : Set V)).edist ⟨u.1, hx⟩ ⟨v.1, hv⟩ +
          (G.induce (T : Set V)).edist ⟨v.1, hv⟩ ⟨w.1, hy⟩ := SimpleGraph.edist_triangle
      _ ≤ 1 + (q'.length : ℕ∞) := by
          rw [h1]
          exact add_le_add le_rfl (ih hv hy (fun z hz ↦ hsupp z (by simp [hz])))
      _ = ((q'.length + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]

/-- Induced distance increases when passing to a subset `T ⊆ C`. -/
private theorem induce_edist_le_induce_subset {G : SimpleGraph V} {C T : Finset V} (hTC : T ⊆ C)
    (a b : T) :
    (G.induce (C : Set V)).edist ⟨a.1, hTC a.2⟩ ⟨b.1, hTC b.2⟩ ≤
      (G.induce (T : Set V)).edist a b := by
  by_cases htop : (G.induce (T : Set V)).edist a b = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    rw [← hp]
    let f : G.induce (T : Set V) →g G.induce (C : Set V) :=
      { toFun := fun x ↦ ⟨x.1, hTC x.2⟩
        map_rel' := fun h ↦ h }
    have hle := SimpleGraph.edist_le (p.map f)
    simpa [f, SimpleGraph.Walk.length_map] using hle

/-- Given a connected subgraph `G[C]` of radius `≤ r` from `v`, a list `A` of branch sets each
adjacent to `C`, and `1 ≤ ℓ ≤ C.card`, build a connected subset `B ⊆ C` of radius `≤ r` from
`v` that touches every set in `A` and satisfies `ℓ ≤ B.card ≤ ℓ + A.length * r`. -/
theorem exists_shallow_branch_set (G : SimpleGraph V) (C : Finset V)
    (v : C) (r ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hrad : ∀ u : C, (G.induce (C : Set V)).edist v u ≤ r)
    (hℓC : ℓ ≤ C.card) (A : List (Finset V))
    (hadjA : ∀ B ∈ A, ∃ x ∈ B, ∃ y ∈ C, G.Adj x y) :
    ∃ (T : Finset V), T ⊆ C ∧ ∃ (hvT : v.1 ∈ T),
      ℓ ≤ T.card ∧ T.card ≤ ℓ + A.length * r ∧
      (G.induce (T : Set V)).Connected ∧
      (∀ x : T, (G.induce (T : Set V)).edist ⟨v.1, hvT⟩ x ≤ r) ∧
      (∀ B ∈ A, ∃ x ∈ B, ∃ y ∈ T, G.Adj x y) := by
  classical
  -- Step 1: Union of shortest paths from `v` to one neighbor of each `B ∈ A`.
  have hbuild_init : ∀ L : List (Finset V), (∀ B ∈ L, ∃ x ∈ B, ∃ y ∈ C, G.Adj x y) →
      ∃ (T₀ : Finset V) (hT₀C : T₀ ⊆ C) (hvT₀ : v.1 ∈ T₀), T₀.card ≤ 1 + L.length * r ∧
        (∀ x : T₀, (G.induce (T₀ : Set V)).edist ⟨v.1, hvT₀⟩ x =
          (G.induce (C : Set V)).edist v ⟨x.1, hT₀C x.2⟩) ∧
        (∀ B ∈ L, ∃ x ∈ B, ∃ y ∈ T₀, G.Adj x y) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨{v.1}, Finset.singleton_subset_iff.mpr v.2, Finset.mem_singleton_self _,
        by simp, ?_, by simp⟩
      rintro ⟨x, hx⟩
      have hxv : x = v.1 := Finset.mem_singleton.mp hx
      subst hxv
      simp
    | cons B tl ih =>
      intro hL
      obtain ⟨T₀, hT₀C, hvT₀, hcard₀, hdist₀, htouch₀⟩ :=
        ih (fun B' hB' ↦ hL B' (by simp [hB']))
      obtain ⟨xB, hxB, yB, hyBC, hxy⟩ := hL B (by simp)
      have hfin : (G.induce (C : Set V)).edist v ⟨yB, hyBC⟩ ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top r) (hrad ⟨yB, hyBC⟩)
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hfin
      have hplen : p.length ≤ r := by
        have hle := hrad ⟨yB, hyBC⟩
        rw [← hp] at hle
        exact_mod_cast hle
      let P : Finset V := (p.support.map Subtype.val).toFinset
      have hPC : P ⊆ C := by
        intro z hz
        simp only [P, List.mem_toFinset, List.mem_map] at hz
        obtain ⟨u, -, rfl⟩ := hz
        exact u.2
      have hvP : v.1 ∈ P := by
        simp only [P, List.mem_toFinset, List.mem_map]
        exact ⟨v, SimpleGraph.Walk.start_mem_support p, rfl⟩
      have hyP : yB ∈ P := by
        simp only [P, List.mem_toFinset, List.mem_map]
        exact ⟨⟨yB, hyBC⟩, SimpleGraph.Walk.end_mem_support p, rfl⟩
      have hPcard : (P.erase v.1).card ≤ r := by
        have h1 : P.card ≤ p.length + 1 := by
          calc P.card ≤ (p.support.map Subtype.val).length := List.toFinset_card_le _
            _ = p.support.length := List.length_map _
            _ = p.length + 1 := SimpleGraph.Walk.length_support p
        rw [Finset.card_erase_of_mem hvP]
        omega
      let T₁ : Finset V := T₀ ∪ P
      have hT₁C : T₁ ⊆ C := Finset.union_subset hT₀C hPC
      have hvT₁ : v.1 ∈ T₁ := Finset.mem_union_left P hvT₀
      have hcard₁ : T₁.card ≤ 1 + (B :: tl).length * r := by
        have hsub_u : T₁ ⊆ T₀ ∪ P.erase v.1 := by
          intro z hz
          rcases Finset.mem_union.mp hz with h | h
          · exact Finset.mem_union_left _ h
          · by_cases hzv : z = v.1
            · exact Finset.mem_union_left _ (hzv ▸ hvT₀)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzv, h⟩)
        calc T₁.card ≤ (T₀ ∪ P.erase v.1).card := Finset.card_le_card hsub_u
          _ ≤ T₀.card + (P.erase v.1).card := Finset.card_union_le _ _
          _ ≤ (1 + tl.length * r) + r := Nat.add_le_add hcard₀ hPcard
          _ = 1 + (B :: tl).length * r := by simp [Nat.add_mul]; omega
      have hdist₁ : ∀ z : T₁, (G.induce (T₁ : Set V)).edist ⟨v.1, hvT₁⟩ z =
          (G.induce (C : Set V)).edist v ⟨z.1, hT₁C z.2⟩ := by
        intro z
        apply le_antisymm _ (induce_edist_le_induce_subset hT₁C ⟨v.1, hvT₁⟩ z)
        rcases Finset.mem_union.mp z.2 with hz₀ | hzP
        · have hsub₀ : T₀ ⊆ T₁ := Finset.subset_union_left
          calc (G.induce (T₁ : Set V)).edist ⟨v.1, hvT₁⟩ z
              ≤ (G.induce (T₀ : Set V)).edist ⟨v.1, hvT₀⟩ ⟨z.1, hz₀⟩ :=
                induce_edist_le_induce_subset hsub₀ ⟨v.1, hvT₀⟩ ⟨z.1, hz₀⟩
            _ = (G.induce (C : Set V)).edist v ⟨z.1, hT₁C z.2⟩ := hdist₀ ⟨z.1, hz₀⟩
        · simp only [P, List.mem_toFinset, List.mem_map] at hzP
          obtain ⟨u, hu_supp, huz⟩ := hzP
          have hu_eq : u = ⟨z.1, hT₁C z.2⟩ := Subtype.ext huz
          subst hu_eq
          let p₁ := p.takeUntil ⟨z.1, hT₁C z.2⟩ hu_supp
          let p₂ := p.dropUntil ⟨z.1, hT₁C z.2⟩ hu_supp
          have hlen_sum : p₁.length + p₂.length = p.length := by
            rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p hu_supp]
          have hp1_eq : (p₁.length : ℕ∞) = (G.induce (C : Set V)).edist v ⟨z.1, hT₁C z.2⟩ := by
            have h1 : (G.induce (C : Set V)).edist v ⟨z.1, hT₁C z.2⟩ ≤ p₁.length :=
              SimpleGraph.edist_le p₁
            have h2 : (G.induce (C : Set V)).edist ⟨z.1, hT₁C z.2⟩ ⟨yB, hyBC⟩ ≤ p₂.length :=
              SimpleGraph.edist_le p₂
            have htri : (p.length : ℕ∞) ≤ (G.induce (C : Set V)).edist v ⟨z.1, hT₁C z.2⟩ +
                (G.induce (C : Set V)).edist ⟨z.1, hT₁C z.2⟩ ⟨yB, hyBC⟩ :=
              hp ▸ SimpleGraph.edist_triangle
            obtain ⟨d₁, hd₁, h1'⟩ := ENat.le_natCast_iff.mp h1
            obtain ⟨d₂, hd₂, h2'⟩ := ENat.le_natCast_iff.mp h2
            rw [hd₁, hd₂] at htri
            have htri' : p.length ≤ d₁ + d₂ := by
              have : ((p.length : ℕ) : ℕ∞) ≤ ((d₁ + d₂ : ℕ) : ℕ∞) := by
                simpa [Nat.cast_add] using htri
              exact_mod_cast this
            rw [hd₁]
            exact_mod_cast (show p₁.length = d₁ by omega)
          have hp1_supp : ∀ w ∈ p₁.support, w.1 ∈ T₁ := by
            intro w hw
            apply Finset.mem_union_right T₀
            simp only [P, List.mem_toFinset, List.mem_map]
            exact ⟨w, SimpleGraph.Walk.support_takeUntil_subset_support p hu_supp hw, rfl⟩
          change (G.induce (T₁ : Set V)).edist ⟨v.1, hvT₁⟩ ⟨z.1, z.2⟩ ≤
            (G.induce (C : Set V)).edist v ⟨z.1, hT₁C z.2⟩
          rw [← hp1_eq]
          exact induce_edist_le_of_walk_support p₁ hvT₁ z.2 hp1_supp
      refine ⟨T₁, hT₁C, hvT₁, hcard₁, hdist₁, ?_⟩
      intro B' hB'
      simp only [List.mem_cons] at hB'
      rcases hB' with rfl | hBtl
      · exact ⟨xB, hxB, yB, Finset.mem_union_right T₀ hyP, hxy⟩
      · obtain ⟨x, hx, y, hy, hxy'⟩ := htouch₀ B' hBtl
        exact ⟨x, hx, y, Finset.mem_union_left P hy, hxy'⟩
  obtain ⟨T₀, hT₀C, hvT₀, hcard₀, hdist₀, htouch₀⟩ := hbuild_init A hadjA
  -- Step 2: Grow `T₀` one minimum-distance vertex at a time until `ℓ ≤ T.card`.
  have hgrow : ∀ k : ℕ, ∀ (T : Finset V) (hTC : T ⊆ C) (hvT : v.1 ∈ T), ℓ - T.card ≤ k →
      (∀ x : T, (G.induce (T : Set V)).edist ⟨v.1, hvT⟩ x =
        (G.induce (C : Set V)).edist v ⟨x.1, hTC x.2⟩) →
      ∃ (T' : Finset V) (hTT' : T ⊆ T') (hT'C : T' ⊆ C), ℓ ≤ T'.card ∧ T'.card ≤ max ℓ T.card ∧
        (∀ x : T', (G.induce (T' : Set V)).edist ⟨v.1, hTT' hvT⟩ x =
          (G.induce (C : Set V)).edist v ⟨x.1, hT'C x.2⟩) := by
    intro k
    induction k with
    | zero =>
      intro T hTC hvT hle hdist
      exact ⟨T, Finset.Subset.rfl, hTC, by omega, le_max_right _ _, hdist⟩
    | succ k ih =>
      intro T hTC hvT hle hdist
      by_cases hdone : ℓ ≤ T.card
      · exact ⟨T, Finset.Subset.rfl, hTC, hdone, le_max_right _ _, hdist⟩
      · have hne : (C \ T).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hCT : C ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have := Finset.card_le_card hCT
          omega
        let distNat : V → ℕ := fun u ↦
          if hu : u ∈ C then ((G.induce (C : Set V)).edist v ⟨u, hu⟩).toNat else 0
        obtain ⟨u, huCT, humin⟩ := Finset.exists_min_image (C \ T) distNat hne
        obtain ⟨huC, huT⟩ := Finset.mem_sdiff.mp huCT
        have huv : u ≠ v.1 := fun h ↦ huT (h ▸ hvT)
        have hufin : (G.induce (C : Set V)).edist v ⟨u, huC⟩ ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top r) (hrad ⟨u, huC⟩)
        obtain ⟨du, hdu⟩ := ENat.ne_top_iff_exists.mp hufin
        have hdu_pos : 0 < du := by
          by_contra h0
          have h0' : du = 0 := by omega
          rw [h0', Nat.cast_zero] at hdu
          exact huv (congrArg Subtype.val (SimpleGraph.edist_eq_zero_iff.mp hdu.symm).symm)
        have hdu_succ : (G.induce (C : Set V)).edist v ⟨u, huC⟩ = ((du - 1 : ℕ) : ℕ∞) + 1 := by
          rw [← hdu]
          have : du = (du - 1) + 1 := by omega
          conv_lhs => rw [this]
          push_cast
          rfl
        obtain ⟨p, hpu, hp_ed⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hdu_succ
        have hpT : p.1 ∈ T := by
          by_contra hpnot
          have hpCT : p.1 ∈ C \ T := Finset.mem_sdiff.mpr ⟨p.2, hpnot⟩
          have hmin := humin p.1 hpCT
          have hdp : distNat p.1 = du - 1 := by
            have hpC : p.1 ∈ C := p.2
            simp only [distNat, hpC, ↓reduceDIte, hp_ed, ENat.toNat_natCast]
          have hdu' : distNat u = du := by
            simp only [distNat, huC, ↓reduceDIte, ← hdu, ENat.toNat_natCast]
          omega
        let T₁ := insert u T
        have hT₁C : T₁ ⊆ C := Finset.insert_subset huC hTC
        have hvT₁ : v.1 ∈ T₁ := Finset.mem_insert_of_mem hvT
        have hcardT₁ : T₁.card = T.card + 1 := Finset.card_insert_of_notMem huT
        have hdist₁ : ∀ x : T₁, (G.induce (T₁ : Set V)).edist ⟨v.1, hvT₁⟩ x =
            (G.induce (C : Set V)).edist v ⟨x.1, hT₁C x.2⟩ := by
          intro x
          apply le_antisymm _ (induce_edist_le_induce_subset hT₁C ⟨v.1, hvT₁⟩ x)
          rcases Finset.mem_insert.mp x.2 with hxu | hxT
          · have hx_eq : x = ⟨u, Finset.mem_insert_self u T⟩ := Subtype.ext hxu
            subst hx_eq
            have hadj₁ : (G.induce (T₁ : Set V)).Adj ⟨p.1, Finset.mem_insert_of_mem hpT⟩
                ⟨u, Finset.mem_insert_self u T⟩ := hpu
            have h1 : (G.induce (T₁ : Set V)).edist ⟨p.1, Finset.mem_insert_of_mem hpT⟩
                ⟨u, Finset.mem_insert_self u T⟩ = 1 :=
              SimpleGraph.edist_eq_one_iff_adj.mpr hadj₁
            calc (G.induce (T₁ : Set V)).edist ⟨v.1, hvT₁⟩ ⟨u, Finset.mem_insert_self u T⟩
                ≤ (G.induce (T₁ : Set V)).edist ⟨v.1, hvT₁⟩ ⟨p.1, Finset.mem_insert_of_mem hpT⟩ +
                  (G.induce (T₁ : Set V)).edist ⟨p.1, Finset.mem_insert_of_mem hpT⟩
                    ⟨u, Finset.mem_insert_self u T⟩ := SimpleGraph.edist_triangle
              _ ≤ (G.induce (T : Set V)).edist ⟨v.1, hvT⟩ ⟨p.1, hpT⟩ + 1 := by
                  rw [h1]
                  exact add_le_add
                    (induce_edist_le_induce_subset (Finset.subset_insert u T)
                      ⟨v.1, hvT⟩ ⟨p.1, hpT⟩) le_rfl
              _ = ((du - 1 : ℕ) : ℕ∞) + 1 := by rw [hdist ⟨p.1, hpT⟩, hp_ed]
              _ = (G.induce (C : Set V)).edist v ⟨u, huC⟩ := hdu_succ.symm
          · calc (G.induce (T₁ : Set V)).edist ⟨v.1, hvT₁⟩ x
                ≤ (G.induce (T : Set V)).edist ⟨v.1, hvT⟩ ⟨x.1, hxT⟩ :=
                  induce_edist_le_induce_subset (Finset.subset_insert u T) ⟨v.1, hvT⟩ ⟨x.1, hxT⟩
              _ = (G.induce (C : Set V)).edist v ⟨x.1, hT₁C x.2⟩ := hdist ⟨x.1, hxT⟩
        obtain ⟨T', hT₁T', hT'C, hℓT', hmax, hdist'⟩ :=
          ih T₁ hT₁C hvT₁ (by omega) hdist₁
        refine ⟨T', (Finset.subset_insert u T).trans hT₁T', hT'C, hℓT', ?_, hdist'⟩
        omega
  obtain ⟨T, hT₀T, hTC, hℓT, hmax, hdistT⟩ := hgrow (ℓ - T₀.card) T₀ hT₀C hvT₀ le_rfl hdist₀
  have hvT : v.1 ∈ T := hT₀T hvT₀
  have hTcard_le : T.card ≤ ℓ + A.length * r := by omega
  have hTrad : ∀ x : T, (G.induce (T : Set V)).edist ⟨v.1, hvT⟩ x ≤ r := fun x ↦ by
    rw [hdistT x]
    exact hrad ⟨x.1, hTC x.2⟩
  have hTconn : (G.induce (T : Set V)).Connected := by
    have : Nonempty (T : Set V) := ⟨⟨v.1, hvT⟩⟩
    refine ⟨?_⟩
    intro a b
    have ha : (G.induce (T : Set V)).Reachable ⟨v.1, hvT⟩ a :=
      SimpleGraph.edist_ne_top_iff_reachable.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top r) (hTrad a))
    have hb : (G.induce (T : Set V)).Reachable ⟨v.1, hvT⟩ b :=
      SimpleGraph.edist_ne_top_iff_reachable.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top r) (hTrad b))
    exact ha.symm.trans hb
  refine ⟨T, hTC, hvT, hℓT, hTcard_le, hTconn, hTrad, ?_⟩
  intro B hB
  obtain ⟨x, hx, y, hy, hxy⟩ := htouch₀ B hB
  exact ⟨x, hx, y, hT₀T hy, hxy⟩

end BFSLayers

end Papers.arxiv_1603_03098
