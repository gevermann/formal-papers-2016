module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Daniel Lokshtanov, "A
   $2\ell k$ Kernel for $\ell$-Component Order Connectivity", arXiv:1610.04711,
   https://arxiv.org/abs/1610.04711. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1610_04711.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_1610_04711.WeightedExpansion

/-!
# Reducible Pairs and Packing Safeness (Section 5, Lemmas 9–12)

This module formalizes the combinatorial half of Section 5 of Kumar and Lokshtanov
(`arXiv:1610.04711`):

- **Connected-subset & small-component helpers**: `exists_connectedSubset_card_eq`,
  `isCOCSolution_iff_hits_connected`, and `isCOCYesInstance_iff_remove_small_components`.
- **Lemma 9**: `exists_reduciblePair_subset_iff` — exact reduction of finding
  a reducible pair `(X, Y)` inside disjoint `(A, B)` to finding a weighted `(2ℓ - 1)`-expansion
  pair in the filtered component-quotient graph.
- **Lemma 10**: `redexist_literal_counterexample` (edgeless graph on `2ℓk`
  vertices) and the repaired theorem `exists_reduciblePair_of_noSmallComponents` (assuming
  `NoSmallComponents G ℓ` and `k ≥ 1`).
- **Lemma 11**: `pack_literal_counterexample` (isolated component inside `G[Y]`),
  `reduciblePair_connected_packing`, `strictReduciblePair_connected_packing`, and the repaired exact
  partition `reduciblePair_partition` (when every component of `G[Y]` has a neighbor in `X`).
- **Lemma 12**: `exists_cocSolution_containing_reduciblePair` and the safeness
  equivalence `cocYesInstance_iff_delete_reduciblePair`.
-/

public section

namespace Papers.arxiv_1610_04711

section ConnectedHelpers

variable {V : Type*}

/-- Every finite connected subset of size `≥ m ≥ 1` contains a connected subset of size `m`. -/
theorem exists_connectedSubset_card_eq {G : SimpleGraph V} {C : Finset V}
    (hC : IsConnectedSubset G C) {m : ℕ} (hm1 : 1 ≤ m) (hmle : m ≤ C.card) :
    ∃ K : Finset V, K ⊆ C ∧ K.card = m ∧ IsConnectedSubset G K := by
  classical
  have hmain : ∀ d : ℕ, ∀ C' : Finset V, IsConnectedSubset G C' → m ≤ C'.card →
      C'.card - m = d → ∃ K : Finset V, K ⊆ C' ∧ K.card = m ∧ IsConnectedSubset G K := by
    intro d
    induction d with
    | zero =>
      intro C' hC' hle hdiff
      exact ⟨C', Finset.Subset.refl _, by omega, hC'⟩
    | succ d ih =>
      intro C' hC' hle hdiff
      have hconn : (G.induce (C' : Set V)).Connected := isConnectedSubset_iff.mp hC'
      obtain ⟨v, hv_pre⟩ := hconn.exists_preconnected_induce_compl_singleton_of_finite
      let C'' : Finset V := C'.erase v.1
      have hcard'' : C''.card = C'.card - 1 := Finset.card_erase_of_mem v.2
      have hne'' : C''.Nonempty := Finset.card_pos.mp (by omega)
      have hC'' : IsConnectedSubset G C'' := by
        rw [isConnectedSubset_iff]
        have : Nonempty (C'' : Set V) := hne''.coe_sort
        refine ⟨fun x y => ?_⟩
        let fx : {u : (C' : Set V) // u ≠ v} :=
          ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
            fun h => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
        let fy : {u : (C' : Set V) // u ≠ v} :=
          ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩,
            fun h => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
        let hom : ((G.induce (C' : Set V)).induce ({v}ᶜ : Set (C' : Set V))) →g
            (G.induce (C'' : Set V)) :=
          ⟨fun u => ⟨u.1.1, Finset.mem_erase.mpr
            ⟨fun heq => u.2 (Subtype.ext heq), u.1.2⟩⟩, fun h => h⟩
        exact (hv_pre fx fy).map hom
      obtain ⟨K, hKsub, hKcard, hKconn⟩ := ih C'' hC'' (by omega) (by omega)
      exact ⟨K, hKsub.trans (Finset.erase_subset _ _), hKcard, hKconn⟩
  exact hmain (C.card - m) C hC hmle rfl

/-- Converting the support of a connected component of `G.induce s` into a `Finset V`. -/
noncomputable def compVertices [Fintype V] (G : SimpleGraph V) (s : Set V)
    (c : (G.induce s).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ hv : v ∈ s, (G.induce s).connectedComponentMk ⟨v, hv⟩ = c

theorem mem_compVertices [Fintype V] {G : SimpleGraph V} {s : Set V}
    {c : (G.induce s).ConnectedComponent} {v : V} :
    v ∈ compVertices G s c ↔ ∃ hv : v ∈ s, (G.induce s).connectedComponentMk ⟨v, hv⟩ = c := by
  classical
  simp [compVertices]

theorem compVertices_subset [Fintype V] {G : SimpleGraph V} {Y : Finset V}
    (c : (G.induce (Y : Set V)).ConnectedComponent) : compVertices G (Y : Set V) c ⊆ Y := by
  intro v hv
  exact (mem_compVertices.mp hv).1

theorem compVertices_card_eq_ncard [Fintype V] (G : SimpleGraph V) (s : Set V)
    (c : (G.induce s).ConnectedComponent) :
    (compVertices G s c).card = c.supp.ncard := by
  classical
  have hfin : c.supp.Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card c.supp hfin]
  refine Finset.card_bij
    (fun v hv => (⟨v, (mem_compVertices.mp hv).1⟩ : s))
    (fun v hv => by
      rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact (mem_compVertices.mp hv).2)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun u hu => by
      rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
      exact ⟨u.1, mem_compVertices.mpr ⟨u.2, hu⟩, rfl⟩)

theorem compVertices_nonempty [Fintype V] (G : SimpleGraph V) (s : Set V)
    (c : (G.induce s).ConnectedComponent) : (compVertices G s c).Nonempty := by
  obtain ⟨u, hu⟩ := c.nonempty_supp
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
  exact ⟨u.1, mem_compVertices.mpr ⟨u.2, hu⟩⟩

theorem compVertices_connected [Fintype V] (G : SimpleGraph V) (s : Set V)
    (c : (G.induce s).ConnectedComponent) : IsConnectedSubset G (compVertices G s c) := by
  rw [isConnectedSubset_iff]
  have : Nonempty (compVertices G s c : Set V) := (compVertices_nonempty G s c).coe_sort
  refine ⟨fun x y => ?_⟩
  obtain ⟨hx, hcx⟩ := mem_compVertices.mp x.2
  obtain ⟨hy, hcy⟩ := mem_compVertices.mp y.2
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hcx.trans hcy.symm)
  suffices ∀ {u v : s} (p : (G.induce s).Walk u v),
      (G.induce s).connectedComponentMk u = c →
      ∀ (hu : u.1 ∈ compVertices G s c) (hv : v.1 ∈ compVertices G s c),
        (G.induce (compVertices G s c : Set V)).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ from
    this w hcx x.2 y.2
  intro u v p
  induction p with
  | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
  | @cons u₁ u₂ v₁ hadj p' ih =>
    intro hcu₁ hu₁ hv₁
    have hcu₂ : (G.induce s).connectedComponentMk u₂ = c :=
      (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hcu₁
    have hu₂ : u₂.1 ∈ compVertices G s c := mem_compVertices.mpr ⟨u₂.2, hcu₂⟩
    exact (show (G.induce (compVertices G s c : Set V)).Adj ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩
      from hadj).reachable.trans (ih hcu₂ hu₂ hv₁)

theorem compVertices_pairwise_disjoint [Fintype V] (G : SimpleGraph V) (s : Set V) :
    Pairwise fun c₁ c₂ : (G.induce s).ConnectedComponent =>
      Disjoint (compVertices G s c₁) (compVertices G s c₂) := by
  intro c₁ c₂ hne
  rw [Finset.disjoint_left]
  intro v h1 h2
  exact hne ((mem_compVertices.mp h1).2.symm.trans (mem_compVertices.mp h2).2)

theorem biUnion_compVertices [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Y : Finset V)
    [Fintype (G.induce (Y : Set V)).ConnectedComponent] :
    (Finset.univ : Finset (G.induce (Y : Set V)).ConnectedComponent).biUnion
      (compVertices G (Y : Set V)) = Y := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_compVertices]
  exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨_, hv, rfl⟩⟩

/-- A star consisting of a center vertex `u` together with a collection of connected components of
`G[Y]`, each having an edge to `u`, induces a connected subgraph of `G`. -/
theorem starComp_connected [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (u : X) (S : Finset (G.induce (Y : Set V)).ConnectedComponent)
    (hadj : ∀ c ∈ S, (componentQuotientGraph G X Y).Adj (.inl u) (.inr c)) :
    IsConnectedSubset G (insert u.1 (S.biUnion (compVertices G (Y : Set V)))) := by
  set Cu := insert u.1 (S.biUnion (compVertices G (Y : Set V)))
  have huCu : u.1 ∈ Cu := Finset.mem_insert_self _ _
  rw [isConnectedSubset_iff]
  have : Nonempty (Cu : Set V) := ⟨⟨u.1, huCu⟩⟩
  have hreach_u : ∀ x : (Cu : Set V), (G.induce (Cu : Set V)).Reachable ⟨u.1, huCu⟩ x := by
    intro x
    rcases Finset.mem_insert.mp x.2 with hx | hx
    · have : x = ⟨u.1, huCu⟩ := Subtype.ext hx; rw [this]
    · obtain ⟨c, hcS, hxc⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨y, hcy, hadjG⟩ := hadj c hcS
      have hyc : y.1 ∈ compVertices G (Y : Set V) c := mem_compVertices.mpr ⟨y.2, hcy⟩
      have hyCu : y.1 ∈ Cu := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hcS, hyc⟩)
      have h1 : (G.induce (Cu : Set V)).Reachable ⟨u.1, huCu⟩ ⟨y.1, hyCu⟩ :=
        (show (G.induce (Cu : Set V)).Adj ⟨u.1, huCu⟩ ⟨y.1, hyCu⟩ from hadjG).reachable
      have h2 := (isConnectedSubset_iff.mp (compVertices_connected G (Y : Set V) c)).preconnected
        ⟨y.1, hyc⟩ ⟨x.1, hxc⟩
      let hom : (G.induce (compVertices G (Y : Set V) c : Set V)) →g (G.induce (Cu : Set V)) :=
        ⟨fun z => ⟨z.1, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hcS, z.2⟩)⟩,
          fun h => h⟩
      exact h1.trans (h2.map hom)
  exact ⟨fun x y => (hreach_u x).symm.trans (hreach_u y)⟩

/-- For any subset `S` of connected components of `G[B]`, the connected components of the union
`Y = ⋃_{c ∈ S} V(c)` correspond bijectively to `S`, preserving vertex sets and weights. -/
theorem compUnion_equiv [Fintype V] [DecidableEq V] (G : SimpleGraph V) (B : Finset V)
    (S : Finset (G.induce (B : Set V)).ConnectedComponent) :
    let Y : Finset V := S.biUnion (compVertices G (B : Set V))
    ∃ e : S ≃ (G.induce (Y : Set V)).ConnectedComponent,
      ∀ c : S, compVertices G (Y : Set V) (e c) = compVertices G (B : Set V) c.1 := by
  classical
  intro Y
  have hYB : Y ⊆ B := fun v hv => by
    obtain ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hv
    exact compVertices_subset c hvc
  have hcomp_eq : ∀ c : S, ∃ cY : (G.induce (Y : Set V)).ConnectedComponent,
      compVertices G (Y : Set V) cY = compVertices G (B : Set V) c.1 := by
    intro c
    obtain ⟨y₀, hy₀⟩ := compVertices_nonempty G (B : Set V) c.1
    have hy₀Y : y₀ ∈ Y := Finset.mem_biUnion.mpr ⟨c.1, c.2, hy₀⟩
    refine ⟨(G.induce (Y : Set V)).connectedComponentMk ⟨y₀, hy₀Y⟩, ?_⟩
    ext v
    constructor
    · intro hv
      obtain ⟨hvY, hcv⟩ := mem_compVertices.mp hv
      have hr := SimpleGraph.ConnectedComponent.exact hcv
      let hom : (G.induce (Y : Set V)) →g (G.induce (B : Set V)) :=
        ⟨fun u => ⟨u.1, hYB u.2⟩, fun h => h⟩
      exact mem_compVertices.mpr ⟨hYB hvY,
        (SimpleGraph.ConnectedComponent.sound (hr.map hom)).trans (mem_compVertices.mp hy₀).2⟩
    · intro hv
      have hvY : v ∈ Y := Finset.mem_biUnion.mpr ⟨c.1, c.2, hv⟩
      have hr := (isConnectedSubset_iff.mp
        (compVertices_connected G (B : Set V) c.1)).preconnected ⟨v, hv⟩ ⟨y₀, hy₀⟩
      let hom : (G.induce (compVertices G (B : Set V) c.1 : Set V)) →g (G.induce (Y : Set V)) :=
        ⟨fun u => ⟨u.1, Finset.mem_biUnion.mpr ⟨c.1, c.2, u.2⟩⟩, fun h => h⟩
      exact mem_compVertices.mpr ⟨hvY, SimpleGraph.ConnectedComponent.sound (hr.map hom)⟩
  let toY : S → (G.induce (Y : Set V)).ConnectedComponent := fun c => Classical.choose (hcomp_eq c)
  have htoY : ∀ c : S, compVertices G (Y : Set V) (toY c) = compVertices G (B : Set V) c.1 :=
    fun c => Classical.choose_spec (hcomp_eq c)
  have hbij : Function.Bijective toY := by
    refine ⟨fun c₁ c₂ h => ?_, fun cY => ?_⟩
    · have h1 := (htoY c₁).symm.trans ((congrArg (compVertices G (Y : Set V)) h).trans (htoY c₂))
      obtain ⟨v, hv⟩ := compVertices_nonempty G (B : Set V) c₁.1
      have hv2 : v ∈ compVertices G (B : Set V) c₂.1 := h1 ▸ hv
      exact Subtype.ext ((mem_compVertices.mp hv).2.symm.trans (mem_compVertices.mp hv2).2)
    · obtain ⟨v, hv⟩ := compVertices_nonempty G (Y : Set V) cY
      obtain ⟨c, hcS, hvc⟩ := Finset.mem_biUnion.mp (compVertices_subset cY hv)
      refine ⟨⟨c, hcS⟩, ?_⟩
      rw [← htoY ⟨c, hcS⟩] at hvc
      exact (mem_compVertices.mp hvc).2.symm.trans (mem_compVertices.mp hv).2
  exact ⟨Equiv.ofBijective toY hbij, htoY⟩

/-- Equivalent hitting-set characterization of $\ell$-COC solutions: `S` is an $\ell$-COC solution
iff `S` intersects every connected subset of size `ℓ + 1`. -/
theorem isCOCSolution_iff_hits_connected [Finite V] {G : SimpleGraph V} {ℓ : ℕ} {S : Finset V} :
    IsCOCSolution G ℓ S ↔
      ∀ C : Finset V, C.card = ℓ + 1 → IsConnectedSubset G C → ∃ v ∈ C, v ∈ S := by
  classical
  have := Fintype.ofFinite V
  constructor
  · intro hsol C hCcard hCconn
    by_contra hnone
    push Not at hnone
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    let c := (G.induce ({v : V | v ∉ S})).connectedComponentMk ⟨v₀, hnone v₀ hv₀⟩
    have hCsub : C ⊆ compVertices G ({v : V | v ∉ S}) c := by
      intro v hv
      refine mem_compVertices.mpr ⟨hnone v hv, ?_⟩
      have hreachC := (isConnectedSubset_iff.mp hCconn).preconnected ⟨v, hv⟩ ⟨v₀, hv₀⟩
      let hom : (G.induce (C : Set V)) →g (G.induce ({v : V | v ∉ S})) :=
        ⟨fun u => ⟨u.1, hnone u.1 u.2⟩, fun h => h⟩
      exact SimpleGraph.ConnectedComponent.sound (hreachC.map hom)
    have hle1 := Finset.card_le_card hCsub
    rw [compVertices_card_eq_ncard] at hle1
    have hle2 := isCOCSolution_iff.mp hsol c
    omega
  · intro hhit
    rw [isCOCSolution_iff]
    intro c
    by_contra hgt
    push Not at hgt
    have hcard : ℓ + 1 ≤ (compVertices G ({v : V | v ∉ S}) c).card := by
      rw [compVertices_card_eq_ncard]; omega
    obtain ⟨K, hKsub, hKcard, hKconn⟩ :=
      exists_connectedSubset_card_eq (compVertices_connected G _ c) (by omega) hcard
    obtain ⟨v, hvK, hvS⟩ := hhit K hKcard hKconn
    exact (mem_compVertices.mp (hKsub hvK)).1 hvS

/-- A connected set `C` disjoint from `X` that intersects `Y` (where `N(Y) ⊆ X`) must lie entirely
inside a single connected component of `G[Y]`. -/
theorem connectedSubset_subset_comp_of_disjoint [Fintype V] {G : SimpleGraph V}
    {X Y C : Finset V} (hclosed : openNbrs G Y ⊆ X)
    (hCconn : IsConnectedSubset G C) (hdisjX : Disjoint C X)
    {y₀ : V} (hy₀C : y₀ ∈ C) (hy₀Y : y₀ ∈ Y) :
    C ⊆ compVertices G (Y : Set V) ((G.induce (Y : Set V)).connectedComponentMk ⟨y₀, hy₀Y⟩) := by
  intro v hv
  obtain ⟨w⟩ := (isConnectedSubset_iff.mp hCconn).preconnected ⟨y₀, hy₀C⟩ ⟨v, hv⟩
  suffices ∀ {u₁ u₂ : (C : Set V)} (p : (G.induce (C : Set V)).Walk u₁ u₂),
      ∀ (hu₁ : u₁.1 ∈ Y),
        ∃ hu₂ : u₂.1 ∈ Y,
          (G.induce (Y : Set V)).connectedComponentMk ⟨u₂.1, hu₂⟩ =
            (G.induce (Y : Set V)).connectedComponentMk ⟨u₁.1, hu₁⟩ by
    obtain ⟨hvY, hceq⟩ := this w hy₀Y
    exact mem_compVertices.mpr ⟨hvY, hceq⟩
  intro u₁ u₂ p
  induction p with
  | nil => intro hu₁; exact ⟨hu₁, rfl⟩
  | @cons a b d hadj p' ih =>
    intro haY
    have hbY : b.1 ∈ Y := by
      by_contra hbnotY
      have hbX : b.1 ∈ X := hclosed (mem_openNbrs.mpr ⟨hbnotY, a.1, haY, hadj⟩)
      exact Finset.disjoint_left.mp hdisjX b.2 hbX
    obtain ⟨hdY, hcd⟩ := ih hbY
    have hadjY : (G.induce (Y : Set V)).Adj ⟨a.1, haY⟩ ⟨b.1, hbY⟩ := hadj
    exact ⟨hdY, hcd.trans (SimpleGraph.ConnectedComponent.sound hadjY.reachable).symm⟩

/-- Every connected set of size `ℓ + 1` meeting `Y` (where `N(Y) ⊆ X` and every component of `G[Y]`
has size `≤ ℓ`) must intersect `X`. -/
theorem connectedSubset_intersects_left [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    {X Y C : Finset V} (hclosed : openNbrs G Y ⊆ X)
    (hcomp_le : ∀ c : (G.induce (Y : Set V)).ConnectedComponent, componentWeight G Y c ≤ ℓ)
    (hCcard : C.card = ℓ + 1) (hCconn : IsConnectedSubset G C)
    (hmeetY : ∃ y ∈ C, y ∈ Y) : ∃ x ∈ C, x ∈ X := by
  by_contra hnone
  push Not at hnone
  have hdisjX : Disjoint C X := Finset.disjoint_left.mpr hnone
  obtain ⟨y₀, hy₀C, hy₀Y⟩ := hmeetY
  have hsub := connectedSubset_subset_comp_of_disjoint hclosed hCconn hdisjX hy₀C hy₀Y
  have hle := Finset.card_le_card hsub
  rw [compVertices_card_eq_ncard] at hle
  have hle2 := hcomp_le ((G.induce (Y : Set V)).connectedComponentMk ⟨y₀, hy₀Y⟩)
  rw [componentWeight_eq] at hle2
  omega

/-- Safe preprocessing rule: deleting all connected components of size `≤ ℓ` leaves an equivalent
$\ell$-COC instance with `NoSmallComponents`. -/
theorem isCOCYesInstance_iff_remove_small_components [Finite V] (G : SimpleGraph V) (ℓ k : ℕ) :
    let Vbig : Set V := {v : V | ℓ < (G.connectedComponentMk v).supp.ncard}
    NoSmallComponents (G.induce Vbig) ℓ ∧
    (IsCOCYesInstance G ℓ k ↔ IsCOCYesInstance (G.induce Vbig) ℓ k) := by
  classical
  have := Fintype.ofFinite V
  intro Vbig
  have hclosed_big : ∀ {u v : V}, G.Adj u v → (u ∈ Vbig ↔ v ∈ Vbig) := by
    intro u v hadj
    simp only [Vbig, Set.mem_ofPred_eq, SimpleGraph.ConnectedComponent.sound hadj.reachable]
  constructor
  · rw [noSmallComponents_iff]
    intro c
    obtain ⟨u, hu⟩ := c.nonempty_supp
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
    have hbig : ℓ < (G.connectedComponentMk u.1).supp.ncard := u.2
    have hle : (G.connectedComponentMk u.1).supp.ncard ≤ c.supp.ncard := by
      have hfin1 : (G.connectedComponentMk u.1).supp.Finite := Set.toFinite _
      have hfin2 : c.supp.Finite := Set.toFinite _
      rw [Set.ncard_eq_toFinset_card _ hfin1, Set.ncard_eq_toFinset_card _ hfin2]
      refine Finset.card_le_card_of_injOn
        (fun w => if hw : w ∈ Vbig then ⟨w, hw⟩ else u)
        (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_)
      · rw [Finset.mem_coe, Set.Finite.mem_toFinset,
          SimpleGraph.ConnectedComponent.mem_supp_iff] at hw
        have hwbig : w ∈ Vbig := by simp only [Vbig, Set.mem_ofPred_eq, hw]; exact hbig
        simp only [hwbig, ↓reduceDIte, Finset.mem_coe, Set.Finite.mem_toFinset,
          SimpleGraph.ConnectedComponent.mem_supp_iff]
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hw
        have hreach_big : (G.induce Vbig).Reachable ⟨w, hwbig⟩ u := by
          suffices ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ Vbig) (hb : b ∈ Vbig),
              (G.induce Vbig).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from this p hwbig u.2
          intro a b q
          induction q with
          | nil => intro _ _; exact SimpleGraph.Reachable.refl _
          | @cons a₁ a₂ b₁ hadj q' ih =>
            intro ha₁ hb₁
            have ha₂ : a₂ ∈ Vbig := (hclosed_big hadj).mp ha₁
            exact (show (G.induce Vbig).Adj ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ from hadj).reachable.trans
              (ih ha₂ hb₁)
        exact (SimpleGraph.ConnectedComponent.sound hreach_big).trans hu
      · rw [Finset.mem_coe, Set.Finite.mem_toFinset,
          SimpleGraph.ConnectedComponent.mem_supp_iff] at hw₁ hw₂
        have h1 : w₁ ∈ Vbig := by simp only [Vbig, Set.mem_ofPred_eq, hw₁]; exact hbig
        have h2 : w₂ ∈ Vbig := by simp only [Vbig, Set.mem_ofPred_eq, hw₂]; exact hbig
        simp only [h1, h2, ↓reduceDIte] at heq
        exact congrArg Subtype.val heq
    exact lt_of_lt_of_le hbig hle
  · constructor
    · intro hyes
      obtain ⟨S, hScard, hSsol⟩ := isCOCYesInstance_iff.mp hyes
      let S' : Finset Vbig := Finset.univ.filter fun u => u.1 ∈ S
      refine isCOCYesInstance_iff.mpr ⟨S', ?_, ?_⟩
      · have hsub : S'.image Subtype.val ⊆ S := fun v hv => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          exact (Finset.mem_filter.mp hu).2
        rw [← Finset.card_image_of_injective S' Subtype.val_injective]
        exact (Finset.card_le_card hsub).trans hScard
      · rw [isCOCSolution_iff_hits_connected] at hSsol ⊢
        intro C hCcard hCconn
        let C₀ : Finset V := C.image Subtype.val
        have hC₀card : C₀.card = ℓ + 1 := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, hCcard]
        have hC₀conn : IsConnectedSubset G C₀ := by
          rw [isConnectedSubset_iff] at hCconn ⊢
          have : Nonempty (C₀ : Set V) := (Finset.card_pos.mp (by omega : 0 < C₀.card)).coe_sort
          refine ⟨fun x y => ?_⟩
          obtain ⟨x', hx', hxv⟩ := Finset.mem_image.mp x.2
          obtain ⟨y', hy', hyv⟩ := Finset.mem_image.mp y.2
          let hom : ((G.induce Vbig).induce (C : Set Vbig)) →g (G.induce (C₀ : Set V)) :=
            ⟨fun u => ⟨u.1.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩, fun h => h⟩
          have hr := (hCconn.preconnected ⟨x', hx'⟩ ⟨y', hy'⟩).map hom
          rwa [show hom ⟨x', hx'⟩ = x from Subtype.ext hxv,
            show hom ⟨y', hy'⟩ = y from Subtype.ext hyv] at hr
        obtain ⟨v, hvC₀, hvS⟩ := hSsol C₀ hC₀card hC₀conn
        obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hvC₀
        exact ⟨u, huC, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvS⟩⟩
    · intro hyes'
      obtain ⟨S', hS'card, hS'sol⟩ := isCOCYesInstance_iff.mp hyes'
      let S : Finset V := S'.image Subtype.val
      refine isCOCYesInstance_iff.mpr ⟨S, (Finset.card_image_le).trans hS'card, ?_⟩
      rw [isCOCSolution_iff_hits_connected] at hS'sol ⊢
      intro C hCcard hCconn
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      have hv₀big : ∀ v ∈ C, v ∈ Vbig := by
        intro v hv
        have hr : G.Reachable v v₀ :=
          ((isConnectedSubset_iff.mp hCconn).preconnected ⟨v, hv⟩ ⟨v₀, hv₀⟩).map
            (⟨Subtype.val, fun h => h⟩ : (G.induce (C : Set V)) →g G)
        simp only [Vbig, Set.mem_ofPred_eq, SimpleGraph.ConnectedComponent.sound hr]
        have hfin : (G.connectedComponentMk v₀).supp.Finite := Set.toFinite _
        rw [Set.ncard_eq_toFinset_card _ hfin]
        have hsub : C ⊆ hfin.toFinset := fun w hw => by
          rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
          exact SimpleGraph.ConnectedComponent.sound
            (((isConnectedSubset_iff.mp hCconn).preconnected ⟨w, hw⟩ ⟨v₀, hv₀⟩).map
              (⟨Subtype.val, fun h => h⟩ : (G.induce (C : Set V)) →g G))
        have hle := Finset.card_le_card hsub
        omega
      let C' : Finset Vbig := C.attach.image fun u => ⟨u.1, hv₀big u.1 u.2⟩
      have hC'card : C'.card = ℓ + 1 := by
        rw [Finset.card_image_of_injective, Finset.card_attach, hCcard]
        intro a b h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
      have hC'conn : IsConnectedSubset (G.induce Vbig) C' := by
        rw [isConnectedSubset_iff] at hCconn ⊢
        have : Nonempty (C' : Set Vbig) := (Finset.card_pos.mp (by omega : 0 < C'.card)).coe_sort
        refine ⟨fun x y => ?_⟩
        obtain ⟨x₀, _, hxv⟩ := Finset.mem_image.mp x.2
        obtain ⟨y₀, _, hyv⟩ := Finset.mem_image.mp y.2
        let hom : (G.induce (C : Set V)) →g ((G.induce Vbig).induce (C' : Set Vbig)) :=
          ⟨fun u => ⟨⟨u.1, hv₀big u.1 u.2⟩,
            Finset.mem_image.mpr ⟨u, Finset.mem_attach _ _, rfl⟩⟩, fun h => h⟩
        have hr := (hCconn.preconnected x₀ y₀).map hom
        rwa [show hom x₀ = x from Subtype.ext hxv, show hom y₀ = y from Subtype.ext hyv] at hr
      obtain ⟨u, huC', huS'⟩ := hS'sol C' hC'card hC'conn
      obtain ⟨w, _, hwu⟩ := Finset.mem_image.mp huC'
      exact ⟨u.1, (congrArg Subtype.val hwu) ▸ w.2, Finset.mem_image.mpr ⟨u, huS', rfl⟩⟩

end ConnectedHelpers

section ReduciblePairs

variable {V : Type*}

/-- Good components of `G[B]` relative to `A`: components of size `≤ ℓ` with `N_G(C) ⊆ A`. -/
noncomputable def goodComps [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) (A B : Finset V) :
    Finset (G.induce (B : Set V)).ConnectedComponent := by
  classical
  have := Fintype.ofFinite (G.induce (B : Set V)).ConnectedComponent
  exact Finset.univ.filter fun c =>
    componentWeight G B c ≤ ℓ ∧ openNbrs G (compVertices G (B : Set V) c) ⊆ A

/-- Semantic membership characterization of `goodComps`. -/
theorem mem_goodComps [Fintype V] {G : SimpleGraph V} {ℓ : ℕ} {A B : Finset V}
    {c : (G.induce (B : Set V)).ConnectedComponent} :
    c ∈ goodComps G ℓ A B ↔
      componentWeight G B c ≤ ℓ ∧ openNbrs G (compVertices G (B : Set V) c) ⊆ A := by
  classical
  simp [goodComps]

/-- **Lemma 9 (`\label{biker}`, `main.tex:297-302`)**: Given disjoint `A, B ⊆ V(G)` and `ℓ ≥ 1`,
there exists a reducible pair `(X, Y)` with `X ⊆ A` and `Y ⊆ B` iff the filtered component-quotient
bipartite graph on `A ⊕ goodComps G ℓ A B` admits nonempty subsets `X' ⊆ A`, `Y' ⊆ goodComps`
with `N(Y') ⊆ X'` and a weighted `(2ℓ - 1)`-expansion. -/
theorem exists_reduciblePair_subset_iff [Fintype V] (G : SimpleGraph V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {A B : Finset V} (hdisjAB : Disjoint A B) :
    (∃ X Y : Finset V, X ⊆ A ∧ Y ⊆ B ∧ IsReduciblePair G ℓ X Y) ↔
    (∃ (X' : Finset A) (Y' : Finset (goodComps G ℓ A B)),
      X'.Nonempty ∧ Y'.Nonempty ∧
      (∀ (a : A) (c : goodComps G ℓ A B), c ∈ Y' →
        (componentQuotientGraph G A B).Adj (.inl a) (.inr c.1) → a ∈ X') ∧
      ∃ f, IsWeightedQExpansion
        (bipartiteOfRel (fun (x : X') (c : Y') =>
          (componentQuotientGraph G A B).Adj (.inl x.1) (.inr c.1.1)))
        (fun c => componentWeight G B c.1.1) (2 * ℓ - 1) f) := by
  classical
  have := Fintype.ofFinite (G.induce (B : Set V)).ConnectedComponent
  constructor
  · rintro ⟨X, Y, hXA, hYB, hred⟩
    obtain ⟨hXne, hXYdisj, hYclosed, hYcomp_le, f, hf⟩ := isReduciblePair_iff.mp hred
    have hYcomp_in_B : ∀ c : (G.induce (Y : Set V)).ConnectedComponent,
        ∃ cB : (G.induce (B : Set V)).ConnectedComponent,
          compVertices G (B : Set V) cB = compVertices G (Y : Set V) c := by
      intro c
      obtain ⟨y₀, hy₀⟩ := compVertices_nonempty G (Y : Set V) c
      obtain ⟨hy₀Y, hcy₀⟩ := mem_compVertices.mp hy₀
      let cB := (G.induce (B : Set V)).connectedComponentMk ⟨y₀, hYB hy₀Y⟩
      refine ⟨cB, ?_⟩
      ext v
      constructor
      · intro hv
        have hdisj_cB_X : Disjoint (compVertices G (B : Set V) cB) X :=
          Disjoint.mono (compVertices_subset cB) hXA hdisjAB.symm
        have hsub := connectedSubset_subset_comp_of_disjoint hYclosed
          (compVertices_connected G (B : Set V) cB) hdisj_cB_X
          (mem_compVertices.mpr ⟨hYB hy₀Y, rfl⟩) hy₀Y
        exact hcy₀ ▸ hsub hv
      · intro hv
        obtain ⟨hvY, hcv⟩ := mem_compVertices.mp hv
        have hr := SimpleGraph.ConnectedComponent.exact (hcv.trans hcy₀.symm)
        let hom : (G.induce (Y : Set V)) →g (G.induce (B : Set V)) :=
          ⟨fun u => ⟨u.1, hYB u.2⟩, fun h => h⟩
        exact mem_compVertices.mpr ⟨hYB hvY, SimpleGraph.ConnectedComponent.sound (hr.map hom)⟩
    let toB : (G.induce (Y : Set V)).ConnectedComponent →
        (G.induce (B : Set V)).ConnectedComponent := fun c => Classical.choose (hYcomp_in_B c)
    have htoB_eq : ∀ c, compVertices G (B : Set V) (toB c) = compVertices G (Y : Set V) c :=
      fun c => Classical.choose_spec (hYcomp_in_B c)
    have htoB_inj : Function.Injective toB := fun c₁ c₂ heq => by
      have h1 := (htoB_eq c₁).symm.trans ((congrArg (compVertices G (B : Set V)) heq).trans
        (htoB_eq c₂))
      obtain ⟨v, hv⟩ := compVertices_nonempty G (Y : Set V) c₁
      exact (mem_compVertices.mp hv).2.symm.trans (mem_compVertices.mp (h1 ▸ hv)).2
    have htoB_good : ∀ c, toB c ∈ goodComps G ℓ A B := by
      intro c
      simp only [goodComps, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [componentWeight_eq, ← compVertices_card_eq_ncard, htoB_eq c,
          compVertices_card_eq_ncard, ← componentWeight_eq]
        exact hYcomp_le c
      · intro w hw
        rw [htoB_eq c] at hw
        obtain ⟨hwnot, u, hu, hadj⟩ := mem_openNbrs.mp hw
        have huY : u ∈ Y := compVertices_subset c hu
        have hwnotY : w ∉ Y := fun hwY => hwnot (mem_compVertices.mpr ⟨hwY,
          (SimpleGraph.ConnectedComponent.sound (show (G.induce (Y : Set V)).Adj ⟨u, huY⟩ ⟨w, hwY⟩
            from hadj).reachable).symm.trans (mem_compVertices.mp hu).2⟩)
        exact hXA (hYclosed (mem_openNbrs.mpr ⟨hwnotY, u, huY, hadj⟩))
    have htoB_wt : ∀ c, componentWeight G B (toB c) = componentWeight G Y c := fun c => by
      rw [componentWeight_eq, componentWeight_eq, ← compVertices_card_eq_ncard,
        ← compVertices_card_eq_ncard, htoB_eq c]
    have hYcomp_ne : Nonempty (G.induce (Y : Set V)).ConnectedComponent := by
      obtain ⟨x₀, hx₀⟩ := hXne
      obtain ⟨_, _, hdem⟩ := isWeightedQExpansion_iff.mp hf
      have := Fintype.ofFinite (G.induce (Y : Set V)).ConnectedComponent
      have hsum := satisfiesDemand_iff.mp hdem ⟨x₀, hx₀⟩
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      simp at hsum
      omega
    have := Fintype.ofFinite (G.induce (Y : Set V)).ConnectedComponent
    let X' : Finset A := X.attach.image fun x => ⟨x.1, hXA x.2⟩
    let Y' : Finset (goodComps G ℓ A B) := Finset.univ.image fun c => ⟨toB c, htoB_good c⟩
    refine ⟨X', Y', ?_, ?_, ?_, ?_⟩
    · obtain ⟨x₀, hx₀⟩ := hXne
      exact ⟨⟨x₀, hXA hx₀⟩, Finset.mem_image.mpr ⟨⟨x₀, hx₀⟩, Finset.mem_attach _ _, rfl⟩⟩
    · obtain ⟨c₀⟩ := hYcomp_ne
      exact ⟨⟨toB c₀, htoB_good c₀⟩, Finset.mem_image.mpr ⟨c₀, Finset.mem_univ _, rfl⟩⟩
    · intro a c hcY' hadj
      obtain ⟨cY, -, hc_eq⟩ := Finset.mem_image.mp hcY'
      have hcval : c.1 = toB cY := congrArg Subtype.val hc_eq.symm
      rw [hcval, componentQuotientGraph_adj_inl_inr] at hadj
      obtain ⟨y, hcy, hadjG⟩ := hadj
      have hyY : y.1 ∈ Y :=
        compVertices_subset cY (htoB_eq cY ▸ mem_compVertices.mpr ⟨y.2, hcy⟩)
      have haNotY : a.1 ∉ Y := fun h => Finset.disjoint_left.mp hdisjAB a.2 (hYB h)
      have haX : a.1 ∈ X := hYclosed (mem_openNbrs.mpr ⟨haNotY, y.1, hyY, hadjG.symm⟩)
      exact Finset.mem_image.mpr ⟨⟨a.1, haX⟩, Finset.mem_attach _ _, rfl⟩
    · let eX : X ≃ X' :=
        { toFun := fun x => ⟨⟨x.1, hXA x.2⟩, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩
          invFun := fun x' => ⟨x'.1.1, by
            obtain ⟨x, _, hx⟩ := Finset.mem_image.mp x'.2
            exact (congrArg Subtype.val hx) ▸ x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let eY : (G.induce (Y : Set V)).ConnectedComponent ≃ Y' :=
        Equiv.ofBijective
          (fun c => ⟨⟨toB c, htoB_good c⟩, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩)
          ⟨fun c₁ c₂ h => htoB_inj (congrArg (fun z => z.1.1) h),
           fun y' => by obtain ⟨c, -, hc⟩ := Finset.mem_image.mp y'.2; exact ⟨c, Subtype.ext hc⟩⟩
      obtain ⟨hf_edge, hf_cap, hf_dem⟩ := isWeightedQExpansion_iff.mp hf
      refine ⟨fun x' y' => f (eX.symm x') (eY.symm y'), isWeightedQExpansion_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · rw [isEdgeWeight_iff]
        intro x' y' hna
        refine isEdgeWeight_iff.mp hf_edge (eX.symm x') (eY.symm y') fun ⟨y, hcy, hadjG⟩ => hna ?_
        have hyB := htoB_eq (eY.symm y') ▸ mem_compVertices.mpr ⟨y.2, hcy⟩
        obtain ⟨hyB_mem, hcyB⟩ := mem_compVertices.mp hyB
        have heq_y : toB (eY.symm y') = y'.1.1 := congrArg (fun z => z.1.1) (eY.apply_symm_apply y')
        exact ⟨⟨y.1, hyB_mem⟩, heq_y ▸ hcyB, hadjG⟩
      · rw [satisfiesCapacity_iff]
        intro y'
        rw [Fintype.sum_equiv eX.symm (fun a => f (eX.symm a) (eY.symm y'))
          (fun a => f a (eY.symm y')) fun _ => rfl]
        have heq_y : toB (eY.symm y') = y'.1.1 := congrArg (fun z => z.1.1) (eY.apply_symm_apply y')
        rw [← heq_y, htoB_wt]
        exact satisfiesCapacity_iff.mp hf_cap (eY.symm y')
      · rw [satisfiesDemand_iff]
        intro x'
        rw [Fintype.sum_equiv eY.symm (fun y => f (eX.symm x') (eY.symm y))
          (fun y => f (eX.symm x') y) fun _ => rfl]
        exact satisfiesDemand_iff.mp hf_dem (eX.symm x')
  · rintro ⟨X', Y', hX'ne, hY'ne, hclosed', f', hf'⟩
    let S : Finset (G.induce (B : Set V)).ConnectedComponent := Y'.image Subtype.val
    let X : Finset V := X'.image Subtype.val
    let Y : Finset V := S.biUnion (compVertices G (B : Set V))
    have hXA : X ⊆ A := fun v hv => by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv; exact a.2
    have hYB : Y ⊆ B := fun v hv => by
      obtain ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hv; exact compVertices_subset c hvc
    have hYclosed : openNbrs G Y ⊆ X := by
      intro w hw
      obtain ⟨hwnotY, u, huY, hadj⟩ := mem_openNbrs.mp hw
      obtain ⟨c, hcS, huc⟩ := Finset.mem_biUnion.mp huY
      obtain ⟨c₀, hc₀Y', rfl⟩ := Finset.mem_image.mp hcS
      have hwnotc : w ∉ compVertices G (B : Set V) c₀.1 := fun h =>
        hwnotY (Finset.mem_biUnion.mpr ⟨c₀.1, Finset.mem_image.mpr ⟨c₀, hc₀Y', rfl⟩, h⟩)
      have hwA : w ∈ A :=
        (Finset.mem_filter.mp c₀.2).2.2 (mem_openNbrs.mpr ⟨hwnotc, u, huc, hadj⟩)
      obtain ⟨huB, hcu⟩ := mem_compVertices.mp huc
      have hwX' := hclosed' ⟨w, hwA⟩ c₀ hc₀Y' ⟨⟨u, huB⟩, hcu, hadj.symm⟩
      exact Finset.mem_image.mpr ⟨⟨w, hwA⟩, hwX', rfl⟩
    obtain ⟨eS, heS⟩ := compUnion_equiv G B S
    let eY'S : Y' ≃ S :=
      { toFun := fun c => ⟨c.1.1, Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩⟩
        invFun := fun s =>
          have hs_good : s.1 ∈ goodComps G ℓ A B := by
            obtain ⟨c₀, _, hc₀⟩ := Finset.mem_image.mp s.2; exact hc₀ ▸ c₀.2
          ⟨⟨s.1, hs_good⟩, by
            obtain ⟨c₀, hc₀, hval⟩ := Finset.mem_image.mp s.2
            have : (⟨s.1, hs_good⟩ : goodComps G ℓ A B) = c₀ := Subtype.ext hval.symm
            exact this ▸ hc₀⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eY : Y' ≃ (G.induce (Y : Set V)).ConnectedComponent := eY'S.trans eS
    let eX : X' ≃ X :=
      { toFun := fun x' => ⟨x'.1.1, Finset.mem_image.mpr ⟨x'.1, x'.2, rfl⟩⟩
        invFun := fun x => ⟨⟨x.1, hXA x.2⟩, by
          obtain ⟨a, ha, hval⟩ := Finset.mem_image.mp x.2
          exact (Subtype.ext hval : a = ⟨x.1, hXA x.2⟩) ▸ ha⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have heY_eq : ∀ y' : Y', compVertices G (Y : Set V) (eY y') =
        compVertices G (B : Set V) y'.1.1 := fun y' => heS (eY'S y')
    refine ⟨X, Y, hXA, hYB, isReduciblePair_iff.mpr ⟨hX'ne.image Subtype.val,
      Disjoint.mono hXA hYB hdisjAB, hYclosed, ?_, ?_⟩⟩
    · intro cY
      rw [componentWeight_eq, ← compVertices_card_eq_ncard, ← eY.apply_symm_apply cY,
        heY_eq, compVertices_card_eq_ncard, ← componentWeight_eq]
      exact (Finset.mem_filter.mp (eY.symm cY).1.2).2.1
    · have := Fintype.ofFinite (G.induce (Y : Set V)).ConnectedComponent
      obtain ⟨hf'_edge, hf'_cap, hf'_dem⟩ := isWeightedQExpansion_iff.mp hf'
      refine ⟨fun x cY => f' (eX.symm x) (eY.symm cY), isWeightedQExpansion_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · rw [isEdgeWeight_iff]
        intro x cY hna
        refine isEdgeWeight_iff.mp hf'_edge (eX.symm x) (eY.symm cY) fun ⟨y, hcy, hadjG⟩ => hna ?_
        have hyY := (heY_eq (eY.symm cY)).symm ▸ mem_compVertices.mpr ⟨y.2, hcy⟩
        rw [eY.apply_symm_apply] at hyY
        obtain ⟨hyY_mem, hcyY⟩ := mem_compVertices.mp hyY
        exact ⟨⟨y.1, hyY_mem⟩, hcyY, hadjG⟩
      · rw [satisfiesCapacity_iff]
        intro cY
        rw [Fintype.sum_equiv eX.symm (fun a => f' (eX.symm a) (eY.symm cY))
          (fun a => f' a (eY.symm cY)) fun _ => rfl]
        have hwt : componentWeight G Y cY = componentWeight G B (eY.symm cY).1.1 := by
          rw [componentWeight_eq, componentWeight_eq, ← compVertices_card_eq_ncard,
            ← compVertices_card_eq_ncard, ← eY.apply_symm_apply cY, heY_eq,
            Equiv.symm_apply_apply]
        rw [hwt]
        exact satisfiesCapacity_iff.mp hf'_cap (eY.symm cY)
      · rw [satisfiesDemand_iff]
        intro x
        rw [Fintype.sum_equiv eY.symm (fun c => f' (eX.symm x) (eY.symm c))
          (fun c => f' (eX.symm x) c) fun _ => rfl]
        exact satisfiesDemand_iff.mp hf'_dem (eX.symm x)

/-- **Counterexample to literal Lemma 10 (`\label{redexist}`, `main.tex:304-306`)**:
Without assuming that $G$ has no connected component of size $\le \ell$, the edgeless graph on
$2\ell k$ vertices (for $\ell, k \ge 1$) is a YES-instance of $\ell$-COC yet admits no reducible
pair. -/
theorem redexist_literal_counterexample {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    let G : SimpleGraph (Fin (2 * ℓ * k)) := ⊥
    0 < Fintype.card (Fin (2 * ℓ * k)) ∧
    2 * ℓ * k ≤ Fintype.card (Fin (2 * ℓ * k)) ∧
    IsCOCYesInstance G ℓ k ∧
    ¬ ∃ X Y : Finset (Fin (2 * ℓ * k)), IsReduciblePair G ℓ X Y := by
  intro G
  refine ⟨by rw [Fintype.card_fin]; exact Nat.mul_pos (by omega) (by omega), by simp, ?_, ?_⟩
  · refine isCOCYesInstance_iff.mpr ⟨∅, Nat.zero_le k, ?_⟩
    rw [isCOCSolution_iff_hits_connected]
    intro C hCcard hCconn
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    obtain ⟨w⟩ := (isConnectedSubset_iff.mp hCconn).preconnected ⟨a, ha⟩ ⟨b, hb⟩
    cases w with
    | nil => exact absurd rfl hne
    | cons hadj _ => exact False.elim hadj
  · rintro ⟨X, Y, hred⟩
    obtain ⟨hXne, -, -, -, f, hf⟩ := isReduciblePair_iff.mp hred
    obtain ⟨hf_edge, -, hf_dem⟩ := isWeightedQExpansion_iff.mp hf
    obtain ⟨x₀, hx₀⟩ := hXne
    have := Fintype.ofFinite (G.induce (Y : Set (Fin (2 * ℓ * k)))).ConnectedComponent
    have hdem := satisfiesDemand_iff.mp hf_dem ⟨x₀, hx₀⟩
    have hzero : ∀ c, f ⟨x₀, hx₀⟩ c = 0 := fun c =>
      isEdgeWeight_iff.mp hf_edge ⟨x₀, hx₀⟩ c (by rintro ⟨y, -, hadj⟩; exact hadj)
    simp [hzero] at hdem
    omega

/-- **Lemma 10 (repaired, `main.tex:304-309`)**: If `ℓ, k ≥ 1`, every connected
component of `G` has order `> ℓ` (`NoSmallComponents G ℓ`), `2ℓk ≤ |V(G)|`, and `(G, k)` is a
YES-instance of $\ell$-COC, then there exists a reducible pair `(X, Y)` (whose components in `G[Y]`
all have neighbors in `X`). -/
theorem exists_reduciblePair_of_noSmallComponents [Fintype V] {G : SimpleGraph V}
    {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (hnosmall : NoSmallComponents G ℓ)
    (hcard : 2 * ℓ * k ≤ Fintype.card V)
    (hyes : IsCOCYesInstance G ℓ k) :
    ∃ X Y : Finset V,
      IsReduciblePair G ℓ X Y ∧
      NoRightIsolated (componentQuotientGraph G X Y) := by
  classical
  obtain ⟨S, hScard, hSsol⟩ := isCOCYesInstance_iff.mp hyes
  let B : Finset V := Finset.univ \ S
  have hSB_disj : Disjoint S B := Finset.disjoint_sdiff
  have hBcard : B.card + S.card = Fintype.card V := by
    simpa [B] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    have hVpos : 0 < Fintype.card V := by nlinarith
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hVpos
    have hbig := noSmallComponents_iff.mp hnosmall (G.connectedComponentMk v₀)
    have hfin : (G.connectedComponentMk v₀).supp.Finite := Set.toFinite _
    let C : Finset V := hfin.toFinset
    have hCcard : ℓ + 1 ≤ C.card := by
      dsimp only [C]
      rw [Set.ncard_eq_toFinset_card _ hfin] at hbig
      omega
    have hCconn : IsConnectedSubset G C := by
      rw [isConnectedSubset_iff]
      have : Nonempty (C : Set V) := (Finset.card_pos.mp (by omega : 0 < C.card)).coe_sort
      refine ⟨fun x y => ?_⟩
      have hx : G.connectedComponentMk x.1 = G.connectedComponentMk v₀ := by
        have h := x.2
        rw [Finset.mem_coe, Set.Finite.mem_toFinset,
          SimpleGraph.ConnectedComponent.mem_supp_iff] at h
        exact h
      have hy : G.connectedComponentMk y.1 = G.connectedComponentMk v₀ := by
        have h := y.2
        rw [Finset.mem_coe, Set.Finite.mem_toFinset,
          SimpleGraph.ConnectedComponent.mem_supp_iff] at h
        exact h
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hx.trans hy.symm)
      suffices ∀ {a b : V} (p : G.Walk a b),
          G.connectedComponentMk a = G.connectedComponentMk v₀ →
          ∀ (ha : a ∈ C) (hb : b ∈ C), (G.induce (C : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from
        this w hx x.2 y.2
      intro a b p
      induction p with
      | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ b₁ hadj p' ih =>
        intro ha₁_eq ha₁ hb₁
        have ha₂_eq : G.connectedComponentMk a₂ = G.connectedComponentMk v₀ :=
          (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans ha₁_eq
        have ha₂ : a₂ ∈ C := by
          dsimp only [C]
          rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
          exact ha₂_eq
        exact (show (G.induce (C : Set V)).Adj ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ from hadj).reachable.trans
          (ih ha₂_eq ha₂ hb₁)
    obtain ⟨K, -, hKcard, hKconn⟩ := exists_connectedSubset_card_eq hCconn (by omega) hCcard
    obtain ⟨v, -, hvS⟩ := (isCOCSolution_iff_hits_connected.mp hSsol) K hKcard hKconn
    exact Finset.notMem_empty v hvS
  have hcomp_le : ∀ c : (G.induce (B : Set V)).ConnectedComponent, componentWeight G B c ≤ ℓ := by
    intro c
    rw [componentWeight_eq, ← compVertices_card_eq_ncard]
    by_contra hgt
    push Not at hgt
    obtain ⟨K, hKsub, hKcard, hKconn⟩ :=
      exists_connectedSubset_card_eq (compVertices_connected G (B : Set V) c) (by omega)
        (by omega : ℓ + 1 ≤ (compVertices G (B : Set V) c).card)
    obtain ⟨v, hvK, hvS⟩ := (isCOCSolution_iff_hits_connected.mp hSsol) K hKcard hKconn
    exact (Finset.mem_sdiff.mp (compVertices_subset c (hKsub hvK))).2 hvS
  have hnoiso : NoRightIsolated (componentQuotientGraph G S B) := by
    rw [noRightIsolated_iff]
    intro c
    by_contra hnone
    push Not at hnone
    obtain ⟨u, hu⟩ := compVertices_nonempty G (B : Set V) c
    have hCclosed : ∀ {a b : V}, a ∈ compVertices G (B : Set V) c → G.Adj a b →
        b ∈ compVertices G (B : Set V) c := by
      intro a b ha hadj
      obtain ⟨haB, hca⟩ := mem_compVertices.mp ha
      have hbB : b ∈ B := by
        by_contra hbnotB
        have hbS : b ∈ S := by
          simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hbnotB
          exact hbnotB
        exact hnone ⟨b, hbS⟩ ⟨⟨a, haB⟩, hca, hadj.symm⟩
      exact mem_compVertices.mpr ⟨hbB,
        (SimpleGraph.ConnectedComponent.sound (show (G.induce (B : Set V)).Adj ⟨a, haB⟩ ⟨b, hbB⟩
          from hadj).reachable).symm.trans hca⟩
    have hbig := noSmallComponents_iff.mp hnosmall (G.connectedComponentMk u)
    have hfin : (G.connectedComponentMk u).supp.Finite := Set.toFinite _
    have hsub : hfin.toFinset ⊆ compVertices G (B : Set V) c := by
      intro w hw
      rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hw
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hw.symm
      suffices ∀ {a b : V} (q : G.Walk a b), a ∈ compVertices G (B : Set V) c →
          b ∈ compVertices G (B : Set V) c from this p hu
      intro a b q
      induction q with
      | nil => exact id
      | @cons _ _ _ hadj _ ih => exact fun ha₁ => ih (hCclosed ha₁ hadj)
    have hle := Finset.card_le_card hsub
    rw [← Set.ncard_eq_toFinset_card _ hfin, compVertices_card_eq_ncard,
      ← componentWeight_eq] at hle
    have := hcomp_le c
    omega
  have := Fintype.ofFinite (G.induce (B : Set V)).ConnectedComponent
  have hwt_sum :
      ∑ c : (G.induce (B : Set V)).ConnectedComponent, componentWeight G B c = B.card := by
    have hdisj :
        Set.PairwiseDisjoint (Finset.univ : Finset (G.induce (B : Set V)).ConnectedComponent)
          (compVertices G (B : Set V)) := fun c₁ _ c₂ _ hne =>
      compVertices_pairwise_disjoint G (B : Set V) hne
    have hcard_bi := Finset.card_biUnion hdisj
    rw [biUnion_compVertices G B] at hcard_bi
    rw [hcard_bi]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [componentWeight_eq, compVertices_card_eq_ncard]
  have hsum_ge : (2 * ℓ - 1) * Fintype.card S ≤
      ∑ c : (G.induce (B : Set V)).ConnectedComponent, componentWeight G B c := by
    rw [hwt_sum, Fintype.card_coe]
    have h1 : (2 * ℓ - 1) * S.card + S.card = 2 * ℓ * S.card := by
      cases ℓ with
      | zero => omega
      | succ m =>
        have hm : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [hm]
        ring
    have h2 : 2 * ℓ * S.card ≤ 2 * ℓ * k := Nat.mul_le_mul_left (2 * ℓ) hScard
    omega
  have hq : 1 ≤ 2 * ℓ - 1 := by omega
  have htwin_card : (2 * ℓ - 1) * Fintype.card S ≤
      Fintype.card
        (Σ c : (G.induce (B : Set V)).ConnectedComponent, Fin (componentWeight G B c)) := by
    simpa [Fintype.card_sigma] using hsum_ge
  have htwin_noiso :
      NoRightIsolated (twinGraph (componentQuotientGraph G S B) (componentWeight G B)) := by
    rw [noRightIsolated_iff]
    rintro ⟨c, _⟩
    exact noRightIsolated_iff.mp hnoiso c
  obtain ⟨X', Ytwin, hX'ne, hYtwin_ne, hclosed_twin, hexp_twin⟩ :=
    expansion_lemma (twinGraph (componentQuotientGraph G S B) (componentWeight G B))
      hq hSne.coe_sort htwin_card htwin_noiso
  obtain ⟨X₁, Y₁, hX₁ne, hY₁ne, hclosed₁, f₁, hf₁⟩ :=
    (exists_weightedQExpansion_pair_iff_twinGraph
      (componentQuotientGraph G S B) (componentWeight G B) hq).mpr
      ⟨X', Ytwin, hX'ne, hYtwin_ne, hclosed_twin, hexp_twin⟩
  let X : Finset V := X₁.image Subtype.val
  let Y : Finset V := Y₁.biUnion (compVertices G (B : Set V))
  have hXsubS : X ⊆ S := fun v hv => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv; exact s.2
  have hYsubB : Y ⊆ B := fun v hv => by
    obtain ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hv; exact compVertices_subset c hvc
  have hYclosed : openNbrs G Y ⊆ X := by
    intro w hw
    obtain ⟨hwnotY, u, huY, hadj⟩ := mem_openNbrs.mp hw
    obtain ⟨c, hcY₁, huc⟩ := Finset.mem_biUnion.mp huY
    obtain ⟨huB, hcu⟩ := mem_compVertices.mp huc
    have hwS : w ∈ S := by
      by_contra hwnotS
      have hwB : w ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwnotS⟩
      have hcw : (G.induce (B : Set V)).connectedComponentMk ⟨w, hwB⟩ = c :=
        (SimpleGraph.ConnectedComponent.sound (show (G.induce (B : Set V)).Adj ⟨u, huB⟩ ⟨w, hwB⟩
          from hadj).reachable).symm.trans hcu
      exact hwnotY (Finset.mem_biUnion.mpr ⟨c, hcY₁, mem_compVertices.mpr ⟨hwB, hcw⟩⟩)
    have hleft : (⟨w, hwS⟩ : S) ∈ leftNeighbors (componentQuotientGraph G S B) Y₁ :=
      mem_leftNeighbors.mpr ⟨c, hcY₁, ⟨⟨u, huB⟩, hcu, hadj.symm⟩⟩
    exact Finset.mem_image.mpr ⟨⟨w, hwS⟩, hclosed₁ hleft, rfl⟩
  obtain ⟨eY, heY⟩ := compUnion_equiv G B Y₁
  let eX : X₁ ≃ X :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun x => ⟨⟨x.1, hXsubS x.2⟩, by
        obtain ⟨s, hs, hval⟩ := Finset.mem_image.mp x.2
        exact (Subtype.ext hval : s = ⟨x.1, hXsubS x.2⟩) ▸ hs⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := Fintype.ofFinite (G.induce (Y : Set V)).ConnectedComponent
  refine ⟨X, Y, isReduciblePair_iff.mpr ⟨hX₁ne.image Subtype.val,
    Disjoint.mono hXsubS hYsubB hSB_disj, hYclosed, ?_, ?_⟩, ?_⟩
  · intro cY
    rw [componentWeight_eq, ← compVertices_card_eq_ncard, ← eY.apply_symm_apply cY, heY,
      compVertices_card_eq_ncard, ← componentWeight_eq]
    exact hcomp_le (eY.symm cY).1
  · obtain ⟨hf₁_edge, hf₁_cap, hf₁_dem⟩ := isWeightedQExpansion_iff.mp hf₁
    refine ⟨fun x cY => f₁ (eX.symm x) (eY.symm cY), isWeightedQExpansion_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [isEdgeWeight_iff]
      intro x cY hna
      refine isEdgeWeight_iff.mp hf₁_edge (eX.symm x) (eY.symm cY) fun ⟨y, hcy, hadjG⟩ => hna ?_
      have hyY := (heY (eY.symm cY)).symm ▸ mem_compVertices.mpr ⟨y.2, hcy⟩
      rw [eY.apply_symm_apply] at hyY
      obtain ⟨hyY_mem, hcyY⟩ := mem_compVertices.mp hyY
      exact ⟨⟨y.1, hyY_mem⟩, hcyY, hadjG⟩
    · rw [satisfiesCapacity_iff]
      intro cY
      rw [Fintype.sum_equiv eX.symm (fun a => f₁ (eX.symm a) (eY.symm cY))
        (fun a => f₁ a (eY.symm cY)) fun _ => rfl]
      have hwt : componentWeight G Y cY = componentWeight G B (eY.symm cY).1 := by
        rw [componentWeight_eq, componentWeight_eq, ← compVertices_card_eq_ncard,
          ← compVertices_card_eq_ncard, ← eY.apply_symm_apply cY, heY, Equiv.symm_apply_apply]
      rw [hwt]
      exact satisfiesCapacity_iff.mp hf₁_cap (eY.symm cY)
    · rw [satisfiesDemand_iff]
      intro x
      rw [Fintype.sum_equiv eY.symm (fun c => f₁ (eX.symm x) (eY.symm c))
        (fun c => f₁ (eX.symm x) c) fun _ => rfl]
      exact satisfiesDemand_iff.mp hf₁_dem (eX.symm x)
  · rw [noRightIsolated_iff]
    intro cY
    obtain ⟨s, hadj⟩ := noRightIsolated_iff.mp hnoiso (eY.symm cY).1
    have hsX₁ : s ∈ X₁ := hclosed₁ (mem_leftNeighbors.mpr ⟨(eY.symm cY).1, (eY.symm cY).2, hadj⟩)
    obtain ⟨y, hcy, hadjG⟩ := hadj
    have hyY := (heY (eY.symm cY)).symm ▸ mem_compVertices.mpr ⟨y.2, hcy⟩
    rw [eY.apply_symm_apply] at hyY
    obtain ⟨hyY_mem, hcyY⟩ := mem_compVertices.mp hyY
    exact ⟨eX ⟨s, hsX₁⟩, ⟨⟨y.1, hyY_mem⟩, hcyY, hadjG⟩⟩

/-- **Counterexample to literal Lemma 11 part (iii) (`\label{pack}`, `main.tex:311-313`)**:
For `ℓ = 1` on `Fin 3` with edge `0 ~ 1` and isolated vertex `2`, `(X, Y) = ({0}, {1, 2})` is a
reducible pair, yet the component `{2}` of `G[Y]` has no neighbor in `X`. -/
theorem pack_literal_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (X Y : Finset (Fin 3)),
      IsReduciblePair G 1 X Y ∧
      ∃ c : (G.induce (Y : Set (Fin 3))).ConnectedComponent,
        ∀ x : X, ¬ (componentQuotientGraph G X Y).Adj (.inl x) (.inr c) := by
  classical
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  let X : Finset (Fin 3) := {0}
  let Y : Finset (Fin 3) := {1, 2}
  have hnoYedge : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b := by
    intro a ha b hb
    have ha' : a = 1 ∨ a = 2 := by simpa [Y] using ha
    have hb' : b = 1 ∨ b = 2 := by simpa [Y] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [G]
  have hYwalk : ∀ u v : (Y : Set (Fin 3)), (G.induce (Y : Set (Fin 3))).Reachable u v → u = v := by
    intro u v ⟨w⟩
    cases w with
    | nil => rfl
    | @cons _ w₂ _ hstep _ => exact absurd hstep (hnoYedge u.1 u.2 w₂.1 w₂.2)
  refine ⟨G, X, Y, ?_, (G.induce (Y : Set (Fin 3))).connectedComponentMk ⟨2, by simp [Y]⟩, ?_⟩
  · rw [isReduciblePair_iff]
    have hcomp_le : ∀ c : (G.induce (Y : Set (Fin 3))).ConnectedComponent,
        componentWeight G Y c ≤ 1 := by
      intro c
      rw [componentWeight_eq, ← compVertices_card_eq_ncard]
      obtain ⟨y, hy⟩ := compVertices_nonempty G (Y : Set (Fin 3)) c
      obtain ⟨hyY, hcy⟩ := mem_compVertices.mp hy
      have hsub : compVertices G (Y : Set (Fin 3)) c ⊆ {y} := fun z hz => by
        obtain ⟨hzY, hcz⟩ := mem_compVertices.mp hz
        have := hYwalk ⟨z, hzY⟩ ⟨y, hyY⟩ (SimpleGraph.ConnectedComponent.exact (hcz.trans hcy.symm))
        exact Finset.mem_singleton.mpr (congrArg Subtype.val this)
      exact (Finset.card_le_card hsub).trans (by simp)
    refine ⟨⟨0, by simp [X]⟩, by decide, ?_, hcomp_le, ?_⟩
    · intro v hv
      obtain ⟨hvnotY, u, huY, hadj⟩ := mem_openNbrs.mp hv
      fin_cases v <;> simp [X, Y, G] at hvnotY huY hadj ⊢
    · let c1 : (G.induce (Y : Set (Fin 3))).ConnectedComponent :=
        (G.induce (Y : Set (Fin 3))).connectedComponentMk ⟨1, by simp [Y]⟩
      let f : X → (G.induce (Y : Set (Fin 3))).ConnectedComponent → ℕ :=
        fun _ c => if c = c1 then 1 else 0
      have := Fintype.ofFinite (G.induce (Y : Set (Fin 3))).ConnectedComponent
      refine ⟨f, isWeightedQExpansion_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · rw [isEdgeWeight_iff]
        intro x c hna
        by_cases hc : c = c1
        · subst hc
          exfalso
          apply hna
          exact ⟨⟨1, by simp [Y]⟩, rfl, by rw [Finset.mem_singleton.mp x.2]; simp [G]⟩
        · simp [f, hc]
      · rw [satisfiesCapacity_iff]
        intro c
        by_cases hc : c = c1
        · subst hc
          have hsum : ∑ x : X, f x c1 = 1 := by simp [f, X]
          rw [hsum, componentWeight_eq, ← compVertices_card_eq_ncard]
          exact (compVertices_nonempty G (Y : Set (Fin 3)) c1).card_pos
        · simp [f, hc]
      · rw [satisfiesDemand_iff]
        intro x
        have hsum : ∑ c, f x c = 1 := by simp [f]
        omega
  · rintro x ⟨y, hcy, hadj⟩
    have hy2 : y.1 = 2 := congrArg Subtype.val
      (hYwalk y ⟨2, by simp [Y]⟩ (SimpleGraph.ConnectedComponent.exact hcy))
    rw [Finset.mem_singleton.mp x.2, hy2] at hadj
    simp [G] at hadj

/-- **Lemma 11 (core packing, `main.tex:311-317`)**: From any reducible pair
`(X, Y)` with `ℓ ≥ 1`, there exist pairwise disjoint connected vertex sets `C u ⊆ X ∪ Y` indexed
by `u : X` of size `≥ ℓ + 1` built from `u.1` and disjoint components of `G[Y]` adjacent to `u.1`.
-/
theorem reduciblePair_connected_packing [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X Y : Finset V} (hred : IsReduciblePair G ℓ X Y) :
    ∃ (assigned : X → Finset (G.induce (Y : Set V)).ConnectedComponent),
      (Pairwise fun u₁ u₂ : X => Disjoint (assigned u₁) (assigned u₂)) ∧
      (∀ u : X, ∀ c ∈ assigned u, (componentQuotientGraph G X Y).Adj (.inl u) (.inr c)) ∧
      (∀ u : X, let Cu : Finset V :=
          insert u.1 ((assigned u).biUnion (compVertices G (Y : Set V)))
        Cu ⊆ X ∪ Y ∧ IsConnectedSubset G Cu ∧ ℓ + 1 ≤ Cu.card) := by
  classical
  have := Fintype.ofFinite (G.induce (Y : Set V)).ConnectedComponent
  obtain ⟨hXne, hXYdisj, -, hcomp_le, f, hf⟩ := isReduciblePair_iff.mp hred
  obtain ⟨h, hunspl, hstrict⟩ := exists_wStrict_unsplitting_of_weightedQExpansion
    (W := ℓ) (q := 2 * ℓ - 1) hXne.coe_sort hcomp_le (by omega) hf
  obtain ⟨hwe, -⟩ := isWStrictWeightedQExpansion_iff.mp hstrict
  obtain ⟨hedge, hcap, hdem⟩ := isWeightedQExpansion_iff.mp hwe
  let assigned : X → Finset (G.induce (Y : Set V)).ConnectedComponent :=
    fun u => Finset.univ.filter fun c => 0 < h u c
  have hass_adj : ∀ u : X, ∀ c ∈ assigned u, (componentQuotientGraph G X Y).Adj (.inl u) (.inr c) :=
    fun u c hc => hedge.adj_of_pos (Finset.mem_filter.mp hc).2
  refine ⟨assigned, ?_, hass_adj, ?_⟩
  · intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact hne (isUnsplitting_iff.mp hunspl c u₁ u₂
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  · intro u
    dsimp only
    set Cu := insert u.1 ((assigned u).biUnion (compVertices G (Y : Set V)))
    have hCu_sub : Cu ⊆ X ∪ Y := fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact Finset.mem_union_left _ u.2
      · obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp hv'
        exact Finset.mem_union_right _ (compVertices_subset c hvc)
    have hu_not_bi : u.1 ∉ (assigned u).biUnion (compVertices G (Y : Set V)) := fun hmem => by
      obtain ⟨c, -, huc⟩ := Finset.mem_biUnion.mp hmem
      exact Finset.disjoint_left.mp hXYdisj u.2 (compVertices_subset c huc)
    have hCu_card : ℓ + 1 ≤ Cu.card := by
      rw [Finset.card_insert_of_notMem hu_not_bi,
        Finset.card_biUnion (fun c₁ _ c₂ _ hne => compVertices_pairwise_disjoint G (Y : Set V) hne)]
      have hdem_u : 2 * ℓ - 1 - (ℓ - 1) ≤ ∑ c, h u c := satisfiesDemand_iff.mp hdem u
      have hsum_eq : ∑ c, h u c = ∑ c ∈ assigned u, h u c := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
        simp only [assigned, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          Nat.le_zero] at hc
        exact hc
      have hle_wt : ∑ c ∈ assigned u, h u c ≤
          ∑ c ∈ assigned u, (compVertices G (Y : Set V) c).card :=
        Finset.sum_le_sum fun c _ => by
          rw [compVertices_card_eq_ncard, ← componentWeight_eq]
          exact (Finset.single_le_sum (fun x _ => Nat.zero_le (h x c)) (Finset.mem_univ u)).trans
            (satisfiesCapacity_iff.mp hcap c)
      omega
    exact ⟨hCu_sub, starComp_connected u (assigned u) (hass_adj u), hCu_card⟩

/-- **Lemma 11 (strict packing, `\label{pack}` part (iv), `main.tex:311-317`)**: If `(X, Y)` is a
*strict* reducible pair, the packing of `reduciblePair_connected_packing` additionally has some
`u₀ : X` with `2 * ℓ + 1 ≤ (C u₀).card`. -/
theorem strictReduciblePair_connected_packing [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X Y : Finset V} (hsred : IsStrictReduciblePair G ℓ X Y) :
    ∃ (assigned : X → Finset (G.induce (Y : Set V)).ConnectedComponent) (u₀ : X),
      (Pairwise fun u₁ u₂ : X => Disjoint (assigned u₁) (assigned u₂)) ∧
      (∀ u : X, ∀ c ∈ assigned u, (componentQuotientGraph G X Y).Adj (.inl u) (.inr c)) ∧
      (∀ u : X, let Cu : Finset V :=
          insert u.1 ((assigned u).biUnion (compVertices G (Y : Set V)))
        Cu ⊆ X ∪ Y ∧ IsConnectedSubset G Cu ∧ ℓ + 1 ≤ Cu.card) ∧
      2 * ℓ + 1 ≤ (insert u₀.1 ((assigned u₀).biUnion (compVertices G (Y : Set V)))).card := by
  classical
  have := Fintype.ofFinite (G.induce (Y : Set V)).ConnectedComponent
  obtain ⟨-, hXYdisj, -, hcomp_le, f, hf⟩ := isStrictReduciblePair_iff.mp hsred
  obtain ⟨h, u₀, hunspl, hwe, hu₀_ge⟩ :=
    exists_strict_unsplitting_of_strictWeightedQExpansion (W := ℓ) hcomp_le hf
  obtain ⟨hedge, hcap, hdem⟩ := isWeightedQExpansion_iff.mp hwe
  let assigned : X → Finset (G.induce (Y : Set V)).ConnectedComponent :=
    fun u => Finset.univ.filter fun c => 0 < h u c
  have hass_adj : ∀ u : X, ∀ c ∈ assigned u, (componentQuotientGraph G X Y).Adj (.inl u) (.inr c) :=
    fun u c hc => hedge.adj_of_pos (Finset.mem_filter.mp hc).2
  have hsum_le_card : ∀ u : X,
      ∑ c, h u c ≤ ((assigned u).biUnion (compVertices G (Y : Set V))).card := fun u => by
    rw [Finset.card_biUnion (fun c₁ _ c₂ _ hne => compVertices_pairwise_disjoint G (Y : Set V) hne)]
    have hsum_eq : ∑ c, h u c = ∑ c ∈ assigned u, h u c := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      simp only [assigned, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hc
      exact hc
    rw [hsum_eq]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [compVertices_card_eq_ncard, ← componentWeight_eq]
    exact (Finset.single_le_sum (fun x _ => Nat.zero_le (h x c)) (Finset.mem_univ u)).trans
      (satisfiesCapacity_iff.mp hcap c)
  have hu_not_bi : ∀ u : X, u.1 ∉ (assigned u).biUnion (compVertices G (Y : Set V)) :=
    fun u hmem => by
      obtain ⟨c, -, huc⟩ := Finset.mem_biUnion.mp hmem
      exact Finset.disjoint_left.mp hXYdisj u.2 (compVertices_subset c huc)
  refine ⟨assigned, u₀, ?_, hass_adj, ?_, ?_⟩
  · intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact hne (isUnsplitting_iff.mp hunspl c u₁ u₂
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  · intro u
    dsimp only
    set Cu := insert u.1 ((assigned u).biUnion (compVertices G (Y : Set V)))
    have hCu_sub : Cu ⊆ X ∪ Y := fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact Finset.mem_union_left _ u.2
      · obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp hv'
        exact Finset.mem_union_right _ (compVertices_subset c hvc)
    have hCu_card : ℓ + 1 ≤ Cu.card := by
      rw [Finset.card_insert_of_notMem (hu_not_bi u)]
      have := satisfiesDemand_iff.mp hdem u
      have := hsum_le_card u
      omega
    exact ⟨hCu_sub, starComp_connected u (assigned u) (hass_adj u), hCu_card⟩
  · rw [Finset.card_insert_of_notMem (hu_not_bi u₀)]
    rw [finsum_eq_sum_of_fintype] at hu₀_ge
    have := hsum_le_card u₀
    omega

/-- **Lemma 11 (repaired exact partition, `main.tex:311-317`)**: If `(X, Y)` is a
reducible pair with `ℓ ≥ 1` and every component of `G[Y]` has at least one neighbor in `X`
(`NoRightIsolated (componentQuotientGraph G X Y)`), then `X ∪ Y` partitions into connected sets
`C u` (`u : X`) satisfying properties (i)–(iii) of Lemma 11. -/
theorem reduciblePair_partition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X Y : Finset V} (hred : IsReduciblePair G ℓ X Y)
    (hnoiso : NoRightIsolated (componentQuotientGraph G X Y)) :
    ∃ C : X → Finset V,
      (Finset.univ.biUnion C = X ∪ Y) ∧
      (Pairwise fun u₁ u₂ : X => Disjoint (C u₁) (C u₂)) ∧
      (∀ u₁ u₂ : X, u₁.1 ∈ C u₂ ↔ u₁ = u₂) ∧
      (∀ u : X, ℓ + 1 ≤ (C u).card ∧ IsConnectedSubset G (C u)) ∧
      (∀ c : (G.induce (Y : Set V)).ConnectedComponent,
        ∃! u : X, compVertices G (Y : Set V) c ⊆ C u ∧
          (componentQuotientGraph G X Y).Adj (.inl u) (.inr c)) := by
  classical
  have := Fintype.ofFinite (G.induce (Y : Set V)).ConnectedComponent
  obtain ⟨-, hXYdisj, -, -, -⟩ := isReduciblePair_iff.mp hred
  obtain ⟨assigned, hass_disj, hass_adj, hCu_props⟩ := reduciblePair_connected_packing hℓ hred
  let owner : (G.induce (Y : Set V)).ConnectedComponent → X := fun c =>
    if h : ∃ u : X, c ∈ assigned u then Classical.choose h
    else Classical.choose (noRightIsolated_iff.mp hnoiso c)
  have howner_adj : ∀ c, (componentQuotientGraph G X Y).Adj (.inl (owner c)) (.inr c) := fun c => by
    simp only [owner]
    split_ifs with h
    · exact hass_adj _ c (Classical.choose_spec h)
    · exact Classical.choose_spec (noRightIsolated_iff.mp hnoiso c)
  have howner_of_assigned : ∀ u c, c ∈ assigned u → owner c = u := fun u c hc => by
    have hex : ∃ u' : X, c ∈ assigned u' := ⟨u, hc⟩
    simp only [owner, hex, ↓reduceDIte]
    by_contra hne
    exact Finset.disjoint_left.mp (hass_disj hne) (Classical.choose_spec hex) hc
  let fullAssigned : X → Finset (G.induce (Y : Set V)).ConnectedComponent :=
    fun u => Finset.univ.filter fun c => owner c = u
  let C : X → Finset V :=
    fun u => insert u.1 ((fullAssigned u).biUnion (compVertices G (Y : Set V)))
  have hdisjC : Pairwise fun u₁ u₂ : X => Disjoint (C u₁) (C u₂) := by
    intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_insert.mp hv1 with rfl | hv1'
    · rcases Finset.mem_insert.mp hv2 with h | hv2'
      · exact hne (Subtype.ext h)
      · obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp hv2'
        exact Finset.disjoint_left.mp hXYdisj u₁.2 (compVertices_subset c hvc)
    · rcases Finset.mem_insert.mp hv2 with h | hv2'
      · obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp hv1'
        exact Finset.disjoint_left.mp hXYdisj u₂.2 (h ▸ compVertices_subset c hvc)
      · obtain ⟨c₁, hc₁, hvc₁⟩ := Finset.mem_biUnion.mp hv1'
        obtain ⟨c₂, hc₂, hvc₂⟩ := Finset.mem_biUnion.mp hv2'
        have hceq : c₁ = c₂ := by
          by_contra hcne
          exact Finset.disjoint_left.mp (compVertices_pairwise_disjoint G (Y : Set V) hcne)
            hvc₁ hvc₂
        subst hceq
        exact hne ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2)
  refine ⟨C, ?_, hdisjC, ?_, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨u, hu⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Or.inl u.2
      · obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp hu'
        exact Or.inr (compVertices_subset c hvc)
    · rintro (hvX | hvY)
      · exact ⟨⟨v, hvX⟩, Finset.mem_insert_self _ _⟩
      · let c := (G.induce (Y : Set V)).connectedComponentMk ⟨v, hvY⟩
        exact ⟨owner c, Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            mem_compVertices.mpr ⟨hvY, rfl⟩⟩)⟩
  · intro u₁ u₂
    constructor
    · intro h
      by_contra hne
      exact Finset.disjoint_left.mp (hdisjC hne) (Finset.mem_insert_self _ _) h
    · intro h
      exact h ▸ Finset.mem_insert_self _ _
  · intro u
    have hsub : assigned u ⊆ fullAssigned u := fun c hc =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, howner_of_assigned u c hc⟩
    have hsubC : insert u.1 ((assigned u).biUnion (compVertices G (Y : Set V))) ⊆ C u :=
      Finset.insert_subset_insert _ (Finset.biUnion_subset_biUnion_of_subset_left _ hsub)
    refine ⟨(hCu_props u).2.2.trans (Finset.card_le_card hsubC),
      starComp_connected u (fullAssigned u) fun c hc =>
        (Finset.mem_filter.mp hc).2 ▸ howner_adj c⟩
  · intro c
    refine ⟨owner c, ⟨fun v hv => Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hv⟩),
      howner_adj c⟩, fun u ⟨hsub, _⟩ => ?_⟩
    obtain ⟨v, hv⟩ := compVertices_nonempty G (Y : Set V) c
    have hv_owner : v ∈ C (owner c) := Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hv⟩)
    by_contra hne
    exact Finset.disjoint_left.mp (hdisjC hne) (hsub hv) hv_owner

/-- **Lemma 12 (`\label{X}`, `main.tex:319-324`)**: If `(X, Y)` is a reducible pair and `(G, k)` is
a YES-instance for $\ell$-COC (`ℓ ≥ 1`), then there exists an $\ell$-COC solution `S` of size at
most `k` such that `X ⊆ S` and `Disjoint S Y`. -/
theorem exists_cocSolution_containing_reduciblePair [Fintype V] {G : SimpleGraph V}
    {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) {X Y : Finset V} (hred : IsReduciblePair G ℓ X Y)
    (hyes : IsCOCYesInstance G ℓ k) :
    ∃ S : Finset V, S.card ≤ k ∧ IsCOCSolution G ℓ S ∧ X ⊆ S ∧ Disjoint S Y := by
  classical
  obtain ⟨S', hS'card, hS'sol⟩ := isCOCYesInstance_iff.mp hyes
  obtain ⟨-, hXYdisj, hYclosed, hYcomp_le, -⟩ := isReduciblePair_iff.mp hred
  obtain ⟨assigned, hass_disj, -, hCu_props⟩ := reduciblePair_connected_packing hℓ hred
  let C : X → Finset V := fun u => insert u.1 ((assigned u).biUnion (compVertices G (Y : Set V)))
  have hC_disj : Pairwise fun u₁ u₂ : X => Disjoint (C u₁) (C u₂) := by
    intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · rcases Finset.mem_insert.mp h2 with h | h2'
      · exact hne (Subtype.ext h)
      · obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp h2'
        exact Finset.disjoint_left.mp hXYdisj u₁.2 (compVertices_subset c hvc)
    · rcases Finset.mem_insert.mp h2 with h | h2'
      · obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp h1'
        exact Finset.disjoint_left.mp hXYdisj u₂.2 (h ▸ compVertices_subset c hvc)
      · obtain ⟨c₁, hc₁, hvc₁⟩ := Finset.mem_biUnion.mp h1'
        obtain ⟨c₂, hc₂, hvc₂⟩ := Finset.mem_biUnion.mp h2'
        have hceq : c₁ = c₂ := by
          by_contra hcne
          exact Finset.disjoint_left.mp (compVertices_pairwise_disjoint G (Y : Set V) hcne)
            hvc₁ hvc₂
        subst hceq
        exact Finset.disjoint_left.mp (hass_disj hne) hc₁ hc₂
  have hhit_C : ∀ u : X, ∃ w ∈ S' ∩ (X ∪ Y), w ∈ C u := by
    intro u
    obtain ⟨hsub, hconn, hcard⟩ := hCu_props u
    obtain ⟨K, hKsub, hKcard, hKconn⟩ := exists_connectedSubset_card_eq hconn (by omega) hcard
    obtain ⟨w, hwK, hwS'⟩ := (isCOCSolution_iff_hits_connected.mp hS'sol) K hKcard hKconn
    exact ⟨w, Finset.mem_inter.mpr ⟨hwS', hsub (hKsub hwK)⟩, hKsub hwK⟩
  have hX_le_inter : X.card ≤ (S' ∩ (X ∪ Y)).card := by
    rw [← Fintype.card_coe, ← Finset.card_univ]
    let pick : X → V := fun u => Classical.choose (hhit_C u)
    have hpick_mem : ∀ u, pick u ∈ S' ∩ (X ∪ Y) := fun u => (Classical.choose_spec (hhit_C u)).1
    have hpick_C : ∀ u, pick u ∈ C u := fun u => (Classical.choose_spec (hhit_C u)).2
    exact Finset.card_le_card_of_injOn pick (fun u _ => hpick_mem u) fun u₁ _ u₂ _ heq => by
      by_contra hne
      exact Finset.disjoint_left.mp (hC_disj hne) (hpick_C u₁) (heq ▸ hpick_C u₂)
  let S : Finset V := (S' \ (X ∪ Y)) ∪ X
  have hScard : S.card ≤ k := by
    have hdisj : Disjoint (S' \ (X ∪ Y)) X :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ h2)
    have hsdiff := Finset.card_sdiff_add_card_inter S' (X ∪ Y)
    rw [Finset.card_union_of_disjoint hdisj]
    omega
  refine ⟨S, hScard, ?_, Finset.subset_union_right, ?_⟩
  · rw [isCOCSolution_iff_hits_connected] at hS'sol ⊢
    intro K hKcard hKconn
    by_cases hKX : ∃ x ∈ K, x ∈ X
    · obtain ⟨v, hvK, hvX⟩ := hKX
      exact ⟨v, hvK, Finset.mem_union_right _ hvX⟩
    · have hKY : ¬ ∃ y ∈ K, y ∈ Y := fun h =>
        hKX (connectedSubset_intersects_left hYclosed hYcomp_le hKcard hKconn h)
      obtain ⟨v, hvK, hvS'⟩ := hS'sol K hKcard hKconn
      have hvnotXY : v ∉ X ∪ Y := fun hmem => by
        rcases Finset.mem_union.mp hmem with hvX | hvY
        · exact hKX ⟨v, hvK, hvX⟩
        · exact hKY ⟨v, hvK, hvY⟩
      exact ⟨v, hvK, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvS', hvnotXY⟩)⟩
  · rw [Finset.disjoint_left]
    intro v hvS hvY
    rcases Finset.mem_union.mp hvS with h | hvX
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hvY)
    · exact Finset.disjoint_left.mp hXYdisj hvX hvY

/-- **Safeness of reducible-pair reduction**: For any reducible pair `(X, Y)` (`ℓ ≥ 1`),
`(G, k)` is a YES-instance of $\ell$-COC iff `|X| ≤ k` and `(G - (X ∪ Y), k - |X|)` is a
YES-instance of $\ell$-COC. -/
theorem cocYesInstance_iff_delete_reduciblePair [Fintype V] {G : SimpleGraph V}
    {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) {X Y : Finset V} (hred : IsReduciblePair G ℓ X Y) :
    IsCOCYesInstance G ℓ k ↔
      X.card ≤ k ∧
      IsCOCYesInstance (G.induce ({v : V | v ∉ X ∧ v ∉ Y})) ℓ (k - X.card) := by
  classical
  obtain ⟨-, hXYdisj, hYclosed, hYcomp_le, -⟩ := isReduciblePair_iff.mp hred
  constructor
  · intro hyes
    obtain ⟨S, hScard, hSsol, hXS, hSYdisj⟩ :=
      exists_cocSolution_containing_reduciblePair hℓ hred hyes
    have hXk : X.card ≤ k := (Finset.card_le_card hXS).trans hScard
    refine ⟨hXk, ?_⟩
    let S' : Finset {v : V | v ∉ X ∧ v ∉ Y} := Finset.univ.filter fun u => u.1 ∈ S
    have hS'card : S'.card ≤ k - X.card := by
      have himg : S'.image Subtype.val ⊆ S \ X := fun v hv => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).2, u.2.1⟩
      have hcard_img := Finset.card_image_of_injective S' Subtype.val_injective
      have hsdiff := Finset.card_sdiff_of_subset hXS
      have hle := Finset.card_le_card himg
      omega
    refine isCOCYesInstance_iff.mpr ⟨S', hS'card, ?_⟩
    rw [isCOCSolution_iff_hits_connected] at hSsol ⊢
    intro C hCcard hCconn
    let C₀ : Finset V := C.image Subtype.val
    have hC₀card : C₀.card = ℓ + 1 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hCcard]
    have hC₀conn : IsConnectedSubset G C₀ := by
      rw [isConnectedSubset_iff] at hCconn ⊢
      have : Nonempty (C₀ : Set V) := (Finset.card_pos.mp (by omega : 0 < C₀.card)).coe_sort
      refine ⟨fun x y => ?_⟩
      obtain ⟨x', hx', hxv⟩ := Finset.mem_image.mp x.2
      obtain ⟨y', hy', hyv⟩ := Finset.mem_image.mp y.2
      let hom : ((G.induce ({v : V | v ∉ X ∧ v ∉ Y})).induce (C : Set _)) →g
          (G.induce (C₀ : Set V)) :=
        ⟨fun u => ⟨u.1.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩, fun h => h⟩
      have hrm := (hCconn.preconnected ⟨x', hx'⟩ ⟨y', hy'⟩).map hom
      rwa [show hom ⟨x', hx'⟩ = x from Subtype.ext hxv,
        show hom ⟨y', hy'⟩ = y from Subtype.ext hyv] at hrm
    obtain ⟨v, hvC₀, hvS⟩ := hSsol C₀ hC₀card hC₀conn
    obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hvC₀
    exact ⟨u, huC, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvS⟩⟩
  · rintro ⟨hXk, hyes'⟩
    obtain ⟨S', hS'card, hS'sol⟩ := isCOCYesInstance_iff.mp hyes'
    let S : Finset V := S'.image Subtype.val ∪ X
    have hScard : S.card ≤ k := by
      dsimp only [S]
      have := Finset.card_union_le (S'.image Subtype.val) X
      have := Finset.card_image_le (s := S') (f := Subtype.val)
      omega
    refine isCOCYesInstance_iff.mpr ⟨S, hScard, ?_⟩
    rw [isCOCSolution_iff_hits_connected] at hS'sol ⊢
    intro C hCcard hCconn
    by_cases hCX : ∃ x ∈ C, x ∈ X
    · obtain ⟨v, hvC, hvX⟩ := hCX
      exact ⟨v, hvC, Finset.mem_union_right _ hvX⟩
    · have hCY : ¬ ∃ y ∈ C, y ∈ Y := fun h =>
        hCX (connectedSubset_intersects_left hYclosed hYcomp_le hCcard hCconn h)
      have hC_out : ∀ v ∈ C, v ∉ X ∧ v ∉ Y := fun v hv =>
        ⟨fun hvX => hCX ⟨v, hv, hvX⟩, fun hvY => hCY ⟨v, hv, hvY⟩⟩
      let C' : Finset {v : V | v ∉ X ∧ v ∉ Y} := C.attach.image fun u => ⟨u.1, hC_out u.1 u.2⟩
      have hC'card : C'.card = ℓ + 1 := by
        rw [Finset.card_image_of_injective, Finset.card_attach, hCcard]
        intro a b h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
      have hC'conn : IsConnectedSubset (G.induce ({v : V | v ∉ X ∧ v ∉ Y})) C' := by
        rw [isConnectedSubset_iff] at hCconn ⊢
        have : Nonempty (C' : Set {v : V | v ∉ X ∧ v ∉ Y}) :=
          (Finset.card_pos.mp (by omega : 0 < C'.card)).coe_sort
        refine ⟨fun x y => ?_⟩
        obtain ⟨x₀, _, hxv⟩ := Finset.mem_image.mp x.2
        obtain ⟨y₀, _, hyv⟩ := Finset.mem_image.mp y.2
        let hom : (G.induce (C : Set V)) →g
            ((G.induce ({v : V | v ∉ X ∧ v ∉ Y})).induce (C' : Set _)) :=
          ⟨fun u => ⟨⟨u.1, hC_out u.1 u.2⟩,
            Finset.mem_image.mpr ⟨u, Finset.mem_attach _ _, rfl⟩⟩, fun h => h⟩
        have hrm := (hCconn.preconnected x₀ y₀).map hom
        rwa [show hom x₀ = x from Subtype.ext hxv, show hom y₀ = y from Subtype.ext hyv] at hrm
      obtain ⟨u, huC', huS'⟩ := hS'sol C' hC'card hC'conn
      obtain ⟨w, _, hwu⟩ := Finset.mem_image.mp huC'
      exact ⟨u.1, (congrArg Subtype.val hwu) ▸ w.2,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, huS', rfl⟩)⟩

end ReduciblePairs

end Papers.arxiv_1610_04711
