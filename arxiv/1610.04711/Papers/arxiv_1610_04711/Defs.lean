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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card

/-!
# Core Definitions for $\ell$-Component Order Connectivity and Weighted Expansion

This module defines the graph-theoretic and linear-programming notions from Kumar and Lokshtanov,
*A $2\ell k$ Kernel for $\ell$-Component Order Connectivity* (`arXiv:1610.04711`):

- Bipartite graphs on `A ⊕ B`, edge weights, capacity and demand constraints, unsplitting
  allocations, and the non-zero-weight support graph $G_f$ (Section 3).
- Unweighted $q$-expansions, twin graphs $T_{AB}$, and weighted / $W$-strict / strict
  $q$-expansions (Section 4).
- $\ell$-Component Order Connectivity ($\ell$-COC) solutions, component quotient bipartite graphs
  $\tilde{G}_{XY}$, (strict, minimal) reducible pairs, and the $\ell$-COC linear programming
  relaxation (Sections 1 and 5).
-/

public section

namespace Papers.arxiv_1610_04711

section Bipartite

variable {A B : Type*}

/-- A `SimpleGraph (A ⊕ B)` respects the bipartition `(A, B)` if it has no edges inside `A` and
no edges inside `B`. -/
def IsBipartiteOn (G : SimpleGraph (A ⊕ B)) : Prop :=
  (∀ a₁ a₂, ¬ G.Adj (.inl a₁) (.inl a₂)) ∧ (∀ b₁ b₂, ¬ G.Adj (.inr b₁) (.inr b₂))

theorem IsBipartiteOn.not_adj_inl {G : SimpleGraph (A ⊕ B)} (h : IsBipartiteOn G) (a₁ a₂ : A) :
    ¬ G.Adj (.inl a₁) (.inl a₂) := h.1 a₁ a₂

theorem IsBipartiteOn.not_adj_inr {G : SimpleGraph (A ⊕ B)} (h : IsBipartiteOn G) (b₁ b₂ : B) :
    ¬ G.Adj (.inr b₁) (.inr b₂) := h.2 b₁ b₂

theorem isBipartiteOn_iff {G : SimpleGraph (A ⊕ B)} :
    IsBipartiteOn G ↔
      (∀ a₁ a₂, ¬ G.Adj (.inl a₁) (.inl a₂)) ∧ (∀ b₁ b₂, ¬ G.Adj (.inr b₁) (.inr b₂)) := Iff.rfl

/-- Construct a bipartite `SimpleGraph (A ⊕ B)` from a cross-part adjacency relation
`E : A → B → Prop`. -/
@[expose] def bipartiteOfRel (E : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inr b => E a b
    | .inr b, .inl a => E a b
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

theorem isBipartiteOn_bipartiteOfRel (E : A → B → Prop) :
    IsBipartiteOn (bipartiteOfRel E) :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

@[simp]
theorem bipartiteOfRel_adj_inl_inr (E : A → B → Prop) (a : A) (b : B) :
    (bipartiteOfRel E).Adj (.inl a) (.inr b) ↔ E a b := Iff.rfl

@[simp]
theorem bipartiteOfRel_adj_inr_inl (E : A → B → Prop) (b : B) (a : A) :
    (bipartiteOfRel E).Adj (.inr b) (.inl a) ↔ E a b := Iff.rfl

@[simp]
theorem bipartiteOfRel_adj_inl_inl (E : A → B → Prop) (a₁ a₂ : A) :
    ¬ (bipartiteOfRel E).Adj (.inl a₁) (.inl a₂) := id

@[simp]
theorem bipartiteOfRel_adj_inr_inr (E : A → B → Prop) (b₁ b₂ : B) :
    ¬ (bipartiteOfRel E).Adj (.inr b₁) (.inr b₂) := id

instance instDecidableRelBipartiteOfRelAdj {E : A → B → Prop} [∀ a b, Decidable (E a b)] :
    DecidableRel (bipartiteOfRel E).Adj
  | .inl a, .inr b => inferInstanceAs (Decidable (E a b))
  | .inr b, .inl a => inferInstanceAs (Decidable (E a b))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- Restrict a bipartite graph on `A ⊕ B` to subsets `X ⊆ A` and `Y ⊆ B`. -/
@[expose] def bipartiteRestrict (G : SimpleGraph (A ⊕ B)) (X : Finset A) (Y : Finset B) :
    SimpleGraph (X ⊕ Y) :=
  bipartiteOfRel fun x y => G.Adj (.inl x.1) (.inr y.1)

theorem isBipartiteOn_bipartiteRestrict (G : SimpleGraph (A ⊕ B)) (X : Finset A) (Y : Finset B) :
    IsBipartiteOn (bipartiteRestrict G X Y) :=
  isBipartiteOn_bipartiteOfRel _

theorem bipartiteRestrict_adj_inl_inr (G : SimpleGraph (A ⊕ B)) (X : Finset A) (Y : Finset B)
    (x : X) (y : Y) :
    (bipartiteRestrict G X Y).Adj (.inl x) (.inr y) ↔ G.Adj (.inl x.1) (.inr y.1) := Iff.rfl

theorem bipartiteRestrict_adj_inr_inl (G : SimpleGraph (A ⊕ B)) (X : Finset A) (Y : Finset B)
    (y : Y) (x : X) :
    (bipartiteRestrict G X Y).Adj (.inr y) (.inl x) ↔ G.Adj (.inl x.1) (.inr y.1) := Iff.rfl

theorem bipartiteRestrict_adj_inl_inl (G : SimpleGraph (A ⊕ B)) (X : Finset A) (Y : Finset B)
    (x₁ x₂ : X) :
    ¬ (bipartiteRestrict G X Y).Adj (.inl x₁) (.inl x₂) := id

theorem bipartiteRestrict_adj_inr_inr (G : SimpleGraph (A ⊕ B)) (X : Finset A) (Y : Finset B)
    (y₁ y₂ : Y) :
    ¬ (bipartiteRestrict G X Y).Adj (.inr y₁) (.inr y₂) := id

/-- The neighbors in `B` of a subset `X ⊆ A` in a bipartite graph on `A ⊕ B`. -/
noncomputable def rightNeighbors [Fintype B] (G : SimpleGraph (A ⊕ B)) (X : Finset A) :
    Finset B := by
  classical
  exact Finset.univ.filter fun b => ∃ a ∈ X, G.Adj (.inl a) (.inr b)

/-- The neighbors in `A` of a subset `Y ⊆ B` in a bipartite graph on `A ⊕ B`. -/
noncomputable def leftNeighbors [Fintype A] (G : SimpleGraph (A ⊕ B)) (Y : Finset B) :
    Finset A := by
  classical
  exact Finset.univ.filter fun a => ∃ b ∈ Y, G.Adj (.inl a) (.inr b)

theorem mem_rightNeighbors [Fintype B] {G : SimpleGraph (A ⊕ B)} {X : Finset A} {b : B} :
    b ∈ rightNeighbors G X ↔ ∃ a ∈ X, G.Adj (.inl a) (.inr b) := by
  classical
  simp [rightNeighbors]

theorem mem_leftNeighbors [Fintype A] {G : SimpleGraph (A ⊕ B)} {Y : Finset B} {a : A} :
    a ∈ leftNeighbors G Y ↔ ∃ b ∈ Y, G.Adj (.inl a) (.inr b) := by
  classical
  simp [leftNeighbors]

theorem rightNeighbors_mono [Fintype B] {G : SimpleGraph (A ⊕ B)} {X₁ X₂ : Finset A}
    (h : X₁ ⊆ X₂) : rightNeighbors G X₁ ⊆ rightNeighbors G X₂ := by
  intro b hb
  obtain ⟨a, ha, hadj⟩ := mem_rightNeighbors.mp hb
  exact mem_rightNeighbors.mpr ⟨a, h ha, hadj⟩

theorem leftNeighbors_mono [Fintype A] {G : SimpleGraph (A ⊕ B)} {Y₁ Y₂ : Finset B}
    (h : Y₁ ⊆ Y₂) : leftNeighbors G Y₁ ⊆ leftNeighbors G Y₂ := by
  intro a ha
  obtain ⟨b, hb, hadj⟩ := mem_leftNeighbors.mp ha
  exact mem_leftNeighbors.mpr ⟨b, h hb, hadj⟩

/-- No vertex in `B` is isolated in a bipartite graph on `A ⊕ B`. -/
def NoRightIsolated (G : SimpleGraph (A ⊕ B)) : Prop :=
  ∀ b : B, ∃ a : A, G.Adj (.inl a) (.inr b)

theorem noRightIsolated_iff {G : SimpleGraph (A ⊕ B)} :
    NoRightIsolated G ↔ ∀ b : B, ∃ a : A, G.Adj (.inl a) (.inr b) := Iff.rfl

/-- An edge weight function `f : A → B → ℕ` on a bipartite graph `G` vanishes on non-edges. -/
def IsEdgeWeight (G : SimpleGraph (A ⊕ B)) (f : A → B → ℕ) : Prop :=
  ∀ a b, ¬ G.Adj (.inl a) (.inr b) → f a b = 0

theorem isEdgeWeight_iff {G : SimpleGraph (A ⊕ B)} {f : A → B → ℕ} :
    IsEdgeWeight G f ↔ ∀ a b, ¬ G.Adj (.inl a) (.inr b) → f a b = 0 := Iff.rfl

theorem IsEdgeWeight.adj_of_pos {G : SimpleGraph (A ⊕ B)} {f : A → B → ℕ}
    (hf : IsEdgeWeight G f) {a : A} {b : B} (hpos : 0 < f a b) : G.Adj (.inl a) (.inr b) := by
  by_contra hna
  have := hf a b hna
  omega

/-- Capacity constraint: every item `b ∈ B` allocates at most `w_b b` in total. -/
def SatisfiesCapacity (w_b : B → ℕ) (f : A → B → ℕ) : Prop :=
  ∀ b : B, ∑ᶠ a : A, f a b ≤ w_b b

/-- Demand constraint: every customer `a ∈ A` receives at least `w_a a` in total. -/
def SatisfiesDemand (w_a : A → ℕ) (f : A → B → ℕ) : Prop :=
  ∀ a : A, w_a a ≤ ∑ᶠ b : B, f a b

theorem satisfiesCapacity_iff [Fintype A] {w_b : B → ℕ} {f : A → B → ℕ} :
    SatisfiesCapacity w_b f ↔ ∀ b : B, ∑ a : A, f a b ≤ w_b b := by
  simp [SatisfiesCapacity, finsum_eq_sum_of_fintype]

theorem satisfiesDemand_iff [Fintype B] {w_a : A → ℕ} {f : A → B → ℕ} :
    SatisfiesDemand w_a f ↔ ∀ a : A, w_a a ≤ ∑ b : B, f a b := by
  simp [SatisfiesDemand, finsum_eq_sum_of_fintype]

/-- Unsplitting allocation: every item `b ∈ B` has positive weight on at most one incident edge. -/
def IsUnsplitting (f : A → B → ℕ) : Prop :=
  ∀ b a₁ a₂, 0 < f a₁ b → 0 < f a₂ b → a₁ = a₂

theorem isUnsplitting_iff {f : A → B → ℕ} :
    IsUnsplitting f ↔ ∀ b a₁ a₂, 0 < f a₁ b → 0 < f a₂ b → a₁ = a₂ := Iff.rfl

/-- The subgraph $G_f = (V(G), \{uv \in E(G) \mid f(uv) > 0\})$ induced by the non-zero weight
edges. -/
@[expose] def supportGraph (f : A → B → ℕ) : SimpleGraph (A ⊕ B) :=
  bipartiteOfRel fun a b => 0 < f a b

theorem isBipartiteOn_supportGraph (f : A → B → ℕ) :
    IsBipartiteOn (supportGraph f) :=
  isBipartiteOn_bipartiteOfRel _

theorem supportGraph_adj_inl_inr (f : A → B → ℕ) (a : A) (b : B) :
    (supportGraph f).Adj (.inl a) (.inr b) ↔ 0 < f a b := Iff.rfl

theorem supportGraph_adj_inr_inl (f : A → B → ℕ) (b : B) (a : A) :
    (supportGraph f).Adj (.inr b) (.inl a) ↔ 0 < f a b := Iff.rfl

theorem supportGraph_adj_inl_inl (f : A → B → ℕ) (a₁ a₂ : A) :
    ¬ (supportGraph f).Adj (.inl a₁) (.inl a₂) := id

theorem supportGraph_adj_inr_inr (f : A → B → ℕ) (b₁ b₂ : B) :
    ¬ (supportGraph f).Adj (.inr b₁) (.inr b₂) := id

theorem supportGraph_le {G : SimpleGraph (A ⊕ B)} {f : A → B → ℕ} (hf : IsEdgeWeight G f) :
    supportGraph f ≤ G := by
  rintro (a | b) (a' | b') h
  · exact False.elim h
  · by_contra hna
    have h0 := hf a b' hna
    simp [supportGraph, h0] at h
  · by_contra hna
    have h0 := hf a' b (fun h' => hna h'.symm)
    simp [supportGraph, h0] at h
  · exact False.elim h

end Bipartite

section Expansion

variable {A B : Type*}

/-- Definition ($q$-expansion, Section 4): `A` has a $q$-expansion into `B` if there is a pairwise
disjoint family $\{V_a \subseteq N(a)\}_{a \in A}$ with $|V_a| \ge q$ for every $a \in A$. -/
def HasQExpansion (G : SimpleGraph (A ⊕ B)) (q : ℕ) : Prop :=
  ∃ V : A → Finset B,
    (∀ a, ∀ b ∈ V a, G.Adj (.inl a) (.inr b)) ∧
    (∀ a, q ≤ (V a).card) ∧
    Pairwise fun a₁ a₂ => Disjoint (V a₁) (V a₂)

theorem hasQExpansion_iff {G : SimpleGraph (A ⊕ B)} {q : ℕ} :
    HasQExpansion G q ↔
      ∃ V : A → Finset B,
        (∀ a, ∀ b ∈ V a, G.Adj (.inl a) (.inr b)) ∧
        (∀ a, q ≤ (V a).card) ∧
        Pairwise fun a₁ a₂ => Disjoint (V a₁) (V a₂) := Iff.rfl

/-- Definition (Twin graph $T_{AB}$, Section 4): replace each $v \in B$ by $w_b(v)$ twins
sharing the same neighborhood in `A`. -/
@[expose] def twinGraph (G : SimpleGraph (A ⊕ B)) (w_b : B → ℕ) :
    SimpleGraph (A ⊕ Σ b : B, Fin (w_b b)) :=
  bipartiteOfRel fun a p => G.Adj (.inl a) (.inr p.1)

theorem isBipartiteOn_twinGraph (G : SimpleGraph (A ⊕ B)) (w_b : B → ℕ) :
    IsBipartiteOn (twinGraph G w_b) :=
  isBipartiteOn_bipartiteOfRel _

theorem twinGraph_adj_inl_inr (G : SimpleGraph (A ⊕ B)) (w_b : B → ℕ)
    (a : A) (p : Σ b : B, Fin (w_b b)) :
    (twinGraph G w_b).Adj (.inl a) (.inr p) ↔ G.Adj (.inl a) (.inr p.1) := Iff.rfl

theorem twinGraph_adj_inr_inl (G : SimpleGraph (A ⊕ B)) (w_b : B → ℕ)
    (p : Σ b : B, Fin (w_b b)) (a : A) :
    (twinGraph G w_b).Adj (.inr p) (.inl a) ↔ G.Adj (.inl a) (.inr p.1) := Iff.rfl

/-- Definition (Weighted $q$-expansion, Section 4): an edge weight function satisfying capacity
`w_b` and constant demand `q`. -/
def IsWeightedQExpansion (G : SimpleGraph (A ⊕ B))
    (w_b : B → ℕ) (q : ℕ) (f : A → B → ℕ) : Prop :=
  IsEdgeWeight G f ∧ SatisfiesCapacity w_b f ∧ SatisfiesDemand (fun _ => q) f

theorem isWeightedQExpansion_iff {G : SimpleGraph (A ⊕ B)} {w_b : B → ℕ} {q : ℕ}
    {f : A → B → ℕ} :
    IsWeightedQExpansion G w_b q f ↔
      IsEdgeWeight G f ∧ SatisfiesCapacity w_b f ∧ SatisfiesDemand (fun _ => q) f := Iff.rfl

/-- Definition ($W$-strict weighted $q$-expansion, Section 4): a weighted $q$-expansion allocating
at least `q + W - 1` to at least one vertex `r ∈ A`. -/
def IsWStrictWeightedQExpansion (G : SimpleGraph (A ⊕ B))
    (w_b : B → ℕ) (W q : ℕ) (f : A → B → ℕ) : Prop :=
  IsWeightedQExpansion G w_b q f ∧ ∃ r : A, q + W - 1 ≤ ∑ᶠ b : B, f r b

theorem isWStrictWeightedQExpansion_iff {G : SimpleGraph (A ⊕ B)} {w_b : B → ℕ} {W q : ℕ}
    {f : A → B → ℕ} :
    IsWStrictWeightedQExpansion G w_b W q f ↔
      IsWeightedQExpansion G w_b q f ∧ ∃ r : A, q + W - 1 ≤ ∑ᶠ b : B, f r b := Iff.rfl

/-- Strict weighted $q$-expansion: a weighted $q$-expansion that strictly over-satisfies the demand
`q` (i.e., allocates at least `q + 1`) for at least one vertex `r ∈ A`. Note that the paper's
Section 4 text writes "$1$-strict" for this notion (which would evaluate to `q + 1 - 1 = q`), while
Lemmas 11 and 15 rely on allocating strictly more than `q`. -/
def IsStrictWeightedQExpansion (G : SimpleGraph (A ⊕ B))
    (w_b : B → ℕ) (q : ℕ) (f : A → B → ℕ) : Prop :=
  IsWeightedQExpansion G w_b q f ∧ ∃ r : A, q < ∑ᶠ b : B, f r b

theorem isStrictWeightedQExpansion_iff {G : SimpleGraph (A ⊕ B)} {w_b : B → ℕ} {q : ℕ}
    {f : A → B → ℕ} :
    IsStrictWeightedQExpansion G w_b q f ↔
      IsWeightedQExpansion G w_b q f ∧ ∃ r : A, q < ∑ᶠ b : B, f r b := Iff.rfl

end Expansion

section COC

variable {V : Type*}

/-- The open neighborhood $N(X) := (\bigcup_{u \in X} N(u)) \setminus X$ of a vertex subset. -/
noncomputable def openNbrs [Fintype V] (G : SimpleGraph V) (X : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => v ∉ X ∧ ∃ u ∈ X, G.Adj u v

theorem mem_openNbrs [Fintype V] {G : SimpleGraph V} {X : Finset V} {v : V} :
    v ∈ openNbrs G X ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v := by
  classical
  simp [openNbrs]

/-- A subset $S \subseteq V(G)$ is an $\ell$-COC solution if every connected component of $G - S$
has order at most $\ell$. -/
def IsCOCSolution (G : SimpleGraph V) (ℓ : ℕ) (S : Finset V) : Prop :=
  ∀ c : (G.induce ({v : V | v ∉ S})).ConnectedComponent, c.supp.ncard ≤ ℓ

theorem isCOCSolution_iff {G : SimpleGraph V} {ℓ : ℕ} {S : Finset V} :
    IsCOCSolution G ℓ S ↔
      ∀ c : (G.induce ({v : V | v ∉ S})).ConnectedComponent, c.supp.ncard ≤ ℓ := Iff.rfl

/-- $(G, k)$ is a YES-instance of $\ell$-COC if there exists an $\ell$-COC solution of size at most
$k$. -/
def IsCOCYesInstance (G : SimpleGraph V) (ℓ k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ IsCOCSolution G ℓ S

theorem isCOCYesInstance_iff {G : SimpleGraph V} {ℓ k : ℕ} :
    IsCOCYesInstance G ℓ k ↔ ∃ S : Finset V, S.card ≤ k ∧ IsCOCSolution G ℓ S := Iff.rfl

/-- Every connected component of $G$ has strictly more than $\ell$ vertices. -/
def NoSmallComponents (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∀ c : G.ConnectedComponent, ℓ < c.supp.ncard

theorem noSmallComponents_iff {G : SimpleGraph V} {ℓ : ℕ} :
    NoSmallComponents G ℓ ↔ ∀ c : G.ConnectedComponent, ℓ < c.supp.ncard := Iff.rfl

/-- Definition ($\tilde{G}_{XY}$, Section 5): the bipartite graph between `X` and the connected
components of $G[Y]$, with an edge $xc$ iff $x \in N_G(C)$. -/
@[expose] def componentQuotientGraph (G : SimpleGraph V) (X Y : Finset V) :
    SimpleGraph (X ⊕ (G.induce (Y : Set V)).ConnectedComponent) :=
  bipartiteOfRel fun x c =>
    ∃ y : (Y : Set V), (G.induce (Y : Set V)).connectedComponentMk y = c ∧ G.Adj x.1 y.1

theorem isBipartiteOn_componentQuotientGraph (G : SimpleGraph V) (X Y : Finset V) :
    IsBipartiteOn (componentQuotientGraph G X Y) :=
  isBipartiteOn_bipartiteOfRel _

theorem componentQuotientGraph_adj_inl_inr (G : SimpleGraph V) (X Y : Finset V)
    (x : X) (c : (G.induce (Y : Set V)).ConnectedComponent) :
    (componentQuotientGraph G X Y).Adj (.inl x) (.inr c) ↔
      ∃ y : (Y : Set V), (G.induce (Y : Set V)).connectedComponentMk y = c ∧ G.Adj x.1 y.1 :=
  Iff.rfl

/-- The weight $w(c) = |C|$ of a connected component $C$ of $G[Y]$. -/
noncomputable def componentWeight (G : SimpleGraph V) (Y : Finset V)
    (c : (G.induce (Y : Set V)).ConnectedComponent) : ℕ :=
  c.supp.ncard

theorem componentWeight_eq (G : SimpleGraph V) (Y : Finset V)
    (c : (G.induce (Y : Set V)).ConnectedComponent) :
    componentWeight G Y c = c.supp.ncard := by rfl

/-- Definition (Reducible pair, Section 5): a nonempty set `X` disjoint from `Y` with
$N(Y) \subseteq X$, every component of $G[Y]$ of size at most $\ell$, and a weighted
$(2\ell - 1)$-expansion in $\tilde{G}_{XY}$. -/
def IsReduciblePair [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) (X Y : Finset V) : Prop :=
  X.Nonempty ∧
  Disjoint X Y ∧
  openNbrs G Y ⊆ X ∧
  (∀ c : (G.induce (Y : Set V)).ConnectedComponent, componentWeight G Y c ≤ ℓ) ∧
  ∃ f, IsWeightedQExpansion (componentQuotientGraph G X Y) (componentWeight G Y) (2 * ℓ - 1) f

theorem isReduciblePair_iff [Fintype V] {G : SimpleGraph V} {ℓ : ℕ} {X Y : Finset V} :
    IsReduciblePair G ℓ X Y ↔
      X.Nonempty ∧ Disjoint X Y ∧ openNbrs G Y ⊆ X ∧
      (∀ c : (G.induce (Y : Set V)).ConnectedComponent, componentWeight G Y c ≤ ℓ) ∧
      ∃ f, IsWeightedQExpansion (componentQuotientGraph G X Y)
        (componentWeight G Y) (2 * ℓ - 1) f := Iff.rfl

/-- Definition (Strict reducible pair, Section 5): a reducible pair admitting a strict weighted
$(2\ell - 1)$-expansion in $\tilde{G}_{XY}$. -/
def IsStrictReduciblePair [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) (X Y : Finset V) : Prop :=
  X.Nonempty ∧
  Disjoint X Y ∧
  openNbrs G Y ⊆ X ∧
  (∀ c : (G.induce (Y : Set V)).ConnectedComponent, componentWeight G Y c ≤ ℓ) ∧
  ∃ f, IsStrictWeightedQExpansion (componentQuotientGraph G X Y)
    (componentWeight G Y) (2 * ℓ - 1) f

theorem isStrictReduciblePair_iff [Fintype V] {G : SimpleGraph V} {ℓ : ℕ} {X Y : Finset V} :
    IsStrictReduciblePair G ℓ X Y ↔
      X.Nonempty ∧ Disjoint X Y ∧ openNbrs G Y ⊆ X ∧
      (∀ c : (G.induce (Y : Set V)).ConnectedComponent, componentWeight G Y c ≤ ℓ) ∧
      ∃ f, IsStrictWeightedQExpansion (componentQuotientGraph G X Y)
        (componentWeight G Y) (2 * ℓ - 1) f := Iff.rfl

theorem IsStrictReduciblePair.isReduciblePair [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    {X Y : Finset V} (h : IsStrictReduciblePair G ℓ X Y) : IsReduciblePair G ℓ X Y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, let ⟨f, hf, _⟩ := h.2.2.2.2; ⟨f, hf⟩⟩

/-- Definition (Minimal reducible pair, Section 5): a reducible pair $(X, Y)$ with no reducible
pair $(X', Y')$ satisfying $X' \subsetneq X$ and $Y' \subseteq Y$. -/
def IsMinimalReduciblePair [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) (X Y : Finset V) : Prop :=
  IsReduciblePair G ℓ X Y ∧
    ¬ ∃ X' Y', IsReduciblePair G ℓ X' Y' ∧ X' ⊂ X ∧ Y' ⊆ Y

theorem isMinimalReduciblePair_iff [Fintype V] {G : SimpleGraph V} {ℓ : ℕ} {X Y : Finset V} :
    IsMinimalReduciblePair G ℓ X Y ↔
      IsReduciblePair G ℓ X Y ∧ ¬ ∃ X' Y', IsReduciblePair G ℓ X' Y' ∧ X' ⊂ X ∧ Y' ⊆ Y := Iff.rfl

/-- A vertex subset $C \subseteq V(G)$ induces a connected subgraph $G[C]$. -/
def IsConnectedSubset (G : SimpleGraph V) (C : Finset V) : Prop :=
  (G.induce (C : Set V)).Connected

theorem isConnectedSubset_iff {G : SimpleGraph V} {C : Finset V} :
    IsConnectedSubset G C ↔ (G.induce (C : Set V)).Connected := Iff.rfl

/-- Feasibility in the $\ell$-COC linear programming relaxation over an ordered semiring `K`:
$0 \le x_v \le 1$ for all $v$, and $\sum_{v \in C} x_v \ge 1$ for every connected subset $C$ of
size $\ell + 1$. -/
def IsLPFeasible {K : Type*} [Semiring K] [LE K]
    (G : SimpleGraph V) (ℓ : ℕ) (x : V → K) : Prop :=
  (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
  (∀ C : Finset V, C.card = ℓ + 1 → IsConnectedSubset G C → 1 ≤ ∑ v ∈ C, x v)

theorem isLPFeasible_iff {K : Type*} [Semiring K] [LE K]
    {G : SimpleGraph V} {ℓ : ℕ} {x : V → K} :
    IsLPFeasible G ℓ x ↔
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
      (∀ C : Finset V, C.card = ℓ + 1 → IsConnectedSubset G C → 1 ≤ ∑ v ∈ C, x v) := Iff.rfl

/-- Optimality in the $\ell$-COC linear programming relaxation over an ordered semiring `K`. -/
def IsLPOptimal {K : Type*} [Semiring K] [LE K]
    [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) (x : V → K) : Prop :=
  IsLPFeasible G ℓ x ∧ ∀ y : V → K, IsLPFeasible G ℓ y → ∑ v : V, x v ≤ ∑ v : V, y v

theorem isLPOptimal_iff {K : Type*} [Semiring K] [LE K]
    [Fintype V] {G : SimpleGraph V} {ℓ : ℕ} {x : V → K} :
    IsLPOptimal G ℓ x ↔
      IsLPFeasible G ℓ x ∧ ∀ y : V → K, IsLPFeasible G ℓ y → ∑ v : V, x v ≤ ∑ v : V, y v :=
  Iff.rfl

end COC

end Papers.arxiv_1610_04711
