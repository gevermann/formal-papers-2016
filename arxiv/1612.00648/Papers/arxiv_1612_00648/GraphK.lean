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

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_1612_00648.Preliminaries
public import Papers.arxiv_1612_00648.QuotientSpectrum
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Extremal Simple Graphs $K(n, k, p)$, Equitable Quotients, and Connectivity Embeddings

This module develops the foundational infrastructure for Section 5 ("Spectral radius of connected
graphs with given connectivity", `main.tex` lines 849–891) of Lihua
You, Man Yang, Jinxi Li, and Liyong Ren, *Spectrum of a class of matrices and its applications*
(`arXiv:1612.00648v1`), in Lean under standard Lean axioms.

## Main declarations

- **Class $\mathcal{C}(n, k)$ and extremal graphs $K(n, k, p)$**:
  `InConnClass`, `inConnClass_iff_of_iso`, `GraphKVertex`, `graphK`, `instDecidableRelGraphK`,
  `graphKJoinForm`, `graphKIsoJoinUnion`, `inConnClass_graphK`, `graphKSymmIso`,
  `nonempty_iso_graphK_iff`, `nonempty_iso_graphK_one_iff`.
- **Affine all-ones block decompositions and $3 \times 3$ equitable quotients**:
  `adjMatrix_graphK_eq_affineOnes`, `signlessLapMatrix_graphK_eq_affineOnes`,
  `distMatrix_graphK_eq_affineOnes`, `distSignlessLapMatrix_graphK_eq_affineOnes`,
  `lapMatrix_graphK_eq_affineOnes`, `distLapMatrix_graphK_eq_affineOnes`, and their explicit
  $3 \times 3$ quotient matrices.
- **Spanning supergraph embedding**:
  `IsSimpleGraphKVertexCut`, `exists_isKVertexCut_of_inConnClass`,
  `exists_le_iso_graphK_of_inConnClass`.

## Source correspondence

All references below correspond to `main.tex` (`arXiv:1612.00648v1`,
lines 849–891):
- Lines 851–879: `InConnClass`, `graphK`, `graphKJoinForm` (using canonical `SimpleGraph.join` and
  `⊕g`), `graphKIsoJoinUnion`, `inConnClass_graphK`, `graphKSymmIso`, `nonempty_iso_graphK_iff`,
  and block decompositions of $A$, $Q$, $\mathcal{D}$, $\mathcal{Q}$, $L$, and $\mathcal{L}$.
- Remark 5.1 (`\label{rem51}`, lines 882–891): `exists_le_iso_graphK_of_inConnClass`.

## Formalization Notes

None in this module (the equation (5.4) erratum is recorded in
`Papers.arxiv_1612_00648.GraphConnectivity`).
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix

namespace Papers.arxiv_1612_00648

/-! ### 1. Class $\mathcal{C}(n, k)$, Graph Join, and $K(n, k, p)$ -/

section ConnClassAndGraphK

/-- Membership in $\mathcal{C}(n, k)$: `G` is a connected finite simple graph on `n` vertices with
vertex connectivity `k`. -/
def InConnClass (n k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  Fintype.card V = n ∧ G.Connected ∧ G.vertexConnectivity = k

/-- Definitional unfolding of `InConnClass`. -/
lemma inConnClass_def (n k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    InConnClass n k G =
      (Fintype.card V = n ∧ G.Connected ∧ G.vertexConnectivity = k) := rfl

/-- Conjunctive characterization of `InConnClass`. -/
@[simp, grind =]
theorem inConnClass_iff {n k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} :
    InConnClass n k G ↔ Fintype.card V = n ∧ G.Connected ∧ G.vertexConnectivity = k := Iff.rfl

/-- Simple graph isomorphisms preserve and reflect membership in $\mathcal{C}(n, k)$. -/
theorem inConnClass_iff_of_iso {n k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    InConnClass n k G ↔ InConnClass n k H := by
  rw [inConnClass_iff, inConnClass_iff, Fintype.card_congr e.toEquiv, e.connected_iff,
    e.vertexConnectivity_eq]

/-- Transporting `InConnClass n k G` forward along a graph isomorphism `e : G ≃g H`. -/
theorem InConnClass.of_iso {n k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : InConnClass n k G) (e : G ≃g H) :
    InConnClass n k H :=
  (inConnClass_iff_of_iso e).mp h

/-- Vertex type `Σ i : Fin 3, Fin (![p, k, n - p - k] i)` of $K(n, k, p)$, partitioned into
blocks `0, 1, 2` of sizes `p`, `k`, and `n - p - k`. -/
abbrev GraphKVertex (n k p : ℕ) : Type :=
  Σ i : Fin 3, Fin (![p, k, n - p - k] i)

/-- Extremal graph $K(n, k, p)$ on `GraphKVertex n k p`: distinct vertices `u ≠ v` are adjacent
unless one lies in block `0` and the other lies in block `2`. -/
def graphK (n k p : ℕ) : SimpleGraph (GraphKVertex n k p) where
  Adj u v := u ≠ v ∧ ¬ ((u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun h' ↦ h (by tauto)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization in `graphK n k p`. -/
@[simp, grind =]
theorem graphK_adj (n k p : ℕ) (u v : GraphKVertex n k p) :
    (graphK n k p).Adj u v ↔
      u ≠ v ∧ ¬ ((u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0)) := Iff.rfl

/-- Decidability of adjacency in `graphK n k p`. -/
instance instDecidableRelGraphK (n k p : ℕ) : DecidableRel (graphK n k p).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0))))

/-- Join-and-union presentation $K_k \bigtriangledown (K_p \cup K_{n - p - k})$ on
`Fin k ⊕ (Fin p ⊕ Fin (n - p - k))` using canonical `SimpleGraph.join` and `⊕g`. -/
def graphKJoinForm (n k p : ℕ) : SimpleGraph (Fin k ⊕ (Fin p ⊕ Fin (n - p - k))) :=
  SimpleGraph.join (⊤ : SimpleGraph (Fin k))
    ((⊤ : SimpleGraph (Fin p)) ⊕g (⊤ : SimpleGraph (Fin (n - p - k))))

/-- Definitional unfolding of `graphKJoinForm`. -/
lemma graphKJoinForm_def (n k p : ℕ) :
    graphKJoinForm n k p =
      SimpleGraph.join (⊤ : SimpleGraph (Fin k))
        ((⊤ : SimpleGraph (Fin p)) ⊕g (⊤ : SimpleGraph (Fin (n - p - k)))) := rfl

private lemma sigma_mk_inj_iff {ι : Type*} {α : ι → Type*} (i : ι) (x y : α i) :
    (⟨i, x⟩ : Σ j, α j) = ⟨i, y⟩ ↔ x = y :=
  ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2, fun h ↦ h ▸ rfl⟩

/-- Explicit graph isomorphism between `graphK n k p` and $K_k \bigtriangledown (K_p \cup
K_{n - p - k})$. -/
def graphKIsoJoinUnion (n k p : ℕ) : graphK n k p ≃g graphKJoinForm n k p :=
  let e : GraphKVertex n k p ≃ Fin k ⊕ (Fin p ⊕ Fin (n - p - k)) :=
    { toFun
        | ⟨⟨0, _⟩, x⟩ => Sum.inr (Sum.inl x)
        | ⟨⟨1, _⟩, x⟩ => Sum.inl x
        | ⟨⟨2, _⟩, x⟩ => Sum.inr (Sum.inr x)
      invFun
        | Sum.inl x => ⟨1, x⟩
        | Sum.inr (Sum.inl x) => ⟨0, x⟩
        | Sum.inr (Sum.inr x) => ⟨2, x⟩
      left_inv x := by
        rcases x with ⟨i, y⟩
        fin_cases i <;> rfl
      right_inv x := by
        rcases x with y | (y | y) <;> rfl }
  { toEquiv := e
    map_rel_iff' := by
      rintro u v
      have hne : e u ≠ e v ↔ u ≠ v := e.injective.ne_iff
      have h02 : ((u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0)) ↔
          ((∃ x y, e u = Sum.inr (Sum.inl x) ∧ e v = Sum.inr (Sum.inr y)) ∨
          (∃ x y, e u = Sum.inr (Sum.inr x) ∧ e v = Sum.inr (Sum.inl y))) := by
        rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
        fin_cases i <;> fin_cases j
        · exact iff_of_false (by simp)
            (by rintro (⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩) <;> simp [e] at h1 h2)
        · simp [e]
        · exact iff_of_true (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨x, y, rfl, rfl⟩)
        · simp [e]
        · simp [e]
        · simp [e]
        · exact iff_of_true (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨x, y, rfl, rfl⟩)
        · simp [e]
        · exact iff_of_false (by simp)
            (by rintro (⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩) <;> simp [e] at h1 h2)
      have hjoin : (graphKJoinForm n k p).Adj (e u) (e v) ↔
          e u ≠ e v ∧ ¬ ((∃ x y, e u = Sum.inr (Sum.inl x) ∧ e v = Sum.inr (Sum.inr y)) ∨
            (∃ x y, e u = Sum.inr (Sum.inr x) ∧ e v = Sum.inr (Sum.inl y))) := by
        rcases heu : e u with x | (x | x) <;> rcases hev : e v with y | (y | y) <;>
          simp [graphKJoinForm_def, ne_eq]
      rw [hjoin, graphK_adj, hne, h02] }

/-- Cardinality of `GraphKVertex n k p` when `p + k ≤ n`. -/
theorem card_graphKVertex {n k p : ℕ} (hpk : p + k ≤ n) :
    Fintype.card (GraphKVertex n k p) = n := by
  rw [Fintype.card_sigma, Fin.sum_univ_three]
  change Fintype.card (Fin p) + Fintype.card (Fin k) + Fintype.card (Fin (n - p - k)) = n
  simp only [Fintype.card_fin]
  omega

/-- Connectivity of `graphK n k p` whenever `1 ≤ k`. -/
theorem connected_graphK {n k p : ℕ} (hk1 : 1 ≤ k) : (graphK n k p).Connected := by
  let w : GraphKVertex n k p := ⟨1, ⟨0, hk1⟩⟩
  refine @SimpleGraph.Connected.mk _ (graphK n k p) ?_ ⟨w⟩
  intro u v
  have huw : (graphK n k p).Reachable u w := by
    by_cases h : u = w
    · subst h; exact .refl _
    · exact SimpleGraph.Adj.reachable ⟨h, by simp [w]⟩
  have hwv : (graphK n k p).Reachable w v := by
    by_cases h : w = v
    · subst h; exact .refl _
    · exact SimpleGraph.Adj.reachable ⟨h, by simp [w]⟩
  exact huw.trans hwv

private lemma card_filter_block_eq {n k p : ℕ} (i : Fin 3) :
    #(Finset.univ.filter fun u : GraphKVertex n k p ↦ u.1 = i) = ![p, k, n - p - k] i := by
  have heq : (Finset.univ.filter fun u : GraphKVertex n k p ↦ u.1 = i) =
      Finset.univ.map ⟨fun y : Fin (![p, k, n - p - k] i) ↦ (⟨i, y⟩ : GraphKVertex n k p),
        fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩ := by
    ext ⟨j, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hj
      change j = i at hj
      subst hj
      exact ⟨y, rfl⟩
    · rintro ⟨y', hy'⟩
      exact (Sigma.mk.inj hy').1.symm
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma encard_block_eq {n k p : ℕ} (i : Fin 3) :
    ({u : GraphKVertex n k p | u.1 = i} : Set (GraphKVertex n k p)).encard =
      (![p, k, n - p - k] i : ℕ∞) := by
  have hcoe : ({u : GraphKVertex n k p | u.1 = i} : Set (GraphKVertex n k p)) =
      ((Finset.univ.filter fun u : GraphKVertex n k p ↦ u.1 = i : Finset _) :
        Set (GraphKVertex n k p)) := by
    ext u; simp
  rw [hcoe, Set.encard_coe_eq_coe_finsetCard, card_filter_block_eq i]

/-- For `1 ≤ k` and `1 ≤ p ≤ n - k - 1`, `graphK n k p` belongs to $\mathcal{C}(n, k)$. -/
theorem inConnClass_graphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    InConnClass n k (graphK n k p) := by
  have hq1 : 1 ≤ n - p - k := by omega
  have hcard : Fintype.card (GraphKVertex n k p) = n := card_graphKVertex (by omega)
  have hne : Nonempty (GraphKVertex n k p) := ⟨⟨1, ⟨0, hk1⟩⟩⟩
  refine ⟨hcard, connected_graphK hk1, ?_⟩
  apply le_antisymm
  · have hnot_vc : ¬ (graphK n k p).IsVertexConnected (k + 1) := by
      rw [SimpleGraph.isVertexConnected_iff]
      rintro ⟨-, hcut⟩
      let S : Set (GraphKVertex n k p) := {u | u.1 = 1}
      have hS_card : S.encard = k := encard_block_eq 1
      have hS_lt : S.encard < ((k + 1 : ℕ) : ℕ∞) := by
        rw [hS_card, Nat.cast_lt]; omega
      let s : ↑(Sᶜ) := ⟨⟨0, ⟨0, hp1⟩⟩, by simp [S]⟩
      let t : ↑(Sᶜ) := ⟨⟨2, ⟨0, hq1⟩⟩, by simp [S]⟩
      obtain ⟨w⟩ := hcut hS_lt s t
      have hclosed : ∀ {a b : ↑(Sᶜ)},
          ((graphK n k p).induce Sᶜ).Walk a b → a.1.1 = 0 → b.1.1 = 0 := by
        intro a b p'
        induction p' with
        | nil => exact id
        | @cons x y z hxy _ ih =>
          intro hx0
          apply ih
          have hy_not1 : y.1.1 ≠ 1 := y.2
          have hadj : (graphK n k p).Adj x.1 y.1 := hxy
          have hy_not2 : y.1.1 ≠ 2 := fun hy2 ↦ hadj.2 (Or.inl ⟨hx0, hy2⟩)
          have hy_cases : y.1.1 = 0 ∨ y.1.1 = 1 ∨ y.1.1 = 2 := by
            rcases y with ⟨⟨yi, _⟩, -⟩
            fin_cases yi <;> simp
          rcases hy_cases with h0 | h1 | h2
          · exact h0
          · exact absurd h1 hy_not1
          · exact absurd h2 hy_not2
      have ht0 : t.1.1 = 0 := hclosed w rfl
      simp [t] at ht0
    have hnot_le : ¬ (((k + 1 : ℕ) : ℕ∞) ≤ (graphK n k p).vertexConnectivity) :=
      mt ((SimpleGraph.isVertexConnected_iff_le_vertexConnectivity (k + 1)).mpr) hnot_vc
    rcases hconn : (graphK n k p).vertexConnectivity with _ | m
    · rw [hconn] at hnot_le
      exact absurd le_top hnot_le
    · rw [hconn] at hnot_le
      have hmk : ¬ (k + 1 ≤ m) := fun hle ↦ hnot_le (Nat.cast_le.mpr hle)
      exact Nat.cast_le.mpr (by omega)
  · rw [← SimpleGraph.isVertexConnected_iff_le_vertexConnectivity]
    rw [SimpleGraph.isVertexConnected_iff]
    refine ⟨?_, fun s hs u v ↦ ?_⟩
    · rw [ENat.card_eq_coe_fintype_card, hcard]
      exact_mod_cast (by omega : k + 1 ≤ n)
    · have hnot_sub : ∃ y : Fin k, (⟨1, y⟩ : GraphKVertex n k p) ∉ s := by
        by_contra! hall
        have hsub : {u : GraphKVertex n k p | u.1 = 1} ⊆ s := by
          rintro ⟨i, y⟩ hi
          change i = 1 at hi
          subst hi
          exact hall y
        have hle := (encard_block_eq 1).symm.trans_le (Set.encard_le_encard hsub)
        change (k : ℕ∞) ≤ s.encard at hle
        exact absurd (hle.trans_lt hs) (lt_irrefl _)
      obtain ⟨y, hy⟩ := hnot_sub
      let w : ↑(sᶜ) := ⟨⟨1, y⟩, hy⟩
      have huw : ((graphK n k p).induce sᶜ).Reachable u w := by
        by_cases h : u = w
        · subst h; exact .refl _
        · exact SimpleGraph.Adj.reachable ⟨Subtype.coe_ne_coe.mpr h, by simp [w]⟩
      have hwv : ((graphK n k p).induce sᶜ).Reachable w v := by
        by_cases h : w = v
        · subst h; exact .refl _
        · exact SimpleGraph.Adj.reachable ⟨Subtype.coe_ne_coe.mpr h, by simp [w]⟩
      exact huw.trans hwv

/-- Symmetry isomorphism $K(n, k, p) \simeq_g K(n, k, n - k - p)$ swapping blocks `0` and `2`. -/
def graphKSymmIso {n k p : ℕ} (hpk : p + k ≤ n) :
    graphK n k p ≃g graphK n k (n - k - p) :=
  let e : GraphKVertex n k p ≃ GraphKVertex n k (n - k - p) :=
    { toFun := fun ⟨i, x⟩ ↦ match i, x with
        | ⟨0, _⟩, x => ⟨2, Fin.cast (by dsimp; omega) x⟩
        | ⟨1, _⟩, x => ⟨1, x⟩
        | ⟨2, _⟩, x => ⟨0, Fin.cast (by dsimp; omega) x⟩
      invFun := fun ⟨i, x⟩ ↦ match i, x with
        | ⟨0, _⟩, x => ⟨2, Fin.cast (by dsimp; omega) x⟩
        | ⟨1, _⟩, x => ⟨1, x⟩
        | ⟨2, _⟩, x => ⟨0, Fin.cast (by dsimp; omega) x⟩
      left_inv x := by
        rcases x with ⟨i, y⟩
        fin_cases i
        · exact (sigma_mk_inj_iff 0 _ _).mpr (Fin.ext rfl)
        · rfl
        · exact (sigma_mk_inj_iff 2 _ _).mpr (Fin.ext rfl)
      right_inv x := by
        rcases x with ⟨i, y⟩
        fin_cases i
        · exact (sigma_mk_inj_iff 0 _ _).mpr (Fin.ext rfl)
        · rfl
        · exact (sigma_mk_inj_iff 2 _ _).mpr (Fin.ext rfl) }
  { toEquiv := e
    map_rel_iff' := by
      rintro u v
      have hne : e u ≠ e v ↔ u ≠ v := e.injective.ne_iff
      have h02 : ((e u).1 = 0 ∧ (e v).1 = 2) ∨ ((e u).1 = 2 ∧ (e v).1 = 0) ↔
          (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) := by
        rcases u with ⟨i, _⟩; rcases v with ⟨j, _⟩
        fin_cases i <;> fin_cases j <;> simp [e]
      simp only [graphK_adj, hne, h02] }

/-- Exact vertex degrees in `graphK n k p` when `p + k ≤ n`. -/
theorem degree_graphK {n k p : ℕ} (hpk : p + k ≤ n)
    (u : GraphKVertex n k p) :
    (graphK n k p).degree u =
      if u.1 = 0 then p + k - 1 else if u.1 = 1 then n - 1 else (n - p - k) + k - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hneigh : (graphK n k p).neighborFinset u =
      Finset.univ.filter fun v : GraphKVertex n k p ↦ (graphK n k p).Adj u v := by
    ext v; simp
  rw [hneigh]
  have hcard0 : #(Finset.univ.filter fun v : GraphKVertex n k p ↦ v.1 = 0) = p :=
    card_filter_block_eq 0
  have hcard2 : #(Finset.univ.filter fun v : GraphKVertex n k p ↦ v.1 = 2) = n - p - k :=
    card_filter_block_eq 2
  have huniv : #(Finset.univ : Finset (GraphKVertex n k p)) = n := by
    rw [Finset.card_univ, card_graphKVertex hpk]
  by_cases hu0 : u.1 = 0
  · have hfilt : (Finset.univ.filter fun v : GraphKVertex n k p ↦ (graphK n k p).Adj u v) =
        (Finset.univ.filter fun v : GraphKVertex n k p ↦ v.1 ≠ 2).erase u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphK_adj, Finset.mem_erase]
      constructor
      · rintro ⟨hne, h⟩; refine ⟨hne.symm, fun hv2 ↦ h (Or.inl ⟨hu0, hv2⟩)⟩
      · rintro ⟨hne, hv2⟩; refine ⟨hne.symm, ?_⟩; rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hv2 h
        · rw [hu0] at h; exact absurd h (by decide)
    have hmem : u ∈ Finset.univ.filter fun v : GraphKVertex n k p ↦ v.1 ≠ 2 := by
      simp [hu0]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (GraphKVertex n k p))) (fun v ↦ v.1 ≠ 2)
    simp only [not_not, huniv, hcard2] at hpart
    rw [ite_eq_left hu0, hfilt, Finset.card_erase_of_mem hmem]
    omega
  · by_cases hu1 : u.1 = 1
    · have hfilt : (Finset.univ.filter fun v : GraphKVertex n k p ↦ (graphK n k p).Adj u v) =
          Finset.univ.erase u := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphK_adj, Finset.mem_erase,
          and_true]
        constructor
        · rintro ⟨hne, -⟩; exact hne.symm
        · intro hne
          refine ⟨hne.symm, ?_⟩
          rintro (⟨h, -⟩ | ⟨h, -⟩) <;> simp [hu1] at h
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu0), ite_eq_left hu1,
        hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), huniv]
    · have hu2 : u.1 = 2 := by
        rcases u with ⟨i, _⟩
        fin_cases i
        · exact absurd rfl hu0
        · exact absurd rfl hu1
        · rfl
      have hfilt : (Finset.univ.filter fun v : GraphKVertex n k p ↦ (graphK n k p).Adj u v) =
          (Finset.univ.filter fun v : GraphKVertex n k p ↦ v.1 ≠ 0).erase u := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphK_adj, Finset.mem_erase]
        constructor
        · rintro ⟨hne, h⟩; refine ⟨hne.symm, fun hv0 ↦ h (Or.inr ⟨hu2, hv0⟩)⟩
        · rintro ⟨hne, hv0⟩; refine ⟨hne.symm, ?_⟩; rintro (⟨h, -⟩ | ⟨-, h⟩)
          · rw [hu2] at h; exact absurd h (by decide)
          · exact hv0 h
      have hmem : u ∈ Finset.univ.filter fun v : GraphKVertex n k p ↦ v.1 ≠ 0 := by
        simp [hu2]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (GraphKVertex n k p))) (fun v ↦ v.1 ≠ 0)
      simp only [not_not, huniv, hcard0] at hpart
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hu1), hfilt, Finset.card_erase_of_mem hmem]
      omega

private lemma sum_degree_graphK {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (∑ u : GraphKVertex n k p, (graphK n k p).degree u : ℤ) =
      (k : ℤ) * ((n : ℤ) - 1) + ((n - k : ℕ) : ℤ) * ((k : ℤ) - 1) +
        (p : ℤ) ^ 2 + ((n - p - k : ℕ) : ℤ) ^ 2 := by
  have hpk : p + k ≤ n := by omega
  have hsum : ∑ u : GraphKVertex n k p, (graphK n k p).degree u =
      p * (p + k - 1) + k * (n - 1) + (n - p - k) * ((n - p - k) + k - 1) := by
    have hdeg : ∀ u : GraphKVertex n k p, (graphK n k p).degree u =
        if u.1 = 0 then p + k - 1 else if u.1 = 1 then n - 1 else (n - p - k) + k - 1 :=
      degree_graphK hpk
    simp_rw [hdeg, Fintype.sum_sigma, Fin.sum_univ_three]
    change (∑ _ : Fin p, (p + k - 1)) + (∑ _ : Fin k, (n - 1)) +
        (∑ _ : Fin (n - p - k), ((n - p - k) + k - 1)) = _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsumZ : (∑ u : GraphKVertex n k p, (graphK n k p).degree u : ℤ) =
      (p : ℤ) * ((p + k - 1 : ℕ) : ℤ) + (k : ℤ) * ((n - 1 : ℕ) : ℤ) +
        ((n - p - k : ℕ) : ℤ) * (((n - p - k) + k - 1 : ℕ) : ℤ) := by
    exact_mod_cast hsum
  have h1 : ((p + k - 1 : ℕ) : ℤ) = (p : ℤ) + (k : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have h2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h3 : (((n - p - k) + k - 1 : ℕ) : ℤ) = ((n - p - k : ℕ) : ℤ) + (k : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have h4 : ((n - k : ℕ) : ℤ) = (p : ℤ) + ((n - p - k : ℕ) : ℤ) := by
    have : n - k = p + (n - p - k) := by omega
    exact_mod_cast this
  rw [hsumZ, h1, h2, h3, h4]
  ring

/-- Isomorphism classification of $K(n, k, p)$ across `1 ≤ p ≤ n - k - 1`: two graphs
`graphK n k p₁` and `graphK n k p₂` are isomorphic if and only if `p₁ = p₂ ∨ p₁ = n - k - p₂`. -/
theorem nonempty_iso_graphK_iff {n k p₁ p₂ : ℕ} (hk1 : 1 ≤ k)
    (hp₁ : 1 ≤ p₁) (hp₁n : p₁ ≤ n - k - 1) (hp₂ : 1 ≤ p₂) (hp₂n : p₂ ≤ n - k - 1) :
    Nonempty (graphK n k p₁ ≃g graphK n k p₂) ↔ p₁ = p₂ ∨ p₁ = n - k - p₂ := by
  classical
  constructor
  · rintro ⟨e⟩
    have hsum_eq : ∑ u : GraphKVertex n k p₁, (graphK n k p₁).degree u =
        ∑ v : GraphKVertex n k p₂, (graphK n k p₂).degree v := by
      refine Fintype.sum_equiv e.toEquiv _ _ fun u ↦ ?_
      exact (e.degree_eq u).symm
    have hZ1 := sum_degree_graphK (n := n) hk1 hp₁ hp₁n
    have hZ2 := sum_degree_graphK (n := n) hk1 hp₂ hp₂n
    have hsumZ : (∑ u : GraphKVertex n k p₁, (graphK n k p₁).degree u : ℤ) =
        (∑ v : GraphKVertex n k p₂, (graphK n k p₂).degree v : ℤ) := by
      exact_mod_cast hsum_eq
    have hq1 : ((n - p₁ - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - (p₁ : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    have hq2 : ((n - p₂ - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - (p₂ : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    have hnk : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Nat.cast_sub (by omega)
    rw [hZ1, hZ2, hq1, hq2, hnk] at hsumZ
    have hfac : ((p₁ : ℤ) - (p₂ : ℤ)) * ((p₁ : ℤ) + (p₂ : ℤ) - ((n : ℤ) - (k : ℤ))) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; omega
    · right; omega
  · rintro (rfl | rfl)
    · exact ⟨SimpleGraph.Iso.refl⟩
    · exact ⟨(graphKSymmIso (n := n) (k := k) (p := p₂) (by omega)).symm⟩

/-- In particular, `graphK n k p` is isomorphic to `graphK n k 1` if and only if
`p = 1 ∨ p = n - k - 1`. -/
theorem nonempty_iso_graphK_one_iff {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    Nonempty (graphK n k p ≃g graphK n k 1) ↔ p = 1 ∨ p = n - k - 1 :=
  nonempty_iso_graphK_iff hk1 hp1 hpn (by omega) (by omega)

end ConnClassAndGraphK

/-! ### 2. Distances, Transmissions, Block Matrices, and $3 \times 3$ Equitable Quotients -/

section GraphKMatrices

/-- Exact pairwise distances in `graphK n k p` when `1 ≤ k`: `0` on the diagonal, `2` between
blocks `0` and `2`, and `1` on all other distinct pairs. -/
theorem dist_graphK {n k p : ℕ} (hk1 : 1 ≤ k) (u v : GraphKVertex n k p) :
    (graphK n k p).dist u v =
      if u = v then 0 else if (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) then 2 else 1 := by
  have hc := connected_graphK (n := n) (p := p) hk1
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    by_cases h02 : (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0)
    · rw [ite_eq_left h02]
      have hnadj : ¬ (graphK n k p).Adj u v := fun h ↦ h.2 h02
      have hne0 : (graphK n k p).dist u v ≠ 0 := (hc.dist_eq_zero_iff).not.mpr huv
      have hne1 : (graphK n k p).dist u v ≠ 1 := fun h1 ↦
        hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      let w : GraphKVertex n k p := ⟨1, ⟨0, hk1⟩⟩
      have huw : (graphK n k p).Adj u w := ⟨fun h ↦ by simp [h, w] at h02, by simp [w]⟩
      have hwv : (graphK n k p).Adj w v := ⟨fun h ↦ by simp [← h, w] at h02, by simp [w]⟩
      have hle2 : (graphK n k p).dist u v ≤ 2 := by
        simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hwv .nil))
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h02]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr ⟨huv, h02⟩

/-- Exact vertex transmissions in `graphK n k p` when `1 ≤ k` and `p + k ≤ n`: `n + (n - p - k) - 1`
on block `0`, `n - 1` on block `1`, and `n + p - 1` on block `2`. -/
theorem transmission_graphK {n k p : ℕ} (hk1 : 1 ≤ k) (hpk : p + k ≤ n)
    (u : GraphKVertex n k p) :
    (graphK n k p).transmission u =
      if u.1 = 0 then n + (n - p - k) - 1 else if u.1 = 1 then n - 1 else n + p - 1 := by
  rw [SimpleGraph.transmission_def]
  have hsum : ∑ v : GraphKVertex n k p, (graphK n k p).dist u v =
      ∑ v ∈ Finset.univ.erase u,
        (if (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) then 2 else 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), SimpleGraph.dist_self, zero_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    rw [dist_graphK hk1, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  rw [hsum]
  by_cases hu0 : u.1 = 0
  · rw [ite_eq_left hu0]
    have hrewrite : ∑ v ∈ Finset.univ.erase u,
          (if (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) then 2 else 1) =
        ∑ v ∈ Finset.univ.erase u, (1 + if v.1 = 2 then 1 else 0) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [hu0]
      split_ifs <;> simp_all
    rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, card_graphKVertex hpk]
    have htot : ∑ v : GraphKVertex n k p, (if v.1 = 2 then 1 else 0) = n - p - k := by
      have hc := card_filter_block_eq (n := n) (k := k) (p := p) 2
      change #(Finset.univ.filter fun v : GraphKVertex n k p ↦ v.1 = 2) = n - p - k at hc
      simpa only [Finset.sum_boole, Nat.cast_id] using hc
    have hu_val : (if u.1 = 2 then 1 else 0) = 0 := by simp [hu0]
    have herase : ∑ v ∈ Finset.univ.erase u, (if v.1 = 2 then 1 else 0) = n - p - k := by
      have := Finset.add_sum_erase Finset.univ (fun v : GraphKVertex n k p ↦
        if v.1 = 2 then 1 else 0) (Finset.mem_univ u)
      omega
    rw [herase]; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0]
    by_cases hu1 : u.1 = 1
    · rw [ite_eq_left hu1]
      have hrewrite : ∑ v ∈ Finset.univ.erase u,
            (if (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) then 2 else 1) =
          ∑ _v ∈ Finset.univ.erase u, 1 :=
        Finset.sum_congr rfl fun v _ ↦ by simp [hu1]
      rw [hrewrite, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, card_graphKVertex hpk]
    · have hu2 : u.1 = 2 := by
        rcases u with ⟨i, x⟩
        fin_cases i
        · exact absurd rfl hu0
        · exact absurd rfl hu1
        · rfl
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu1]
      have hrewrite : ∑ v ∈ Finset.univ.erase u,
            (if (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) then 2 else 1) =
          ∑ v ∈ Finset.univ.erase u, (1 + if v.1 = 0 then 1 else 0) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [hu2]
        split_ifs <;> simp_all
      rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, card_graphKVertex hpk]
      have htot : ∑ v : GraphKVertex n k p, (if v.1 = 0 then 1 else 0) = p := by
        have hc := card_filter_block_eq (n := n) (k := k) (p := p) 0
        change #(Finset.univ.filter fun v : GraphKVertex n k p ↦ v.1 = 0) = p at hc
        simpa only [Finset.sum_boole, Nat.cast_id] using hc
      have hu_val : (if u.1 = 0 then 1 else 0) = 0 := by simp [hu0]
      have herase : ∑ v ∈ Finset.univ.erase u, (if v.1 = 0 then 1 else 0) = p := by
        have := Finset.add_sum_erase Finset.univ (fun v : GraphKVertex n k p ↦
          if v.1 = 0 then 1 else 0) (Finset.mem_univ u)
        omega
      rw [herase]; omega

/-- Block-matrix identification for the adjacency matrix $A(K(n, k, p))$. -/
theorem adjMatrix_graphK_eq_affineOnes (n k p : ℕ) :
    (graphK n k p).adjMatrix ℝ =
      affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
        ![1, 1, 1] ![-1, -1, -1] !![1, 1, 0; 1, 1, 1; 0, 1, 1] := by
  ext u v
  rw [SimpleGraph.adjMatrix_apply, affineOnesBlockMatrix_apply]
  by_cases huv : u = v
  · subst huv; rcases u with ⟨i, x⟩; fin_cases i <;> simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    simp only [graphK_adj, huv, ne_eq, not_false_eq_true, true_and]
    rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
    fin_cases i <;> fin_cases j <;> simp

/-- Block-matrix identification for the signless Laplacian matrix $Q(K(n, k, p))$. -/
theorem signlessLapMatrix_graphK_eq_affineOnes {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (graphK n k p).signlessLapMatrix ℝ =
      affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
        ![1, 1, 1] ![(p : ℝ) + k - 2, (n : ℝ) - 2, (n : ℝ) - p - 2]
        !![1, 1, 0; 1, 1, 1; 0, 1, 1] := by
  have hpkn : p + k + 1 ≤ n := by omega
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [SimpleGraph.signlessLapMatrix_apply_eq, degree_graphK (by omega),
      affineOnesBlockMatrix_apply, ite_eq_left rfl]
    rcases u with ⟨i, x⟩
    have hpk1 : ((p + k - 1 : ℕ) : ℝ) = (p : ℝ) + (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
    have hnp1 : (((n - p - k) + k - 1 : ℕ) : ℝ) = (n : ℝ) - p - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_one]
      ring
    fin_cases i <;> simp [hpk1, hn1, hnp1] <;> ring
  · rw [SimpleGraph.signlessLapMatrix_apply_ne _ ℝ huv, ← SimpleGraph.adjMatrix_apply,
      adjMatrix_graphK_eq_affineOnes, affineOnesBlockMatrix_apply, affineOnesBlockMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h huv, ite_eq_right_iff.mpr fun h ↦ absurd h huv]

/-- Block-matrix identification for the distance matrix $\mathcal{D}(K(n, k, p))$ when
`1 ≤ k`. -/
theorem distMatrix_graphK_eq_affineOnes {n k p : ℕ} (hk1 : 1 ≤ k) :
    (graphK n k p).distanceMatrix ℝ =
      affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
        ![1, 1, 1] ![-1, -1, -1] !![1, 1, 2; 1, 1, 1; 2, 1, 1] := by
  ext u v
  rw [SimpleGraph.distanceMatrix_apply, dist_graphK hk1, affineOnesBlockMatrix_apply]
  by_cases huv : u = v
  · subst huv; rcases u with ⟨i, x⟩; fin_cases i <;> simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv, ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
    fin_cases i <;> fin_cases j <;> simp

/-- Block-matrix identification for the distance signless Laplacian matrix
$\mathcal{Q}(K(n, k, p))$. -/
theorem distSignlessLapMatrix_graphK_eq_affineOnes {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (graphK n k p).distSignlessLapMatrix ℝ =
      affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
        ![1, 1, 1]
        ![(n : ℝ) + ((n - p - k : ℕ) : ℝ) - 2, (n : ℝ) - 2, (n : ℝ) + p - 2]
        !![1, 1, 2; 1, 1, 1; 2, 1, 1] := by
  have hpkn : p + k + 1 ≤ n := by omega
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [SimpleGraph.distSignlessLapMatrix_apply_eq, transmission_graphK hk1 (by omega),
      affineOnesBlockMatrix_apply, ite_eq_left rfl]
    rcases u with ⟨i, x⟩
    have hnq1 : ((n + (n - p - k) - 1 : ℕ) : ℝ) = (n : ℝ) + ((n - p - k : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
    have hnp1 : ((n + p - 1 : ℕ) : ℝ) = (n : ℝ) + p - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    fin_cases i <;> simp [hnq1, hn1, hnp1] <;> ring
  · rw [SimpleGraph.distSignlessLapMatrix_apply_ne _ ℝ huv, ← SimpleGraph.distanceMatrix_apply,
      distMatrix_graphK_eq_affineOnes hk1, affineOnesBlockMatrix_apply,
      affineOnesBlockMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h huv, ite_eq_right_iff.mpr fun h ↦ absurd h huv]

/-- Block-matrix identification for the Laplacian matrix $L(K(n, k, p))$. -/
theorem lapMatrix_graphK_eq_affineOnes {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (graphK n k p).lapMatrix ℝ =
      affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
        ![-1, -1, -1] ![(p : ℝ) + k, (n : ℝ), ((n - p - k : ℕ) : ℝ) + k]
        !![-1, -1, 0; -1, -1, -1; 0, -1, -1] := by
  have hpkn : p + k + 1 ≤ n := by omega
  ext u v
  change ((graphK n k p).degMatrix ℝ - (graphK n k p).adjMatrix ℝ) u v = _
  rw [Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    adjMatrix_graphK_eq_affineOnes, affineOnesBlockMatrix_apply, affineOnesBlockMatrix_apply]
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, degree_graphK (by omega)]
    rcases u with ⟨i, x⟩
    have hpk1 : ((p + k - 1 : ℕ) : ℝ) = (p : ℝ) + (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
    have hqk1 : (((n - p - k) + k - 1 : ℕ) : ℝ) = ((n - p - k : ℕ) : ℝ) + (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    fin_cases i <;> simp [hpk1, hn1, hqk1] <;> ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv, zero_sub,
      ite_eq_right_iff.mpr fun h ↦ absurd h huv, ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
    fin_cases i <;> fin_cases j <;> simp

/-- Block-matrix identification for the distance Laplacian matrix $\mathcal{L}(K(n, k, p))$. -/
theorem distLapMatrix_graphK_eq_affineOnes {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (graphK n k p).distLapMatrix ℝ =
      affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
        ![-1, -1, -1] ![(n : ℝ) + ((n - p - k : ℕ) : ℝ), (n : ℝ), (n : ℝ) + p]
        !![-1, -1, -2; -1, -1, -1; -2, -1, -1] := by
  have hpkn : p + k + 1 ≤ n := by omega
  ext u v
  rw [SimpleGraph.distLapMatrix_def, Matrix.sub_apply, distMatrix_graphK_eq_affineOnes hk1,
    affineOnesBlockMatrix_apply, affineOnesBlockMatrix_apply]
  by_cases huv : u = v
  · subst huv
    rw [SimpleGraph.transmissionMatrix_apply_eq, transmission_graphK hk1 (by omega),
      ite_eq_left rfl, ite_eq_left rfl]
    rcases u with ⟨i, x⟩
    have hnq1 : ((n + (n - p - k) - 1 : ℕ) : ℝ) = (n : ℝ) + ((n - p - k : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
    have hnp1 : ((n + p - 1 : ℕ) : ℝ) = (n : ℝ) + p - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    fin_cases i <;> simp [hnq1, hn1, hnp1] <;> ring
  · rw [SimpleGraph.transmissionMatrix_apply_ne _ _ huv, zero_sub,
      ite_eq_right_iff.mpr fun h ↦ absurd h huv, ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
    fin_cases i <;> fin_cases j <;> simp

lemma nonempty_graphKBlocks {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) := by
  intro i
  fin_cases i
  · exact ⟨⟨0, hp1⟩⟩
  · exact ⟨⟨0, hk1⟩⟩
  · have hq1 : 1 ≤ n - p - k := by omega
    exact ⟨⟨0, hq1⟩⟩

/-- Explicit $3 \times 3$ equitable quotient matrix $B(A)$ of `(graphK n k p).adjMatrix ℝ`. -/
theorem quotientMatrix_adjMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    quotientMatrix Sigma.fst ((graphK n k p).adjMatrix ℝ) =
      !![(p : ℝ) - 1, (k : ℝ), 0;
         (p : ℝ), (k : ℝ) - 1, ((n - p - k : ℕ) : ℝ);
         0, (k : ℝ), ((n - p - k : ℕ) : ℝ) - 1] := by
  let _ : ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) :=
    nonempty_graphKBlocks hk1 hp1 hpn
  rw [adjMatrix_graphK_eq_affineOnes, quotientMatrix_affineOnesBlockMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit $3 \times 3$ equitable quotient matrix $B(Q)$ of `(graphK n k p).signlessLapMatrix ℝ`.
-/
theorem quotientMatrix_signlessLapMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    quotientMatrix Sigma.fst ((graphK n k p).signlessLapMatrix ℝ) =
      !![2 * (p : ℝ) + k - 2, (k : ℝ), 0;
         (p : ℝ), (k : ℝ) + n - 2, ((n - p - k : ℕ) : ℝ);
         0, (k : ℝ), ((n - p - k : ℕ) : ℝ) + n - p - 2] := by
  let _ : ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) :=
    nonempty_graphKBlocks hk1 hp1 hpn
  rw [signlessLapMatrix_graphK_eq_affineOnes hk1 hp1 hpn, quotientMatrix_affineOnesBlockMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit $3 \times 3$ equitable quotient matrix $B(\mathcal{D})$ of
`(graphK n k p).distanceMatrix ℝ`. -/
theorem quotientMatrix_distMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    quotientMatrix Sigma.fst ((graphK n k p).distanceMatrix ℝ) =
      !![(p : ℝ) - 1, (k : ℝ), 2 * ((n - p - k : ℕ) : ℝ);
         (p : ℝ), (k : ℝ) - 1, ((n - p - k : ℕ) : ℝ);
         2 * (p : ℝ), (k : ℝ), ((n - p - k : ℕ) : ℝ) - 1] := by
  let _ : ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) :=
    nonempty_graphKBlocks hk1 hp1 hpn
  rw [distMatrix_graphK_eq_affineOnes hk1, quotientMatrix_affineOnesBlockMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit $3 \times 3$ equitable quotient matrix $B(\mathcal{Q})$ of
`(graphK n k p).distSignlessLapMatrix ℝ`. -/
theorem quotientMatrix_distSignlessLapMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    quotientMatrix Sigma.fst ((graphK n k p).distSignlessLapMatrix ℝ) =
      !![(n : ℝ) + p + ((n - p - k : ℕ) : ℝ) - 2, (k : ℝ), 2 * ((n - p - k : ℕ) : ℝ);
         (p : ℝ), (n : ℝ) + k - 2, ((n - p - k : ℕ) : ℝ);
         2 * (p : ℝ), (k : ℝ), (n : ℝ) + p + ((n - p - k : ℕ) : ℝ) - 2] := by
  let _ : ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) :=
    nonempty_graphKBlocks hk1 hp1 hpn
  rw [distSignlessLapMatrix_graphK_eq_affineOnes hk1 hp1 hpn,
    quotientMatrix_affineOnesBlockMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit $3 \times 3$ equitable quotient matrix $B(L)$ of `(graphK n k p).lapMatrix ℝ`. -/
theorem quotientMatrix_lapMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    quotientMatrix Sigma.fst ((graphK n k p).lapMatrix ℝ) =
      !![(k : ℝ), -(k : ℝ), 0;
         -(p : ℝ), (n : ℝ) - k, -((n - p - k : ℕ) : ℝ);
         0, -(k : ℝ), (k : ℝ)] := by
  let _ : ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) :=
    nonempty_graphKBlocks hk1 hp1 hpn
  have hq_cast : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [lapMatrix_graphK_eq_affineOnes hk1 hp1 hpn, quotientMatrix_affineOnesBlockMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hq_cast]; ring

/-- Explicit $3 \times 3$ equitable quotient matrix $B(\mathcal{L})$ of
`(graphK n k p).distLapMatrix ℝ`. -/
theorem quotientMatrix_distLapMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    quotientMatrix Sigma.fst ((graphK n k p).distLapMatrix ℝ) =
      !![(n : ℝ) + ((n - p - k : ℕ) : ℝ) - p, -(k : ℝ), -2 * ((n - p - k : ℕ) : ℝ);
         -(p : ℝ), (n : ℝ) - k, -((n - p - k : ℕ) : ℝ);
         -2 * (p : ℝ), -(k : ℝ), (n : ℝ) + p - ((n - p - k : ℕ) : ℝ)] := by
  let _ : ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) :=
    nonempty_graphKBlocks hk1 hp1 hpn
  rw [distLapMatrix_graphK_eq_affineOnes hk1 hp1 hpn, quotientMatrix_affineOnesBlockMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

end GraphKMatrices

/-! ### 3. Remark 5.1: Vertex Cuts and Spanning Supergraph Embedding into $K(n, k, p)$ -/

section Remark51

/-- A finite vertex subset `S : Finset V` is a `k`-vertex cut of a simple graph `G` if `#S = k`,
`(S : Set V)ᶜ` is nonempty, and `G.induce (S : Set V)ᶜ` is not preconnected. -/
def IsSimpleGraphKVertexCut {V : Type*} (k : ℕ) (G : SimpleGraph V) (S : Finset V) : Prop :=
  #S = k ∧ ((S : Set V)ᶜ).Nonempty ∧ ¬ (G.induce (S : Set V)ᶜ).Preconnected

/-- Definitional unfolding of `IsSimpleGraphKVertexCut`. -/
lemma isSimpleGraphKVertexCut_def {V : Type*} (k : ℕ) (G : SimpleGraph V) (S : Finset V) :
    IsSimpleGraphKVertexCut k G S =
      (#S = k ∧ ((S : Set V)ᶜ).Nonempty ∧ ¬ (G.induce (S : Set V)ᶜ).Preconnected) := rfl

/-- Conjunctive characterization of `IsSimpleGraphKVertexCut`. -/
@[simp, grind =]
theorem isSimpleGraphKVertexCut_iff {V : Type*} {k : ℕ} {G : SimpleGraph V} {S : Finset V} :
    IsSimpleGraphKVertexCut k G S ↔
      #S = k ∧ ((S : Set V)ᶜ).Nonempty ∧ ¬ (G.induce (S : Set V)ᶜ).Preconnected := Iff.rfl

/-- Every connected graph `G ∈ \mathcal{C}(n, k)` (`1 ≤ k ≤ n - 2`) admits a `k`-vertex cut `S`. -/
theorem exists_isKVertexCut_of_inConnClass {n k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hG : InConnClass n k G) :
    ∃ S : Finset V, IsSimpleGraphKVertexCut k G S := by
  classical
  rcases hG with ⟨hcard, hconn, hvc⟩
  have : Nonempty V := hconn.nonempty
  have hvc_k : G.IsVertexConnected k :=
    (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity k).mpr (by rw [hvc])
  have hnot_vc_k1 : ¬ G.IsVertexConnected ((k + 1 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.isVertexConnected_iff_le_vertexConnectivity (k + 1), hvc]
    intro hle
    have hlt : (k + 1 : ℕ) ≤ k := by exact_mod_cast hle
    omega
  rw [SimpleGraph.isVertexConnected_iff] at hvc_k hnot_vc_k1
  have hcard_k1 : ((k + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card, hcard]
    have hlt : k + 2 ≤ n := by omega
    exact_mod_cast hlt
  have hex : ∃ s : Set V, s.encard < ((k + 1 : ℕ) : ℕ∞) ∧ ¬ (G.induce sᶜ).Preconnected := by
    by_contra! hall
    exact hnot_vc_k1 ⟨hcard_k1, fun {s} hs ↦ hall s hs⟩
  obtain ⟨s, hs_lt, hnot_pre⟩ := hex
  have hs_fin : s.Finite := Set.encard_lt_top_iff.mp (hs_lt.trans (ENat.natCast_lt_top (k + 1)))
  let S : Finset V := hs_fin.toFinset
  have hS_set : (S : Set V) = s := hs_fin.coe_toFinset
  have hS_lt : #S < k + 1 := by
    have henc : s.encard = (#S : ℕ∞) := by
      rw [← hS_set, Set.encard_coe_eq_coe_finsetCard]
    rw [henc, Nat.cast_lt] at hs_lt
    exact hs_lt
  have hS_ge : k ≤ #S := by
    by_contra hlt
    have henc : s.encard < (k : ℕ∞) := by
      rw [← hS_set, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]
      omega
    exact hnot_pre (hvc_k.2 henc)
  have hS_eq : #S = k := by omega
  have hcompl_ne : ((S : Set V)ᶜ).Nonempty := by
    have hlt_univ : #S < #(Finset.univ : Finset V) := by rw [Finset.card_univ, hcard]; omega
    obtain ⟨v, -, hvS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    exact ⟨v, hvS⟩
  exact ⟨S, hS_eq, hcompl_ne, hS_set.symm ▸ hnot_pre⟩

private def sigmaBlockEquiv {n k p : ℕ} {V : Type*} (blk : V → Fin 3)
    (e₀ : {v : V // blk v = 0} ≃ Fin p)
    (e₁ : {v : V // blk v = 1} ≃ Fin k)
    (e₂ : {v : V // blk v = 2} ≃ Fin (n - p - k)) :
    (Σ i : Fin 3, {v : V // blk v = i}) ≃ GraphKVertex n k p where
  toFun
    | ⟨⟨0, _⟩, x⟩ => ⟨0, e₀ x⟩
    | ⟨⟨1, _⟩, x⟩ => ⟨1, e₁ x⟩
    | ⟨⟨2, _⟩, x⟩ => ⟨2, e₂ x⟩
  invFun
    | ⟨⟨0, _⟩, y⟩ => ⟨0, e₀.symm y⟩
    | ⟨⟨1, _⟩, y⟩ => ⟨1, e₁.symm y⟩
    | ⟨⟨2, _⟩, y⟩ => ⟨2, e₂.symm y⟩
  left_inv x := by
    rcases x with ⟨i, x'⟩
    fin_cases i
    · exact Sigma.ext rfl (heq_of_eq (e₀.symm_apply_apply x'))
    · exact Sigma.ext rfl (heq_of_eq (e₁.symm_apply_apply x'))
    · exact Sigma.ext rfl (heq_of_eq (e₂.symm_apply_apply x'))
  right_inv y := by
    rcases y with ⟨i, y'⟩
    fin_cases i
    · exact Sigma.ext rfl (heq_of_eq (e₀.apply_symm_apply y'))
    · exact Sigma.ext rfl (heq_of_eq (e₁.apply_symm_apply y'))
    · exact Sigma.ext rfl (heq_of_eq (e₂.apply_symm_apply y'))

private lemma sigmaBlockEquiv_fst {n k p : ℕ} {V : Type*} (blk : V → Fin 3)
    (e₀ : {v : V // blk v = 0} ≃ Fin p)
    (e₁ : {v : V // blk v = 1} ≃ Fin k)
    (e₂ : {v : V // blk v = 2} ≃ Fin (n - p - k))
    (x : Σ i : Fin 3, {v : V // blk v = i}) :
    (sigmaBlockEquiv blk e₀ e₁ e₂ x).1 = x.1 := by
  rcases x with ⟨i, x'⟩
  fin_cases i <;> rfl

/-- **Remark 5.1**: every graph `G ∈ \mathcal{C}(n, k)` (`1 ≤ k ≤ n - 2`) is a
spanning subgraph of some `H : SimpleGraph V` isomorphic to `graphK n k p` for some
`1 ≤ p ≤ n - k - 1`, yielding all four spectral radius comparisons with equality in each if and
only if `G = H`. -/
theorem exists_le_iso_graphK_of_inConnClass {n k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hG : InConnClass n k G) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ n - k - 1 ∧
      ∃ H : SimpleGraph V, G ≤ H ∧ Nonempty (H ≃g graphK n k p) ∧
        (graphAdjSpectralRadius G ≤ graphAdjSpectralRadius (graphK n k p) ∧
          (graphAdjSpectralRadius G = graphAdjSpectralRadius (graphK n k p) ↔ G = H)) ∧
        (graphSignlessLapSpectralRadius G ≤ graphSignlessLapSpectralRadius (graphK n k p) ∧
          (graphSignlessLapSpectralRadius G =
            graphSignlessLapSpectralRadius (graphK n k p) ↔ G = H)) ∧
        (distSpectralRadius (graphK n k p) ≤ distSpectralRadius G ∧
          (distSpectralRadius G = distSpectralRadius (graphK n k p) ↔ G = H)) ∧
        (SimpleGraph.distSignlessLapSpectralRadius (graphK n k p) ≤
            SimpleGraph.distSignlessLapSpectralRadius G ∧
          (SimpleGraph.distSignlessLapSpectralRadius G =
            SimpleGraph.distSignlessLapSpectralRadius (graphK n k p) ↔ G = H)) := by
  classical
  obtain ⟨S, hS_card, _, hnot_pre⟩ := exists_isKVertexCut_of_inConnClass hk1 hkn hG
  rcases hG with ⟨hcard, hG_conn, -⟩
  have hnot_pre' : ¬ ∀ u v : ↑((S : Set V)ᶜ), (G.induce (S : Set V)ᶜ).Reachable u v := hnot_pre
  push Not at hnot_pre'
  obtain ⟨u₀, v₀, hnot_reach⟩ := hnot_pre'
  let V₁ : Finset V := Finset.univ.filter fun x : V ↦
    ∃ hx : x ∉ (S : Set V), (G.induce (S : Set V)ᶜ).Reachable ⟨x, hx⟩ u₀
  have hu₀_mem : u₀.1 ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀.2, .refl u₀⟩
  have hv₀_not : v₀.1 ∉ V₁ := by
    rw [Finset.mem_filter]
    rintro ⟨-, hv₀_notS, hreach⟩
    exact hnot_reach hreach.symm
  have hV₁_disj_S : Disjoint V₁ S := by
    rw [Finset.disjoint_left]
    intro x hxV₁ hxS
    rcases (Finset.mem_filter.mp hxV₁).2 with ⟨hx_notS, -⟩
    exact hx_notS hxS
  let V₂ : Finset V := (Finset.univ \ S) \ V₁
  have hV₁_sub : V₁ ⊆ Finset.univ \ S :=
    fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hV₁_disj_S hx⟩
  have hv₀_mem : v₀.1 ∈ V₂ :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v₀.2⟩, hv₀_not⟩
  let p : ℕ := #V₁
  have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨u₀.1, hu₀_mem⟩
  have hsdiff_card : #(Finset.univ \ S) = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard, hS_card]
  have hV₂_card : #V₂ = n - p - k := by
    rw [Finset.card_sdiff_of_subset hV₁_sub, hsdiff_card]
    change n - k - p = n - p - k
    omega
  have hV₂_pos : 1 ≤ #V₂ := Finset.card_pos.mpr ⟨v₀.1, hv₀_mem⟩
  have hp_le : p ≤ n - k - 1 := by omega
  have hno_edge : ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v := by
    intro u huV₁ v hvV₂ hadj
    rcases (Finset.mem_filter.mp huV₁).2 with ⟨hu_notS, hreach_u⟩
    have hv_notS : v ∉ (S : Set V) := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvV₂).1).2
    have hv_notV₁ : v ∉ V₁ := (Finset.mem_sdiff.mp hvV₂).2
    have huv_ind : (G.induce (S : Set V)ᶜ).Adj ⟨u, hu_notS⟩ ⟨v, hv_notS⟩ := hadj
    exact hv_notV₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_notS,
      huv_ind.symm.reachable.trans hreach_u⟩)
  let blk : V → Fin 3 := fun v ↦ if v ∈ V₁ then 0 else if v ∈ S then 1 else 2
  have hblk0 : ∀ v : V, blk v = 0 ↔ v ∈ V₁ := fun v ↦ by
    dsimp only [blk]; split_ifs with h1 h2 <;> simp [h1]
  have hblk1 : ∀ v : V, blk v = 1 ↔ v ∈ S := fun v ↦ by
    dsimp only [blk]
    split_ifs with h1 h2
    · exact iff_of_false (by decide) (Finset.disjoint_left.mp hV₁_disj_S h1)
    · simp [h2]
    · simp [h2]
  have hblk2 : ∀ v : V, blk v = 2 ↔ v ∈ V₂ := fun v ↦ by
    dsimp only [blk, V₂]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · simp [h1, h2]
  let e₀ : {v : V // blk v = 0} ≃ Fin p :=
    (Equiv.subtypeEquivRight hblk0).trans (Fintype.equivFinOfCardEq (Fintype.card_coe V₁))
  let e₁ : {v : V // blk v = 1} ≃ Fin k :=
    (Equiv.subtypeEquivRight hblk1).trans
      (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS_card))
  let e₂ : {v : V // blk v = 2} ≃ Fin (n - p - k) :=
    (Equiv.subtypeEquivRight hblk2).trans
      (Fintype.equivFinOfCardEq ((Fintype.card_coe V₂).trans hV₂_card))
  let φ : V ≃ GraphKVertex n k p :=
    (Equiv.sigmaFiberEquiv blk).symm.trans (sigmaBlockEquiv blk e₀ e₁ e₂)
  have hφ_fst : ∀ v : V, (φ v).1 = blk v := fun v ↦ by
    dsimp only [φ, Equiv.trans_apply]
    rw [sigmaBlockEquiv_fst, Equiv.sigmaFiberEquiv_symm_apply_fst]
  let H : SimpleGraph V := SimpleGraph.comap φ (graphK n k p)
  let ψ : H ≃g graphK n k p :=
    { toEquiv := φ
      map_rel_iff' := Iff.rfl }
  have hGH : G ≤ H := fun u v hadj ↦ by
    change (graphK n k p).Adj (φ u) (φ v)
    rw [graphK_adj]
    refine ⟨φ.injective.ne hadj.ne, ?_⟩
    rintro (⟨hu0, hv2⟩ | ⟨hu2, hv0⟩)
    · rw [hφ_fst, hblk0] at hu0
      rw [hφ_fst, hblk2] at hv2
      exact hno_edge u hu0 v hv2 hadj
    · rw [hφ_fst, hblk2] at hu2
      rw [hφ_fst, hblk0] at hv0
      exact hno_edge v hv0 u hu2 hadj.symm
  have hH_conn : H.Connected := (ψ.connected_iff).mpr (connected_graphK hk1)
  have h_adj_eq := graphAdjSpectralRadius_eq_of_iso ψ
  have h_q_eq := graphSignlessLapSpectralRadius_eq_of_iso ψ
  have h_dist_eq := distSpectralRadius_eq_of_iso ψ
  have h_qd_eq := SimpleGraph.Iso.distSignlessLapSpectralRadius_eq ψ
  have hmono := graph_adj_signlessLap_mono hGH
  have hanti := graph_dist_distSignlessLap_anti hG_conn hGH
  refine ⟨p, hp1, hp_le, H, hGH, ⟨ψ⟩,
    ⟨h_adj_eq ▸ hmono.1, h_adj_eq ▸ graphAdjSpectralRadius_eq_iff_eq_of_le hH_conn hGH⟩,
    ⟨h_q_eq ▸ hmono.2, h_q_eq ▸ graphSignlessLapSpectralRadius_eq_iff_eq_of_le hH_conn hGH⟩,
    ⟨h_dist_eq ▸ hanti.1,
      eq_comm.trans (h_dist_eq ▸ distSpectralRadius_eq_iff_eq_of_le hG_conn hGH)⟩,
    ⟨h_qd_eq ▸ hanti.2,
      eq_comm.trans (h_qd_eq ▸ distSignlessLapSpectralRadius_eq_iff_eq_of_le hG_conn hGH)⟩⟩

end Remark51

end Papers.arxiv_1612_00648
