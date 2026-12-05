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

public import PaperLib.Combinatorics.Digraph.Components
public import Papers.arxiv_1612_00648.DigraphSpectra
public import Papers.arxiv_1612_00648.QuotientSpectrum
public import TauCeti.Combinatorics.Digraph.Connectivity

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Radius of Strongly Connected Digraphs with Given Connectivity

Formalizes Section 4 (`main.tex` lines 667–846) of Lihua You, Man
Yang, Jinxi Li, and Liyong Ren, *Spectrum of a class of matrices and its applications*
(`arXiv:1612.00648v1`), in Lean under standard Lean axioms.

## Main declarations

- `InOmega`, `inOmega_iff_of_iso`, `digraphDisjointUnion`, `digraphJoin`, `DigraphKVertex`,
  `digraphK`, `digraphKJoinForm`, `digraphKIsoJoinForm`, `inOmega_digraphK`, `digraphK_iso_iff`.
- `IsKVertexCut`, `exists_isKVertexCut_of_inOmega`, `scc_topological_ordering_induce_compl`,
  `not_exists_strict_scc_ordering_digraphK_four_one_two`, `exists_le_iso_digraphK_of_inOmega`.
- `digraphAdjSpectralRadius_le_of_inOmega`, `digraphSignlessLapSpectralRadius_le_of_inOmega`,
  `digraphDistSpectralRadius_ge_of_inOmega`, `digraphDistSignlessLapSpectralRadius_ge_of_inOmega`,
  `digraph_connectivity_spectral_bounds`, `roots_charpoly_lapMatrix_digraphK`,
  `roots_charpoly_distLapMatrix_digraphK`.

## Source correspondence

- Lines 669–695: `InOmega`, `digraphDisjointUnion`, `digraphJoin`, `digraphK`, `digraphKJoinForm`,
  `digraphKIsoJoinForm`, `inOmega_digraphK`, `digraphK_iso_iff`, and affine all-ones block forms.
- Proposition 4.1, Remark 4.2:
  `scc_topological_ordering_induce_compl`, `not_exists_strict_scc_ordering_digraphK_four_one_two`,
  `exists_le_iso_digraphK_of_inOmega`.
- Main Theorem (`\label{eq41}`–`\label{eq44}`) and Proposition 4.4:
  `digraph_connectivity_spectral_bounds`, `roots_charpoly_lapMatrix_digraphK`,
  `roots_charpoly_distLapMatrix_digraphK` (with complex counterparts).

## Formalization Notes

In `arXiv:1612.00648v1`, Proposition 4.1 (`\label{prop41}`, line 700) states that the SCCs
$\overrightarrow{G}_1, \ldots, \overrightarrow{G}_t$ of $\overrightarrow{G} - S$ admit an ordering
placing every tail of $v \in V(\overrightarrow{G}_i)$ in $\bigcup_{j=1}^{i-1} \overrightarrow{G}_j$.
Any SCC of size $\ge 2$ has internal arcs with tails in $\overrightarrow{G}_i$
(`not_exists_strict_scc_ordering_digraphK_four_one_two` on $\overrightarrow{K}(4, 1, 2)$); the
condensation ordering (`scc_topological_ordering_induce_compl`) places inter-component tails in
$\bigcup_{j=1}^{i-1} \overrightarrow{G}_j$, which suffices for Remark 4.2.
-/
public section
open Finset Function Relation
open scoped Matrix
namespace Papers.arxiv_1612_00648
/-! ### 1. Class $\Omega(n, k)$, Digraph Join, and $\overrightarrow{K}(n, k, p)$ -/
section OmegaAndDigraphK
/-- Membership in $\Omega(n, k)$: loopless strongly connected `n`-vertex digraph with connectivity
`k`. -/
def InOmega (n k : ℕ) {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  Fintype.card V = n ∧ D.IsLoopless ∧ D.IsStronglyConnected ∧
    TauCeti.vertexStrongConnectivity D.AdjHom = k
/-- Definitional unfolding of `InOmega`. -/
lemma inOmega_def (n k : ℕ) {V : Type*} [Fintype V] (D : Digraph V) :
    InOmega n k D = (Fintype.card V = n ∧ D.IsLoopless ∧ D.IsStronglyConnected ∧
      TauCeti.vertexStrongConnectivity D.AdjHom = k) := by rfl
/-- Conjunctive characterization of `InOmega`. -/
@[simp, grind =] theorem inOmega_iff {n k : ℕ} {V : Type*} [Fintype V] {D : Digraph V} :
    InOmega n k D ↔ Fintype.card V = n ∧ D.IsLoopless ∧ D.IsStronglyConnected ∧
      TauCeti.vertexStrongConnectivity D.AdjHom = k := by rfl
private lemma isVertexStrong_of_iso {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {k : ℕ} (h : TauCeti.IsVertexStrong D.AdjHom k) : TauCeti.IsVertexStrong E.AdjHom k := by
  rw [Digraph.isVertexStrong_iff] at h ⊢
  refine ⟨(ENat.card_congr φ.toEquiv) ▸ h.1, fun Y hY s t ↦ ?_⟩
  let Z : Finset V := Y.map φ.symm.toEmbedding
  have hmem : ∀ w : W, w ∉ Y → φ.symm w ∉ (Z : Set V) := fun w hw hmemZ ↦ by
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hmemZ) with ⟨y, hy, heq⟩
    exact hw (φ.symm.injective heq.symm ▸ hy)
  let s' : ↑((Z : Set V)ᶜ) := ⟨φ.symm s.1, hmem s.1 s.2⟩
  let t' : ↑((Z : Set V)ᶜ) := ⟨φ.symm t.1, hmem t.1 t.2⟩
  have hpush : ∀ {a b : ↑((Z : Set V)ᶜ)}, ReflTransGen (D.induce (Z : Set V)ᶜ).Adj a b →
      ∀ (ha : φ a.1 ∉ (Y : Set W)) (hb : φ b.1 ∉ (Y : Set W)),
        ReflTransGen (E.induce (Y : Set W)ᶜ).Adj ⟨φ a.1, ha⟩ ⟨φ b.1, hb⟩ := by
    intro a b hab; induction hab with
    | refl => intro _ _; exact .refl
    | @tail x _ _ hxy ih =>
      intro ha hy
      have hx : φ x.1 ∉ (Y : Set W) := fun hxY ↦
        x.2 (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨φ x.1, hxY, φ.symm_apply_apply x.1⟩))
      exact (ih ha hx).tail (Digraph.induce_adj.mpr (φ.map_rel_iff.mpr (Digraph.induce_adj.mp hxy)))
  have hs2 : φ s'.1 ∉ (Y : Set W) := by
    change φ (φ.symm s.1) ∉ (Y : Set W); rw [φ.apply_symm_apply]; exact s.2
  have ht2 : φ t'.1 ∉ (Y : Set W) := by
    change φ (φ.symm t.1) ∉ (Y : Set W); rw [φ.apply_symm_apply]; exact t.2
  have hst := hpush (h.2 Z (by simpa [Z] using hY) s' t') hs2 ht2
  have hs_eq : (⟨φ s'.1, hs2⟩ : ↑((Y : Set W)ᶜ)) = s := Subtype.ext (φ.apply_symm_apply s.1)
  have ht_eq : (⟨φ t'.1, ht2⟩ : ↑((Y : Set W)ᶜ)) = t := Subtype.ext (φ.apply_symm_apply t.1)
  rwa [hs_eq, ht_eq] at hst
private lemma enat_eq_of_forall_natCast_le_iff {a b : ℕ∞}
    (h : ∀ k : ℕ, (k : ℕ∞) ≤ a ↔ (k : ℕ∞) ≤ b) : a = b := by
  by_cases ha : a = ⊤ <;> by_cases hb : b = ⊤
  · rw [ha, hb]
  · let m := b.toNat; have hb' : (m : ℕ∞) = b := ENat.natCast_toNat hb
    exact absurd (Nat.cast_le.mp (hb' ▸ (h (m + 1)).mp (ha ▸ le_top) :
      ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞))) (by omega)
  · let m := a.toNat; have ha' : (m : ℕ∞) = a := ENat.natCast_toNat ha
    exact absurd (Nat.cast_le.mp (ha' ▸ (h (m + 1)).mpr (hb ▸ le_top) :
      ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞))) (by omega)
  · let ma := a.toNat; let mb := b.toNat
    have ha' : (ma : ℕ∞) = a := ENat.natCast_toNat ha
    have hb' : (mb : ℕ∞) = b := ENat.natCast_toNat hb
    have h1 : (ma : ℕ∞) ≤ (mb : ℕ∞) := hb' ▸ (h ma).mp (ha' ▸ le_rfl)
    have h2 : (mb : ℕ∞) ≤ (ma : ℕ∞) := ha' ▸ (h mb).mpr (hb' ▸ le_rfl)
    rw [← ha', ← hb', le_antisymm (Nat.cast_le.mp h1) (Nat.cast_le.mp h2)]
private lemma vertexStrongConnectivity_eq_of_iso {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    TauCeti.vertexStrongConnectivity D.AdjHom = TauCeti.vertexStrongConnectivity E.AdjHom := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := φ.toEquiv.symm.isEmpty; simp
  · have : Nonempty W := hV.map φ
    refine enat_eq_of_forall_natCast_le_iff fun k ↦ ?_
    rw [← TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity,
      ← TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity]
    exact ⟨isVertexStrong_of_iso φ, isVertexStrong_of_iso φ.symm⟩
private lemma isStronglyConnected_iff_of_iso {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.IsStronglyConnected ↔ E.IsStronglyConnected := by
  have heq : D.mapEquiv φ.toEquiv = E := by
    ext u v; change D.Adj (φ.symm u) (φ.symm v) ↔ E.Adj u v
    simpa only [φ.apply_symm_apply] using (φ.map_rel_iff (a := φ.symm u) (b := φ.symm v)).symm
  rw [← heq, Digraph.isStronglyConnected_mapEquiv_iff]
/-- Digraph isomorphisms preserve and reflect membership in $\Omega(n, k)$. -/
theorem inOmega_iff_of_iso {n k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : InOmega n k D ↔ InOmega n k E := by
  rw [inOmega_iff, inOmega_iff, Fintype.card_congr φ.toEquiv, φ.isLoopless_iff,
    isStronglyConnected_iff_of_iso φ, vertexStrongConnectivity_eq_of_iso φ]
/-- Transporting `InOmega n k D` forward along a digraph isomorphism `φ : D.Iso E`. -/
theorem InOmega.of_iso {n k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (h : InOmega n k D) (φ : D.Iso E) : InOmega n k E :=
  (inOmega_iff_of_iso φ).mp h

/-- Disjoint union `D₁ ∪ D₂` of two digraphs on `V₁ ⊕ V₂`, keeping only internal arcs. -/
def digraphDisjointUnion {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    Digraph (V₁ ⊕ V₂) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => D₁.Adj a b | Sum.inr a, Sum.inr b => D₂.Adj a b | _, _ => False
/-- Definitional unfolding of `digraphDisjointUnion`. -/
lemma digraphDisjointUnion_def {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    digraphDisjointUnion D₁ D₂ = ⟨fun u v ↦ match u, v with
      | Sum.inl u₁, Sum.inl v₁ => D₁.Adj u₁ v₁
      | Sum.inr u₂, Sum.inr v₂ => D₂.Adj u₂ v₂ | _, _ => False⟩ := by rfl
/-- Adjacency in `digraphDisjointUnion D₁ D₂` on `(Sum.inl u₁, Sum.inl v₁)`. -/
@[simp, grind =] theorem digraphDisjointUnion_adj_inl_inl {V₁ V₂ : Type*} (D₁ : Digraph V₁)
    (D₂ : Digraph V₂) (u₁ v₁ : V₁) :
    (digraphDisjointUnion D₁ D₂).Adj (Sum.inl u₁) (Sum.inl v₁) ↔ D₁.Adj u₁ v₁ := by rfl
/-- Adjacency in `digraphDisjointUnion D₁ D₂` on `(Sum.inr u₂, Sum.inr v₂)`. -/
@[simp, grind =] theorem digraphDisjointUnion_adj_inr_inr {V₁ V₂ : Type*} (D₁ : Digraph V₁)
    (D₂ : Digraph V₂) (u₂ v₂ : V₂) :
    (digraphDisjointUnion D₁ D₂).Adj (Sum.inr u₂) (Sum.inr v₂) ↔ D₂.Adj u₂ v₂ := by rfl
/-- No arc in `digraphDisjointUnion D₁ D₂` crosses from `V₁` to `V₂`. -/
@[simp] theorem digraphDisjointUnion_adj_inl_inr {V₁ V₂ : Type*} (D₁ : Digraph V₁)
    (D₂ : Digraph V₂) (u₁ : V₁) (v₂ : V₂) :
    ¬ (digraphDisjointUnion D₁ D₂).Adj (Sum.inl u₁) (Sum.inr v₂) := by exact id
/-- No arc in `digraphDisjointUnion D₁ D₂` crosses from `V₂` to `V₁`. -/
@[simp] theorem digraphDisjointUnion_adj_inr_inl {V₁ V₂ : Type*} (D₁ : Digraph V₁)
    (D₂ : Digraph V₂) (u₂ : V₂) (v₁ : V₁) :
    ¬ (digraphDisjointUnion D₁ D₂).Adj (Sum.inr u₂) (Sum.inl v₁) := by exact id

/-- Directed join $D_1 \bigtriangledown D_2$ on `V₁ ⊕ V₂`, adding all bidirectional cross-arcs. -/
def digraphJoin {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂) : Digraph (V₁ ⊕ V₂) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => D₁.Adj a b | Sum.inr a, Sum.inr b => D₂.Adj a b | _, _ => True
/-- Definitional unfolding of `digraphJoin`. -/
lemma digraphJoin_def {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    digraphJoin D₁ D₂ = ⟨fun u v ↦ match u, v with
      | Sum.inl u₁, Sum.inl v₁ => D₁.Adj u₁ v₁
      | Sum.inr u₂, Sum.inr v₂ => D₂.Adj u₂ v₂ | _, _ => True⟩ := by rfl
/-- Adjacency in `digraphJoin D₁ D₂` on `(Sum.inl u₁, Sum.inl v₁)`. -/
@[simp, grind =] theorem digraphJoin_adj_inl_inl {V₁ V₂ : Type*} (D₁ : Digraph V₁)
    (D₂ : Digraph V₂) (u₁ v₁ : V₁) :
    (digraphJoin D₁ D₂).Adj (Sum.inl u₁) (Sum.inl v₁) ↔ D₁.Adj u₁ v₁ := by rfl
/-- Adjacency in `digraphJoin D₁ D₂` on `(Sum.inr u₂, Sum.inr v₂)`. -/
@[simp, grind =] theorem digraphJoin_adj_inr_inr {V₁ V₂ : Type*} (D₁ : Digraph V₁)
    (D₂ : Digraph V₂) (u₂ v₂ : V₂) :
    (digraphJoin D₁ D₂).Adj (Sum.inr u₂) (Sum.inr v₂) ↔ D₂.Adj u₂ v₂ := by rfl
/-- Every vertex in `V₁` has an arc to every vertex in `V₂` in `digraphJoin D₁ D₂`. -/
@[simp] theorem digraphJoin_adj_inl_inr {V₁ V₂ : Type*} (D₁ : Digraph V₁)
    (D₂ : Digraph V₂) (u₁ : V₁) (v₂ : V₂) :
    (digraphJoin D₁ D₂).Adj (Sum.inl u₁) (Sum.inr v₂) := by trivial
/-- Every vertex in `V₂` has an arc to every vertex in `V₁` in `digraphJoin D₁ D₂`. -/
@[simp] theorem digraphJoin_adj_inr_inl {V₁ V₂ : Type*} (D₁ : Digraph V₁)
    (D₂ : Digraph V₂) (u₂ : V₂) (v₁ : V₁) :
    (digraphJoin D₁ D₂).Adj (Sum.inr u₂) (Sum.inl v₁) := by trivial

/-- Vertex type `Σ i : Fin 3, Fin (![p, k, n - p - k] i)` of $\overrightarrow{K}(n, k, p)$. -/
abbrev DigraphKVertex (n k p : ℕ) : Type := Σ i : Fin 3, Fin (![p, k, n - p - k] i)
/-- Extremal digraph $\overrightarrow{K}(n, k, p)$ on `DigraphKVertex n k p`. -/
def digraphK (n k p : ℕ) : Digraph (DigraphKVertex n k p) where
  Adj u v := u ≠ v ∧ ¬ (u.1 = 2 ∧ v.1 = 0)
/-- Definitional unfolding of `digraphK`. -/
lemma digraphK_def (n k p : ℕ) :
    digraphK n k p = ⟨fun u v ↦ u ≠ v ∧ ¬ (u.1 = 2 ∧ v.1 = 0)⟩ := by rfl
/-- Adjacency characterization in `digraphK n k p`. -/
@[simp, grind =] theorem digraphK_adj (n k p : ℕ) (u v : DigraphKVertex n k p) :
    (digraphK n k p).Adj u v ↔ u ≠ v ∧ ¬ (u.1 = 2 ∧ v.1 = 0) := by rfl
/-- `digraphK n k p` is loopless for all `n, k, p`. -/
@[simp] theorem isLoopless_digraphK (n k p : ℕ) : (digraphK n k p).IsLoopless := by
  exact fun _ h ↦ h.1 rfl
private lemma forall_digraphKVertex {n k p : ℕ} {P : DigraphKVertex n k p → Prop}
    (h0 : ∀ x, P ⟨0, x⟩) (h1 : ∀ x, P ⟨1, x⟩) (h2 : ∀ x, P ⟨2, x⟩) : ∀ u, P u := fun ⟨i, x⟩ ↦ by
  revert x; exact Fin.cases h0 (Fin.cases h1 (Fin.cases h2 fun j ↦ j.elim0)) i
private lemma fin_three_eq_two {i : Fin 3} (h0 : i ≠ 0) (h1 : i ≠ 1) : i = 2 := by
  fin_cases i <;> first | rfl | contradiction

/-- Join-and-union presentation of $\overrightarrow{K}(n,k,p)$. -/
def digraphKJoinForm (n k p : ℕ) : Digraph (Fin k ⊕ (Fin p ⊕ Fin (n - p - k))) :=
  digraphJoin (⊤ : Digraph (Fin k)).loopless
    (digraphDisjointUnion (⊤ : Digraph (Fin p)).loopless
      (⊤ : Digraph (Fin (n - p - k))).loopless) ⊔
  Digraph.ofArcSet {e | ∃ (u : Fin p) (v : Fin (n - p - k)),
    e = (Sum.inr (Sum.inl u), Sum.inr (Sum.inr v))}
/-- Definitional unfolding of `digraphKJoinForm`. -/
lemma digraphKJoinForm_def (n k p : ℕ) :
    digraphKJoinForm n k p =
      digraphJoin (⊤ : Digraph (Fin k)).loopless
        (digraphDisjointUnion (⊤ : Digraph (Fin p)).loopless
          (⊤ : Digraph (Fin (n - p - k))).loopless) ⊔
      Digraph.ofArcSet {e | ∃ (u : Fin p) (v : Fin (n - p - k)),
        e = (Sum.inr (Sum.inl u), Sum.inr (Sum.inr v))} := by rfl
/-- Adjacency characterization for `digraphKJoinForm`. -/
@[simp, grind =] theorem digraphKJoinForm_adj (n k p : ℕ)
    (u v : Fin k ⊕ (Fin p ⊕ Fin (n - p - k))) :
    (digraphKJoinForm n k p).Adj u v ↔
      (digraphJoin (⊤ : Digraph (Fin k)).loopless
        (digraphDisjointUnion (⊤ : Digraph (Fin p)).loopless
          (⊤ : Digraph (Fin (n - p - k))).loopless)).Adj u v ∨
      ∃ (a : Fin p) (b : Fin (n - p - k)),
        (u, v) = (Sum.inr (Sum.inl a), Sum.inr (Sum.inr b)) := by rfl
/-- Explicit digraph isomorphism between `digraphK n k p` and `digraphKJoinForm n k p`. -/
def digraphKIsoJoinForm (n k p : ℕ) : (digraphK n k p).Iso (digraphKJoinForm n k p) where
  toEquiv :=
    { toFun := fun u ↦ Fin.cases (fun x ↦ Sum.inr (Sum.inl x))
        (Fin.cases (fun x ↦ Sum.inl x)
          (Fin.cases (fun x ↦ Sum.inr (Sum.inr x)) fun j ↦ j.elim0)) u.1 u.2
      invFun := fun
        | Sum.inl x => ⟨1, x⟩ | Sum.inr (Sum.inl x) => ⟨0, x⟩ | Sum.inr (Sum.inr x) => ⟨2, x⟩
      left_inv := by exact forall_digraphKVertex (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      right_inv := by rintro (x | x | x) <;> rfl }
  map_rel_iff' := fun {a b} ↦ by
    rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩
    revert x; refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun m ↦ m.elim0)) i <;> intro x <;>
      (revert y; refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun m ↦ m.elim0)) j <;>
        intro y <;> simp only [Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ] <;>
        dsimp at x y ⊢ <;> simp [Sigma.ext_iff])
/-- Cardinality of `DigraphKVertex n k p` when `p + k ≤ n`. -/
theorem card_digraphKVertex {n k p : ℕ} (hpk : p + k ≤ n) :
    Fintype.card (DigraphKVertex n k p) = n := by
  rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]; rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]; omega
private lemma card_filter_digraphKVertex_fst (n k p : ℕ) (i : Fin 3) :
    #(Finset.univ.filter fun u : DigraphKVertex n k p ↦ u.1 = i) = ![p, k, n - p - k] i := by
  rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
  exacts [by simp, fun a _ hai ↦ by simp [hai], fun hi ↦ absurd (Finset.mem_univ i) hi]
/-- Strong connectivity of `digraphK n k p` whenever `1 ≤ k`. -/
theorem isStronglyConnected_digraphK {n k p : ℕ} (hk1 : 1 ≤ k) :
    (digraphK n k p).IsStronglyConnected := by
  let w : DigraphKVertex n k p := ⟨1, ⟨0, hk1⟩⟩; intro u v
  have huw : ReflTransGen (digraphK n k p).Adj u w :=
    if h : u = w then h ▸ .refl else .single ⟨h, by simp [w]⟩
  have hwv : ReflTransGen (digraphK n k p).Adj w v :=
    if h : w = v then h ▸ .refl else .single ⟨h, by simp [w]⟩
  exact huw.trans hwv
private lemma block_two_closed_of_disjoint_block_one {n k p : ℕ}
    {Z : Finset (DigraphKVertex n k p)} (hZ1 : ∀ u : DigraphKVertex n k p, u.1 = 1 → u ∈ Z)
    {a b : ↑((Z : Set (DigraphKVertex n k p))ᶜ)}
    (hab : ReflTransGen ((digraphK n k p).induce (Z : Set _)ᶜ).Adj a b)
    (ha : a.1.1 = 2) : b.1.1 = 2 := by
  induction hab with
  | refl => exact ha
  | @tail _ y _ hxy ih =>
    exact fin_three_eq_two (fun hy0 ↦ (Digraph.induce_adj.mp hxy).2 ⟨ih, hy0⟩)
      (fun hy1 ↦ y.2 (hZ1 y.1 hy1))
/-- For `1 ≤ k` and `1 ≤ p ≤ n - k - 1`, `digraphK n k p` belongs to $\Omega(n, k)$. -/
theorem inOmega_digraphK {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - k - 1) : InOmega n k (digraphK n k p) := by
  have hq1 : 1 ≤ n - p - k := by omega
  have hcard : Fintype.card (DigraphKVertex n k p) = n := card_digraphKVertex (by omega)
  have : Nonempty (DigraphKVertex n k p) := ⟨⟨1, ⟨0, hk1⟩⟩⟩
  refine ⟨hcard, isLoopless_digraphK n k p, isStronglyConnected_digraphK hk1, le_antisymm ?_ ?_⟩
  · have hnot_vs : ¬ TauCeti.IsVertexStrong (digraphK n k p).AdjHom (k + 1) := by
      rw [Digraph.isVertexStrong_iff]; rintro ⟨-, hcut⟩
      let Z : Finset (DigraphKVertex n k p) := Finset.univ.filter fun u ↦ u.1 = 1
      have hZ_card : #Z < k + 1 := by rw [card_filter_digraphKVertex_fst]; simp
      let s : ↑((Z : Set (DigraphKVertex n k p))ᶜ) := ⟨⟨2, ⟨0, hq1⟩⟩, by simp [Z]⟩
      let t : ↑((Z : Set (DigraphKVertex n k p))ᶜ) := ⟨⟨0, ⟨0, hp1⟩⟩, by simp [Z]⟩
      have ht2 := block_two_closed_of_disjoint_block_one
        (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) (hcut Z hZ_card s t) rfl
      simp [t] at ht2
    have hnot_le := mt (TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity (k + 1)).mpr hnot_vs
    have hlt_top : TauCeti.vertexStrongConnectivity (digraphK n k p).AdjHom ≠ ⊤ :=
      ne_top_of_lt (TauCeti.vertexStrongConnectivity_lt_card (Q := (digraphK n k p).AdjHom))
    let m := (TauCeti.vertexStrongConnectivity (digraphK n k p).AdjHom).toNat
    have hcoe : (m : ℕ∞) = TauCeti.vertexStrongConnectivity (digraphK n k p).AdjHom :=
      ENat.natCast_toNat hlt_top
    rw [← hcoe, Nat.cast_le] at hnot_le ⊢; omega
  · rw [← TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity, Digraph.isVertexStrong_iff]
    refine ⟨by rw [ENat.card_eq_coe_fintype_card, hcard]; exact Nat.cast_lt.mpr (by omega),
      fun Z hZ s t ↦ ?_⟩
    let B₁ : Finset (DigraphKVertex n k p) := Finset.univ.filter fun u ↦ u.1 = 1
    have hB₁_card : #B₁ = k := by rw [card_filter_digraphKVertex_fst]; simp
    have hnot_sub : ¬ B₁ ⊆ Z := fun hsub ↦ by have := Finset.card_le_card hsub; omega
    obtain ⟨w, hwB₁, hwZ⟩ := Finset.not_subset.mp hnot_sub
    have hw1 : w.1 = 1 := (Finset.mem_filter.mp hwB₁).2
    let w' : ↑((Z : Set (DigraphKVertex n k p))ᶜ) := ⟨w, hwZ⟩
    have hsw : ReflTransGen ((digraphK n k p).induce (Z : Set _)ᶜ).Adj s w' :=
      if h : s = w' then h ▸ .refl else
        .single (Digraph.induce_adj.mpr ⟨Subtype.coe_ne_coe.mpr h, by simp [w', hw1]⟩)
    have hwt : ReflTransGen ((digraphK n k p).induce (Z : Set _)ᶜ).Adj w' t :=
      if h : w' = t then h ▸ .refl else
        .single (Digraph.induce_adj.mpr ⟨Subtype.coe_ne_coe.mpr h, by simp [w', hw1]⟩)
    exact hsw.trans hwt
/-- Exact vertex out-degrees in `digraphK n k p` when `p + k ≤ n`. -/
theorem outDegree_digraphK {n k p : ℕ} (hpk : p + k ≤ n) (u : DigraphKVertex n k p) :
    (digraphK n k p).outDegree u = if u.1 = 2 then n - p - 1 else n - 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]; split_ifs with hu2
  · have hu_mem : u ∈ (Finset.univ.filter fun v : DigraphKVertex n k p ↦ v.1 ≠ 0) := by simp [hu2]
    have hfilt : (Finset.univ.filter fun v ↦ (digraphK n k p).Adj u v) =
        (Finset.univ.filter fun v : DigraphKVertex n k p ↦ v.1 ≠ 0).erase u := by
      ext v; simp [hu2, eq_comm]
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun v : DigraphKVertex n k p ↦ v.1 = 0)
    have hne : (Finset.univ.filter fun v : DigraphKVertex n k p ↦ ¬ v.1 = 0) =
        Finset.univ.filter (fun v ↦ v.1 ≠ 0) := Finset.filter_congr fun _ _ ↦ Iff.rfl
    rw [hne, Finset.card_univ, card_digraphKVertex hpk, card_filter_digraphKVertex_fst] at hpart
    simp only [Matrix.cons_val_zero] at hpart; rw [hfilt, Finset.card_erase_of_mem hu_mem]; omega
  · have hfilt : (Finset.univ.filter fun v ↦ (digraphK n k p).Adj u v) = Finset.univ.erase u := by
      ext v; simp [hu2, eq_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      card_digraphKVertex hpk]
/-- Isomorphism uniqueness of $\overrightarrow{K}(n, k, p)$ across `1 ≤ p ≤ n - k - 1`. -/
theorem digraphK_iso_iff {n k p₁ p₂ : ℕ} (hk1 : 1 ≤ k)
    (hp₁ : 1 ≤ p₁) (hp₁n : p₁ ≤ n - k - 1) (hp₂ : 1 ≤ p₂) (hp₂n : p₂ ≤ n - k - 1) :
    Nonempty ((digraphK n k p₁).Iso (digraphK n k p₂)) ↔ p₁ = p₂ := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ ⟨h ▸ RelIso.refl _⟩⟩
  have hcount : ∀ {p : ℕ}, 1 ≤ p → p ≤ n - k - 1 →
      #(Finset.univ.filter fun u : DigraphKVertex n k p ↦
        (digraphK n k p).outDegree u = n - 1) = p + k := fun {p} hp hpn ↦ by
    have hfilt : (Finset.univ.filter fun u : DigraphKVertex n k p ↦
        (digraphK n k p).outDegree u = n - 1) =
        Finset.univ.filter (fun u : DigraphKVertex n k p ↦ u.1 ≠ 2) := by
      ext u; rw [Finset.mem_filter, Finset.mem_filter, outDegree_digraphK (by omega)]
      split_ifs with hu2
      · simp only [hu2, ne_eq, not_true_eq_false, Finset.mem_univ, true_and, iff_false]; omega
      · simp [hu2]
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun u : DigraphKVertex n k p ↦ u.1 = 2)
    have hne : (Finset.univ.filter fun u : DigraphKVertex n k p ↦ ¬ u.1 = 2) =
        Finset.univ.filter (fun u ↦ u.1 ≠ 2) := Finset.filter_congr fun _ _ ↦ Iff.rfl
    rw [hne, Finset.card_univ, card_digraphKVertex (by omega),
      card_filter_digraphKVertex_fst] at hpart
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hpart; rw [hfilt]; omega
  have hbij : #(Finset.univ.filter fun u : DigraphKVertex n k p₁ ↦
      (digraphK n k p₁).outDegree u = n - 1) =
      #(Finset.univ.filter fun w : DigraphKVertex n k p₂ ↦
        (digraphK n k p₂).outDegree w = n - 1) :=
    Finset.card_bij (fun u _ ↦ φ u)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (φ.outDegree_eq u).trans (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ φ.injective h)
      (fun w hw ↦ ⟨φ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hd := φ.outDegree_eq (φ.symm w); rw [φ.apply_symm_apply] at hd
        exact hd.symm.trans (Finset.mem_filter.mp hw).2⟩, φ.apply_symm_apply w⟩)
  have hc1 := hcount hp₁ hp₁n; have hc2 := hcount hp₂ hp₂n; omega
/-- Exact pairwise directed distances in `digraphK n k p` when `1 ≤ k`. -/
theorem dist_digraphK {n k p : ℕ} (hk1 : 1 ≤ k) (u v : DigraphKVertex n k p) :
    (digraphK n k p).dist u v =
      if u = v then 0 else if u.1 = 2 ∧ v.1 = 0 then 2 else 1 := by
  have hsc := isStronglyConnected_digraphK (n := n) (p := p) hk1
  split_ifs with huv h20
  · subst huv; simp
  · have hnadj : ¬ (digraphK n k p).Adj u v := fun h ↦ h.2 h20
    have hne0 : (digraphK n k p).dist u v ≠ 0 := hsc.dist_eq_zero_iff.not.mpr huv
    have hne1 : (digraphK n k p).dist u v ≠ 1 := fun h1 ↦ hnadj (hsc.dist_eq_one_iff.mp h1).1
    let w : DigraphKVertex n k p := ⟨1, ⟨0, hk1⟩⟩
    have huw := hsc.dist_le_of_adj (u := u) (v := w) ⟨fun h ↦ by simp [h, w] at h20, by simp [w]⟩
    have hwv := hsc.dist_le_of_adj (u := w) (v := v) ⟨fun h ↦ by simp [← h, w] at h20, by simp [w]⟩
    have := hsc.dist_triangle u w v; omega
  · exact hsc.dist_eq_one_of_adj_of_ne ⟨huv, h20⟩ huv
/-- Exact directed vertex transmissions in `digraphK n k p` when `1 ≤ k` and `p + k ≤ n`. -/
theorem digraphTransmission_digraphK {n k p : ℕ} (hk1 : 1 ≤ k) (hpk : p + k ≤ n)
    (u : DigraphKVertex n k p) :
    digraphTransmission (digraphK n k p) u = if u.1 = 2 then n + p - 1 else n - 1 := by
  rw [digraphTransmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), Digraph.dist_self,
    zero_add, Finset.sum_congr rfl (g := fun v ↦ if u.1 = 2 ∧ v.1 = 0 then 2 else 1) fun v hv ↦ by
      rw [dist_digraphK hk1]; simp [(Finset.ne_of_mem_erase hv).symm]]
  split_ifs with hu2
  · have hrewrite : ∑ v ∈ Finset.univ.erase u, (if u.1 = 2 ∧ v.1 = 0 then 2 else 1) =
        ∑ v ∈ Finset.univ.erase u, (1 + if v.1 = 0 then 1 else 0) :=
      Finset.sum_congr rfl fun v _ ↦ by simp only [hu2, true_and]; split_ifs <;> rfl
    rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, card_digraphKVertex hpk]
    have hu_val : (if u.1 = 0 then 1 else 0) = 0 := by simp [hu2]
    have htot : ∑ v : DigraphKVertex n k p, (if v.1 = 0 then 1 else 0) = p := by
      rw [← Finset.card_filter, card_filter_digraphKVertex_fst]; simp
    have := Finset.add_sum_erase Finset.univ
      (fun v : DigraphKVertex n k p ↦ if v.1 = 0 then 1 else 0) (Finset.mem_univ u)
    omega
  · rw [Finset.sum_congr rfl (g := fun _ ↦ 1) (fun _ _ ↦ by simp [hu2]), Finset.sum_const,
      smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      card_digraphKVertex hpk]

/-- Block-matrix identification for the adjacency matrix $A(\overrightarrow{K}(n, k, p))$. -/
theorem adjMatrix_digraphK_eq_affineOnes (n k p : ℕ) :
    (digraphK n k p).adjMatrix ℝ =
      affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
        ![1, 1, 1] ![-1, -1, -1] !![1, 1, 1; 1, 1, 1; 0, 1, 1] := by
  classical
  ext u v; rw [Digraph.adjMatrix_apply, affineOnesBlockMatrix_apply]; by_cases huv : u = v
  · subst huv; rcases u with ⟨i, _⟩; fin_cases i <;> simp
  · simp only [huv, ↓reduceIte, digraphK_adj, ne_eq, not_false_eq_true, true_and]
    rcases u with ⟨i, _⟩; rcases v with ⟨j, _⟩; fin_cases i <;> fin_cases j <;> simp
/-- Block-matrix identification for $\mathcal{D}(\overrightarrow{K}(n, k, p))$ when `1 ≤ k`. -/
theorem distMatrix_digraphK_eq_affineOnes {n k p : ℕ} (hk1 : 1 ≤ k) :
    digraphDistMatrix (digraphK n k p) =
      affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
        ![1, 1, 1] ![-1, -1, -1] !![1, 1, 1; 1, 1, 1; 2, 1, 1] := by
  ext u v; rw [digraphDistMatrix_apply, dist_digraphK hk1, affineOnesBlockMatrix_apply]
  by_cases huv : u = v
  · subst huv; rcases u with ⟨i, _⟩; fin_cases i <;> simp
  · simp only [huv, ↓reduceIte]
    rcases u with ⟨i, _⟩; rcases v with ⟨j, _⟩; fin_cases i <;> fin_cases j <;> simp
private lemma deg_plus_smul_affineOnes {n k p : ℕ} {d₀ d₂ c : ℝ}
    (M B : Matrix (DigraphKVertex n k p) (DigraphKVertex n k p) ℝ)
    (p_vec : Fin 3 → ℝ) (s s' : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : B = affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
      ![1, 1, 1] ![-1, -1, -1] s)
    (hdiag : ∀ u, M u u = if u.1 = 2 then d₂ else d₀) (hoff : ∀ u v, u ≠ v → M u v = c * B u v)
    (hp_vec : ![d₀ - c, d₀ - c, d₂ - c] = p_vec) (hs' : c • s = s') :
    M = affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i)) ![c, c, c] p_vec s' := by
  subst hp_vec; subst hs'; ext u v; by_cases huv : u = v
  · subst huv; rw [hdiag, affineOnesBlockMatrix_apply]; rcases u with ⟨i, _⟩; fin_cases i <;> simp
  · rw [hoff u v huv, hB, affineOnesBlockMatrix_apply, affineOnesBlockMatrix_apply]
    simp only [huv, ↓reduceIte]; rcases u with ⟨i, _⟩; rcases v with ⟨j, _⟩
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul]
private lemma cast_sub_one_of_bounds {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - k - 1) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 ∧
    ((n - p - 1 : ℕ) : ℝ) = (n : ℝ) - p - 1 ∧ ((n + p - 1 : ℕ) : ℝ) = (n : ℝ) + p - 1 :=
  ⟨by exact_mod_cast Nat.cast_sub (by omega),
   by rw [Nat.sub_right_comm, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring,
   by rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]⟩
/-- Block-matrix identification for $Q(\overrightarrow{K}(n, k, p))$. -/
theorem signlessLapMatrix_digraphK_eq_affineOnes {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) : digraphSignlessLapMatrix (digraphK n k p) =
      affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
        ![1, 1, 1] ![(n : ℝ) - 2, (n : ℝ) - 2, (n : ℝ) - p - 2] !![1, 1, 1; 1, 1, 1; 0, 1, 1] := by
  obtain ⟨hn1, hnp1, -⟩ := cast_sub_one_of_bounds hk1 hp1 hpn
  exact deg_plus_smul_affineOnes (d₀ := (n : ℝ) - 1) (d₂ := (n : ℝ) - p - 1) (c := 1) _ _ _ _ _
    (adjMatrix_digraphK_eq_affineOnes n k p) (fun u ↦ by
      rw [digraphSignlessLapMatrix_apply_eq_of_isLoopless (isLoopless_digraphK n k p),
        outDegree_digraphK (by omega)]; split_ifs <;> simp [hn1, hnp1])
    (fun u v huv ↦ by rw [digraphSignlessLapMatrix_apply_ne _ huv, one_mul])
    (by ext i; fin_cases i <;> simp <;> ring) (by simp)
/-- Block-matrix identification for $\mathcal{Q}(\overrightarrow{K}(n, k, p))$. -/
theorem distSignlessLapMatrix_digraphK_eq_affineOnes {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) : digraphDistSignlessLapMatrix (digraphK n k p) =
      affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
        ![1, 1, 1] ![(n : ℝ) - 2, (n : ℝ) - 2, (n : ℝ) + p - 2] !![1, 1, 1; 1, 1, 1; 2, 1, 1] := by
  obtain ⟨hn1, -, hnp1⟩ := cast_sub_one_of_bounds hk1 hp1 hpn
  exact deg_plus_smul_affineOnes (d₀ := (n : ℝ) - 1) (d₂ := (n : ℝ) + p - 1) (c := 1) _ _ _ _ _
    (distMatrix_digraphK_eq_affineOnes hk1) (fun u ↦ by
      rw [digraphDistSignlessLapMatrix_apply_eq, digraphTransmission_digraphK hk1 (by omega)]
      split_ifs <;> simp [hn1, hnp1]) (fun u v huv ↦ by
      rw [digraphDistSignlessLapMatrix_apply_ne _ huv, ← digraphDistMatrix_apply, one_mul])
    (by ext i; fin_cases i <;> simp <;> ring) (by simp)
/-- Block-matrix identification for $L(\overrightarrow{K}(n, k, p))$. -/
theorem lapMatrix_digraphK_eq_affineOnes {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) : digraphLapMatrix (digraphK n k p) =
      affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
        ![-1, -1, -1] ![(n : ℝ), (n : ℝ), (n : ℝ) - p] !![-1, -1, -1; -1, -1, -1; 0, -1, -1] := by
  classical
  obtain ⟨hn1, hnp1, -⟩ := cast_sub_one_of_bounds hk1 hp1 hpn
  exact deg_plus_smul_affineOnes (d₀ := (n : ℝ) - 1) (d₂ := (n : ℝ) - p - 1) (c := -1) _ _ _ _ _
    (adjMatrix_digraphK_eq_affineOnes n k p) (fun u ↦ by
      rw [digraphLapMatrix_def, Matrix.sub_apply, digraphDegMatrix_apply_eq,
        outDegree_digraphK (by omega), Digraph.adjMatrix_apply]
      have : ¬ (digraphK n k p).Adj u u := isLoopless_digraphK n k p u
      split_ifs <;> simp [hn1, hnp1]) (fun u v huv ↦ by
      rw [digraphLapMatrix_def, Matrix.sub_apply, digraphDegMatrix_apply_ne _ huv, zero_sub,
        neg_one_mul])
    (by ext i; fin_cases i <;> simp) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
/-- Block-matrix identification for $\mathcal{L}(\overrightarrow{K}(n, k, p))$. -/
theorem distLapMatrix_digraphK_eq_affineOnes {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) : digraphDistLapMatrix (digraphK n k p) =
      affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i))
        ![-1, -1, -1] ![(n : ℝ), (n : ℝ), (n : ℝ) + p] !![-1, -1, -1; -1, -1, -1; -2, -1, -1] := by
  obtain ⟨hn1, -, hnp1⟩ := cast_sub_one_of_bounds hk1 hp1 hpn
  exact deg_plus_smul_affineOnes (d₀ := (n : ℝ) - 1) (d₂ := (n : ℝ) + p - 1) (c := -1) _ _ _ _ _
    (distMatrix_digraphK_eq_affineOnes hk1) (fun u ↦ by
      rw [digraphDistLapMatrix_def, Matrix.sub_apply, digraphTransmissionMatrix_apply_eq,
        digraphTransmission_digraphK hk1 (by omega), digraphDistMatrix_apply, Digraph.dist_self]
      split_ifs <;> simp [hn1, hnp1]) (fun u v huv ↦ by
      rw [digraphDistLapMatrix_def, Matrix.sub_apply, digraphTransmissionMatrix_apply_ne _ huv,
        zero_sub, neg_one_mul])
    (by ext i; fin_cases i <;> simp) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
private lemma nonempty_digraphKBlocks {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - k - 1) : ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) := fun i ↦ by
  fin_cases i; exacts [⟨⟨0, hp1⟩⟩, ⟨⟨0, hk1⟩⟩, ⟨⟨0, by change 0 < n - p - k; omega⟩⟩]
private lemma quotientMatrix_of_affineOnes_digraphK {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - k - 1) {M : Matrix (DigraphKVertex n k p) (DigraphKVertex n k p) ℝ}
    {l p_vec : Fin 3 → ℝ} {s B : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M = affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i)) l p_vec s)
    (hB : Matrix.of (fun i j : Fin 3 ↦ if i = j then l i * ![p, k, n - p - k] i + p_vec i
      else s i j * ![p, k, n - p - k] j) = B) : quotientMatrix Sigma.fst M = B := by
  let _ := nonempty_digraphKBlocks hk1 hp1 hpn
  rw [hM, quotientMatrix_affineOnesBlockMatrix, ← hB]; ext i j; simp_rw [Fintype.card_fin]
/-- Explicit $3 \times 3$ quotient matrix $B(A)$ of `(digraphK n k p).adjMatrix ℝ`. -/
theorem quotientMatrix_adjMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) : quotientMatrix Sigma.fst ((digraphK n k p).adjMatrix ℝ) =
      !![(p : ℝ) - 1, (k : ℝ), ((n - p - k : ℕ) : ℝ); (p : ℝ), (k : ℝ) - 1, ((n - p - k : ℕ) : ℝ);
         0, (k : ℝ), ((n - p - k : ℕ) : ℝ) - 1] :=
  quotientMatrix_of_affineOnes_digraphK hk1 hp1 hpn (adjMatrix_digraphK_eq_affineOnes n k p)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring)
/-- Explicit $3 \times 3$ quotient matrix $B(Q)$ of `digraphSignlessLapMatrix (digraphK n k p)`. -/
theorem quotientMatrix_signlessLapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    quotientMatrix Sigma.fst (digraphSignlessLapMatrix (digraphK n k p)) =
      !![(p : ℝ) + n - 2, (k : ℝ), ((n - p - k : ℕ) : ℝ);
         (p : ℝ), (k : ℝ) + n - 2, ((n - p - k : ℕ) : ℝ);
         0, (k : ℝ), ((n - p - k : ℕ) : ℝ) + n - p - 2] :=
  quotientMatrix_of_affineOnes_digraphK hk1 hp1 hpn
    (signlessLapMatrix_digraphK_eq_affineOnes hk1 hp1 hpn)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring)
/-- Explicit $3 \times 3$ quotient matrix $B(\mathcal{D})$ of `digraphDistMatrix` on `digraphK`. -/
theorem quotientMatrix_distMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    quotientMatrix Sigma.fst (digraphDistMatrix (digraphK n k p)) =
      !![(p : ℝ) - 1, (k : ℝ), ((n - p - k : ℕ) : ℝ); (p : ℝ), (k : ℝ) - 1, ((n - p - k : ℕ) : ℝ);
         2 * (p : ℝ), (k : ℝ), ((n - p - k : ℕ) : ℝ) - 1] :=
  quotientMatrix_of_affineOnes_digraphK hk1 hp1 hpn (distMatrix_digraphK_eq_affineOnes hk1)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring)
/-- Explicit $3 \times 3$ quotient matrix $B(\mathcal{Q})$ of `digraphDistSignlessLapMatrix`. -/
theorem quotientMatrix_distSignlessLapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    quotientMatrix Sigma.fst (digraphDistSignlessLapMatrix (digraphK n k p)) =
      !![(p : ℝ) + n - 2, (k : ℝ), ((n - p - k : ℕ) : ℝ);
         (p : ℝ), (k : ℝ) + n - 2, ((n - p - k : ℕ) : ℝ);
         2 * (p : ℝ), (k : ℝ), ((n - p - k : ℕ) : ℝ) + n + p - 2] :=
  quotientMatrix_of_affineOnes_digraphK hk1 hp1 hpn
    (distSignlessLapMatrix_digraphK_eq_affineOnes hk1 hp1 hpn)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring)
/-- Explicit $3 \times 3$ quotient matrix $B(L)$ of `digraphLapMatrix (digraphK n k p)`. -/
theorem quotientMatrix_lapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    quotientMatrix Sigma.fst (digraphLapMatrix (digraphK n k p)) =
      !![(n : ℝ) - p, -(k : ℝ), -((n - p - k : ℕ) : ℝ);
         -(p : ℝ), (n : ℝ) - k, -((n - p - k : ℕ) : ℝ); 0, -(k : ℝ), (k : ℝ)] := by
  have hq : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  exact quotientMatrix_of_affineOnes_digraphK hk1 hp1 hpn
    (lapMatrix_digraphK_eq_affineOnes hk1 hp1 hpn)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [hq] <;> ring)
/-- Explicit $3 \times 3$ quotient matrix $B(\mathcal{L})$ of `digraphDistLapMatrix`. -/
theorem quotientMatrix_distLapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    quotientMatrix Sigma.fst (digraphDistLapMatrix (digraphK n k p)) =
      !![(n : ℝ) - p, -(k : ℝ), -((n - p - k : ℕ) : ℝ);
         -(p : ℝ), (n : ℝ) - k, -((n - p - k : ℕ) : ℝ);
         -2 * (p : ℝ), -(k : ℝ), (n : ℝ) + p - ((n - p - k : ℕ) : ℝ)] :=
  quotientMatrix_of_affineOnes_digraphK hk1 hp1 hpn
    (distLapMatrix_digraphK_eq_affineOnes hk1 hp1 hpn)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring)
end OmegaAndDigraphK

/-! ### 2. Topological SCC Ordering on Vertex-Cut Complements and Spanning Superdigraphs -/

section VertexCutsAndTopologicalOrdering

/-- A `k`-vertex cut of `D`: `#S = k`, `(S : Set V)ᶜ` nonempty, `D - S` not strongly connected. -/
def IsKVertexCut {V : Type*} (k : ℕ) (D : Digraph V) (S : Finset V) : Prop :=
  #S = k ∧ ((S : Set V)ᶜ).Nonempty ∧ ¬ (D.induce (S : Set V)ᶜ).IsStronglyConnected
/-- Definitional unfolding of `IsKVertexCut`. -/
lemma isKVertexCut_def {V : Type*} (k : ℕ) (D : Digraph V) (S : Finset V) :
    IsKVertexCut k D S =
      (#S = k ∧ ((S : Set V)ᶜ).Nonempty ∧ ¬ (D.induce (S : Set V)ᶜ).IsStronglyConnected) := by rfl
/-- Conjunctive characterization of `IsKVertexCut`. -/
@[simp, grind =] theorem isKVertexCut_iff {V : Type*} {k : ℕ} {D : Digraph V} {S : Finset V} :
    IsKVertexCut k D S ↔
      #S = k ∧ ((S : Set V)ᶜ).Nonempty ∧ ¬ (D.induce (S : Set V)ᶜ).IsStronglyConnected := by rfl

/-- Every digraph `D ∈ Ω(n, k)` with `1 ≤ k ≤ n - 2` admits a `k`-vertex cut `S`. -/
theorem exists_isKVertexCut_of_inOmega {n k : ℕ} {V : Type*} [Fintype V] {D : Digraph V}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hD : InOmega n k D) : ∃ S : Finset V, IsKVertexCut k D S := by
  classical
  rcases hD with ⟨hcard, -, -, hconn⟩; have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hvs_k : TauCeti.IsVertexStrong D.AdjHom k :=
    (TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity k).mpr (by rw [hconn])
  have hnot_vs_k1 : ¬ TauCeti.IsVertexStrong D.AdjHom (k + 1) := by
    rw [TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity, hconn, Nat.cast_le]; omega
  rw [Digraph.isVertexStrong_iff, ENat.card_eq_coe_fintype_card, hcard] at hvs_k hnot_vs_k1
  have hex : ∃ S : Finset V, #S < k + 1 ∧ ¬ (D.induce (S : Set V)ᶜ).IsStronglyConnected := by
    by_contra! hall; exact hnot_vs_k1 ⟨Nat.cast_lt.mpr (by omega), fun Z hZ s t ↦ hall Z hZ s t⟩
  obtain ⟨S, hS_lt, hnot_sc⟩ := hex
  have hS_ge : k ≤ #S := by by_contra hlt; exact hnot_sc (hvs_k.2 S (by omega))
  obtain ⟨v, -, hvS⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by rw [Finset.card_univ, hcard]; omega : #S < #(Finset.univ : Finset V))
  exact ⟨S, by omega, ⟨v, hvS⟩, hnot_sc⟩
/-- Sharp topological ordering of the SCCs of `D - S`, sending every arc of `D - S` weakly forward
and every inter-component arc strictly forward. -/
theorem scc_topological_ordering_induce_compl {V : Type*} [Finite V]
    (D : Digraph V) (S : Finset V) :
    let D' := D.induce (S : Set V)ᶜ
    have : Fintype D'.SCC := Fintype.ofFinite D'.SCC
    ∃ e : D'.SCC ≃ Fin (Fintype.card D'.SCC),
      (∀ ⦃C₁ C₂ : D'.SCC⦄, C₁ ≤ C₂ → e C₁ ≤ e C₂) ∧
      (∀ ⦃C₁ C₂ : D'.SCC⦄, C₁ < C₂ → e C₁ < e C₂) ∧
      (∀ ⦃u v : ↑((S : Set V)ᶜ)⦄, D'.Adj u v → e (D'.toSCC u) ≤ e (D'.toSCC v)) ∧
      (∀ ⦃u v : ↑((S : Set V)ᶜ)⦄, D'.Adj u v → D'.toSCC u ≠ D'.toSCC v →
        e (D'.toSCC u) < e (D'.toSCC v)) := by
  classical
  let D' := D.induce (S : Set V)ᶜ; let _ : Fintype D'.SCC := Fintype.ofFinite D'.SCC
  obtain ⟨e₀, -, hlt, hle⟩ := Digraph.exists_scc_equiv_fin_anti_fintype (D := D')
  let e : D'.SCC ≃ Fin (Fintype.card D'.SCC) := e₀.trans Fin.revPerm
  have he_le : ∀ ⦃C₁ C₂ : D'.SCC⦄, C₁ ≤ C₂ → e C₁ ≤ e C₂ := fun _ _ h ↦ Fin.rev_le_rev.mpr (hle h)
  have he_lt : ∀ ⦃C₁ C₂ : D'.SCC⦄, C₁ < C₂ → e C₁ < e C₂ := fun _ _ h ↦ Fin.rev_lt_rev.mpr (hlt h)
  exact ⟨e, he_le, he_lt, fun _ _ huv ↦ he_le (Digraph.toSCC_le_of_adj huv),
    fun _ _ huv hne ↦ he_lt (lt_of_le_of_ne (Digraph.toSCC_le_of_adj huv) hne)⟩
/-- Counterexample on $\overrightarrow{K}(4, 1, 2) \in \Omega(4, 1)$ refuting strict SCC-index
increase on internal arcs of `D - S`. -/
theorem not_exists_strict_scc_ordering_digraphK_four_one_two :
    InOmega 4 1 (digraphK 4 1 2) ∧
      ∃ S : Finset (DigraphKVertex 4 1 2), IsKVertexCut 1 (digraphK 4 1 2) S ∧
        (∀ (hF : Fintype ((digraphK 4 1 2).induce (S : Set _)ᶜ).SCC),
          ¬ ∃ e : ((digraphK 4 1 2).induce (S : Set _)ᶜ).SCC ≃ Fin (@Fintype.card _ hF),
            ∀ u v : ↑((S : Set (DigraphKVertex 4 1 2))ᶜ),
              ((digraphK 4 1 2).induce (S : Set _)ᶜ).Adj u v →
                e (((digraphK 4 1 2).induce (S : Set _)ᶜ).toSCC u) <
                  e (((digraphK 4 1 2).induce (S : Set _)ᶜ).toSCC v)) := by
  refine ⟨inOmega_digraphK (by omega) (by omega) (by omega), ?_⟩
  let S : Finset (DigraphKVertex 4 1 2) := {⟨1, ⟨0, by decide⟩⟩}
  let D' := (digraphK 4 1 2).induce (S : Set (DigraphKVertex 4 1 2))ᶜ
  let u₀ : ↑((S : Set (DigraphKVertex 4 1 2))ᶜ) := ⟨⟨0, ⟨0, by decide⟩⟩, by decide⟩
  let u₁ : ↑((S : Set (DigraphKVertex 4 1 2))ᶜ) := ⟨⟨0, ⟨1, by decide⟩⟩, by decide⟩
  let w₂ : ↑((S : Set (DigraphKVertex 4 1 2))ᶜ) := ⟨⟨2, ⟨0, by decide⟩⟩, by decide⟩
  have h01 : D'.Adj u₀ u₁ := Digraph.induce_adj.mpr ⟨by decide, by decide⟩
  have h10 : D'.Adj u₁ u₀ := Digraph.induce_adj.mpr ⟨by decide, by decide⟩
  have hS1 : ∀ u : DigraphKVertex 4 1 2, u.1 = 1 → u ∈ S :=
    forall_digraphKVertex (fun _ h ↦ by cases h)
      (fun x _ ↦ by fin_cases x; exact Finset.mem_singleton_self _) (fun _ h ↦ by cases h)
  have hnot_sc : ¬ D'.IsStronglyConnected := fun hsc ↦ by
    have := block_two_closed_of_disjoint_block_one hS1 (hsc w₂ u₀) rfl; simp [u₀] at this
  refine ⟨S, ⟨rfl, ⟨u₀.1, u₀.2⟩, hnot_sc⟩, fun _ ⟨e, he⟩ ↦ ?_⟩
  have hsame : D'.toSCC u₀ = D'.toSCC u₁ := Digraph.toSCC_eq_iff.mpr ⟨.single h01, .single h10⟩
  have hlt := he u₀ u₁ h01; rw [hsame] at hlt; exact lt_irrefl _ hlt
/-- Spanning superdigraph embedding into $\overrightarrow{K}(n, k, p)$ for every `D ∈ Ω(n, k)`
(`1 ≤ k ≤ n - 2`), yielding all four spectral radius comparisons with equality iff `D = H`. -/
theorem exists_le_iso_digraphK_of_inOmega {n k : ℕ} {V : Type*} [Fintype V] {D : Digraph V}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hD : InOmega n k D) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ n - k - 1 ∧
      ∃ H : Digraph V, D ≤ H ∧ Nonempty (H.Iso (digraphK n k p)) ∧
        (digraphAdjSpectralRadius D ≤ digraphAdjSpectralRadius (digraphK n k p) ∧
          (digraphAdjSpectralRadius D = digraphAdjSpectralRadius (digraphK n k p) ↔ D = H)) ∧
        (digraphSignlessLapSpectralRadius D ≤
            digraphSignlessLapSpectralRadius (digraphK n k p) ∧
          (digraphSignlessLapSpectralRadius D =
              digraphSignlessLapSpectralRadius (digraphK n k p) ↔ D = H)) ∧
        (digraphDistSpectralRadius (digraphK n k p) ≤ digraphDistSpectralRadius D ∧
          (digraphDistSpectralRadius D = digraphDistSpectralRadius (digraphK n k p) ↔ D = H)) ∧
        (digraphDistSignlessLapSpectralRadius (digraphK n k p) ≤
            digraphDistSignlessLapSpectralRadius D ∧
          (digraphDistSignlessLapSpectralRadius D =
              digraphDistSignlessLapSpectralRadius (digraphK n k p) ↔ D = H)) := by
  classical
  obtain ⟨S, hS_card, -, hnot_sc⟩ := exists_isKVertexCut_of_inOmega hk1 hkn hD
  rcases hD with ⟨hcard, hD_loop, hD_sc, -⟩
  have hord := scc_topological_ordering_induce_compl D S; dsimp only at hord
  let _ : Fintype (D.induce (S : Set V)ᶜ).SCC := Fintype.ofFinite (D.induce (S : Set V)ᶜ).SCC
  obtain ⟨e, -, -, -, he_strict⟩ := hord
  have ht2 : 2 ≤ Fintype.card (D.induce (S : Set V)ᶜ).SCC := by
    by_contra hlt2; apply hnot_sc; intro u v
    have hsub : Fintype.card (D.induce (S : Set V)ᶜ).SCC ≤ 1 := by omega
    have hsame : (D.induce (S : Set V)ᶜ).toSCC u = (D.induce (S : Set V)ᶜ).toSCC v :=
      @Subsingleton.elim _ (Fintype.card_le_one_iff_subsingleton.mp hsub) _ _
    exact (Digraph.toSCC_eq_iff.mp hsame).1
  let C₀ : (D.induce (S : Set V)ᶜ).SCC := e.symm ⟨0, ht2.trans_lt' Nat.zero_lt_two⟩
  let C₁ : (D.induce (S : Set V)ᶜ).SCC := e.symm ⟨1, ht2⟩
  have hC₀₁ : C₀ ≠ C₁ := fun h ↦ by have := congrArg e h; simp [C₀, C₁] at this
  let V₁ : Finset V := C₀.finset.map ⟨Subtype.val, Subtype.val_injective⟩
  let p : ℕ := #V₁; have hp_eq : p = C₀.finset.card := Finset.card_map _
  have hp1 : 1 ≤ p := hp_eq ▸ C₀.card_finset_pos
  have hsdiff_S : #(Finset.univ \ S) = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard, hS_card]
  have hcompl_card : Fintype.card ↑((S : Set V)ᶜ) = n - k := by
    rw [Fintype.card_of_finset' (Finset.univ \ S) (fun x ↦ by simp), hsdiff_S]
  have hsum_scc : ∑ C : (D.induce (S : Set V)ᶜ).SCC, C.finset.card = n - k :=
    (Digraph.SCC.sum_card_finset (D := D.induce (S : Set V)ᶜ)).trans hcompl_card
  have hp_le : p ≤ n - k - 1 := by
    have hle := Finset.sum_le_sum_of_subset
      (Finset.subset_univ ({C₀, C₁} : Finset (D.induce (S : Set V)ᶜ).SCC)) (f := (·.finset.card))
    rw [Finset.sum_pair hC₀₁] at hle; have := C₁.card_finset_pos
    have : ∑ C ∈ (Finset.univ : Finset (D.induce (S : Set V)ᶜ).SCC), C.finset.card = n - k :=
      hsum_scc
    omega
  let V₂ : Finset V := (Finset.univ \ S) \ V₁
  have hV₁_disj_S : Disjoint V₁ S := Finset.disjoint_left.mpr fun _ hvV₁ hvS ↦ by
    rcases Finset.mem_map.mp hvV₁ with ⟨u, -, rfl⟩; exact u.2 hvS
  have hV₂_card : #V₂ = n - p - k := by
    rw [Finset.card_sdiff_of_subset (fun v hv ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
      Finset.disjoint_left.mp hV₁_disj_S hv⟩), hsdiff_S]; change n - k - p = n - p - k; omega
  have hno_arc_20 : ∀ u ∈ V₂, ∀ v ∈ V₁, ¬ D.Adj u v := fun u huV₂ v hvV₁ hadj ↦ by
    have hu_notS : u ∉ (S : Set V) := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huV₂).1).2
    have hu_notV₁ : u ∉ V₁ := (Finset.mem_sdiff.mp huV₂).2
    rcases Finset.mem_map.mp hvV₁ with ⟨v', hv'C₀, rfl⟩; let u' : ↑((S : Set V)ᶜ) := ⟨u, hu_notS⟩
    have hv'_C₀ : (D.induce (S : Set V)ᶜ).toSCC v' = C₀ := Digraph.SCC.mem_finset.mp hv'C₀
    have hu'_notC₀ : (D.induce (S : Set V)ᶜ).toSCC u' ≠ C₀ := fun hEq ↦
      hu_notV₁ (Finset.mem_map.mpr ⟨u', Digraph.SCC.mem_finset.mpr hEq, rfl⟩)
    have hlt0 := he_strict (Digraph.induce_adj.mpr hadj) (hv'_C₀ ▸ hu'_notC₀); rw [hv'_C₀] at hlt0
    have : (e ((D.induce (S : Set V)ᶜ).toSCC u')).1 < 0 := by simpa [C₀] using Fin.lt_def.mp hlt0
    omega
  let blk : V → Fin 3 := fun v ↦ if v ∈ V₁ then 0 else if v ∈ S then 1 else 2
  have hblk0 : ∀ v : V, blk v = 0 ↔ v ∈ V₁ := fun v ↦ by
    dsimp [blk]; split_ifs with h1 <;> simp [h1]
  have hblk1 : ∀ v : V, blk v = 1 ↔ v ∈ S := fun v ↦ by
    dsimp [blk]; split_ifs with h1 h2
    exacts [iff_of_false (by decide) (Finset.disjoint_left.mp hV₁_disj_S h1),
      by simp [h2], by simp [h2]]
  have hblk2 : ∀ v : V, blk v = 2 ↔ v ∈ V₂ := fun v ↦ by
    dsimp [blk, V₂]; split_ifs with h1 h2 <;> simp_all
  have hcard_blk : ∀ i : Fin 3, Fintype.card {v : V // blk v = i} = ![p, k, n - p - k] i := by
    intro i; rw [Fintype.card_subtype]; fin_cases i
    exacts [by simp [Finset.filter_congr (fun v _ ↦ hblk0 v), p],
      by simp [Finset.filter_congr (fun v _ ↦ hblk1 v), hS_card],
      by simp [Finset.filter_congr (fun v _ ↦ hblk2 v), hV₂_card]]
  let φ : V ≃ DigraphKVertex n k p := (Equiv.sigmaFiberEquiv blk).symm.trans
    (Equiv.sigmaCongrRight fun i ↦ Fintype.equivFinOfCardEq (hcard_blk i))
  let H : Digraph V := (digraphK n k p).mapEquiv φ.symm
  let ψ : H.Iso (digraphK n k p) := ((digraphK n k p).isoMapEquiv φ.symm).symm
  have hDH : D ≤ H := fun u v hadj ↦ ⟨φ.injective.ne (hD_loop.ne_of_adj hadj),
    fun ⟨hu2, hv0⟩ ↦ hno_arc_20 u ((hblk2 u).mp hu2) v ((hblk0 v).mp hv0) hadj⟩
  have hH_omega : InOmega n k H := (inOmega_digraphK hk1 hp1 hp_le).of_iso ψ.symm
  have h_adj := digraphAdjSpectralRadius_eq_of_iso ψ
  have h_q := digraphSignlessLapSpectralRadius_eq_of_iso ψ
  have h_dist := digraphDistSpectralRadius_eq_of_iso ψ
  have h_qd := digraphDistSignlessLapSpectralRadius_eq_of_iso ψ
  have hmono := digraph_adj_signlessLap_mono hDH
  have hanti := digraph_dist_distSignlessLap_anti hD_sc hDH
  exact ⟨p, hp1, hp_le, H, hDH, ⟨ψ⟩,
    ⟨h_adj ▸ hmono.1,
      h_adj ▸ digraphAdjSpectralRadius_eq_iff_eq_of_le hH_omega.2.1 hH_omega.2.2.1 hDH⟩,
    ⟨h_q ▸ hmono.2,
      h_q ▸ digraphSignlessLapSpectralRadius_eq_iff_eq_of_le hH_omega.2.1 hH_omega.2.2.1 hDH⟩,
    ⟨h_dist ▸ hanti.1,
      eq_comm.trans (h_dist ▸ digraphDistSpectralRadius_eq_iff_eq_of_le hH_omega.2.1 hD_sc hDH)⟩,
    ⟨h_qd ▸ hanti.2,
      eq_comm.trans
        (h_qd ▸ digraphDistSignlessLapSpectralRadius_eq_iff_eq_of_le hH_omega.2.1 hD_sc hDH)⟩⟩
end VertexCutsAndTopologicalOrdering

/-! ### 3. Exact Spectra of $\overrightarrow{K}(n, k, p)$ and Sharp Connectivity Bounds -/

section ConnectivitySpectralBounds
private lemma charpoly_fin_three_factor {M : Matrix (Fin 3) (Fin 3) ℝ} {r₀ b c : ℝ}
    (htr : M 0 0 + M 1 1 + M 2 2 = r₀ + b) (hc1 : M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
        M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1 = r₀ * b + c)
    (hdet : M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
        M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) = r₀ * c) :
    M.charpoly = (Polynomial.X - Polynomial.C r₀) *
      (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c) := by
  have htr' := congrArg Polynomial.C htr; simp only [map_add] at htr'
  have hc1' := congrArg Polynomial.C hc1; simp only [map_add, map_sub, map_mul] at hc1'
  have hdet' := congrArg Polynomial.C hdet; simp only [map_add, map_sub, map_mul] at hdet'
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1)]
  linear_combination -(Polynomial.X ^ 2) * htr' + Polynomial.X * hc1' - hdet'
private lemma charpoly_three_quad_disc {M : Matrix (Fin 3) (Fin 3) ℝ} {r₀ b c d : ℝ}
    (htr : M 0 0 + M 1 1 + M 2 2 = r₀ + b) (hc1 : M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
        M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1 = r₀ * b + c)
    (hdet : M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
        M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) = r₀ * c) (hd : b ^ 2 - 4 * c = d) (hd0 : 0 ≤ d) :
    M.charpoly = (Polynomial.X - Polynomial.C r₀) *
      (Polynomial.X - Polynomial.C ((b + Real.sqrt d) / 2)) *
      (Polynomial.X - Polynomial.C ((b - Real.sqrt d) / 2)) := by
  let r₁ := (b + Real.sqrt d) / 2; let r₂ := (b - Real.sqrt d) / 2
  have hsum : r₁ + r₂ = b := by dsimp [r₁, r₂]; ring
  have hprod : r₁ * r₂ = c := by
    calc r₁ * r₂ = (b ^ 2 - Real.sqrt d ^ 2) / 4 := by dsimp [r₁, r₂]; ring
      _ = c := by rw [Real.sq_sqrt hd0, ← hd]; ring
  rw [charpoly_fin_three_factor htr hc1 hdet]
  calc (Polynomial.X - Polynomial.C r₀) *
        (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c)
      = (Polynomial.X - Polynomial.C r₀) *
        (Polynomial.X ^ 2 - (Polynomial.C r₁ + Polynomial.C r₂) * Polynomial.X +
          Polynomial.C r₁ * Polynomial.C r₂) := by rw [← map_add, ← map_mul, hsum, hprod]
    _ = (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂) := by ring
private lemma roots_of_three_linear_factors {R : Type*} [CommRing R] [IsDomain R] (r₀ r₁ r₂ : R) :
    ((Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂)).roots = {r₀, r₁, r₂} := by
  have h0 := (Polynomial.monic_X_sub_C r₀).ne_zero; have h1 := (Polynomial.monic_X_sub_C r₁).ne_zero
  have h2 := (Polynomial.monic_X_sub_C r₂).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h0 h1) h2),
    Polynomial.roots_mul (mul_ne_zero h0 h1),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.singleton_add]; rfl
private lemma roots_digraphK_affineOnes {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - k - 1) {M : Matrix (DigraphKVertex n k p) (DigraphKVertex n k p) ℝ}
    {l : Fin 3 → ℝ} {p₀ p₂ : ℝ} {s : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M = affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i)) l ![p₀, p₀, p₂] s)
    {r₀ r₁ r₂ : ℝ} (hB : (quotientMatrix Sigma.fst M).charpoly =
      (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂)) :
    M.charpoly.roots = {r₀, r₁, r₂} + Multiset.replicate (p + k - 2) p₀ +
        Multiset.replicate (n - p - k - 1) p₂ ∧ (M.map Complex.ofRealHom).charpoly.roots =
      {(r₀ : ℂ), (r₁ : ℂ), (r₂ : ℂ)} + Multiset.replicate (p + k - 2) (p₀ : ℂ) +
        Multiset.replicate (n - p - k - 1) (p₂ : ℂ) := by
  let _ := nonempty_digraphKBlocks hk1 hp1 hpn
  have hpk2 : (p - 1) + (k - 1) = p + k - 2 := by omega
  have hmap : ((quotientMatrix Sigma.fst M).map Complex.ofRealHom).charpoly =
      (Polynomial.X - Polynomial.C (r₀ : ℂ)) * (Polynomial.X - Polynomial.C (r₁ : ℂ)) *
        (Polynomial.X - Polynomial.C (r₂ : ℂ)) := by rw [Matrix.charpoly_map, hB]; simp
  constructor <;> [rw [hM, roots_charpoly_affineOnesBlockMatrix, ← hM, hB];
      rw [hM, roots_charpoly_map_complex_affineOnesBlockMatrix, ← hM, hmap]] <;>
    (rw [roots_of_three_linear_factors]; simp_rw [Fintype.card_fin]; rw [Fin.sum_univ_three];
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, ← Multiset.replicate_add, hpk2, ← add_assoc])
private lemma roots_digraphK_minus_one {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - k - 1) {M : Matrix (DigraphKVertex n k p) (DigraphKVertex n k p) ℝ}
    {l : Fin 3 → ℝ} {s : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M = affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i)) l ![-1, -1, -1] s)
    {r₁ r₂ : ℝ} (hB : (quotientMatrix Sigma.fst M).charpoly =
      (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂)) :
    M.charpoly.roots = {-1, r₁, r₂} + Multiset.replicate (n - 3) (-1 : ℝ) ∧
    (M.map Complex.ofRealHom).charpoly.roots =
      {(-1 : ℂ), (r₁ : ℂ), (r₂ : ℂ)} + Multiset.replicate (n - 3) (-1 : ℂ) := by
  obtain ⟨hR, hC⟩ := roots_digraphK_affineOnes hk1 hp1 hpn hM hB
  have hn3 : (p + k - 2) + (n - p - k - 1) = n - 3 := by omega
  have hm1 : ((-1 : ℝ) : ℂ) = -1 := by norm_num
  rw [hR, hC, add_assoc, ← Multiset.replicate_add, hn3]
  refine ⟨rfl, ?_⟩; rw [hm1, add_assoc, ← Multiset.replicate_add, hn3]
private lemma realSpectralRadius_digraphK_of_charpoly {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - k - 1) {M : Matrix (DigraphKVertex n k p) (DigraphKVertex n k p) ℝ}
    (hM_nonneg : ∀ u v, 0 ≤ M u v) {l p_vec : Fin 3 → ℝ} {s : Matrix (Fin 3) (Fin 3) ℝ}
    (hM_eq : M = affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i)) l p_vec s)
    {r₀ r₁ r₂ : ℝ} (hchar : (quotientMatrix Sigma.fst M).charpoly =
      (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂))
    (h01 : r₀ ≤ r₁) (h21 : r₂ ≤ r₁) : M.realSpectralRadius = r₁ := by
  let _ := nonempty_digraphKBlocks hk1 hp1 hpn
  have heq : IsEquitableBlockPartition Sigma.fst M := by
    rw [hM_eq]; exact isEquitableBlockPartition_affineOnesBlockMatrix _ l p_vec s
  rw [← heq.realSpectralRadius_quotientMatrix_eq hM_nonneg]
  have hgreat := isGreatest_spectrum_realSpectralRadius_of_nonneg
    (quotientMatrix_nonneg Sigma.fst hM_nonneg)
  have hmem : ∀ μ : ℝ, μ ∈ spectrum ℝ (quotientMatrix Sigma.fst M) ↔
      μ = r₀ ∨ μ = r₁ ∨ μ = r₂ := fun μ ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar]
    simp [mul_eq_zero, sub_eq_zero, or_assoc]
  have := hgreat.2 ((hmem r₁).mpr (.inr (.inl rfl)))
  rcases (hmem _).mp hgreat.1 with h | h | h <;> linarith
private lemma cast_rem_digraphK {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k ∧ (0 : ℝ) ≤ (n : ℝ) - p - k := by
  have hq : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  exact ⟨hq, by rw [← hq]; positivity⟩
private lemma charpoly_quotientMatrix_adjMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    let d := 4 * (p : ℝ) ^ 2 - 4 * ((n : ℝ) - k) * p + (n : ℝ) ^ 2
    (quotientMatrix Sigma.fst ((digraphK n k p).adjMatrix ℝ)).charpoly =
      (Polynomial.X - Polynomial.C (-1)) *
        (Polynomial.X - Polynomial.C (((n : ℝ) - 2 + Real.sqrt d) / 2)) *
        (Polynomial.X - Polynomial.C (((n : ℝ) - 2 - Real.sqrt d) / 2)) := by
  intro d; obtain ⟨hq, hq_nn⟩ := cast_rem_digraphK hk1 hp1 hpn
  rw [quotientMatrix_adjMatrix_digraphK hk1 hp1 hpn]
  exact charpoly_three_quad_disc (c := 1 - (n : ℝ) + (p : ℝ) * ((n : ℝ) - p - k))
    (by simp [hq]; ring) (by simp [hq]; ring) (by simp [hq]; ring) (by dsimp [d]; ring)
    (by rw [show d = ((p : ℝ) - ((n : ℝ) - p - k)) ^ 2 + (k : ℝ) ^ 2 +
      2 * (k : ℝ) * ((p : ℝ) + ((n : ℝ) - p - k)) by dsimp [d]; ring]; positivity)
/-- Real and complex eigenvalue multisets of $A(\overrightarrow{K}(n, k, p))$. -/
theorem roots_charpoly_adjMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    let d := 4 * (p : ℝ) ^ 2 - 4 * ((n : ℝ) - k) * p + (n : ℝ) ^ 2
    let r₁ := ((n : ℝ) - 2 + Real.sqrt d) / 2; let r₂ := ((n : ℝ) - 2 - Real.sqrt d) / 2
    ((digraphK n k p).adjMatrix ℝ).charpoly.roots =
      {-1, r₁, r₂} + Multiset.replicate (n - 3) (-1 : ℝ) ∧
    (((digraphK n k p).adjMatrix ℝ).map Complex.ofRealHom).charpoly.roots =
      {(-1 : ℂ), (r₁ : ℂ), (r₂ : ℂ)} + Multiset.replicate (n - 3) (-1 : ℂ) :=
  roots_digraphK_minus_one hk1 hp1 hpn (adjMatrix_digraphK_eq_affineOnes n k p)
    (charpoly_quotientMatrix_adjMatrix_digraphK hk1 hp1 hpn)
/-- Exact adjacency spectral radius $\rho(\overrightarrow{K}(n, k, p))$. -/
theorem digraphAdjSpectralRadius_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) : digraphAdjSpectralRadius (digraphK n k p) =
      ((n : ℝ) - 2 + Real.sqrt (4 * (p : ℝ) ^ 2 - 4 * ((n : ℝ) - k) * p + (n : ℝ) ^ 2)) / 2 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
  have hsqrt := Real.sqrt_nonneg (4 * (p : ℝ) ^ 2 - 4 * ((n : ℝ) - k) * p + (n : ℝ) ^ 2)
  exact realSpectralRadius_digraphK_of_charpoly hk1 hp1 hpn (digraphAdjMatrix_nonneg _)
    (adjMatrix_digraphK_eq_affineOnes n k p)
    (charpoly_quotientMatrix_adjMatrix_digraphK hk1 hp1 hpn) (by linarith) (by linarith)
private lemma charpoly_quotientMatrix_signlessLapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    let d := ((n : ℝ) - 3 * p) ^ 2 + 8 * p * k
    (quotientMatrix Sigma.fst (digraphSignlessLapMatrix (digraphK n k p))).charpoly =
      (Polynomial.X - Polynomial.C ((n : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C ((3 * (n : ℝ) - p - 4 + Real.sqrt d) / 2)) *
        (Polynomial.X - Polynomial.C ((3 * (n : ℝ) - p - 4 - Real.sqrt d) / 2)) := by
  intro d; obtain ⟨hq, -⟩ := cast_rem_digraphK hk1 hp1 hpn
  let c := ((n : ℝ) - 2) ^ 2 + ((n : ℝ) - 2) * ((n : ℝ) - p) + (p : ℝ) * ((n : ℝ) - 2 * p - 2 * k)
  rw [quotientMatrix_signlessLapMatrix_digraphK hk1 hp1 hpn]
  exact charpoly_three_quad_disc (c := c) (by simp [hq]; ring) (by dsimp [c]; simp [hq]; ring)
    (by dsimp [c]; simp [hq]; ring) (by dsimp [c, d]; ring) (by dsimp [d]; positivity)
/-- Real and complex eigenvalue multisets of $Q(\overrightarrow{K}(n, k, p))$. -/
theorem roots_charpoly_signlessLapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) : let d := ((n : ℝ) - 3 * p) ^ 2 + 8 * p * k
    let r₁ := (3 * (n : ℝ) - p - 4 + Real.sqrt d) / 2
    let r₂ := (3 * (n : ℝ) - p - 4 - Real.sqrt d) / 2
    (digraphSignlessLapMatrix (digraphK n k p)).charpoly.roots =
      {(n : ℝ) - 2, r₁, r₂} + Multiset.replicate (p + k - 2) ((n : ℝ) - 2) +
        Multiset.replicate (n - p - k - 1) ((n : ℝ) - p - 2) ∧
    ((digraphSignlessLapMatrix (digraphK n k p)).map Complex.ofRealHom).charpoly.roots =
      {(((n : ℝ) - 2 : ℝ) : ℂ), (r₁ : ℂ), (r₂ : ℂ)} +
        Multiset.replicate (p + k - 2) (((n : ℝ) - 2 : ℝ) : ℂ) +
        Multiset.replicate (n - p - k - 1) (((n : ℝ) - p - 2 : ℝ) : ℂ) :=
  roots_digraphK_affineOnes hk1 hp1 hpn (signlessLapMatrix_digraphK_eq_affineOnes hk1 hp1 hpn)
    (charpoly_quotientMatrix_signlessLapMatrix_digraphK hk1 hp1 hpn)
/-- Exact signless Laplacian spectral radius $q(\overrightarrow{K}(n, k, p))$. -/
theorem digraphSignlessLapSpectralRadius_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) : digraphSignlessLapSpectralRadius (digraphK n k p) =
      (3 * (n : ℝ) - p - 4 + Real.sqrt (((n : ℝ) - 3 * p) ^ 2 + 8 * p * k)) / 2 := by
  have hpn_real : (p : ℝ) ≤ n := by exact_mod_cast (by omega : p ≤ n)
  have hsqrt := Real.sqrt_nonneg (((n : ℝ) - 3 * p) ^ 2 + 8 * p * k)
  exact realSpectralRadius_digraphK_of_charpoly hk1 hp1 hpn (digraphSignlessLapMatrix_nonneg _)
    (signlessLapMatrix_digraphK_eq_affineOnes hk1 hp1 hpn)
    (charpoly_quotientMatrix_signlessLapMatrix_digraphK hk1 hp1 hpn) (by linarith) (by linarith)
private lemma charpoly_quotientMatrix_distMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    let d := -4 * (p : ℝ) ^ 2 + 4 * ((n : ℝ) - k) * p + (n : ℝ) ^ 2
    (quotientMatrix Sigma.fst (digraphDistMatrix (digraphK n k p))).charpoly =
      (Polynomial.X - Polynomial.C (-1)) *
        (Polynomial.X - Polynomial.C (((n : ℝ) - 2 + Real.sqrt d) / 2)) *
        (Polynomial.X - Polynomial.C (((n : ℝ) - 2 - Real.sqrt d) / 2)) := by
  intro d; obtain ⟨hq, hq_nn⟩ := cast_rem_digraphK hk1 hp1 hpn
  rw [quotientMatrix_distMatrix_digraphK hk1 hp1 hpn]
  exact charpoly_three_quad_disc (c := 1 - (n : ℝ) - (p : ℝ) * ((n : ℝ) - p - k))
    (by simp [hq]; ring) (by simp [hq]; ring) (by simp [hq]; ring) (by dsimp [d]; ring)
    (by rw [show d = (n : ℝ) ^ 2 + 4 * (p : ℝ) * ((n : ℝ) - p - k) by dsimp [d]; ring]; positivity)
/-- Real and complex eigenvalue multisets of $\mathcal{D}(\overrightarrow{K}(n, k, p))$. -/
theorem roots_charpoly_distMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    let d := -4 * (p : ℝ) ^ 2 + 4 * ((n : ℝ) - k) * p + (n : ℝ) ^ 2
    let r₁ := ((n : ℝ) - 2 + Real.sqrt d) / 2; let r₂ := ((n : ℝ) - 2 - Real.sqrt d) / 2
    (digraphDistMatrix (digraphK n k p)).charpoly.roots =
      {-1, r₁, r₂} + Multiset.replicate (n - 3) (-1 : ℝ) ∧
    ((digraphDistMatrix (digraphK n k p)).map Complex.ofRealHom).charpoly.roots =
      {(-1 : ℂ), (r₁ : ℂ), (r₂ : ℂ)} + Multiset.replicate (n - 3) (-1 : ℂ) :=
  roots_digraphK_minus_one hk1 hp1 hpn (distMatrix_digraphK_eq_affineOnes hk1)
    (charpoly_quotientMatrix_distMatrix_digraphK hk1 hp1 hpn)
/-- Exact distance spectral radius $\rho^{\mathcal{D}}(\overrightarrow{K}(n, k, p))$. -/
theorem digraphDistSpectralRadius_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) : digraphDistSpectralRadius (digraphK n k p) =
      ((n : ℝ) - 2 + Real.sqrt (-4 * (p : ℝ) ^ 2 + 4 * ((n : ℝ) - k) * p + (n : ℝ) ^ 2)) / 2 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
  have hsqrt := Real.sqrt_nonneg (-4 * (p : ℝ) ^ 2 + 4 * ((n : ℝ) - k) * p + (n : ℝ) ^ 2)
  exact realSpectralRadius_digraphK_of_charpoly hk1 hp1 hpn (digraphDistMatrix_nonneg _)
    (distMatrix_digraphK_eq_affineOnes hk1)
    (charpoly_quotientMatrix_distMatrix_digraphK hk1 hp1 hpn) (by linarith) (by linarith)
private lemma charpoly_quotientMatrix_distSignlessLapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    let d := ((n : ℝ) + 3 * p) ^ 2 - 16 * (p : ℝ) ^ 2 - 8 * k * p
    (quotientMatrix Sigma.fst (digraphDistSignlessLapMatrix (digraphK n k p))).charpoly =
      (Polynomial.X - Polynomial.C ((n : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C ((3 * (n : ℝ) + p - 4 + Real.sqrt d) / 2)) *
        (Polynomial.X - Polynomial.C ((3 * (n : ℝ) + p - 4 - Real.sqrt d) / 2)) := by
  intro d; obtain ⟨hq, hq_nn⟩ := cast_rem_digraphK hk1 hp1 hpn
  let c := ((n : ℝ) - 2) ^ 2 + ((n : ℝ) - 2) * ((n : ℝ) + p) + (p : ℝ) * (2 * p + 2 * k - n)
  rw [quotientMatrix_distSignlessLapMatrix_digraphK hk1 hp1 hpn]
  exact charpoly_three_quad_disc (c := c) (by simp [hq]; ring) (by dsimp [c]; simp [hq]; ring)
    (by dsimp [c]; simp [hq]; ring) (by dsimp [c, d]; ring)
    (by rw [show d = (k : ℝ) ^ 2 + ((n : ℝ) - p - k) ^ 2 + 8 * (p : ℝ) * ((n : ℝ) - p - k) +
      2 * (k : ℝ) * ((n : ℝ) - p - k) by dsimp [d]; ring]; positivity)
/-- Real and complex eigenvalue multisets of $\mathcal{Q}(\overrightarrow{K}(n, k, p))$. -/
theorem roots_charpoly_distSignlessLapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    let d := ((n : ℝ) + 3 * p) ^ 2 - 16 * (p : ℝ) ^ 2 - 8 * k * p
    let r₁ := (3 * (n : ℝ) + p - 4 + Real.sqrt d) / 2
    let r₂ := (3 * (n : ℝ) + p - 4 - Real.sqrt d) / 2
    (digraphDistSignlessLapMatrix (digraphK n k p)).charpoly.roots =
      {(n : ℝ) - 2, r₁, r₂} + Multiset.replicate (p + k - 2) ((n : ℝ) - 2) +
        Multiset.replicate (n - p - k - 1) ((n : ℝ) + p - 2) ∧
    ((digraphDistSignlessLapMatrix (digraphK n k p)).map Complex.ofRealHom).charpoly.roots =
      {(((n : ℝ) - 2 : ℝ) : ℂ), (r₁ : ℂ), (r₂ : ℂ)} +
        Multiset.replicate (p + k - 2) (((n : ℝ) - 2 : ℝ) : ℂ) +
        Multiset.replicate (n - p - k - 1) (((n : ℝ) + p - 2 : ℝ) : ℂ) :=
  roots_digraphK_affineOnes hk1 hp1 hpn
    (distSignlessLapMatrix_digraphK_eq_affineOnes hk1 hp1 hpn)
    (charpoly_quotientMatrix_distSignlessLapMatrix_digraphK hk1 hp1 hpn)
/-- Exact distance signless Laplacian spectral radius of `digraphK n k p`. -/
theorem digraphDistSignlessLapSpectralRadius_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    digraphDistSignlessLapSpectralRadius (digraphK n k p) = (3 * (n : ℝ) + p - 4 +
        Real.sqrt (((n : ℝ) + 3 * p) ^ 2 - 16 * (p : ℝ) ^ 2 - 8 * k * p)) / 2 := by
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsqrt := Real.sqrt_nonneg (((n : ℝ) + 3 * p) ^ 2 - 16 * (p : ℝ) ^ 2 - 8 * k * p)
  exact realSpectralRadius_digraphK_of_charpoly hk1 hp1 hpn (digraphDistSignlessLapMatrix_nonneg _)
    (distSignlessLapMatrix_digraphK_eq_affineOnes hk1 hp1 hpn)
    (charpoly_quotientMatrix_distSignlessLapMatrix_digraphK hk1 hp1 hpn)
    (by linarith) (by linarith)
private lemma endpoint_sqrt_opt {n k p : ℕ} {a d₁ d₂ : ℝ} (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1)
    (hd1 : 0 ≤ d₁) (hdiff : d₂ - d₁ = 4 * ((p : ℝ) - 1) * (((n : ℝ) - k - 1) - p)) :
    (a + Real.sqrt d₁) / 2 ≤ (a + Real.sqrt d₂) / 2 ∧
    ((a + Real.sqrt d₁) / 2 = (a + Real.sqrt d₂) / 2 ↔ p = 1 ∨ p = n - k - 1) := by
  have hm_cast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hp_ge : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hp_le : (p : ℝ) ≤ (n : ℝ) - k - 1 := by rw [← hm_cast]; exact_mod_cast hpn
  have hd_le : d₁ ≤ d₂ := by nlinarith
  refine ⟨by linarith [Real.sqrt_le_sqrt hd_le], ⟨fun heq ↦ ?_, fun hp_end ↦ ?_⟩⟩
  · have hd_eq : d₁ = d₂ := (Real.sqrt_inj hd1 (hd1.trans hd_le)).mp (by linarith)
    rcases mul_eq_zero.mp (by linarith : ((p : ℝ) - 1) * (((n : ℝ) - k - 1) - p) = 0) with h1 | hm
    · left; exact_mod_cast (by linarith : (p : ℝ) = 1)
    · right; exact_mod_cast (by rw [hm_cast]; linarith : (p : ℝ) = ((n - k - 1 : ℕ) : ℝ))
  · have h0 : ((p : ℝ) - 1) * (((n : ℝ) - k - 1) - p) = 0 := by
      rcases hp_end with rfl | rfl <;> simp [hm_cast]
    rw [show d₁ = d₂ by linarith]
private lemma adj_bound_digraphK {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - k - 1) : digraphAdjSpectralRadius (digraphK n k p) ≤
      ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) - 2) ^ 2 + 4 * k)) / 2 ∧
    (digraphAdjSpectralRadius (digraphK n k p) =
        ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) - 2) ^ 2 + 4 * k)) / 2 ↔ p = 1 ∨ p = n - k - 1) := by
  rw [digraphAdjSpectralRadius_digraphK hk1 hp1 hpn]
  obtain ⟨hq, hq_nn⟩ := cast_rem_digraphK hk1 hp1 hpn; refine endpoint_sqrt_opt hp1 hpn ?_ (by ring)
  rw [show 4 * (p : ℝ) ^ 2 - 4 * ((n : ℝ) - k) * p + (n : ℝ) ^ 2 =
    ((p : ℝ) - ((n : ℝ) - p - k)) ^ 2 + (k : ℝ) ^ 2 +
      2 * (k : ℝ) * ((p : ℝ) + ((n : ℝ) - p - k)) by ring]; positivity
private lemma dist_bound_digraphK {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - k - 1) : ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) + 2) ^ 2 - 4 * k - 8)) / 2 ≤
      digraphDistSpectralRadius (digraphK n k p) ∧ (digraphDistSpectralRadius (digraphK n k p) =
        ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) + 2) ^ 2 - 4 * k - 8)) / 2 ↔ p = 1 ∨ p = n - k - 1) := by
  rw [digraphDistSpectralRadius_digraphK hk1 hp1 hpn, eq_comm]
  have : (0 : ℝ) ≤ (n : ℝ) - k - 1 := by
    have h : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h]; positivity
  refine endpoint_sqrt_opt hp1 hpn ?_ (by ring)
  rw [show ((n : ℝ) + 2) ^ 2 - 4 * (k : ℝ) - 8 = (n : ℝ) ^ 2 + 4 * ((n : ℝ) - k - 1) by ring]
  positivity
private lemma signlessLap_bound_digraphK {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - k - 1) : digraphSignlessLapSpectralRadius (digraphK n k p) ≤
      (2 * (n : ℝ) + k - 3 + Real.sqrt ((2 * (n : ℝ) - k - 3) ^ 2 + 4 * k)) / 2 ∧
    (digraphSignlessLapSpectralRadius (digraphK n k p) =
        (2 * (n : ℝ) + k - 3 + Real.sqrt ((2 * (n : ℝ) - k - 3) ^ 2 + 4 * k)) / 2 ↔
      p = n - k - 1) := by
  rw [digraphSignlessLapSpectralRadius_digraphK hk1 hp1 hpn]; let m : ℕ := n - k - 1
  have hm_cast : (m : ℝ) = (n : ℝ) - k - 1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rcases eq_or_lt_of_le hpn with rfl | hplt
  · have h1 : 3 * (n : ℝ) - ((n - k - 1 : ℕ) : ℝ) - 4 = 2 * (n : ℝ) + k - 3 := by
      change 3 * (n : ℝ) - (m : ℝ) - 4 = _; rw [hm_cast]; ring
    have h2 : ((n : ℝ) - 3 * ((n - k - 1 : ℕ) : ℝ)) ^ 2 + 8 * ((n - k - 1 : ℕ) : ℝ) * k =
        (2 * (n : ℝ) - k - 3) ^ 2 + 4 * k := by
      change ((n : ℝ) - 3 * (m : ℝ)) ^ 2 + 8 * (m : ℝ) * k = _; rw [hm_cast]; ring
    rw [h1, h2]; exact ⟨le_rfl, iff_of_true rfl rfl⟩
  · have hstrict : (3 * (n : ℝ) - p - 4 + Real.sqrt (((n : ℝ) - 3 * p) ^ 2 + 8 * p * k)) / 2 <
        (2 * (n : ℝ) + k - 3 + Real.sqrt ((2 * (n : ℝ) - k - 3) ^ 2 + 4 * k)) / 2 := by
      let d : ℝ := (m : ℝ) - p
      have hd_pos : 0 < d := by dsimp [d]; linarith [show (p : ℝ) < (m : ℝ) by exact_mod_cast hplt]
      have hp_ge : (1 : ℝ) ≤ p := by exact_mod_cast hp1
      have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hn_eq : (n : ℝ) = p + d + k + 1 := by dsimp [d]; linarith
      set dm := (2 * (n : ℝ) - k - 3) ^ 2 + 4 * (k : ℝ); set dp := ((n : ℝ) - 3 * p) ^ 2 + 8 * p * k
      have hdm_nn : 0 ≤ dm := by dsimp [dm]; positivity
      have h_ub : (2 * (n : ℝ) - k - 1) ^ 2 - dm = 8 * ((p : ℝ) + d) := by
        dsimp [dm]; rw [hn_eq]; ring
      have hsqrt_dm_lt := (Real.sqrt_lt' (by rw [hn_eq]; linarith)).mpr
        (by linarith : dm < (2 * (n : ℝ) - k - 1) ^ 2)
      have hsqrt_dm_ge : 2 * (n : ℝ) - k - 3 ≤ Real.sqrt dm :=
        (Real.sqrt_sq (by rw [hn_eq]; linarith)).symm.trans_le
          (Real.sqrt_le_sqrt (by dsimp [dm]; linarith))
      have hid : dm - 2 * d * (2 * (n : ℝ) - k - 1) + d ^ 2 - dp = 8 * ((p : ℝ) - 1) * d := by
        dsimp [dm, dp]; rw [hn_eq]; ring
      have hexp : (Real.sqrt dm - d) ^ 2 = dm - 2 * d * Real.sqrt dm + d ^ 2 := by
        have := Real.sq_sqrt hdm_nn; nlinarith
      have hsqrt_dp_lt := (Real.sqrt_lt' (by rw [hn_eq] at hsqrt_dm_ge; linarith)).mpr
        (by nlinarith : dp < (Real.sqrt dm - d) ^ 2)
      linarith
    exact ⟨hstrict.le, iff_of_false hstrict.ne (by omega)⟩
private lemma distSignlessLap_bound_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (3 * (n : ℝ) - 3 + Real.sqrt (((n : ℝ) + 3) ^ 2 - 8 * k - 16)) / 2 ≤
      digraphDistSignlessLapSpectralRadius (digraphK n k p) ∧
    (digraphDistSignlessLapSpectralRadius (digraphK n k p) =
        (3 * (n : ℝ) - 3 + Real.sqrt (((n : ℝ) + 3) ^ 2 - 8 * k - 16)) / 2 ↔ p = 1) := by
  rw [digraphDistSignlessLapSpectralRadius_digraphK hk1 hp1 hpn]
  rcases eq_or_lt_of_le hp1 with h1 | hp_gt1
  · subst h1; simp only [Nat.cast_one, mul_one, one_pow, iff_true]
    rw [show 3 * (n : ℝ) + 1 - 4 = 3 * (n : ℝ) - 3 by ring,
      show ((n : ℝ) + 3) ^ 2 - 16 - 8 * (k : ℝ) = ((n : ℝ) + 3) ^ 2 - 8 * k - 16 by ring]
    exact ⟨le_rfl, rfl⟩
  · have hstrict : (3 * (n : ℝ) - 3 + Real.sqrt (((n : ℝ) + 3) ^ 2 - 8 * k - 16)) / 2 <
        (3 * (n : ℝ) + p - 4 +
          Real.sqrt (((n : ℝ) + 3 * p) ^ 2 - 16 * (p : ℝ) ^ 2 - 8 * k * p)) / 2 := by
      let m : ℕ := n - k - 1; have hm_cast : (m : ℝ) = (n : ℝ) - k - 1 := by
        dsimp [m]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      have hp_gt : (1 : ℝ) < p := by exact_mod_cast hp_gt1
      have hp_le : (p : ℝ) ≤ m := by exact_mod_cast hpn
      set α := ((n : ℝ) + 3 * (m : ℝ)) ^ 2 - 16 * (m : ℝ) ^ 2 - 8 * (k : ℝ) * m
      set β := ((n : ℝ) + 3) ^ 2 - 8 * (k : ℝ) - 16
      set dp := ((n : ℝ) + 3 * p) ^ 2 - 16 * (p : ℝ) ^ 2 - 8 * k * p
      have hα_id : α = (k : ℝ) ^ 2 - 6 * k - 7 + 8 * n := by dsimp [α]; rw [hm_cast]; ring
      have hα_pos : 0 < α := by rw [hα_id]; nlinarith
      have hβ_pos : 0 < β := by rw [show β = (k : ℝ) ^ 2 + (m : ℝ) ^ 2 + 8 * m + 2 * k * m by
          dsimp [β]; rw [show (n : ℝ) = m + k + 1 by linarith]; ring]; positivity
      let sα := Real.sqrt α; let sβ := Real.sqrt β
      have hsα : α = sα ^ 2 := (Real.sq_sqrt hα_pos.le).symm
      have hsβ : β = sβ ^ 2 := (Real.sq_sqrt hβ_pos.le).symm
      have hfm_gt_f1 : 0 < ((m : ℝ) - 1) + sα - sβ := by
        by_contra hle; push Not at hle
        have hdiff_sq : (sβ - sα) * (sα + sβ) = ((m : ℝ) - 1) * ((n : ℝ) + k) := by
          calc (sβ - sα) * (sα + sβ) = β - α := by rw [hsβ, hsα]; ring
            _ = ((m : ℝ) - 1) * ((n : ℝ) + k) := by dsimp [β]; rw [hα_id, hm_cast]; ring
        have hsum_pos := add_pos (Real.sqrt_pos.mpr hα_pos) (Real.sqrt_pos.mpr hβ_pos)
        have hsum_le : sα + sβ ≤ (n : ℝ) + k := by nlinarith
        have ha_sq := hsα ▸ sq_le_sq' (by linarith [Real.sqrt_nonneg α])
          (by linarith : sα ≤ (k : ℝ) + 1)
        rw [hα_id] at ha_sq; nlinarith
      let t : ℝ := ((p : ℝ) - 1) / ((m : ℝ) - 1)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      have ht_le1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hp_conv : (p : ℝ) = (1 - t) * 1 + t * m := by
        dsimp [t]; have : (m : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      have hcomb_nn := add_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - t) (Real.sqrt_nonneg β))
        (mul_nonneg ht_pos.le (Real.sqrt_nonneg α))
      have hconcav : ((1 - t) * sβ + t * sα) ^ 2 ≤ dp := by
        have hdp_eq : dp = (1 - t) * β + t * α + 7 * t * (1 - t) * ((m : ℝ) - 1) ^ 2 := by
          dsimp [dp, α, β]; rw [hp_conv]; ring
        have hid : dp - ((1 - t) * sβ + t * sα) ^ 2 =
            7 * t * (1 - t) * ((m : ℝ) - 1) ^ 2 + t * (1 - t) * (sβ - sα) ^ 2 := by
          rw [hdp_eq, hsα, hsβ]; ring
        have h1t : 0 ≤ 1 - t := by linarith
        have : 0 ≤ 7 * t * (1 - t) * ((m : ℝ) - 1) ^ 2 + t * (1 - t) * (sβ - sα) ^ 2 := by
          positivity
        linarith
      have hsqrt_ge := (Real.sqrt_sq hcomb_nn).symm.trans_le (Real.sqrt_le_sqrt hconcav)
      have hp_sub1 : (p : ℝ) - 1 = t * ((m : ℝ) - 1) := by linarith [hp_conv]
      nlinarith
    exact ⟨hstrict.le, iff_of_false hstrict.ne' (by omega)⟩
/-- Sharp upper bound on $\rho(D)$ over $D \in \Omega(n, k)$ (`1 ≤ k ≤ n - 2`), with equality iff
$D \cong \overrightarrow{K}(n, k, 1)$ or $D \cong \overrightarrow{K}(n, k, n - k - 1)$. -/
theorem digraphAdjSpectralRadius_le_of_inOmega {n k : ℕ} {V : Type*} [Fintype V] {D : Digraph V}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hD : InOmega n k D) :
    digraphAdjSpectralRadius D ≤ ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) - 2) ^ 2 + 4 * k)) / 2 ∧
    (digraphAdjSpectralRadius D = ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) - 2) ^ 2 + 4 * k)) / 2 ↔
      Nonempty (D.Iso (digraphK n k 1)) ∨ Nonempty (D.Iso (digraphK n k (n - k - 1)))) := by
  obtain ⟨p, hp1, hpn, H, -, ⟨ψ⟩, ⟨hD_le, hD_eq⟩, -, -, -⟩ :=
    exists_le_iso_digraphK_of_inOmega hk1 hkn hD
  obtain ⟨hp_le, hp_eq⟩ := adj_bound_digraphK hk1 hp1 hpn
  refine ⟨hD_le.trans hp_le, ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
  · have hDH_eq : D = H := hD_eq.mp (le_antisymm hD_le (heq ▸ hp_le))
    rcases hp_eq.mp (le_antisymm hp_le (heq ▸ hD_le)) with rfl | rfl
    exacts [.inl ⟨hDH_eq ▸ ψ⟩, .inr ⟨hDH_eq ▸ ψ⟩]
  · rcases h with h | h <;> obtain ⟨φ⟩ := h
    · exact digraphAdjSpectralRadius_eq_of_iso φ ▸
        (adj_bound_digraphK hk1 le_rfl (by omega)).2.mpr (.inl rfl)
    · exact digraphAdjSpectralRadius_eq_of_iso φ ▸
        (adj_bound_digraphK hk1 (by omega) le_rfl).2.mpr (.inr rfl)
/-- Sharp upper bound on $q(D)$ over $D \in \Omega(n, k)$ (`1 ≤ k ≤ n - 2`), with equality iff
$D \cong \overrightarrow{K}(n, k, n - k - 1)$. -/
theorem digraphSignlessLapSpectralRadius_le_of_inOmega {n k : ℕ} {V : Type*} [Fintype V]
    {D : Digraph V} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hD : InOmega n k D) :
    digraphSignlessLapSpectralRadius D ≤
      (2 * (n : ℝ) + k - 3 + Real.sqrt ((2 * (n : ℝ) - k - 3) ^ 2 + 4 * k)) / 2 ∧
    (digraphSignlessLapSpectralRadius D =
        (2 * (n : ℝ) + k - 3 + Real.sqrt ((2 * (n : ℝ) - k - 3) ^ 2 + 4 * k)) / 2 ↔
      Nonempty (D.Iso (digraphK n k (n - k - 1)))) := by
  obtain ⟨p, hp1, hpn, H, -, ⟨ψ⟩, -, ⟨hD_le, hD_eq⟩, -, -⟩ :=
    exists_le_iso_digraphK_of_inOmega hk1 hkn hD
  obtain ⟨hp_le, hp_eq⟩ := signlessLap_bound_digraphK hk1 hp1 hpn
  refine ⟨hD_le.trans hp_le, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩⟩
  · exact hp_eq.mp (le_antisymm hp_le (heq ▸ hD_le)) ▸
      ⟨hD_eq.mp (le_antisymm hD_le (heq ▸ hp_le)) ▸ ψ⟩
  · exact digraphSignlessLapSpectralRadius_eq_of_iso φ ▸
      (signlessLap_bound_digraphK hk1 (by omega) le_rfl).2.mpr rfl
/-- Sharp lower bound on $\rho^{\mathcal{D}}(D)$ over $D \in \Omega(n, k)$ (`1 ≤ k ≤ n - 2`),
with equality iff `D` is isomorphic to `digraphK n k 1` or `digraphK n k (n - k - 1)`. -/
theorem digraphDistSpectralRadius_ge_of_inOmega {n k : ℕ} {V : Type*} [Fintype V] {D : Digraph V}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hD : InOmega n k D) :
    ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) + 2) ^ 2 - 4 * k - 8)) / 2 ≤ digraphDistSpectralRadius D ∧
    (digraphDistSpectralRadius D = ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) + 2) ^ 2 - 4 * k - 8)) / 2 ↔
      Nonempty (D.Iso (digraphK n k 1)) ∨ Nonempty (D.Iso (digraphK n k (n - k - 1)))) := by
  obtain ⟨p, hp1, hpn, H, -, ⟨ψ⟩, -, -, ⟨hD_ge, hD_eq⟩, -⟩ :=
    exists_le_iso_digraphK_of_inOmega hk1 hkn hD
  obtain ⟨hp_ge, hp_eq⟩ := dist_bound_digraphK hk1 hp1 hpn
  refine ⟨hp_ge.trans hD_ge, ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
  · have hDH_eq : D = H := hD_eq.mp (le_antisymm (heq ▸ hp_ge) hD_ge)
    rcases hp_eq.mp (le_antisymm (heq ▸ hD_ge) hp_ge) with rfl | rfl
    exacts [.inl ⟨hDH_eq ▸ ψ⟩, .inr ⟨hDH_eq ▸ ψ⟩]
  · rcases h with h | h <;> obtain ⟨φ⟩ := h
    exacts [digraphDistSpectralRadius_eq_of_iso φ ▸
        (dist_bound_digraphK hk1 le_rfl (by omega)).2.mpr (.inl rfl),
      digraphDistSpectralRadius_eq_of_iso φ ▸
        (dist_bound_digraphK hk1 (by omega) le_rfl).2.mpr (.inr rfl)]
/-- Sharp lower bound on $q^{\mathcal{D}}(D)$ over $D \in \Omega(n, k)$ (`1 ≤ k ≤ n - 2`), with
equality iff $D \cong \overrightarrow{K}(n, k, 1)$. -/
theorem digraphDistSignlessLapSpectralRadius_ge_of_inOmega {n k : ℕ} {V : Type*} [Fintype V]
    {D : Digraph V} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hD : InOmega n k D) :
    (3 * (n : ℝ) - 3 + Real.sqrt (((n : ℝ) + 3) ^ 2 - 8 * k - 16)) / 2 ≤
      digraphDistSignlessLapSpectralRadius D ∧ (digraphDistSignlessLapSpectralRadius D =
        (3 * (n : ℝ) - 3 + Real.sqrt (((n : ℝ) + 3) ^ 2 - 8 * k - 16)) / 2 ↔
      Nonempty (D.Iso (digraphK n k 1))) := by
  obtain ⟨p, hp1, hpn, H, -, ⟨ψ⟩, -, -, -, ⟨hD_ge, hD_eq⟩⟩ :=
    exists_le_iso_digraphK_of_inOmega hk1 hkn hD
  obtain ⟨hp_ge, hp_eq⟩ := distSignlessLap_bound_digraphK hk1 hp1 hpn
  refine ⟨hp_ge.trans hD_ge, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩⟩
  · exact hp_eq.mp (le_antisymm (heq ▸ hD_ge) hp_ge) ▸
      ⟨hD_eq.mp (le_antisymm (heq ▸ hp_ge) hD_ge) ▸ ψ⟩
  · exact digraphDistSignlessLapSpectralRadius_eq_of_iso φ ▸
      (distSignlessLap_bound_digraphK hk1 le_rfl (by omega)).2.mpr rfl
/-- Combined extremal spectral radius bounds over $\Omega(n, k)$ (`1 ≤ k ≤ n - 2`). -/
theorem digraph_connectivity_spectral_bounds {n k : ℕ} {V : Type*} [Fintype V] {D : Digraph V}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hD : InOmega n k D) :
    (digraphAdjSpectralRadius D ≤ ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) - 2) ^ 2 + 4 * k)) / 2 ∧
      (digraphAdjSpectralRadius D = ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) - 2) ^ 2 + 4 * k)) / 2 ↔
        Nonempty (D.Iso (digraphK n k 1)) ∨ Nonempty (D.Iso (digraphK n k (n - k - 1))))) ∧
    (digraphSignlessLapSpectralRadius D ≤
        (2 * (n : ℝ) + k - 3 + Real.sqrt ((2 * (n : ℝ) - k - 3) ^ 2 + 4 * k)) / 2 ∧
      (digraphSignlessLapSpectralRadius D =
          (2 * (n : ℝ) + k - 3 + Real.sqrt ((2 * (n : ℝ) - k - 3) ^ 2 + 4 * k)) / 2 ↔
        Nonempty (D.Iso (digraphK n k (n - k - 1))))) ∧
    (((n : ℝ) - 2 + Real.sqrt (((n : ℝ) + 2) ^ 2 - 4 * k - 8)) / 2 ≤ digraphDistSpectralRadius D ∧
      (digraphDistSpectralRadius D = ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) + 2) ^ 2 - 4 * k - 8)) / 2 ↔
        Nonempty (D.Iso (digraphK n k 1)) ∨ Nonempty (D.Iso (digraphK n k (n - k - 1))))) ∧
    ((3 * (n : ℝ) - 3 + Real.sqrt (((n : ℝ) + 3) ^ 2 - 8 * k - 16)) / 2 ≤
        digraphDistSignlessLapSpectralRadius D ∧ (digraphDistSignlessLapSpectralRadius D =
          (3 * (n : ℝ) - 3 + Real.sqrt (((n : ℝ) + 3) ^ 2 - 8 * k - 16)) / 2 ↔
        Nonempty (D.Iso (digraphK n k 1)))) :=
  ⟨digraphAdjSpectralRadius_le_of_inOmega hk1 hkn hD,
    digraphSignlessLapSpectralRadius_le_of_inOmega hk1 hkn hD,
    digraphDistSpectralRadius_ge_of_inOmega hk1 hkn hD,
    digraphDistSignlessLapSpectralRadius_ge_of_inOmega hk1 hkn hD⟩
end ConnectivitySpectralBounds
/-! ### 4. Laplacian and Distance Laplacian Eigenvalue Multisets of $\overrightarrow{K}(n, k, p)$ -/
section LaplacianSpectraOfDigraphK
private lemma factor_zero_quad (a b : ℝ) :
    (Polynomial.X - Polynomial.C 0) *
      (Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b)) =
    (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C b) := by rw [map_add, map_mul]; ring
private lemma multiset_laplacian_combine {α : Type*} {n k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - k - 1) (z a b : α) : ({z, a, b} : Multiset α) +
      Multiset.replicate (p + k - 2) a + Multiset.replicate (n - p - k - 1) b =
    {z} + Multiset.replicate (p + k - 1) a + Multiset.replicate (n - p - k) b := by
  have hpk1 : 1 + (p + k - 2) = p + k - 1 := by omega
  have hq1 : 1 + (n - p - k - 1) = n - p - k := by omega
  change {z} + Multiset.replicate 1 a + Multiset.replicate 1 b +
    Multiset.replicate (p + k - 2) a + Multiset.replicate (n - p - k - 1) b = _
  calc {z} + Multiset.replicate 1 a + Multiset.replicate 1 b +
        Multiset.replicate (p + k - 2) a + Multiset.replicate (n - p - k - 1) b
      = {z} + (Multiset.replicate 1 a + Multiset.replicate (p + k - 2) a) +
        (Multiset.replicate 1 b + Multiset.replicate (n - p - k - 1) b) := by ac_rfl
    _ = {z} + Multiset.replicate (p + k - 1) a + Multiset.replicate (n - p - k) b := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, hpk1, hq1]
private lemma roots_laplacian_pair {n k p m : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - k - 1) {M : Matrix (DigraphKVertex n k p) (DigraphKVertex n k p) ℝ} {p₂ : ℝ}
    {s : Matrix (Fin 3) (Fin 3) ℝ} (hm : (m : ℝ) = p₂)
    (hM : M = affineOnesBlockMatrix (fun i : Fin 3 ↦ Fin (![p, k, n - p - k] i)) ![-1, -1, -1]
      ![(n : ℝ), (n : ℝ), p₂] s)
    (hB : (quotientMatrix Sigma.fst M).charpoly =
      (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C (n : ℝ)) *
        (Polynomial.X - Polynomial.C (m : ℝ))) :
    M.charpoly.roots = {0} + Multiset.replicate (p + k - 1) (n : ℝ) +
      Multiset.replicate (n - p - k) (m : ℝ) ∧
    (M.map Complex.ofRealHom).charpoly.roots = {0} + Multiset.replicate (p + k - 1) (n : ℂ) +
      Multiset.replicate (n - p - k) (m : ℂ) := by
  obtain ⟨hR, hC⟩ := roots_digraphK_affineOnes hk1 hp1 hpn hM (hm ▸ hB)
  have hmC : (p₂ : ℂ) = (m : ℂ) := hm ▸ Complex.ofReal_natCast m
  exact ⟨by rw [hR, ← hm, multiset_laplacian_combine hk1 hp1 hpn],
    by rw [hC, hmC]; simpa using multiset_laplacian_combine hk1 hp1 hpn (0 : ℂ) (n : ℂ) (m : ℂ)⟩
private lemma charpoly_quotientMatrix_lapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (quotientMatrix Sigma.fst (digraphLapMatrix (digraphK n k p))).charpoly =
      (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C (n : ℝ)) *
        (Polynomial.X - Polynomial.C ((n - p : ℕ) : ℝ)) := by
  obtain ⟨hq, -⟩ := cast_rem_digraphK hk1 hp1 hpn
  have hnp : ((n - p : ℕ) : ℝ) = (n : ℝ) - p := by rw [Nat.cast_sub (by omega)]
  rw [quotientMatrix_lapMatrix_digraphK hk1 hp1 hpn, hnp, charpoly_fin_three_factor (r₀ := 0)
    (b := (n : ℝ) + ((n : ℝ) - p)) (c := (n : ℝ) * ((n : ℝ) - p)) (by simp [hq]; ring)
    (by simp [hq]; ring) (by simp [hq]; ring), factor_zero_quad]
/-- Real eigenvalue multiset of $L(\overrightarrow{K}(n, k, p))$. -/
theorem roots_charpoly_lapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) : (digraphLapMatrix (digraphK n k p)).charpoly.roots =
      {0} + Multiset.replicate (p + k - 1) (n : ℝ) +
        Multiset.replicate (n - p - k) ((n - p : ℕ) : ℝ) :=
  (roots_laplacian_pair hk1 hp1 hpn (by rw [Nat.cast_sub (by omega)])
    (lapMatrix_digraphK_eq_affineOnes hk1 hp1 hpn)
    (charpoly_quotientMatrix_lapMatrix_digraphK hk1 hp1 hpn)).1
/-- Complex eigenvalue multiset of $L(\overrightarrow{K}(n, k, p))$. -/
theorem roots_charpoly_map_complex_lapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    ((digraphLapMatrix (digraphK n k p)).map Complex.ofRealHom).charpoly.roots =
      {0} + Multiset.replicate (p + k - 1) (n : ℂ) +
        Multiset.replicate (n - p - k) ((n - p : ℕ) : ℂ) :=
  (roots_laplacian_pair hk1 hp1 hpn (by rw [Nat.cast_sub (by omega)])
    (lapMatrix_digraphK_eq_affineOnes hk1 hp1 hpn)
    (charpoly_quotientMatrix_lapMatrix_digraphK hk1 hp1 hpn)).2
private lemma charpoly_quotientMatrix_distLapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (quotientMatrix Sigma.fst (digraphDistLapMatrix (digraphK n k p))).charpoly =
      (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C (n : ℝ)) *
        (Polynomial.X - Polynomial.C ((n + p : ℕ) : ℝ)) := by
  obtain ⟨hq, -⟩ := cast_rem_digraphK hk1 hp1 hpn
  rw [quotientMatrix_distLapMatrix_digraphK hk1 hp1 hpn, Nat.cast_add,
    charpoly_fin_three_factor (r₀ := 0) (b := (n : ℝ) + ((n : ℝ) + p))
      (c := (n : ℝ) * ((n : ℝ) + p)) (by simp [hq]; ring) (by simp [hq]; ring)
      (by simp [hq]; ring), factor_zero_quad]
/-- Real eigenvalue multiset of $\mathcal{L}(\overrightarrow{K}(n, k, p))$. -/
theorem roots_charpoly_distLapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) : (digraphDistLapMatrix (digraphK n k p)).charpoly.roots =
      {0} + Multiset.replicate (p + k - 1) (n : ℝ) +
        Multiset.replicate (n - p - k) ((n + p : ℕ) : ℝ) :=
  (roots_laplacian_pair hk1 hp1 hpn (Nat.cast_add n p)
    (distLapMatrix_digraphK_eq_affineOnes hk1 hp1 hpn)
    (charpoly_quotientMatrix_distLapMatrix_digraphK hk1 hp1 hpn)).1
/-- Complex eigenvalue multiset of $\mathcal{L}(\overrightarrow{K}(n, k, p))$. -/
theorem roots_charpoly_map_complex_distLapMatrix_digraphK {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    ((digraphDistLapMatrix (digraphK n k p)).map Complex.ofRealHom).charpoly.roots =
      {0} + Multiset.replicate (p + k - 1) (n : ℂ) +
        Multiset.replicate (n - p - k) ((n + p : ℕ) : ℂ) :=
  (roots_laplacian_pair hk1 hp1 hpn (Nat.cast_add n p)
    (distLapMatrix_digraphK_eq_affineOnes hk1 hp1 hpn)
    (charpoly_quotientMatrix_distLapMatrix_digraphK hk1 hp1 hpn)).2
end LaplacianSpectraOfDigraphK
end Papers.arxiv_1612_00648
