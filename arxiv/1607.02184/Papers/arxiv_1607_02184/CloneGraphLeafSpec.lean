module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Maximizing the Sum of
   Radii of Disjoint Balls or Disks", arXiv:1607.02184, https://arxiv.org/abs/1607.02184, DOI:
   https://doi.org/10.20382/jocg.v8i1a12. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1607_02184.CloneGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leaf-Gadget Specification for the Separator-Aligned Degree-`≤ 3` Clone Graph

Proves the leaf-gadget specification (`buildCloneLeafM_spec`), subtree nonemptiness, and
`r`-truncation cut-localization predicates for `buildCloneGraphM` (`CloneGraph.lean`).

## Main definitions

* `origDigraph`: weighted digraph on `Fin n` induced by `w : Fin n → Fin n → Option ℝ`.
* `SepTree.isHighSep`, `SepTree.inSameTruncLeaf`: `r`-truncation cut-localization predicates on
  clone indices.
* `CloneBlockSpec`: post-order inductive invariant for `buildCloneAuxM`.

## Main results

* `IsSepHierarchyOn.size_pos`, `IsSepHierarchyOn.cloneCount_pos`: every subtree of a nonempty
  separator hierarchy is nonempty.
* `SepTree.exists_finset_isHighSep`: exact cardinality `T.truncSepSum r` of high-separator clones.
* `buildCloneLeafM_spec`: leaf-gadget soundness, degree `≤ 3`, 0-weight hub-port connectivity,
  and original-edge lifting.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Original Digraph & Subtree Nonemptiness -/

/-- Weighted digraph on `Fin n` whose edges are pairs `(u, v)` with `w u v = some d`. -/
def origDigraph {n : ℕ} (w : Fin n → Fin n → Option ℝ) : AdjDigraph ℝ n where
  outAdj := Vector.ofFn fun u ↦
    (List.finRange n).filterMap fun v ↦ (w u v).map fun d ↦ (v, d)

theorem hasEdge_origDigraph {n : ℕ} (w : Fin n → Fin n → Option ℝ) (u v : Fin n) (d : ℝ) :
    (origDigraph w).HasEdge u v d ↔ w u v = some d := by
  rw [AdjDigraph.hasEdge_iff]
  unfold origDigraph vget
  simp only [Vector.getElem_ofFn, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v', hv'⟩
    cases hw : w u v' with
    | none => rw [hw] at hv'; simp at hv'
    | some d' =>
      rw [hw] at hv'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv'
      rcases hv' with ⟨rfl, rfl⟩
      exact hw
  · intro hw
    exact ⟨v, by rw [hw]; rfl⟩

theorem nonnegWeights_origDigraph {n : ℕ} {w : Fin n → Fin n → Option ℝ}
    (hw : ∀ u v d, w u v = some d → 0 ≤ d) : (origDigraph w).NonnegWeights := by
  rw [AdjDigraph.nonnegWeights_iff]
  intro u v d he
  exact hw u v d ((hasEdge_origDigraph w u v d).mp he)

/-- In any separator hierarchy on a nonempty vertex set, every child subtree is nonempty. -/
theorem IsSepHierarchyOn.child_nonempty {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {P : SepParams} {U : Finset V} {vs l r s : List V} {tl tr : SepTree V}
    (h : IsSepHierarchyOn G P U (.node vs l r s tl tr)) :
    (l.toFinset ∪ s.toFinset).Nonempty ∧ (r.toFinset ∪ s.toFinset).Nonempty := by
  cases h with
  | node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion _ hbig hl_le hr_le _ _ _ =>
    have hcard : U.card = vs.length := by
      rw [← hset, List.toFinset_card_of_nodup hnd]
    have hpos : (0 : ℝ) < (vs.length : ℝ) := by
      have hp0 := P.hp₀; exact_mod_cast (by omega : 0 < vs.length)
    have hlt_s : P.s * (vs.length : ℝ) < (vs.length : ℝ) := by
      nlinarith [P.hs1]
    constructor
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hUeq : U = r.toFinset := by
        rw [← hunion]
        ext x
        simp only [mem_union]
        have hx : x ∉ l.toFinset ∧ x ∉ s.toFinset := by
          have : x ∉ l.toFinset ∪ s.toFinset := by rw [hemp]; simp
          simpa [mem_union] using this
        tauto
      have hrc : r.length = vs.length := by
        rw [← List.toFinset_card_of_nodup hr_nd, ← hUeq, hcard]
      have : (vs.length : ℝ) ≤ P.s * (vs.length : ℝ) := by exact_mod_cast (hrc ▸ hr_le)
      linarith
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hUeq : U = l.toFinset := by
        rw [← hunion]
        ext x
        simp only [mem_union]
        have hx : x ∉ r.toFinset ∧ x ∉ s.toFinset := by
          have : x ∉ r.toFinset ∪ s.toFinset := by rw [hemp]; simp
          simpa [mem_union] using this
        tauto
      have hlc : l.length = vs.length := by
        rw [← List.toFinset_card_of_nodup hl_nd, ← hUeq, hcard]
      have : (vs.length : ℝ) ≤ P.s * (vs.length : ℝ) := by exact_mod_cast (hlc ▸ hl_le)
      linarith

theorem IsSepHierarchyOn.size_pos {V : Type} [DecidableEq V] {G : SimpleGraph V} {P : SepParams}
    {U : Finset V} {T : SepTree V} (h : IsSepHierarchyOn G P U T) (hU : U.Nonempty) :
    0 < T.size := by
  rw [h.size_eq_card]
  exact Finset.card_pos.mpr hU

theorem IsSepHierarchyOn.cloneCount_pos {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {P : SepParams} {U : Finset V} {T : SepTree V} (h : IsSepHierarchyOn G P U T)
    (hU : U.Nonempty) : 0 < T.cloneCount := by
  induction h with
  | @leaf U vs hnd hset _ =>
    have hpos : 0 < vs.length := by
      rw [← List.toFinset_card_of_nodup hnd, hset]
      exact Finset.card_pos.mpr hU
    simp only [SepTree.cloneCount_leaf]
    omega
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl _ =>
    have hnode : IsSepHierarchyOn G P U (.node vs l r s tl tr) :=
      .node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le hs_le htl htr
    have hLpos := ihl (hnode.child_nonempty).1
    simp only [SepTree.cloneCount_node]
    omega

/-! ### `r`-Truncation High-Separator and Same-Leaf Predicates -/

/-- Half-open index range predicate `lo ≤ x.val < hi`. -/
abbrev inRange {N : ℕ} (lo hi : ℕ) (x : Fin N) : Prop :=
  lo ≤ x.val ∧ x.val < hi

/-- Clone index `x` is a separator clone at some internal node of `T` of size strictly exceeding
`r` (offset `off`). -/
def SepTree.isHighSep {V : Type} (r : ℕ) : SepTree V → ℕ → ℕ → Prop
  | .leaf _, _, _ => False
  | .node vs _ _ s tl tr, off, x =>
    if vs.length ≤ r then False
    else
      (off ≤ x ∧ x < off + s.length) ∨
        tl.isHighSep r (off + s.length) x ∨
        tr.isHighSep r (off + s.length + tl.cloneCount) x

@[simp] theorem SepTree.isHighSep_leaf {V : Type} (r : ℕ) (vs : List V) (off x : ℕ) :
    (SepTree.leaf vs).isHighSep r off x = False := by rfl

@[simp] theorem SepTree.isHighSep_node {V : Type} (r : ℕ) (vs l r' s : List V)
    (tl tr : SepTree V) (off x : ℕ) :
    (SepTree.node vs l r' s tl tr).isHighSep r off x =
      (if vs.length ≤ r then False
      else
        (off ≤ x ∧ x < off + s.length) ∨
          tl.isHighSep r (off + s.length) x ∨
          tr.isHighSep r (off + s.length + tl.cloneCount) x) := by rfl

/-- Clone indices `x, y` lie inside the same maximal subtree of `T` of size `≤ r` (an
`r`-truncation leaf). -/
def SepTree.inSameTruncLeaf {V : Type} (r : ℕ) : SepTree V → ℕ → ℕ → ℕ → Prop
  | .leaf vs, off, x, y =>
    off ≤ x ∧ x < off + (SepTree.leaf vs).cloneCount ∧
      off ≤ y ∧ y < off + (SepTree.leaf vs).cloneCount
  | .node vs l r' s tl tr, off, x, y =>
    if vs.length ≤ r then
      off ≤ x ∧ x < off + (SepTree.node vs l r' s tl tr).cloneCount ∧
        off ≤ y ∧ y < off + (SepTree.node vs l r' s tl tr).cloneCount
    else
      tl.inSameTruncLeaf r (off + s.length) x y ∨
        tr.inSameTruncLeaf r (off + s.length + tl.cloneCount) x y

@[simp] theorem SepTree.inSameTruncLeaf_leaf {V : Type} (r : ℕ) (vs : List V) (off x y : ℕ) :
    (SepTree.leaf vs).inSameTruncLeaf r off x y =
      (off ≤ x ∧ x < off + (SepTree.leaf vs).cloneCount ∧
        off ≤ y ∧ y < off + (SepTree.leaf vs).cloneCount) := by rfl

@[simp] theorem SepTree.inSameTruncLeaf_node {V : Type} (r : ℕ) (vs l r' s : List V)
    (tl tr : SepTree V) (off x y : ℕ) :
    (SepTree.node vs l r' s tl tr).inSameTruncLeaf r off x y =
      (if vs.length ≤ r then
        off ≤ x ∧ x < off + (SepTree.node vs l r' s tl tr).cloneCount ∧
          off ≤ y ∧ y < off + (SepTree.node vs l r' s tl tr).cloneCount
      else
        tl.inSameTruncLeaf r (off + s.length) x y ∨
          tr.inSameTruncLeaf r (off + s.length + tl.cloneCount) x y) := by rfl

theorem SepTree.isHighSep_imp_bounds {V : Type} {r : ℕ} {T : SepTree V} {off x : ℕ}
    (h : T.isHighSep r off x) : off ≤ x ∧ x < off + T.cloneCount := by
  induction T generalizing off with
  | leaf _ => exact False.elim h
  | node vs l r' s tl tr ihl ihr =>
    unfold isHighSep at h
    by_cases hle : vs.length ≤ r
    · rw [ite_eq_left hle] at h; exact False.elim h
    · rw [ite_eq_right hle] at h
      simp only [SepTree.cloneCount_node]
      rcases h with ⟨h1, h2⟩ | hL | hR
      · omega
      · have := ihl hL; omega
      · have := ihr hR; omega

/-- There is a finset of exactly `T.truncSepSum r` clone indices satisfying `T.isHighSep r off`. -/
theorem SepTree.exists_finset_isHighSep {V : Type} {N : ℕ} (r : ℕ) (T : SepTree V) (off : ℕ)
    (hbound : off + T.cloneCount ≤ N) :
    ∃ S : Finset (Fin N), (∀ x : Fin N, x ∈ S ↔ T.isHighSep r off x.val) ∧
      S.card = T.truncSepSum r := by
  classical
  refine ⟨Finset.univ.filter fun x : Fin N ↦ T.isHighSep r off x.val,
    fun x ↦ by simp, ?_⟩
  induction T generalizing off with
  | leaf vs =>
    have hemp : (Finset.univ.filter fun x : Fin N ↦
        (SepTree.leaf vs).isHighSep r off x.val) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h ↦ h
    rw [hemp, Finset.card_empty, SepTree.truncSepSum_leaf]
  | node vs l r' s tl tr ihl ihr =>
    simp only [SepTree.truncSepSum_node]
    by_cases hle : vs.length ≤ r
    · rw [ite_eq_left hle]
      have hemp : (Finset.univ.filter fun x : Fin N ↦
          (SepTree.node vs l r' s tl tr).isHighSep r off x.val) = ∅ := by
        ext x
        simp [SepTree.isHighSep, hle]
      rw [hemp, Finset.card_empty]
    · rw [ite_eq_right hle]
      have hbL : off + s.length + tl.cloneCount ≤ N := by
        simp only [SepTree.cloneCount_node] at hbound; omega
      have hbR : off + s.length + tl.cloneCount + tr.cloneCount ≤ N := by
        simp only [SepTree.cloneCount_node] at hbound; omega
      let A := Finset.univ.filter fun x : Fin N ↦ off ≤ x.val ∧ x.val < off + s.length
      let B := Finset.univ.filter fun x : Fin N ↦ tl.isHighSep r (off + s.length) x.val
      let C := Finset.univ.filter fun x : Fin N ↦
        tr.isHighSep r (off + s.length + tl.cloneCount) x.val
      have hunion : (Finset.univ.filter fun x : Fin N ↦
          (SepTree.node vs l r' s tl tr).isHighSep r off x.val) = A ∪ B ∪ C := by
        ext x
        simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          SepTree.isHighSep, ite_eq_right hle]
        tauto
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
        have := tl.isHighSep_imp_bounds hxB
        omega
      have hAC : Disjoint A C := by
        rw [Finset.disjoint_left]
        intro x hxA hxC
        simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxC
        have := tr.isHighSep_imp_bounds hxC
        omega
      have hBC : Disjoint B C := by
        rw [Finset.disjoint_left]
        intro x hxB hxC
        simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hxB hxC
        have h1 := tl.isHighSep_imp_bounds hxB
        have h2 := tr.isHighSep_imp_bounds hxC
        omega
      have hcardA : A.card = s.length := by
        have hbij : A = (Finset.univ : Finset (Fin s.length)).image
            (fun k : Fin s.length ↦ (⟨off + k.val, by omega⟩ : Fin N)) := by
          ext x
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨x.val - off, by omega⟩, by ext; dsimp; omega⟩
          · rintro ⟨k, rfl⟩
            exact ⟨by dsimp; omega, by dsimp; omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦ by
          have := congrArg Fin.val hab; dsimp at this; ext; omega),
          Finset.card_univ, Fintype.card_fin]
      rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
        Finset.card_union_of_disjoint hAB, hcardA, ihl (off + s.length) hbL,
        ihr (off + s.length + tl.cloneCount) hbR]

/-! ### Inductive Block Specification for `buildCloneAuxM` -/

/-- Post-order specification of `buildCloneAuxM` on subtree `T'` with vertex set `U` at offset
`off` inside `Fin N`. -/
structure CloneBlockSpec {n N : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → Option ℝ)
    (T' : SepTree (Fin n)) (U : Finset (Fin n)) (off : ℕ)
    (stIn stOut : CloneBuildState ℝ n N) : Prop where
  outAdj_outside : ∀ x : Fin N, ¬ inRange off (off + T'.cloneCount) x →
    vget stOut.graph.outAdj x = vget stIn.graph.outAdj x
  inDeg_outside : ∀ x : Fin N, ¬ inRange off (off + T'.cloneCount) x →
    stOut.graph.inDeg x = stIn.graph.inDeg x
  origVert_outside : ∀ x : Fin N, ¬ inRange off (off + T'.cloneCount) x →
    vget stOut.origVert x = vget stIn.origVert x
  lastClone_outside : ∀ v : Fin n, v ∉ U →
    vget stOut.lastClone v = vget stIn.lastClone v
  edges_mono : ∀ a b d, stIn.graph.HasEdge a b d → stOut.graph.HasEdge a b d
  new_edges_inRange : ∀ a b d, stOut.graph.HasEdge a b d →
    stIn.graph.HasEdge a b d ∨
      (inRange off (off + T'.cloneCount) a ∧ inRange off (off + T'.cloneCount) b)
  origVert_mem : ∀ x : Fin N, inRange off (off + T'.cloneCount) x →
    vget stOut.origVert x ∈ U
  lastClone_mem : ∀ v ∈ U, ∃ c : Fin N,
    vget stOut.lastClone v = some c ∧ inRange off (off + T'.cloneCount) c ∧
      vget stOut.origVert c = v ∧ stOut.graph.outDeg c ≤ 2 ∧ stOut.graph.inDeg c ≤ 2
  deg_le_three : ∀ x : Fin N, inRange off (off + T'.cloneCount) x →
    stOut.graph.outDeg x ≤ 3 ∧ stOut.graph.inDeg x ≤ 3
  edge_sound : ∀ a b d, stOut.graph.HasEdge a b d → ¬ stIn.graph.HasEdge a b d →
    (d = 0 ∧ vget stOut.origVert a = vget stOut.origVert b) ∨
      w (vget stOut.origVert a) (vget stOut.origVert b) = some d
  zero_walk_to_last : ∀ x : Fin N, inRange off (off + T'.cloneCount) x →
    ∀ c : Fin N, vget stOut.lastClone (vget stOut.origVert x) = some c →
      (∃ p : DWalk stOut.graph x c, p.weight = 0) ∧
      (∃ q : DWalk stOut.graph c x, q.weight = 0)
  orig_edge_lifted : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ d, w u v = some d →
    ∃ a b : Fin N, inRange off (off + T'.cloneCount) a ∧ inRange off (off + T'.cloneCount) b ∧
      vget stOut.origVert a = u ∧ vget stOut.origVert b = v ∧ stOut.graph.HasEdge a b d
  cut_localized : ∀ r a b d, stOut.graph.HasEdge a b d → ¬ stIn.graph.HasEdge a b d →
    T'.inSameTruncLeaf r off a.val b.val ∨ T'.isHighSep r off a.val ∨ T'.isHighSep r off b.val

theorem DWalk.map_mono {N : ℕ} {g1 g2 : AdjDigraph ℝ N}
    (hmono : ∀ a b d, g1.HasEdge a b d → g2.HasEdge a b d)
    {u v : Fin N} (p : DWalk g1 u v) :
    ∃ q : DWalk g2 u v, q.weight = p.weight := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons he rest ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.cons (hmono _ _ _ he) q, by simp [hq]⟩

private theorem leafPortLt' {k i j : ℕ} (hi : i < k) (hj : j < k) : i * k + j < k * k := by
  have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
  have h2 : (i + 1) * k = i * k + k := by ring
  omega

private theorem pair_idx_inj {k a1 b1 a2 b2 : ℕ} (hb1 : b1 < k) (hb2 : b2 < k)
    (heq : a1 * k + b1 = a2 * k + b2) : a1 = a2 ∧ b1 = b2 := by
  have hq := congrArg (· / k) heq
  have hr := congrArg (· % k) heq
  have hk : 0 < k := by omega
  rw [Nat.mul_comm a1 k, Nat.mul_comm a2 k, Nat.mul_add_div hk, Nat.mul_add_div hk,
    Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2] at hq
  rw [Nat.mul_comm a1 k, Nat.mul_comm a2 k, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hr
  omega

private def leafOwner {n N : ℕ} (vs : List (Fin n)) (off : ℕ) (defaultV : Fin n)
    (x : Fin N) : Fin n :=
  if h1 : off ≤ x.val ∧ x.val < off + vs.length then
    vs[x.val - off]'(by omega)
  else if h2 : off + vs.length ≤ x.val ∧ x.val < off + vs.length + vs.length * vs.length then
    let idx := x.val - (off + vs.length)
    have hk : 0 < vs.length := by
      by_contra h0
      have : vs.length = 0 := by omega
      rw [this] at h2; omega
    vs[idx / vs.length]'(by
      have : idx < vs.length * vs.length := by omega
      exact Nat.div_lt_of_lt_mul this)
  else defaultV

private theorem leafOwner_hub {n N : ℕ} (vs : List (Fin n)) (off : ℕ) (defaultV : Fin n)
    (hbound : off + (vs.length + vs.length * vs.length) ≤ N) (i : Fin vs.length) :
    leafOwner vs off defaultV (⟨off + i.val, by omega⟩ : Fin N) = vs[i.val]'i.isLt := by
  unfold leafOwner
  have h1 : off ≤ off + i.val ∧ off + i.val < off + vs.length := ⟨by omega, by omega⟩
  rw [dite_eq_left h1]
  congr 1; dsimp; omega

private theorem leafOwner_port {n N : ℕ} (vs : List (Fin n)) (off : ℕ) (defaultV : Fin n)
    (hbound : off + (vs.length + vs.length * vs.length) ≤ N) (i j : Fin vs.length) :
    leafOwner vs off defaultV
      (⟨off + vs.length + i.val * vs.length + j.val, by
        have := leafPortLt' i.isLt j.isLt; omega⟩ : Fin N) = vs[i.val]'i.isLt := by
  unfold leafOwner
  have h1 : ¬ (off ≤ off + vs.length + i.val * vs.length + j.val ∧
      off + vs.length + i.val * vs.length + j.val < off + vs.length) := by omega
  have hlt := leafPortLt' i.isLt j.isLt
  have h2 : off + vs.length ≤ off + vs.length + i.val * vs.length + j.val ∧
      off + vs.length + i.val * vs.length + j.val < off + vs.length + vs.length * vs.length :=
    ⟨by omega, by omega⟩
  rw [dite_eq_right h1, dite_eq_left h2]
  dsimp only
  have hsub : off + vs.length + i.val * vs.length + j.val - (off + vs.length) =
      i.val * vs.length + j.val := by omega
  have hdiv : (i.val * vs.length + j.val) / vs.length = i.val := by
    have hk : 0 < vs.length := by omega
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt]; omega
  congr 1; rw [hsub, hdiv]

theorem buildCloneLeafM_spec {Q : Type} (inp : Q → ℝ) {n N : ℕ}
    {G : SimpleGraph (Fin n)} {w : Fin n → Fin n → Option ℝ}
    (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v)
    {vs : List (Fin n)} {U : Finset (Fin n)} (hnd : vs.Nodup) (hset : vs.toFinset = U)
    (off : ℕ) (hbound : off + (SepTree.leaf vs).cloneCount ≤ N)
    (st0 : CloneBuildState ℝ n N)
    (hfresh : ∀ x : Fin N, inRange off (off + (SepTree.leaf vs).cloneCount) x →
      st0.graph.outDeg x = 0 ∧ st0.graph.inDeg x = 0) :
    CloneBlockSpec G w (.leaf vs) U off st0
      ((buildCloneLeafM wM 0 vs off
        (by simpa [SepTree.cloneCount_leaf] using hbound) st0).eval (RealOp.honest inp)) := by
  classical
  have hbound' : off + (vs.length + vs.length * vs.length) ≤ N := by
    simpa [SepTree.cloneCount_leaf] using hbound
  set k := vs.length
  by_cases hk0 : k = 0
  · have hvs : vs = [] := List.eq_nil_of_length_eq_zero hk0
    subst hvs
    have hU : U = ∅ := by simpa using hset.symm
    subst hU
    have heval : (buildCloneLeafM wM 0 [] off hbound' st0).eval (RealOp.honest inp) = st0 := by
      rw [eval_buildCloneLeafM]
      dsimp only [List.length_nil]
      have h1 : (forFinM 0 st0 (leafHubStepM (Q := Q) [] off hbound')).eval
          (RealOp.honest inp) = st0 :=
        eval_forFinM_inv (Q := Q) inp (n := 0) (init := st0)
          (P := fun _ st ↦ st = st0) rfl (fun i _ _ ↦ Fin.elim0 i)
      rw [h1]
      exact eval_forFinM_inv (Q := Q) inp (n := 0) (init := st0)
        (P := fun _ st ↦ st = st0) rfl (fun i _ _ ↦ Fin.elim0 i)
    rw [heval]
    refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ _ h ↦ h, fun _ _ _ h ↦ Or.inl h, fun x hx ↦ by simp [inRange] at hx; omega,
      fun v hv ↦ by simp at hv, fun x hx ↦ by simp [inRange] at hx; omega,
      fun _ _ _ h hn ↦ False.elim (hn h), fun x hx ↦ by simp [inRange] at hx; omega,
      fun u hu ↦ by simp at hu, fun _ _ _ _ h hn ↦ False.elim (hn h)⟩
  · have hdefV : Fin n := vs[0]'(by omega)
    let st1 := (forFinM vs.length st0 (leafHubStepM (Q := Q) vs off hbound')).eval
      (RealOp.honest inp)
    have hst1 : st1.graph = st0.graph ∧
        (∀ x : Fin N, ¬ inRange off (off + k) x →
          vget st1.origVert x = vget st0.origVert x) ∧
        (∀ (i : Fin vs.length),
          vget st1.origVert ⟨off + i.val, by omega⟩ = vs[i.val]'i.isLt ∧
          vget st1.lastClone (vs[i.val]'i.isLt) = some ⟨off + i.val, by omega⟩) ∧
        (∀ v : Fin n, v ∉ U → vget st1.lastClone v = vget st0.lastClone v) := by
      have hinv := eval_forFinM_inv (Q := Q) inp (n := vs.length) (init := st0)
        (f := leafHubStepM (Q := Q) vs off hbound')
        (P := fun t st ↦ st.graph = st0.graph ∧
          (∀ x : Fin N, ¬ (off ≤ x.val ∧ x.val < off + t) →
            vget st.origVert x = vget st0.origVert x) ∧
          (∀ (i : Fin vs.length), i.val < t →
            vget st.origVert ⟨off + i.val, by omega⟩ = vs[i.val]'i.isLt ∧
            vget st.lastClone (vs[i.val]'i.isLt) = some ⟨off + i.val, by omega⟩) ∧
          (∀ v : Fin n, v ∉ U → vget st.lastClone v = vget st0.lastClone v))
        ⟨rfl, fun _ _ ↦ rfl, fun _ hi ↦ by omega, fun _ _ ↦ rfl⟩
        (fun i st ⟨hg, ho, hi, hl⟩ ↦ by
          rw [eval_leafHubStepM]
          refine ⟨hg, fun x hx ↦ ?_, fun j hj ↦ ?_, fun v hv ↦ ?_⟩
          · have hne : (⟨off + i.val, by omega⟩ : Fin N) ≠ x := by
              intro heq; apply hx; have := congrArg Fin.val heq; dsimp at this; omega
            rw [vget_vset_ne _ _ hne]
            exact ho x (by omega)
          · by_cases hji : j = i
            · subst hji
              exact ⟨vget_vset_self _ _ _, vget_vset_self _ _ _⟩
            · have hlt : j.val < i.val := by
                have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h); omega
              have hneN : (⟨off + i.val, by omega⟩ : Fin N) ≠ ⟨off + j.val, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; dsimp at this; omega
              have hnev : (vs[i.val]'i.isLt) ≠ (vs[j.val]'j.isLt) := by
                intro heq
                exact hji (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq).symm)
              rw [vget_vset_ne _ _ hneN, vget_vset_ne _ _ hnev]
              exact hi j hlt
          · have hnev : (vs[i.val]'i.isLt) ≠ v := by
              intro heq
              apply hv
              rw [← hset, List.mem_toFinset, ← heq]
              exact List.getElem_mem _
            rw [vget_vset_ne _ _ hnev]
            exact hl v hv)
      exact ⟨hinv.1, fun x hx ↦ hinv.2.1 x hx, fun i ↦ hinv.2.2.1 i i.isLt, hinv.2.2.2⟩
    let hub (a : Fin vs.length) : Fin N := ⟨off + a.val, by dsimp only [k] at hbound'; omega⟩
    let port (a b : Fin vs.length) : Fin N :=
      ⟨off + vs.length + a.val * vs.length + b.val,
        by have := leafPortLt' a.isLt b.isLt; dsimp only [k] at hbound'; omega⟩
    let prevOf (a b : Fin vs.length) : Fin N :=
      if b.val = 0 then hub a
      else ⟨off + vs.length + a.val * vs.length + (b.val - 1),
        by have := leafPortLt' a.isLt b.isLt; dsimp only [k] at hbound'; omega⟩
    let done (i j a b : ℕ) : Prop := a < i ∨ (a = i ∧ b < j)
    let Inv (i j : ℕ) (st : CloneBuildState ℝ n N) : Prop :=
      st.lastClone = st1.lastClone ∧
      (∀ x : Fin N, ¬ inRange off (off + (k + k * k)) x →
        vget st.graph.outAdj x = vget st0.graph.outAdj x ∧
        st.graph.inDeg x = st0.graph.inDeg x ∧
        vget st.origVert x = vget st0.origVert x) ∧
      (∀ a : Fin vs.length, vget st.origVert (hub a) = vs[a.val]'a.isLt) ∧
      (∀ a b : Fin vs.length, done i j a.val b.val →
        vget st.origVert (port a b) = vs[a.val]'a.isLt) ∧
      (∀ a b d, st0.graph.HasEdge a b d → st.graph.HasEdge a b d) ∧
      (∀ a b d, st.graph.HasEdge a b d → st0.graph.HasEdge a b d ∨
        (inRange off (off + (k + k * k)) a ∧ inRange off (off + (k + k * k)) b ∧
          ((d = 0 ∧ leafOwner vs off hdefV a = leafOwner vs off hdefV b) ∨
            w (leafOwner vs off hdefV a) (leafOwner vs off hdefV b) = some d))) ∧
      (∀ a : Fin vs.length,
        st.graph.outDeg (hub a) ≤ (if done i j a.val 0 then 1 else 0) ∧
        st.graph.inDeg (hub a) ≤ (if done i j a.val 0 then 1 else 0)) ∧
      (∀ a b : Fin vs.length,
        st.graph.outDeg (port a b) ≤
          (if done i j a.val b.val then 1 else 0) +
          (if b.val + 1 < k ∧ done i j a.val (b.val + 1) then 1 else 0) +
          (if a ≠ b ∧ done i j a.val b.val then 1 else 0) ∧
        st.graph.inDeg (port a b) ≤
          (if done i j a.val b.val then 1 else 0) +
          (if b.val + 1 < k ∧ done i j a.val (b.val + 1) then 1 else 0) +
          (if a ≠ b ∧ done i j b.val a.val then 1 else 0)) ∧
      (∀ a b : Fin vs.length, done i j a.val b.val →
        st.graph.HasEdge (prevOf a b) (port a b) 0 ∧
        st.graph.HasEdge (port a b) (prevOf a b) 0) ∧
      (∀ a b : Fin vs.length, a ≠ b → done i j a.val b.val →
        ∀ d, w (vs[a.val]'a.isLt) (vs[b.val]'b.isLt) = some d →
          st.graph.HasEdge (port a b) (port b a) d)
    have hInv0 : Inv 0 0 st1 := by
      refine ⟨rfl, fun x hx ↦ ?_, fun a ↦ (hst1.2.2.1 a).1,
        fun _ _ hd ↦ by simp [done] at hd,
        fun _ _ _ h ↦ hst1.1 ▸ h, fun _ _ _ h ↦ Or.inl (hst1.1 ▸ h),
        fun a ↦ ?_, fun a b ↦ ?_,
        fun _ _ hd ↦ by simp [done] at hd, fun _ _ _ hd ↦ by simp [done] at hd⟩
      · refine ⟨by rw [hst1.1], by rw [hst1.1], hst1.2.1 x ?_⟩
        intro h1; apply hx; exact ⟨h1.1, by exact Nat.lt_of_lt_of_le h1.2 (by omega)⟩
      · have hf := hfresh (hub a)
          ⟨by dsimp [hub]; omega, by simp [SepTree.cloneCount_leaf, hub]; omega⟩
        rw [hst1.1]; simp [done, hf.1, hf.2]
      · have hlt := leafPortLt' a.isLt b.isLt
        have hf := hfresh (port a b)
          ⟨by dsimp [port]; omega, by simp [SepTree.cloneCount_leaf, port]; omega⟩
        rw [hst1.1]; simp [done, hf.1, hf.2]
    have hstep : ∀ (i j : Fin vs.length) (st : CloneBuildState ℝ n N),
        Inv i.val j.val st →
        Inv i.val (j.val + 1) ((leafPortStepM wM 0 vs off hbound' i j st).eval
          (RealOp.honest inp)) := by
      intro i j st ⟨hlc, hout, hhubO, hportO, hmono, hedge, hhubD, hportD, hchain, hcross⟩
      rw [eval_leafPortStepM]
      dsimp only
      have hltIJ := leafPortLt' i.isLt j.isLt
      have hltJI := leafPortLt' j.isLt i.isLt
      have hhub_in : inRange off (off + (k + k * k)) (hub i) :=
        ⟨by dsimp [hub]; omega, by dsimp [hub, k]; omega⟩
      have hportIJ_in : inRange off (off + (k + k * k)) (port i j) :=
        ⟨by dsimp [port]; omega, by dsimp [port, k]; omega⟩
      have hportJI_in : inRange off (off + (k + k * k)) (port j i) :=
        ⟨by dsimp [port]; omega, by dsimp [port, k]; omega⟩
      have hprev_in : inRange off (off + (k + k * k)) (prevOf i j) := by
        unfold prevOf; split_ifs <;> exact ⟨by dsimp [hub]; omega, by dsimp [hub, k]; omega⟩
      have hprev_owner : leafOwner vs off hdefV (prevOf i j) = vs[i.val]'i.isLt := by
        unfold prevOf
        split_ifs with hj0
        · exact leafOwner_hub vs off hdefV hbound' i
        · have hjm1 : j.val - 1 < vs.length := by omega
          exact leafOwner_port vs off hdefV hbound' i ⟨j.val - 1, hjm1⟩
      have hportIJ_owner : leafOwner vs off hdefV (port i j) = vs[i.val]'i.isLt :=
        leafOwner_port vs off hdefV hbound' i j
      have hportJI_owner : leafOwner vs off hdefV (port j i) = vs[j.val]'j.isLt :=
        leafOwner_port vs off hdefV hbound' j i
      have hdone_mono : ∀ a b, done i.val j.val a b → done i.val (j.val + 1) a b := by
        intro a b hd; rcases hd with h1 | ⟨rfl, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨rfl, by omega⟩
      have hdone_iff : ∀ a b, done i.val (j.val + 1) a b ↔
          (a = i.val ∧ b = j.val) ∨ done i.val j.val a b := by
        intro a b; simp only [done]; omega
      have hprev_eq_hub : ∀ a : Fin vs.length, (hub a = prevOf i j) ↔ (a = i ∧ j.val = 0) := by
        intro a
        unfold prevOf
        split_ifs with hj0
        · constructor
          · intro h; have := congrArg Fin.val h; dsimp [hub] at this
            exact ⟨Fin.ext (by omega), hj0⟩
          · rintro ⟨rfl, _⟩; rfl
        · constructor
          · intro h; have := congrArg Fin.val h; dsimp [hub] at this; omega
          · rintro ⟨_, h0⟩; exact False.elim (hj0 h0)
      have hprev_eq_port : ∀ a b : Fin vs.length,
          (port a b = prevOf i j) ↔ (a = i ∧ b.val + 1 = j.val) := by
        intro a b
        unfold prevOf
        split_ifs with hj0
        · constructor
          · intro h; have := congrArg Fin.val h; dsimp [port, hub] at this; omega
          · rintro ⟨_, h1⟩; omega
        · constructor
          · intro h
            have hval := congrArg Fin.val h; dsimp [port] at hval
            have hpair := pair_idx_inj b.isLt (by omega : j.val - 1 < vs.length)
              (by omega : a.val * vs.length + b.val = i.val * vs.length + (j.val - 1))
            exact ⟨Fin.ext hpair.1, by omega⟩
          · rintro ⟨rfl, h1⟩; ext; dsimp [port]; omega
      have hport_eq_port : ∀ a b c d : Fin vs.length,
          (port a b = port c d) ↔ (a = c ∧ b = d) := by
        intro a b c d
        constructor
        · intro h
          have hval := congrArg Fin.val h; dsimp [port] at hval
          have hpair := pair_idx_inj b.isLt d.isLt (by omega : a.val * vs.length + b.val =
            c.val * vs.length + d.val)
          exact ⟨Fin.ext hpair.1, Fin.ext hpair.2⟩
        · rintro ⟨rfl, rfl⟩; rfl
      have hhub_ne_port : ∀ a b c : Fin vs.length, hub a ≠ port b c := by
        intro a b c h; have := congrArg Fin.val h; dsimp [hub, port] at this; omega
      let g1 := st.graph.addBiEdge (prevOf i j) (port i j) 0
      let ov1 := vset st.origVert (port i j) (vs[i.val]'i.isLt)
      have hcheck : ∀ (gFinal : AdjDigraph ℝ n → AdjDigraph ℝ N) (g2 : AdjDigraph ℝ N),
          g2 = g1 ∨ (i ≠ j ∧ ∃ d, w (vs[i.val]'i.isLt) (vs[j.val]'j.isLt) = some d ∧
            g2 = g1.addEdge (port i j) (port j i) d) →
          (i ≠ j → ∀ d, w (vs[i.val]'i.isLt) (vs[j.val]'j.isLt) = some d →
            g2.HasEdge (port i j) (port j i) d) →
          Inv i.val (j.val + 1) { st with graph := g2, origVert := ov1 } := by
        intro _ g2 hg2 hcrossIJ
        have hg2_out : ∀ x, ¬ inRange off (off + (k + k * k)) x →
            vget g2.outAdj x = vget st.graph.outAdj x := by
          intro x hx
          have hne1 : x ≠ prevOf i j := fun h ↦ hx (h ▸ hprev_in)
          have hne2 : x ≠ port i j := fun h ↦ hx (h ▸ hportIJ_in)
          have hg1x : vget g1.outAdj x = vget st.graph.outAdj x := by
            dsimp only [g1]; rw [AdjDigraph.addBiEdge_eq]
            rw [AdjDigraph.outAdj_addEdge_ne _ _ hne2, AdjDigraph.outAdj_addEdge_ne _ _ hne1]
          rcases hg2 with rfl | ⟨_, d, _, rfl⟩
          · exact hg1x
          · rw [AdjDigraph.outAdj_addEdge_ne _ _ hne2, hg1x]
        have hg2_in_out : ∀ x, ¬ inRange off (off + (k + k * k)) x →
            g2.inDeg x = st.graph.inDeg x := by
          intro x hx
          have hne1 : x ≠ prevOf i j := fun h ↦ hx (h ▸ hprev_in)
          have hne2 : x ≠ port i j := fun h ↦ hx (h ▸ hportIJ_in)
          have hne3 : x ≠ port j i := fun h ↦ hx (h ▸ hportJI_in)
          have hg1x : g1.inDeg x = st.graph.inDeg x := by
            dsimp only [g1]; rw [AdjDigraph.inDeg_addBiEdge]; simp [hne1, hne2]
          rcases hg2 with rfl | ⟨_, d, _, rfl⟩
          · exact hg1x
          · rw [AdjDigraph.inDeg_addEdge, hg1x]; simp [hne3]
        have hg2_mono : ∀ a b d, st.graph.HasEdge a b d → g2.HasEdge a b d := by
          intro a b d he
          have hg1e : g1.HasEdge a b d := (AdjDigraph.hasEdge_addBiEdge ..).mpr (Or.inr (Or.inr he))
          rcases hg2 with rfl | ⟨_, d', _, rfl⟩
          · exact hg1e
          · exact (AdjDigraph.hasEdge_addEdge ..).mpr (Or.inr hg1e)
        have hg2_has_chain : g2.HasEdge (prevOf i j) (port i j) 0 ∧
            g2.HasEdge (port i j) (prevOf i j) 0 := by
          have h1 : g1.HasEdge (prevOf i j) (port i j) 0 :=
            (AdjDigraph.hasEdge_addBiEdge ..).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          have h2 : g1.HasEdge (port i j) (prevOf i j) 0 :=
            (AdjDigraph.hasEdge_addBiEdge ..).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
          rcases hg2 with rfl | ⟨_, d', _, rfl⟩
          · exact ⟨h1, h2⟩
          · exact ⟨(AdjDigraph.hasEdge_addEdge ..).mpr (Or.inr h1),
              (AdjDigraph.hasEdge_addEdge ..).mpr (Or.inr h2)⟩
        refine ⟨hlc, fun x hx ↦ ?_, fun a ↦ ?_, fun a b hd ↦ ?_,
          fun a b d h ↦ hg2_mono a b d (hmono a b d h),
          fun a b d h ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_, fun a b hd ↦ ?_, fun a b hab hd d hwd ↦ ?_⟩
        · have hne2 : port i j ≠ x := fun h ↦ hx (h ▸ hportIJ_in)
          exact ⟨by rw [hg2_out x hx, (hout x hx).1], by rw [hg2_in_out x hx, (hout x hx).2.1],
            by rw [vget_vset_ne _ _ hne2, (hout x hx).2.2]⟩
        · rw [vget_vset_ne _ _ (hhub_ne_port a i j).symm]
          exact hhubO a
        · rw [hdone_iff] at hd
          rcases hd with ⟨ha, hb⟩ | hd'
          · have hai : a = i := Fin.ext ha
            have hbj : b = j := Fin.ext hb
            subst hai; subst hbj
            exact vget_vset_self _ _ _
          · have hne : port i j ≠ port a b := by
              intro heq
              rcases (hport_eq_port i j a b).mp heq with ⟨rfl, rfl⟩
              simp [done] at hd'
            rw [vget_vset_ne _ _ hne]
            exact hportO a b hd'
        · have hg1_case : ∀ x y e, g1.HasEdge x y e → st0.graph.HasEdge x y e ∨
              (inRange off (off + (k + k * k)) x ∧ inRange off (off + (k + k * k)) y ∧
                ((e = 0 ∧ leafOwner vs off hdefV x = leafOwner vs off hdefV y) ∨
                  w (leafOwner vs off hdefV x) (leafOwner vs off hdefV y) = some e)) := by
            intro x y e hx
            rw [AdjDigraph.hasEdge_addBiEdge] at hx
            rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | hx'
            · exact Or.inr ⟨hportIJ_in, hprev_in, Or.inl ⟨rfl, by rw [hportIJ_owner, hprev_owner]⟩⟩
            · exact Or.inr ⟨hprev_in, hportIJ_in, Or.inl ⟨rfl, by rw [hprev_owner, hportIJ_owner]⟩⟩
            · exact hedge x y e hx'
          rcases hg2 with rfl | ⟨_, d', hwd', rfl⟩
          · exact hg1_case a b d h
          · rw [AdjDigraph.hasEdge_addEdge] at h
            rcases h with ⟨rfl, rfl, rfl⟩ | hg1h
            · exact Or.inr ⟨hportIJ_in, hportJI_in,
                Or.inr (by rw [hportIJ_owner, hportJI_owner]; exact hwd')⟩
            · exact hg1_case a b d hg1h
        · have ⟨ho, hi⟩ := hhubD a
          have hneIJ : hub a ≠ port i j := hhub_ne_port a i j
          have hneJI : hub a ≠ port j i := hhub_ne_port a j i
          have hinc_out : g2.outDeg (hub a) =
              st.graph.outDeg (hub a) + if a = i ∧ j.val = 0 then 1 else 0 := by
            have hg1d : g1.outDeg (hub a) =
                st.graph.outDeg (hub a) + if a = i ∧ j.val = 0 then 1 else 0 := by
              dsimp only [g1]
              rw [AdjDigraph.outDeg_addBiEdge, ite_eq_right hneIJ, add_zero]
              congr 1; exact if_congr (hprev_eq_hub a) rfl rfl
            rcases hg2 with rfl | ⟨_, _, _, rfl⟩
            · exact hg1d
            · rw [AdjDigraph.outDeg_addEdge_le, ite_eq_right hneIJ, add_zero, hg1d]
          have hinc_in : g2.inDeg (hub a) =
              st.graph.inDeg (hub a) + if a = i ∧ j.val = 0 then 1 else 0 := by
            have hg1d : g1.inDeg (hub a) =
                st.graph.inDeg (hub a) + if a = i ∧ j.val = 0 then 1 else 0 := by
              dsimp only [g1]
              rw [AdjDigraph.inDeg_addBiEdge, ite_eq_right hneIJ, add_zero]
              congr 1; exact if_congr (hprev_eq_hub a) rfl rfl
            rcases hg2 with rfl | ⟨_, _, _, rfl⟩
            · exact hg1d
            · rw [AdjDigraph.inDeg_addEdge, ite_eq_right hneJI, add_zero, hg1d]
          rw [hinc_out, hinc_in]
          by_cases hcond : a = i ∧ j.val = 0
          · rcases hcond with ⟨rfl, hj0⟩
            have hd0 : ¬ done a.val j.val a.val 0 := by simp [done, hj0]
            have hd1 : done a.val (j.val + 1) a.val 0 := by simp [done, hj0]
            split_ifs at ho hi ⊢ <;> exact ⟨by omega, by omega⟩
          · have hiff : done i.val (j.val + 1) a.val 0 ↔ done i.val j.val a.val 0 := by
              rw [hdone_iff]; constructor
              · rintro (⟨ha, hb⟩ | h)
                · exact False.elim (hcond ⟨Fin.ext ha, hb.symm⟩)
                · exact h
              · exact Or.inr
            simp only [ite_eq_right hcond, add_zero, if_congr hiff rfl rfl]
            exact ⟨ho, hi⟩
        · have ⟨ho, hi⟩ := hportD a b
          have hout_eq : g2.outDeg (port a b) ≤ st.graph.outDeg (port a b) +
              (if a = i ∧ b = j then 1 else 0) +
              (if a = i ∧ b.val + 1 = j.val then 1 else 0) +
              (if a ≠ b ∧ a = i ∧ b = j then 1 else 0) := by
            have hg1d : g1.outDeg (port a b) = st.graph.outDeg (port a b) +
                (if a = i ∧ b.val + 1 = j.val then 1 else 0) +
                (if a = i ∧ b = j then 1 else 0) := by
              dsimp only [g1]
              rw [AdjDigraph.outDeg_addBiEdge]
              rw [if_congr (hprev_eq_port a b) rfl rfl, if_congr (hport_eq_port a b i j) rfl rfl]
            rcases hg2 with rfl | ⟨hneij, _, _, rfl⟩
            · omega
            · rw [AdjDigraph.outDeg_addEdge_le, hg1d, if_congr (hport_eq_port a b i j) rfl rfl]
              by_cases h1 : a = i ∧ b = j
              · rcases h1 with ⟨rfl, rfl⟩
                simp [hneij]
              · simp [h1]
          have hin_eq : g2.inDeg (port a b) ≤ st.graph.inDeg (port a b) +
              (if a = i ∧ b = j then 1 else 0) +
              (if a = i ∧ b.val + 1 = j.val then 1 else 0) +
              (if a ≠ b ∧ a = j ∧ b = i then 1 else 0) := by
            have hg1d : g1.inDeg (port a b) = st.graph.inDeg (port a b) +
                (if a = i ∧ b = j then 1 else 0) +
                (if a = i ∧ b.val + 1 = j.val then 1 else 0) := by
              dsimp only [g1]
              rw [AdjDigraph.inDeg_addBiEdge]
              rw [if_congr (hport_eq_port a b i j) rfl rfl, if_congr (hprev_eq_port a b) rfl rfl]
            rcases hg2 with rfl | ⟨hneij, _, _, rfl⟩
            · omega
            · rw [AdjDigraph.inDeg_addEdge, hg1d, if_congr (hport_eq_port a b j i) rfl rfl]
              by_cases h1 : a = j ∧ b = i
              · rcases h1 with ⟨rfl, rfl⟩
                simp [hneij.symm]
              · simp [h1]
          have ht1 : (if done i.val j.val a.val b.val then 1 else 0) +
              (if a = i ∧ b = j then 1 else 0) ≤
              (if done i.val (j.val + 1) a.val b.val then 1 else 0) := by
            split_ifs <;> simp only [done] at * <;> omega
          have ht2 : (if b.val + 1 < k ∧ done i.val j.val a.val (b.val + 1) then 1 else 0) +
              (if a = i ∧ b.val + 1 = j.val then 1 else 0) ≤
              (if b.val + 1 < k ∧ done i.val (j.val + 1) a.val (b.val + 1) then 1 else 0) := by
            split_ifs <;> simp only [done] at * <;> omega
          have ht3_out : (if a ≠ b ∧ done i.val j.val a.val b.val then 1 else 0) +
              (if a ≠ b ∧ a = i ∧ b = j then 1 else 0) ≤
              (if a ≠ b ∧ done i.val (j.val + 1) a.val b.val then 1 else 0) := by
            split_ifs <;> simp only [done] at * <;> omega
          have ht3_in : (if a ≠ b ∧ done i.val j.val b.val a.val then 1 else 0) +
              (if a ≠ b ∧ a = j ∧ b = i then 1 else 0) ≤
              (if a ≠ b ∧ done i.val (j.val + 1) b.val a.val then 1 else 0) := by
            split_ifs <;> simp only [done] at * <;> omega
          dsimp only
          omega
        · rw [hdone_iff] at hd
          rcases hd with ⟨ha, hb⟩ | hd'
          · have hai : a = i := Fin.ext ha
            have hbj : b = j := Fin.ext hb
            subst hai; subst hbj
            exact hg2_has_chain
          · exact ⟨hg2_mono _ _ _ (hchain a b hd').1, hg2_mono _ _ _ (hchain a b hd').2⟩
        · rw [hdone_iff] at hd
          rcases hd with ⟨ha, hb⟩ | hd'
          · have hai : a = i := Fin.ext ha
            have hbj : b = j := Fin.ext hb
            subst hai; subst hbj
            exact hcrossIJ hab d hwd
          · exact hg2_mono _ _ _ (hcross a b hab hd' d hwd)
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        exact hcheck (fun _ ↦ g1) g1 (Or.inl rfl) (fun h ↦ False.elim (h hij))
      · rw [ite_eq_right hij, hw_eval]
        cases hw : w (vs[i.val]'i.isLt) (vs[j.val]'j.isLt) with
        | none =>
          exact hcheck (fun _ ↦ g1) g1 (Or.inl rfl) (fun _ d hd ↦ by rw [hw] at hd; cases hd)
        | some d =>
          exact hcheck (fun _ ↦ g1.addEdge (port i j) (port j i) d)
            (g1.addEdge (port i j) (port j i) d) (Or.inr ⟨hij, d, hw, rfl⟩)
            (fun _ d' hd' ↦ by
              rw [hw] at hd'; cases hd'
              exact (AdjDigraph.hasEdge_addEdge ..).mpr (Or.inl ⟨rfl, rfl, rfl⟩))
    have hdone_next : ∀ (i : Fin vs.length) (st : CloneBuildState ℝ n N),
        Inv i.val k st → Inv (i.val + 1) 0 st := by
      intro i st hI
      have hiff : ∀ a b, b < k → (done i.val k a b ↔ done (i.val + 1) 0 a b) := by
        intro a b hb; simp only [done]; omega
      rcases hI with ⟨hlc, hout, hhubO, hportO, hmono, hedge, hhubD, hportD, hchain, hcross⟩
      refine ⟨hlc, hout, hhubO, fun a b hd ↦ hportO a b ((hiff a.val b.val b.isLt).mpr hd),
        hmono, hedge, fun a ↦ ?_, fun a b ↦ ?_,
        fun a b hd ↦ hchain a b ((hiff a.val b.val b.isLt).mpr hd),
        fun a b hab hd ↦ hcross a b hab ((hiff a.val b.val b.isLt).mpr hd)⟩
      · have h0 : done i.val k a.val 0 ↔ done (i.val + 1) 0 a.val 0 := hiff a.val 0 (by omega)
        simpa only [if_congr h0 rfl rfl] using hhubD a
      · have h1 := hiff a.val b.val b.isLt
        have h2 : (b.val + 1 < k ∧ done i.val k a.val (b.val + 1)) ↔
            (b.val + 1 < k ∧ done (i.val + 1) 0 a.val (b.val + 1)) :=
          and_congr_right fun hlt ↦ hiff a.val (b.val + 1) hlt
        have h3 := hiff b.val a.val a.isLt
        have hd := hportD a b
        simpa only [if_congr h1 rfl rfl, if_congr h2 rfl rfl,
          if_congr (and_congr_right fun _ ↦ h1) rfl rfl,
          if_congr (and_congr_right fun _ ↦ h3) rfl rfl] using hd
    have hfinal : Inv k 0 ((buildCloneLeafM wM 0 vs off hbound' st0).eval (RealOp.honest inp)) := by
      rw [eval_buildCloneLeafM]
      exact eval_forFinM_inv (Q := Q) inp (n := vs.length) (init := st1)
        (f := fun i stA ↦ forFinM vs.length stA (leafPortStepM wM 0 vs off hbound' i))
        (P := fun i st ↦ Inv i 0 st)
        hInv0
        (fun i stA hI ↦ hdone_next i _ (eval_forFinM_inv (Q := Q) inp (n := vs.length)
          (init := stA) (f := leafPortStepM wM 0 vs off hbound' i)
          (P := fun j stB ↦ Inv i.val j stB) hI (fun j stB hJ ↦ hstep i j stB hJ)))
    set stF := (buildCloneLeafM wM 0 vs off hbound' st0).eval (RealOp.honest inp)
    rcases hfinal with ⟨hlc, hout, hhubO, hportO, hmono, hedge, hhubD, hportD, hchain, hcross⟩
    have hdecomp : ∀ x : Fin N, inRange off (off + (k + k * k)) x →
        (∃ a : Fin vs.length, x = hub a) ∨ (∃ a b : Fin vs.length, x = port a b) := by
      intro x ⟨h1, h2⟩
      by_cases hx : x.val < off + k
      · exact Or.inl ⟨⟨x.val - off, by omega⟩, by ext; dsimp [hub]; omega⟩
      · let idx := x.val - (off + k)
        have hidx : idx < k * k := by omega
        have hkpos : 0 < k := by omega
        refine Or.inr ⟨⟨idx / k, Nat.div_lt_of_lt_mul hidx⟩, ⟨idx % k, Nat.mod_lt _ hkpos⟩, ?_⟩
        ext; dsimp [port]
        have hdm := Nat.div_add_mod idx vs.length
        rw [Nat.mul_comm] at hdm; dsimp only [k] at *; omega
    have horig_eq_owner : ∀ x : Fin N, inRange off (off + (k + k * k)) x →
        vget stF.origVert x = leafOwner vs off hdefV x := by
      intro x hx
      rcases hdecomp x hx with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · rw [hhubO a, leafOwner_hub vs off hdefV hbound' a]
      · rw [hportO a b (Or.inl a.isLt), leafOwner_port vs off hdefV hbound' a b]
    have hport_walk : ∀ (a : Fin vs.length) (b : ℕ) (hb : b < vs.length),
        (∃ p : DWalk stF.graph (port a ⟨b, hb⟩) (hub a), p.weight = 0) ∧
        (∃ q : DWalk stF.graph (hub a) (port a ⟨b, hb⟩), q.weight = 0) := by
      intro a b
      induction b with
      | zero =>
        intro hb
        have hc := hchain a ⟨0, hb⟩ (Or.inl a.isLt)
        have hp : prevOf a ⟨0, hb⟩ = hub a := by simp [prevOf]
        rw [hp] at hc
        exact ⟨⟨.cons hc.2 .nil, by simp⟩,
          ⟨.cons hc.1 .nil, by simp⟩⟩
      | succ b ih =>
        intro hb
        obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := ih (by omega)
        have hc := hchain a ⟨b + 1, hb⟩ (Or.inl a.isLt)
        have hpr : prevOf a ⟨b + 1, hb⟩ = port a ⟨b, by omega⟩ := by
          ext; simp [prevOf, port]
        rw [hpr] at hc
        exact ⟨⟨.cons hc.2 p, by simp [ hp]⟩,
          ⟨q.append (.cons hc.1 .nil), by simp [DWalk.weight_append, hq]⟩⟩
    refine ⟨fun x hx ↦ (hout x (by simpa [SepTree.cloneCount_leaf] using hx)).1,
      fun x hx ↦ (hout x (by simpa [SepTree.cloneCount_leaf] using hx)).2.1,
      fun x hx ↦ (hout x (by simpa [SepTree.cloneCount_leaf] using hx)).2.2,
      fun v hv ↦ by rw [hlc]; exact hst1.2.2.2 v hv,
      hmono,
      fun a b d he ↦ by
        rcases hedge a b d he with h0 | ⟨ha, hb, _⟩
        · exact Or.inl h0
        · exact Or.inr ⟨by simpa [SepTree.cloneCount_leaf] using ha,
            by simpa [SepTree.cloneCount_leaf] using hb⟩,
      fun x hx ↦ ?_, fun v hv ↦ ?_, fun x hx ↦ ?_, fun a b d he hn ↦ ?_,
      fun x hx c hc ↦ ?_, fun u hu v hv hadj d hwd ↦ ?_, fun r a b d he hn ↦ ?_⟩
    · have hx' : inRange off (off + (k + k * k)) x := by simpa [SepTree.cloneCount_leaf] using hx
      rcases hdecomp x hx' with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · rw [hhubO a, ← hset, List.mem_toFinset]; exact List.getElem_mem _
      · rw [hportO a b (Or.inl a.isLt), ← hset, List.mem_toFinset]; exact List.getElem_mem _
    · have hvmem : v ∈ vs := List.mem_toFinset.mp (hset.symm ▸ hv)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvmem
      let a : Fin vs.length := ⟨i, hi⟩
      refine ⟨hub a, by rw [hlc]; exact (hst1.2.2.1 a).2,
        ⟨by dsimp [hub]; omega, by simp [SepTree.cloneCount_leaf, hub]; omega⟩, hhubO a, ?_, ?_⟩
      · have := (hhubD a).1; split_ifs at this <;> omega
      · have := (hhubD a).2; split_ifs at this <;> omega
    · have hx' : inRange off (off + (k + k * k)) x := by simpa [SepTree.cloneCount_leaf] using hx
      rcases hdecomp x hx' with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · have hd := hhubD a
        exact ⟨by split_ifs at hd <;> omega, by split_ifs at hd <;> omega⟩
      · have hd := hportD a b
        have ho1 : (if done k 0 a.val b.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have ho2 : (if b.val + 1 < k ∧ done k 0 a.val (b.val + 1) then 1 else 0) ≤ 1 := by
          split_ifs <;> omega
        have ho3 : (if a ≠ b ∧ done k 0 a.val b.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have hi3 : (if a ≠ b ∧ done k 0 b.val a.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
    · rcases hedge a b d he with h0 | ⟨ha, hb, hsnd⟩
      · exact False.elim (hn h0)
      · rw [horig_eq_owner a ha, horig_eq_owner b hb]
        exact hsnd
    · have hx' : inRange off (off + (k + k * k)) x := by simpa [SepTree.cloneCount_leaf] using hx
      rcases hdecomp x hx' with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · rw [hhubO a, hlc, (hst1.2.2.1 a).2] at hc
        cases hc
        exact ⟨⟨.nil, by simp⟩, ⟨.nil, by simp⟩⟩
      · rw [hportO a b (Or.inl a.isLt), hlc, (hst1.2.2.1 a).2] at hc
        cases hc
        exact hport_walk a b.val b.isLt
    · have humem : u ∈ vs := List.mem_toFinset.mp (hset.symm ▸ hu)
      have hvmem : v ∈ vs := List.mem_toFinset.mp (hset.symm ▸ hv)
      obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp humem
      obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hvmem
      let au : Fin vs.length := ⟨iu, hiu⟩
      let av : Fin vs.length := ⟨iv, hiv⟩
      have hne : au ≠ av := fun h ↦ hadj.ne (by
        have hval : iu = iv := congrArg Fin.val h
        subst hval; rfl)
      refine ⟨port au av, port av au,
        ⟨by dsimp [port]; omega,
          by simp [SepTree.cloneCount_leaf, port, au, av]; have := leafPortLt' hiu hiv; omega⟩,
        ⟨by dsimp [port]; omega,
          by simp [SepTree.cloneCount_leaf, port, au, av]; have := leafPortLt' hiv hiu; omega⟩,
        hportO au av (Or.inl hiu), hportO av au (Or.inl hiv),
        hcross au av hne (Or.inl hiu) d hwd⟩
    · rcases hedge a b d he with h0 | ⟨ha, hb, _⟩
      · exact False.elim (hn h0)
      · left
        simp only [SepTree.inSameTruncLeaf, SepTree.cloneCount_leaf]
        exact ⟨ha.1, ha.2, hb.1, hb.2⟩

end Papers.arxiv_1607_02184
