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

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_1610_04711.Defs
public import Papers.arxiv_1610_04711.GraphPolyTime
public import Papers.arxiv_1610_04711.KhachiyanOptimize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Papers.arxiv_1610_04711.KhachiyanPolyTime

/-!
# Polynomial-Time Vertex Deletion and Exact $\ell$-COC LP Solver

This module provides:
- `deleteVertices`: polynomial-time vertex deletion on `Cslib.Complexity.Graph` with exact
  induced-subgraph isomorphism `deleteVerticesIso`;
- `incTuples` and `connectedSubsets`: polynomial-time enumeration (for fixed `ℓ : ℕ`) of all
  connected `(ℓ + 1)`-vertex subsets of a graph;
- `cocLP`, `cocLPOptVal`, and `solveCOCLP`: construction and exact rational optimization of the
  $\ell$-COC linear program via `lpOptVal` and `lpMinimizeUnitBox`, bridged directly to
  `IsLPFeasible` and `IsLPOptimal` on `G.induced`.
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped Matrix

section VertexDeletion

/-- Delete all vertices in `D` from the declared vertex list of `G` (keeping `edges` intact, as
`G.induced` only reads declared vertices). -/
@[expose] def deleteVertices (G : Graph) (D : List ℕ) : Graph :=
  { vertices := G.distinctVertices.filter fun v => !(D.any fun d => decide (d = v))
    edges := G.edges }

theorem nodup_deleteVertices_vertices (G : Graph) (D : List ℕ) :
    (deleteVertices G D).vertices.Nodup :=
  G.nodup_distinctVertices.filter _

theorem mem_deleteVertices_vertices_iff {G : Graph} {D : List ℕ} {v : ℕ} :
    v ∈ (deleteVertices G D).vertices ↔ v ∈ G.vertices ∧ v ∉ D := by
  simp only [deleteVertices, List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true',
    List.any_eq_false, decide_eq_true_eq]
  exact ⟨fun ⟨hv, h⟩ => ⟨hv, fun hd => h v hd rfl⟩,
    fun ⟨hv, h⟩ => ⟨hv, fun d hd hdv => h (hdv ▸ hd)⟩⟩

theorem length_deleteVertices_distinctVertices_le (G : Graph) (D : List ℕ) :
    (deleteVertices G D).distinctVertices.length ≤ G.distinctVertices.length := by
  rw [Graph.length_distinctVertices,
    List.toFinset_card_of_nodup (nodup_deleteVertices_vertices G D)]
  exact List.length_filter_le _ _

/-- Graph isomorphism `(deleteVertices G D).induced ≃g G.induced.induce {v | v.1 ∉ D}`. -/
noncomputable def deleteVerticesIso (G : Graph) (D : List ℕ) :
    (deleteVertices G D).induced ≃g
      G.induced.induce {v : {x // x ∈ G.vertices} | v.1 ∉ D} where
  toFun u :=
    let h := mem_deleteVertices_vertices_iff.mp u.2
    ⟨⟨u.1, h.1⟩, h.2⟩
  invFun u := ⟨u.1.1, mem_deleteVertices_vertices_iff.mpr ⟨u.1.2, u.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_rel_iff' {u v} := by
    change G.toSimpleGraph.Adj u.1 v.1 ↔ (deleteVertices G D).toSimpleGraph.Adj u.1 v.1
    rw [Graph.toSimpleGraph_adj, Graph.toSimpleGraph_adj]
    rfl

theorem deleteVerticesIso_symm_val (G : Graph) (D : List ℕ)
    (u : {v : {x // x ∈ G.vertices} | v.1 ∉ D}) :
    ((deleteVerticesIso G D).symm u : ℕ) = u.1.1 := by rfl

end VertexDeletion

section COCLPDefs

/-- Strictly increasing `r`-tuples of indices in `0 .. n - 1`. -/
@[expose] def incTuples (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | r + 1 =>
    (incTuples n r).flatMap fun t =>
      ((List.range n).filter fun i =>
        decide (t.length = 0) || decide (i < t.getD 0 0)).map fun i => i :: t

/-- All strictly increasing index `(ℓ + 1)`-tuples of `G.distinctVertices` that induce a connected
subgraph of `G`. -/
@[expose] def connectedSubsets (ℓ : ℕ) (G : Graph) : List (List ℕ) :=
  let V := G.distinctVertices
  (incTuples V.length (ℓ + 1)).filter fun t =>
    isConnectedIn G (t.map fun i => V.getD i 0)

/-- The $\ell$-COC linear program for `G` encoded as `List LinearInequality` on
`n = G.distinctVertices.length` variables (`0 ≤ x_i ≤ 1` and `∑_{i ∈ t} x_i ≥ 1` for each
connected `(ℓ + 1)`-subset `t`). -/
@[expose] def cocLP (ℓ : ℕ) (G : Graph) : List LinearInequality :=
  let n := G.distinctVertices.length
  let lowRows := (List.range n).map fun i =>
    LinearInequality.mk ((List.range n).map fun j => if decide (j = i) then -1 else 0) 0
  let highRows := (List.range n).map fun i =>
    LinearInequality.mk ((List.range n).map fun j => if decide (j = i) then 1 else 0) 1
  let connRows := (connectedSubsets ℓ G).map fun t =>
    LinearInequality.mk
      ((List.range n).map fun j => if t.any (fun k => decide (k = j)) then -1 else 0) (-1)
  lowRows ++ highRows ++ connRows

/-- Exact rational optimal LP objective value for $\ell$-COC on `G`. -/
@[expose] def cocLPOptVal (ℓ : ℕ) (G : Graph) : ℚ :=
  lpOptVal G.distinctVertices.length (cocLP ℓ G)

/-- Exact rational optimal primal LP vector for $\ell$-COC on `G` (indexed by
`G.distinctVertices`). -/
@[expose] def solveCOCLP (ℓ : ℕ) (G : Graph) : List ℚ :=
  lpMinimizeUnitBox G.distinctVertices.length (cocLP ℓ G)

end COCLPDefs

section COCLPCorrectness

private theorem incTuples_props {n r : ℕ} {t : List ℕ} (ht : t ∈ incTuples n r) :
    t.length = r ∧ t.Pairwise (· < ·) ∧ ∀ i ∈ t, i < n := by
  induction r generalizing t with
  | zero =>
    simp only [incTuples, List.mem_singleton] at ht
    subst ht
    simp
  | succ r ih =>
    simp only [incTuples, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.or_eq_true, decide_eq_true_eq] at ht
    obtain ⟨t', ht', i, ⟨hin, hord⟩, rfl⟩ := ht
    obtain ⟨hlen, hpw, hlt⟩ := ih ht'
    refine ⟨by simp [hlen], ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun j hj => ?_, hpw⟩
      cases t' with
      | nil => simp at hj
      | cons h tl =>
        simp only [List.length_cons, Nat.add_one_ne_zero, false_or, List.getD_cons_zero] at hord
        rcases List.mem_cons.mp hj with rfl | hjtl
        · exact hord
        · exact lt_trans hord ((List.pairwise_cons.mp hpw).1 j hjtl)
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hkt'
      · exact hin
      · exact hlt k hkt'

private theorem exists_mem_incTuples {n r : ℕ} (S : Finset (Fin n)) (hcard : S.card = r) :
    ∃ t ∈ incTuples n r, ∀ i : Fin n, i ∈ S ↔ i.1 ∈ t := by
  induction r generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact ⟨[], by simp [incTuples], fun _ => by simp⟩
  | succ r ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : Fin n := S.min' hSne
    have hmS : m ∈ S := Finset.min'_mem S hSne
    let S' : Finset (Fin n) := S.erase m
    have hS'card : S'.card = r := by rw [Finset.card_erase_of_mem hmS, hcard]; omega
    obtain ⟨t', ht'mem, ht'iff⟩ := ih S' hS'card
    have hord : decide (t'.length = 0) || decide (m.1 < t'.getD 0 0) = true := by
      cases t' with
      | nil => simp
      | cons h tl =>
        simp only [List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.false_or,
          List.getD_cons_zero, decide_eq_true_eq]
        obtain ⟨_, _, hlt⟩ := incTuples_props ht'mem
        have hhn : h < n := hlt h List.mem_cons_self
        have hhS' : (⟨h, hhn⟩ : Fin n) ∈ S' := (ht'iff ⟨h, hhn⟩).mpr List.mem_cons_self
        have hhne : (⟨h, hhn⟩ : Fin n) ≠ m := (Finset.mem_erase.mp hhS').1
        have hhle : m ≤ ⟨h, hhn⟩ := Finset.min'_le S _ (Finset.mem_erase.mp hhS').2
        exact lt_of_le_of_ne hhle (fun heq => hhne (Fin.ext heq.symm))
    refine ⟨m.1 :: t', ?_, fun i => ?_⟩
    · simp only [incTuples, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨t', ht'mem, m.1, ⟨m.isLt, hord⟩, rfl⟩
    · simp only [List.mem_cons]
      by_cases him : i = m
      · subst him; simp [hmS]
      · have hne : i.1 ≠ m.1 := fun h => him (Fin.ext h)
        rw [← ht'iff i, Finset.mem_erase]
        simp [him, hne]

private theorem cocLP_coeffs_le (ℓ : ℕ) (G : Graph) :
    ∀ c ∈ cocLP ℓ G, c.coeffs.length ≤ G.distinctVertices.length := by
  intro c hc
  simp only [cocLP, List.mem_append, List.mem_map] at hc
  rcases hc with (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨t, -, rfl⟩ <;> simp

private theorem matrix_mulVec_le_iff {n : ℕ} (C : List LinearInequality) (x : Fin n → ℚ) :
    ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
      fun i => (LPFeasibility.rhs C i : ℚ)) ↔
    ∀ c ∈ C, ∑ j : Fin n, ((c.coeffs.getD j.1 0 : ℤ) : ℚ) * x j ≤ (c.bound : ℚ) := by
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hi_le := h ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix,
      LPFeasibility.rhs, Matrix.of_apply] at hi_le
    exact hi_le
  · intro h i
    have hc := h C[i.1] (List.getElem_mem i.isLt)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix,
      LPFeasibility.rhs, Matrix.of_apply]
    exact hc

private theorem cocLP_feas_iff (ℓ : ℕ) (G : Graph) (x : Fin G.distinctVertices.length → ℚ) :
    ((LPFeasibility.matrix (cocLP ℓ G) G.distinctVertices.length).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
      fun i => (LPFeasibility.rhs (cocLP ℓ G) i : ℚ)) ↔
    IsLPFeasible G.induced ℓ (fun v => x (G.vertexEquiv.symm v)) := by
  classical
  let n := G.distinctVertices.length
  rw [matrix_mulVec_le_iff, isLPFeasible_iff]
  have hlow_sum : ∀ i : Fin n,
      ∑ j : Fin n,
        ((((List.range n).map fun k => if decide (k = i.1) then (-1 : ℤ) else 0).getD j.1 0 : ℤ) :
          ℚ) * x j = -x i := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [List.getD_eq_getElem _ _ (by simp [i.isLt])]
      simp
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
      rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hhigh_sum : ∀ i : Fin n,
      ∑ j : Fin n,
        ((((List.range n).map fun k => if decide (k = i.1) then (1 : ℤ) else 0).getD j.1 0 : ℤ) :
          ℚ) * x j = x i := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [List.getD_eq_getElem _ _ (by simp [i.isLt])]
      simp
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
      rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hconn_sum : ∀ t : List ℕ,
      ∑ j : Fin n,
        ((((List.range n).map fun k => if t.any (fun r => decide (r = k)) then (-1 : ℤ) else 0).getD
          j.1 0 : ℤ) : ℚ) * x j =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ∈ t), x j) := by
    intro t
    rw [← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]
    simp only [List.getElem_map, List.getElem_range]
    by_cases hjt : j.1 ∈ t
    · have hany : t.any (fun r => decide (r = j.1)) = true :=
        List.any_eq_true.mpr ⟨j.1, hjt, decide_eq_true rfl⟩
      simp [hjt, hany]
    · have hany : t.any (fun r => decide (r = j.1)) = false := by
        rw [List.any_eq_false]
        intro r hr
        simp only [decide_eq_true_eq]
        intro h; exact hjt (h ▸ hr)
      simp [hjt, hany]
  constructor
  · intro hall
    refine ⟨fun v => ?_, fun C hCcard hCconn => ?_⟩
    · let i := G.vertexEquiv.symm v
      have h1 : LinearInequality.mk
          ((List.range n).map fun j => if decide (j = i.1) then (-1 : ℤ) else 0) 0 ∈ cocLP ℓ G := by
        simp only [cocLP, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl ⟨i.1, i.isLt, rfl⟩)
      have h2 : LinearInequality.mk
          ((List.range n).map fun j => if decide (j = i.1) then (1 : ℤ) else 0) 1 ∈ cocLP ℓ G := by
        simp only [cocLP, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨i.1, i.isLt, rfl⟩)
      have hl := hall _ h1
      have hh := hall _ h2
      dsimp only at hl hh
      rw [hlow_sum i] at hl
      rw [hhigh_sum i] at hh
      simp only [Int.cast_zero, Int.cast_one] at hl hh
      exact ⟨by linarith, hh⟩
    · let S : Finset (Fin n) := C.image G.vertexEquiv.symm
      have hScard : S.card = ℓ + 1 := by
        rw [Finset.card_image_of_injective _ G.vertexEquiv.symm.injective, hCcard]
      obtain ⟨t, ht_inc, ht_iff⟩ := exists_mem_incTuples S hScard
      obtain ⟨_, _, ht_lt⟩ := incTuples_props ht_inc
      have hsub_map : ∀ v ∈ t.map (fun i => G.distinctVertices.getD i 0), v ∈ G.vertices := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        have hilt : i < n := ht_lt i hi
        rw [List.getD_eq_getElem _ _ hilt]
        exact Graph.mem_distinctVertices.mp (List.getElem_mem hilt)
      have hfin_eq : finsetOfList G (t.map fun i => G.distinctVertices.getD i 0) = C := by
        ext v
        rw [mem_finsetOfList, List.mem_map]
        constructor
        · rintro ⟨i, hit, hiv⟩
          have hilt : i < n := ht_lt i hit
          have hiS : (⟨i, hilt⟩ : Fin n) ∈ S := (ht_iff ⟨i, hilt⟩).mpr hit
          obtain ⟨w, hwC, hwi⟩ := Finset.mem_image.mp hiS
          have hwv : w = v := by
            apply Subtype.ext
            have h1 : (G.vertexEquiv ⟨i, hilt⟩ : ℕ) = G.distinctVertices.getD i 0 :=
              G.vertexEquiv_apply ⟨i, hilt⟩
            rw [← hwi, Equiv.apply_symm_apply] at h1
            exact h1.trans hiv
          exact hwv ▸ hwC
        · intro hvC
          let i := G.vertexEquiv.symm v
          have hiS : i ∈ S := Finset.mem_image.mpr ⟨v, hvC, rfl⟩
          refine ⟨i.1, (ht_iff i).mp hiS, ?_⟩
          have h1 := G.vertexEquiv_apply i
          simp only [i, Equiv.apply_symm_apply] at h1
          exact h1.symm
      have ht_conn : t ∈ connectedSubsets ℓ G := by
        refine List.mem_filter.mpr ⟨ht_inc, ?_⟩
        rw [isConnectedIn_eq_true_iff hsub_map, hfin_eq]
        exact hCconn
      have hrow : LinearInequality.mk
          ((List.range n).map fun j => if t.any (fun k => decide (k = j)) then (-1 : ℤ) else 0)
          (-1) ∈ cocLP ℓ G := by
        simp only [cocLP, List.mem_append, List.mem_map]
        exact Or.inr ⟨t, ht_conn, rfl⟩
      have hle := hall _ hrow
      dsimp only at hle
      rw [hconn_sum t] at hle
      simp only [Int.cast_neg, Int.cast_one] at hle
      have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ∈ t), x j =
          ∑ v ∈ C, x (G.vertexEquiv.symm v) := by
        have hS_eq : Finset.univ.filter (fun j : Fin n => j.1 ∈ t) = S := by
          ext j; simp [ht_iff]
        rw [hS_eq, Finset.sum_image (fun a _ b _ h => G.vertexEquiv.symm.injective h)]
      rw [hsum_eq] at hle
      linarith
  · rintro ⟨hbounds, hconn⟩ c hc
    simp only [cocLP, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨t, ht, rfl⟩
    · dsimp only
      rw [hlow_sum ⟨i, hi⟩]
      have h0 := (hbounds (G.vertexEquiv ⟨i, hi⟩)).1
      simp only [Equiv.symm_apply_apply] at h0
      simp only [Int.cast_zero]
      linarith
    · dsimp only
      rw [hhigh_sum ⟨i, hi⟩]
      have h1 := (hbounds (G.vertexEquiv ⟨i, hi⟩)).2
      simp only [Equiv.symm_apply_apply] at h1
      simpa using h1
    · dsimp only
      rw [hconn_sum t]
      obtain ⟨ht_inc, ht_isconn⟩ := List.mem_filter.mp ht
      obtain ⟨ht_len, ht_pw, ht_lt⟩ := incTuples_props ht_inc
      have ht_nodup : t.Nodup := ht_pw.imp fun h => ne_of_lt h
      have hsub_map : ∀ v ∈ t.map (fun i => G.distinctVertices.getD i 0), v ∈ G.vertices := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        rw [List.getD_eq_getElem _ _ (ht_lt i hi)]
        exact Graph.mem_distinctVertices.mp (List.getElem_mem _)
      let C := finsetOfList G (t.map fun i => G.distinctVertices.getD i 0)
      have hmap_nodup : (t.map fun i => G.distinctVertices.getD i 0).Nodup :=
        ht_nodup.map_on fun i₁ hi₁ i₂ hi₂ heq => by
          rw [List.getD_eq_getElem _ _ (ht_lt i₁ hi₁),
            List.getD_eq_getElem _ _ (ht_lt i₂ hi₂)] at heq
          exact G.nodup_distinctVertices.getElem_inj_iff.mp heq
      have hCcard : C.card = ℓ + 1 := by
        rw [card_finsetOfList hmap_nodup hsub_map, List.length_map, ht_len]
      have hCconn : IsConnectedSubset G.induced C :=
        (isConnectedIn_eq_true_iff hsub_map).mp ht_isconn
      have hCsum := hconn C hCcard hCconn
      have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ∈ t), x j =
          ∑ v ∈ C, x (G.vertexEquiv.symm v) := by
        refine Finset.sum_bij (fun j _ => G.vertexEquiv j)
          (fun j hj => ?_) (fun _ _ _ _ h => G.vertexEquiv.injective h)
          (fun v hv => ?_) (fun j _ => by simp)
        · rw [mem_finsetOfList, List.mem_map]
          exact ⟨j.1, (Finset.mem_filter.mp hj).2, (G.vertexEquiv_apply j).symm⟩
        · obtain ⟨i, hit, hiv⟩ := List.mem_map.mp (mem_finsetOfList.mp hv)
          refine ⟨⟨i, ht_lt i hit⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩, ?_⟩
          exact Subtype.ext ((G.vertexEquiv_apply ⟨i, ht_lt i hit⟩).trans hiv)
      rw [hsum_eq]
      simp only [Int.cast_neg, Int.cast_one]
      linarith

private theorem cocLP_mem_LPFeasibility (ℓ : ℕ) (G : Graph) :
    cocLP ℓ G ∈ LPFeasibility := by
  rw [LPFeasibility.mem_iff_exists_mulVec_le (cocLP_coeffs_le ℓ G)]
  refine ⟨fun _ => (1 : ℚ), ?_⟩
  rw [cocLP_feas_iff, isLPFeasible_iff]
  refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun C hCcard _ => ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hCcard]
  exact_mod_cast (by omega : 1 ≤ ℓ + 1)

private theorem cocLP_box (ℓ : ℕ) (G : Graph) :
    ∀ x : Fin G.distinctVertices.length → ℚ,
      (LPFeasibility.matrix (cocLP ℓ G) G.distinctVertices.length).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        (fun i => (LPFeasibility.rhs (cocLP ℓ G) i : ℚ)) →
      ∀ j : Fin G.distinctVertices.length, 0 ≤ x j ∧ x j ≤ 1 := by
  intro x hx j
  have hf := (isLPFeasible_iff.mp ((cocLP_feas_iff ℓ G x).mp hx)).1 (G.vertexEquiv j)
  simpa using hf

/-- **Exact specification of `solveCOCLP` and `cocLPOptVal`**: `solveCOCLP ℓ G` returns a rational
vector of length `G.distinctVertices.length` corresponding to an exact optimal LP solution on
`G.induced`, with total sum equal to `cocLPOptVal ℓ G`. -/
theorem solveCOCLP_spec (ℓ : ℕ) (G : Graph) :
    let xList := solveCOCLP ℓ G
    let x : {v // v ∈ G.vertices} → ℚ := fun v => xList.getD (G.vertexEquiv.symm v).1 0
    xList.length = G.distinctVertices.length ∧
    IsLPOptimal G.induced ℓ x ∧
    (∑ v : {v // v ∈ G.vertices}, x v = cocLPOptVal ℓ G) := by
  intro xList x
  have hmin := lpMinimizeUnitBox_spec (cocLP_coeffs_le ℓ G)
    (cocLP_mem_LPFeasibility ℓ G) (cocLP_box ℓ G)
  have hopt := lpOptVal_spec (cocLP_coeffs_le ℓ G)
    (cocLP_mem_LPFeasibility ℓ G) (cocLP_box ℓ G)
  obtain ⟨hlen, hfeas, hle⟩ := hmin
  obtain ⟨x_opt, hx_opt_feas, hv_eq, hv_min⟩ := hopt
  have hx_eq : (fun v => xList.getD (G.vertexEquiv.symm v).1 0) = x := rfl
  have hx_feas : IsLPFeasible G.induced ℓ x := (cocLP_feas_iff ℓ G _).mp hfeas
  have hx_opt : IsLPOptimal G.induced ℓ x := by
    refine isLPOptimal_iff.mpr ⟨hx_feas, fun y hy => ?_⟩
    let y' : Fin G.distinctVertices.length → ℚ := fun j => y (G.vertexEquiv j)
    have hy'_feas :
        (LPFeasibility.matrix (cocLP ℓ G) G.distinctVertices.length).map (Int.cast : ℤ → ℚ) *ᵥ y' ≤
          fun i => (LPFeasibility.rhs (cocLP ℓ G) i : ℚ) := by
      rw [cocLP_feas_iff]
      simpa [y'] using hy
    have hsum1 : ∑ v : {v // v ∈ G.vertices}, x v =
        ∑ j : Fin G.distinctVertices.length, xList.getD j.1 0 :=
      (Fintype.sum_equiv G.vertexEquiv _ _ fun j => by simp [x]).symm
    have hsum2 : ∑ v : {v // v ∈ G.vertices}, y v = ∑ j : Fin G.distinctVertices.length, y' j :=
      (Fintype.sum_equiv G.vertexEquiv _ _ fun _ => rfl).symm
    rw [hsum1, hsum2]
    exact hle y' hy'_feas
  have hsum_val : ∑ v : {v // v ∈ G.vertices}, x v = cocLPOptVal ℓ G := by
    have hsum1 : ∑ v : {v // v ∈ G.vertices}, x v =
        ∑ j : Fin G.distinctVertices.length, xList.getD j.1 0 :=
      (Fintype.sum_equiv G.vertexEquiv _ _ fun j => by simp [x]).symm
    rw [hsum1]
    have h1 := hle x_opt hx_opt_feas
    have h2 := hv_min (fun j => xList.getD j.1 0) hfeas
    dsimp only [cocLPOptVal]
    dsimp only [xList, solveCOCLP] at h2 ⊢
    linarith
  exact ⟨hlen, hx_opt, hsum_val⟩

end COCLPCorrectness

section COCLPPolyTime

attribute [local irreducible] encGraph encNat encUnary encList encPair encBool encIntBin encRat
  encLinearInequality

/-- Polynomial-time certificate for `deleteVertices`. -/
theorem computableInPolyTime_deleteVertices :
    ComputableInPolyTime (fun p : Graph × List ℕ => deleteVertices p.1 p.2)
      (encPair encGraph (encList encNat)) encGraph := by
  let encIn := encPair encGraph (encList encNat)
  have hdist : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.distinctVertices)
      encIn (encList encNat) :=
    poly_of_fun_eq (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))
      fun _ => by simp only [Function.comp_apply]
  have hverts : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        p.1.distinctVertices.filter fun v => !(p.2.any fun d => decide (d = v)))
      encIn (encList encNat) := by
    refine filterWithInput hdist ?_
    let enc1 := encPair encIn encNat
    have hD1 : ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => x.1.2)
        enc1 (encList encNat) := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
    have hany : ComputableInPolyTime
        (fun x : (Graph × List ℕ) × ℕ => x.1.2.any fun d => decide (d = x.2)) enc1 encBool :=
      anyWithInput hD1
        (decide_eq' (snd _ _) (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl))
    exact poly_of_fun_eq (bool_not.comp hany) fun _ => by simp only [Function.comp_apply]
  have hedges : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.edges)
      encIn (encList (encPair encNat encNat)) :=
    poly_of_fun_eq (encGraph_edges_polyTime (fst _ _)) fun _ => rfl
  exact poly_of_fun_eq (encGraph_mk_polyTime hverts hedges) fun p => by rw [deleteVertices]

/-- For each fixed `r : ℕ`, `incTuples · r` is computable in polynomial time (on unary `n`). -/
theorem computableInPolyTime_incTuples (r : ℕ) :
    ComputableInPolyTime (fun n : ℕ => incTuples n r) encUnary (encList (encList encUnary)) := by
  induction r with
  | zero => exact const [[]]
  | succ r ih =>
    refine poly_of_fun_eq (flatMapWithInput ih ?_) fun n => by rw [incTuples]
    let enc1 := encPair encUnary (encList encUnary)
    have hn1 : ComputableInPolyTime (fun x : ℕ × List ℕ => x.1) enc1 encUnary := fst _ _
    have ht1 : ComputableInPolyTime (fun x : ℕ × List ℕ => x.2) enc1 (encList encUnary) := snd _ _
    have hfilt : ComputableInPolyTime
        (fun x : ℕ × List ℕ =>
          (List.range x.1).filter fun i => decide (x.2.length = 0) || decide (i < x.2.getD 0 0))
        enc1 (encList encUnary) := by
      refine filterWithInput (unary_range' hn1) ?_
      let enc2 := encPair enc1 encUnary
      have ht2 : ComputableInPolyTime (fun y : (ℕ × List ℕ) × ℕ => y.1.2)
          enc2 (encList encUnary) := poly_of_fun_eq (ht1.comp (fst _ _)) fun _ => rfl
      have htlen : ComputableInPolyTime (fun y : (ℕ × List ℕ) × ℕ => y.1.2.length)
          enc2 encUnary :=
        poly_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp ht2)
          fun _ => by simp only [Function.comp_apply]
      have ht0 : ComputableInPolyTime (fun y : (ℕ × List ℕ) × ℕ => y.1.2.getD 0 0)
          enc2 encUnary := listGetDWithInput ht2 (const 0) 0
      exact bool_or' (unary_eq' htlen (const 0)) (poly_unary_lt' (snd _ _) ht0)
    refine mapWithInput hfilt ?_
    let enc2 := encPair enc1 encUnary
    have ht2 : ComputableInPolyTime (fun y : (ℕ × List ℕ) × ℕ => y.1.2)
        enc2 (encList encUnary) := poly_of_fun_eq (ht1.comp (fst _ _)) fun _ => rfl
    exact poly_of_fun_eq ((ComputableInPolyTime.cons encUnary).comp ((snd _ _).prod ht2))
      fun _ => by simp only [Function.comp_apply]

/-- For each fixed `ℓ : ℕ`, `connectedSubsets ℓ` is computable in polynomial time. -/
theorem computableInPolyTime_connectedSubsets (ℓ : ℕ) :
    ComputableInPolyTime (connectedSubsets ℓ) encGraph (encList (encList encUnary)) := by
  have hV : ComputableInPolyTime (fun G : Graph => G.distinctVertices)
      encGraph (encList encNat) := Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hV)
      fun _ => by simp only [Function.comp_apply]
  have htup : ComputableInPolyTime (fun G : Graph => incTuples G.distinctVertices.length (ℓ + 1))
      encGraph (encList (encList encUnary)) :=
    poly_of_fun_eq ((computableInPolyTime_incTuples (ℓ + 1)).comp hn)
      fun _ => by simp only [Function.comp_apply]
  refine poly_of_fun_eq (filterWithInput htup ?_) fun G => by rw [connectedSubsets]
  let enc1 := encPair encGraph (encList encUnary)
  have hG1 : ComputableInPolyTime (fun x : Graph × List ℕ => x.1) enc1 encGraph := fst _ _
  have hV1 : ComputableInPolyTime (fun x : Graph × List ℕ => x.1.distinctVertices)
      enc1 (encList encNat) := poly_of_fun_eq (hV.comp hG1) fun _ => rfl
  have hmapped : ComputableInPolyTime
      (fun x : Graph × List ℕ => x.2.map fun i => x.1.distinctVertices.getD i 0)
      enc1 (encList encNat) :=
    mapWithInput (snd _ _)
      (listGetDWithInput (poly_of_fun_eq (hV1.comp (fst _ _)) fun _ => rfl) (snd _ _) 0)
  exact poly_of_fun_eq (computableInPolyTime_isConnectedIn.comp (hG1.prod hmapped))
    fun _ => by simp only [Function.comp_apply]

/-- For each fixed `ℓ : ℕ`, `cocLP ℓ` is computable in polynomial time. -/
theorem computableInPolyTime_cocLP (ℓ : ℕ) :
    ComputableInPolyTime (cocLP ℓ) encGraph LPFeasibility.encSystem := by
  have hV : ComputableInPolyTime (fun G : Graph => G.distinctVertices)
      encGraph (encList encNat) := Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hV)
      fun _ => by simp only [Function.comp_apply]
  have hlow : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).map fun i =>
          LinearInequality.mk
            ((List.range G.distinctVertices.length).map fun j =>
              if decide (j = i) then (-1 : ℤ) else 0) 0)
      encGraph LPFeasibility.encSystem := by
    refine mapWithInput (unary_range' hn) ?_
    let enc1 := encPair encGraph encUnary
    have hn1 : ComputableInPolyTime (fun x : Graph × ℕ => x.1.distinctVertices.length)
        enc1 encUnary := poly_of_fun_eq (hn.comp (fst _ _)) fun _ => rfl
    have hcoeffs : ComputableInPolyTime
        (fun x : Graph × ℕ =>
          (List.range x.1.distinctVertices.length).map fun j =>
            if decide (j = x.2) then (-1 : ℤ) else 0)
        enc1 (encList encIntBin) := by
      refine mapWithInput (unary_range' hn1) ?_
      have hi2 : ComputableInPolyTime (fun y : (Graph × ℕ) × ℕ => y.1.2)
          (encPair enc1 encUnary) encUnary := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
      exact (unary_eq' (snd _ _) hi2).ite (const (-1 : ℤ)) (const (0 : ℤ))
    exact encLinearInequality_mk_polyTime hcoeffs (const (0 : ℤ))
  have hhigh : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).map fun i =>
          LinearInequality.mk
            ((List.range G.distinctVertices.length).map fun j =>
              if decide (j = i) then (1 : ℤ) else 0) 1)
      encGraph LPFeasibility.encSystem := by
    refine mapWithInput (unary_range' hn) ?_
    let enc1 := encPair encGraph encUnary
    have hn1 : ComputableInPolyTime (fun x : Graph × ℕ => x.1.distinctVertices.length)
        enc1 encUnary := poly_of_fun_eq (hn.comp (fst _ _)) fun _ => rfl
    have hcoeffs : ComputableInPolyTime
        (fun x : Graph × ℕ =>
          (List.range x.1.distinctVertices.length).map fun j =>
            if decide (j = x.2) then (1 : ℤ) else 0)
        enc1 (encList encIntBin) := by
      refine mapWithInput (unary_range' hn1) ?_
      have hi2 : ComputableInPolyTime (fun y : (Graph × ℕ) × ℕ => y.1.2)
          (encPair enc1 encUnary) encUnary := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
      exact (unary_eq' (snd _ _) hi2).ite (const (1 : ℤ)) (const (0 : ℤ))
    exact encLinearInequality_mk_polyTime hcoeffs (const (1 : ℤ))
  have hconn : ComputableInPolyTime
      (fun G : Graph =>
        (connectedSubsets ℓ G).map fun t =>
          LinearInequality.mk
            ((List.range G.distinctVertices.length).map fun j =>
              if t.any (fun k => decide (k = j)) then (-1 : ℤ) else 0) (-1))
      encGraph LPFeasibility.encSystem := by
    refine mapWithInput (computableInPolyTime_connectedSubsets ℓ) ?_
    let enc1 := encPair encGraph (encList encUnary)
    have hn1 : ComputableInPolyTime (fun x : Graph × List ℕ => x.1.distinctVertices.length)
        enc1 encUnary := poly_of_fun_eq (hn.comp (fst _ _)) fun _ => rfl
    have hcoeffs : ComputableInPolyTime
        (fun x : Graph × List ℕ =>
          (List.range x.1.distinctVertices.length).map fun j =>
            if x.2.any (fun k => decide (k = j)) then (-1 : ℤ) else 0)
        enc1 (encList encIntBin) := by
      refine mapWithInput (unary_range' hn1) ?_
      let enc2 := encPair enc1 encUnary
      have ht2 : ComputableInPolyTime (fun y : (Graph × List ℕ) × ℕ => y.1.2)
          enc2 (encList encUnary) := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
      have hany : ComputableInPolyTime
          (fun y : (Graph × List ℕ) × ℕ => y.1.2.any fun k => decide (k = y.2)) enc2 encBool :=
        anyWithInput ht2
          (unary_eq' (snd _ _) (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl))
      exact hany.ite (const (-1 : ℤ)) (const (0 : ℤ))
    exact encLinearInequality_mk_polyTime hcoeffs (const (-1 : ℤ))
  have h12 : ComputableInPolyTime
      (fun G : Graph =>
        ((List.range G.distinctVertices.length).map fun i =>
          LinearInequality.mk
            ((List.range G.distinctVertices.length).map fun j =>
              if decide (j = i) then (-1 : ℤ) else 0) 0) ++
        ((List.range G.distinctVertices.length).map fun i =>
          LinearInequality.mk
            ((List.range G.distinctVertices.length).map fun j =>
              if decide (j = i) then (1 : ℤ) else 0) 1))
      encGraph LPFeasibility.encSystem :=
    listAppend' hlow hhigh
  exact poly_of_fun_eq (listAppend' h12 hconn) fun G => by rw [cocLP]

/-- For each fixed `ℓ : ℕ`, `cocLPOptVal ℓ` is computable in polynomial time. -/
theorem computableInPolyTime_cocLPOptVal (ℓ : ℕ) :
    ComputableInPolyTime (cocLPOptVal ℓ) encGraph encRat := by
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp
      Graph.computableInPolyTime_distinctVertices) fun _ => by simp only [Function.comp_apply]
  exact poly_of_fun_eq
    (computableInPolyTime_lpOptVal.comp (hn.prod (computableInPolyTime_cocLP ℓ)))
    fun G => by simp only [Function.comp_apply]; rw [cocLPOptVal]

/-- For each fixed `ℓ : ℕ`, `solveCOCLP ℓ` is computable in polynomial time. -/
theorem computableInPolyTime_solveCOCLP (ℓ : ℕ) :
    ComputableInPolyTime (solveCOCLP ℓ) encGraph (encList encRat) := by
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp
      Graph.computableInPolyTime_distinctVertices) fun _ => by simp only [Function.comp_apply]
  exact poly_of_fun_eq
    (computableInPolyTime_lpMinimizeUnitBox.comp (hn.prod (computableInPolyTime_cocLP ℓ)))
    fun G => by simp only [Function.comp_apply]; rw [solveCOCLP]

end COCLPPolyTime

end Papers.arxiv_1610_04711
