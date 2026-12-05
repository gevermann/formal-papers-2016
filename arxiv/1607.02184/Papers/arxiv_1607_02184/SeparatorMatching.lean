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

public import Papers.arxiv_1607_02184.BipartiteDoubleCover
public import Papers.arxiv_1607_02184.SeparatorReconcile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divide-and-Conquer Weighted Matching in Separated Bipartite Graphs (Lemma 17)

Formalizes Section 6.2 (`lem:sparse-bipartite-matching`, `main.tex:394-441`) of David Eppstein,
*"Maximizing the Sum of Radii of Disjoint Balls or Disks"* (`arXiv:1607.02184`).

Given a bipartite graph `G` with nonnegative edge weights and a separator hierarchy `T` in which
every `p`-vertex subgraph has a balanced separator of size `O(p^c)` (`0 < c < 1`), the recursive
algorithm `sepMatchingM`:
1. recurses on the induced subgraphs `G[L ∪ S]` and `G[R ∪ S]`,
2. reconciles the two subproblem matchings and dual variable systems across `S` via
   `reconcileSepM`, losing at most `|S|` edges of cardinality, and
3. performs at most `|S|` linear-time shortest augmenting-path searches via `augmentLoopM`.

## Main definitions

* `sepMatchRecM`, `unpackMatchM`, `sepMatchingM`: `O(n^{1+c})` divide-and-conquer bipartite
  matching and dual-variable solver in `RealM`.
* `SparseBipMatchInstance`: input bundle for Lemma 17.
* `doubleCoverMatchingM`: `O(n^{1+c})` minimum-weight perfect matching and dual solver on the
  bipartite double cover `2G` returning `(permVec, aVec, bVec)` directly for `clampedAvgRadiiM`.

## Main results

* `sepMatchingM_spec`, `sepMatchingM_cost`: exact correctness and `O(n^{1+c})` query cost.
* `lemma_sparse_bipartite_matching`: Lemma 17 (`lem:sparse-bipartite-matching`, `main.tex:434-437`)
  with asymptotic `CostIsBigO Filter.atTop (fun n ↦ (n : ℝ) ^ (1 + P.c))`.
* `doubleCoverMatchingM_spec`, `doubleCoverMatchingM_cost`: `O(n^{1+c})` solver for `2G`.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Divide-and-Conquer Separator Matching (Lemma 17) -/

section SeparatorMatchingAlg

/-- Locally reducible root vertex list of a separator tree (matches `SepTree.verts`). -/
@[expose] def treeVerts {V : Type} : SepTree V → List V
  | .leaf vs => vs
  | .node vs _ _ _ _ _ => vs

theorem treeVerts_eq {V : Type} (T : SepTree V) : treeVerts T = T.verts := by
  cases T with
  | leaf vs => rw [SepTree.verts_leaf]; rfl
  | node vs l r s tl tr => rw [SepTree.verts_node]; rfl

/-- Recursive divide-and-conquer bipartite matching on a separator hierarchy `T`
(`main.tex:415-432`), threading a reusable `pos` array restored to all `none` after every call. -/
noncomputable def sepMatchRecM {Q : Type} {n : ℕ} (P : SepParams)
    (side : Fin n → Bool) (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ)) :
    (T : SepTree (Fin n)) → Vector (Option ℕ) n →
      RealM ℝ Q (BipartiteMatchState ℝ (treeVerts T).length × Vector (Option ℕ) n)
  | .leaf vs, pos =>
    if hp : 0 < vs.length then
      let Tloc : SepTree (Fin vs.length) := .leaf (List.finRange vs.length)
      let f : Fin vs.length → Fin n := fun i ↦ vs[i.val]'i.isLt
      let st0 : BipartiteMatchState ℝ vs.length :=
        ⟨Vector.replicate vs.length none, Vector.replicate vs.length 0⟩
      if hN : 0 < Tloc.cloneCount then do
        let stF ← augmentLoopM hp P Tloc hN (fun i ↦ side (f i))
          (fun i j ↦ wM (f i) (f j)) vs.length st0
        pure (stF, pos)
      else
        pure (st0, pos)
    else
      pure (⟨Vector.replicate vs.length none, Vector.replicate vs.length 0⟩, pos)
  | .node vs l r s tl tr, pos => do
    let (stL, pos1) ← sepMatchRecM P side wM tl pos
    let (stR, pos2) ← sepMatchRecM P side wM tr pos1
    if hp : 0 < vs.length then
      let pos3 ← markPosM vs pos2
      let Tloc ← remapSepTreeM hp pos3 (.node vs l r s tl tr)
      let st0 ← reconcileSepM hp pos3 (treeVerts tl) stL (treeVerts tr) stR
      let pos4 ← clearPosM vs pos3
      let f : Fin vs.length → Fin n := fun i ↦ vs[i.val]'i.isLt
      if hN : 0 < Tloc.cloneCount then do
        let stF ← augmentLoopM hp P Tloc hN (fun i ↦ side (f i))
          (fun i j ↦ wM (f i) (f j)) s.length st0
        pure (stF, pos4)
      else
        pure (st0, pos4)
    else
      pure (⟨Vector.replicate vs.length none, Vector.replicate vs.length 0⟩, pos2)

/-- Single unpack step copying a local vertex's mate and dual back to `Fin n`. -/
def unpackMatchStepM {R Q : Type} {n : ℕ} (vs : List (Fin n))
    (st : BipartiteMatchState R vs.length) (i : Fin vs.length)
    (acc : Vector (Option (Fin n)) n × Vector R n) :
    RealM R Q (Vector (Option (Fin n)) n × Vector R n) :=
  let u := vs[i.val]'i.isLt
  let m' := match vget st.mate i with
    | none => acc.1
    | some j => vset acc.1 u (some (vs[j.val]'j.isLt))
  pure (m', vset acc.2 u (vget st.dual i))

/-- Unpack a local matching and dual system on `Fin vs.length` back to global vertex indices
`Fin n` in `O(n)` steps. -/
def unpackMatchM {R Q : Type} {n : ℕ} (vs : List (Fin n))
    (st : BipartiteMatchState R vs.length) (z0 : R) : RealM R Q (BipartiteMatchState R n) := do
  let res ← forFinM vs.length (Vector.replicate n none, Vector.replicate n z0)
    (unpackMatchStepM vs st)
  pure ⟨res.1, res.2⟩

/-- Top-level `O(n^{1+c})` divide-and-conquer bipartite matching and dual-variable solver
(`lem:sparse-bipartite-matching`, `main.tex:434-437`). -/
noncomputable def sepMatchingM {Q : Type} {n : ℕ} (P : SepParams) (T : SepTree (Fin n))
    (side : Fin n → Bool) (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ)) :
    RealM ℝ Q (BipartiteMatchState ℝ n) := do
  let (stRoot, _) ← sepMatchRecM P side wM T (Vector.replicate n none)
  unpackMatchM (treeVerts T) stRoot 0

/-- Per-node cost coefficient in `sepMatchRecM_cost`. -/
noncomputable def sepMatchNodeConst (P : SepParams) (B : ℕ) : ℝ :=
  max ((P.p₀ : ℝ) * augmentStepConst P B)
    (7 + 2 * P.powSumConst + P.α * augmentStepConst P B)

/-- Total `O(n^{1+c})` constant for `sepMatchingM`. -/
noncomputable def sepMatchingConst (P : SepParams) (B : ℕ) : ℝ :=
  sepMatchNodeConst P B * P.powSumConst + 1

end SeparatorMatchingAlg

section SeparatorMatchingProofs

variable {Q : Type} (inp : Q → ℝ)

private theorem augmentStepConst_nonneg (P : SepParams) (B : ℕ) :
    0 ≤ augmentStepConst P B := by
  have hT : IsSepHierarchy (⊥ : SimpleGraph (Fin 1)) P (.leaf [0]) := by
    rw [isSepHierarchy_iff]
    refine IsSepHierarchyOn.leaf (by simp) (by ext x; fin_cases x; simp) (by simpa using P.hp₀)
  have hN : 0 < (SepTree.leaf [(0 : Fin 1)]).cloneCount := by
    rw [SepTree.cloneCount_leaf]; simp
  have hval : MatchDualValid (⊥ : SimpleGraph (Fin 1)) (fun _ _ ↦ (none : Option ℝ))
      ⟨Vector.replicate 1 none, Vector.replicate 1 0⟩ :=
    ⟨⟨fun _ _ h ↦ by simp [vget] at h, fun _ _ h ↦ by simp [vget] at h⟩,
     fun _ _ _ h ↦ by simp at h, fun _ _ _ h _ ↦ by simp [vget] at h⟩
  have hc := augmentStepM_cost (Q := Unit) (fun _ ↦ 0) (m := 1) (B := B) Nat.one_pos hT hN
    (fun _ ↦ false) (fun _ _ _ h ↦ by simp at h) (fun _ _ ↦ pure none) (fun _ _ ↦ rfl)
    (fun _ _ ↦ by simp) hval
  have h0 : (0 : ℝ) ≤ augmentStepConst P B * (1 : ℝ) := by
    simpa using le_trans (Nat.cast_nonneg _) hc
  linarith

private theorem sepMatchNodeConst_nonneg (P : SepParams) (B : ℕ) :
    0 ≤ sepMatchNodeConst P B := by
  unfold sepMatchNodeConst
  refine le_trans ?_ (le_max_right _ _)
  have h1 : 0 ≤ P.powSumConst := P.powSumConst_pos.le
  have h2 : 0 ≤ P.α := P.hα.le
  have h3 : 0 ≤ augmentStepConst P B := augmentStepConst_nonneg P B
  positivity

private theorem eval_reconcileSepM_spec_eq {n : ℕ} {G : SimpleGraph (Fin n)} {P : SepParams}
    {U : Finset (Fin n)} {vs l r s : List (Fin n)} {tl tr : SepTree (Fin n)}
    (hnode : IsSepHierarchyOn G P U (.node vs l r s tl tr))
    (hp : 0 < vs.length) (pos : Vector (Option ℕ) n)
    (hpos : ∀ i : Fin vs.length, vget pos (vs[i.val]'i.isLt) = some i.val)
    {side : Fin n → Bool} (hBip : ∀ u v, G.Adj u v → side u ≠ side v)
    {w : Fin n → Fin n → Option ℝ} (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    {tlVerts trVerts : List (Fin n)} (htlV : tlVerts = tl.verts) (htrV : trVerts = tr.verts)
    {stL : BipartiteMatchState ℝ tlVerts.length} {stR : BipartiteMatchState ℝ trVerts.length}
    (hvalL : MatchDualValid (G.comap fun i : Fin tlVerts.length ↦ tlVerts[i.val]'i.isLt)
      (fun i j ↦ w (tlVerts[i.val]'i.isLt) (tlVerts[j.val]'j.isLt)) stL)
    (hmaxL : IsMaxCardMatching (G.comap fun i : Fin tlVerts.length ↦ tlVerts[i.val]'i.isLt)
      (fun i ↦ side (tlVerts[i.val]'i.isLt)) stL.mate)
    (hvalR : MatchDualValid (G.comap fun j : Fin trVerts.length ↦ trVerts[j.val]'j.isLt)
      (fun i j ↦ w (trVerts[i.val]'i.isLt) (trVerts[j.val]'j.isLt)) stR)
    (hmaxR : IsMaxCardMatching (G.comap fun j : Fin trVerts.length ↦ trVerts[j.val]'j.isLt)
      (fun j ↦ side (trVerts[j.val]'j.isLt)) stR.mate) :
    let f : Fin vs.length → Fin n := fun i ↦ vs[i.val]'i.isLt
    let st0 := (reconcileSepM (Q := Q) hp pos tlVerts stL trVerts stR).eval (RealOp.honest inp)
    MatchDualValid (G.comap f) (fun i j ↦ w (f i) (f j)) st0 ∧
    (∀ mate', IsValidMatching (G.comap f) mate' →
      matchCard (fun i ↦ side (f i)) mate' ≤
        matchCard (fun i ↦ side (f i)) st0.mate + s.length) := by
  subst htlV; subst htrV
  exact eval_reconcileSepM_spec inp hnode hp pos hpos hBip hw_supp hvalL hmaxL hvalR hmaxR

private theorem sepMatchRecM_spec_and_cost {n B : ℕ} {G : SimpleGraph (Fin n)} {P : SepParams}
    {side : Fin n → Bool} (hBip : ∀ u v, G.Adj u v → side u ≠ side v)
    {w : Fin n → Fin n → Option ℝ} (hw_symm : ∀ u v, w u v = w v u)
    (hw_nn : ∀ u v d, w u v = some d → 0 ≤ d)
    (hw_adj : ∀ u v, G.Adj u v → (w u v).isSome)
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v)
    (hwB : ∀ u v, (wM u v).countQueries (RealOp.honest inp) ≤ B) :
    ∀ {U : Finset (Fin n)} {T : SepTree (Fin n)}, IsSepHierarchyOn G P U T →
      ∀ pos : Vector (Option ℕ) n, (∀ x, vget pos x = none) →
        let f : Fin (treeVerts T).length → Fin n := fun i ↦ (treeVerts T)[i.val]'i.isLt
        let res := (sepMatchRecM P side wM T pos).eval (RealOp.honest inp)
        MatchDualValid (G.comap f) (fun i j ↦ w (f i) (f j)) res.1 ∧
        IsMaxCardMatching (G.comap f) (fun i ↦ side (f i)) res.1.mate ∧
        (∀ x, vget res.2 x = none) ∧
        ((sepMatchRecM P side wM T pos).countQueries (RealOp.honest inp) : ℝ) ≤
          sepMatchNodeConst P B * T.powSum P.c := by
  intro U T hT
  induction hT with
  | @leaf U vs hnd hset hsmall =>
    intro pos hpos0
    set f : Fin vs.length → Fin n := fun i ↦ vs[i.val]'i.isLt
    have hBip_loc : ∀ i j, (G.comap f).Adj i j → side (f i) ≠ side (f j) :=
      fun i j h ↦ hBip (f i) (f j) h
    have hw_symm_loc : ∀ i j, w (f i) (f j) = w (f j) (f i) := fun i j ↦ hw_symm (f i) (f j)
    have hw_adj_loc : ∀ i j, (G.comap f).Adj i j → (w (f i) (f j)).isSome :=
      fun i j h ↦ hw_adj (f i) (f j) h
    have hw_supp_loc : ∀ i j d, w (f i) (f j) = some d → (G.comap f).Adj i j :=
      fun i j d h ↦ hw_supp (f i) (f j) d h
    have hst0_val : MatchDualValid (G.comap f) (fun i j ↦ w (f i) (f j))
        ⟨Vector.replicate vs.length none, Vector.replicate vs.length 0⟩ := by
      refine ⟨⟨fun u v h ↦ by simp at h, fun u v h ↦ by simp at h⟩,
        fun u v d h ↦ by simpa using hw_nn (f u) (f v) d h,
        fun u v d h _ ↦ by simp at h⟩
    by_cases hp : 0 < vs.length
    · let Tloc : SepTree (Fin vs.length) := .leaf (List.finRange vs.length)
      have hTloc : IsSepHierarchy (G.comap f) P Tloc := by
        rw [isSepHierarchy_iff]
        refine IsSepHierarchyOn.leaf (List.nodup_finRange vs.length) ?_ (by simpa using hsmall)
        ext i; simp
      have hN : 0 < Tloc.cloneCount := by
        dsimp only [Tloc]; rw [SepTree.cloneCount_leaf]; simp only [List.length_finRange]; omega
      dsimp only [sepMatchRecM, treeVerts]
      rw [dite_eq_left hp, dite_eq_left hN]
      simp only [FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind, FreeM.countQueries_pure,
        add_zero]
      obtain ⟨hvalF, hmaxOr⟩ := augmentLoopM_spec inp hp hTloc hN hBip_loc hw_symm_loc hw_adj_loc
        hw_supp_loc (fun i j ↦ wM (f i) (f j)) (fun i j ↦ hw_eval (f i) (f j)) vs.length
        ⟨Vector.replicate vs.length none, Vector.replicate vs.length 0⟩ hst0_val
      have hmaxF : IsMaxCardMatching (G.comap f) (fun i ↦ side (f i))
          ((augmentLoopM hp P Tloc hN (fun i ↦ side (f i)) (fun i j ↦ wM (f i) (f j)) vs.length
            ⟨Vector.replicate vs.length none, Vector.replicate vs.length 0⟩).eval
              (RealOp.honest inp)).mate := by
        rcases hmaxOr with hmax | hcard
        · exact hmax
        · refine ⟨hvalF.1, fun mate' _ ↦ ?_⟩
          have hle1 : matchCard (fun i ↦ side (f i)) mate' ≤ vs.length := by
            refine (matchCard_le_side_false _ _).trans ?_
            simpa [Fintype.card_fin] using
              (Finset.card_le_univ (Finset.univ.filter fun u : Fin vs.length ↦ side (f u) = false))
          omega
      have hcost := augmentLoopM_cost inp hp hTloc hN hBip_loc hw_symm_loc hw_adj_loc hw_supp_loc
        (fun i j ↦ wM (f i) (f j)) (fun i j ↦ hw_eval (f i) (f j))
        (fun i j ↦ hwB (f i) (f j)) vs.length
        ⟨Vector.replicate vs.length none, Vector.replicate vs.length 0⟩ hst0_val
      refine ⟨hvalF, hmaxF, hpos0, ?_⟩
      have hsmall_r : (vs.length : ℝ) ≤ (P.p₀ : ℝ) := by exact_mod_cast hsmall
      have hstep_nn : 0 ≤ augmentStepConst P B := augmentStepConst_nonneg P B
      have hv_pow := nat_cast_le_rpow_one_add P.hc0.le vs.length
      have hK_ge : (P.p₀ : ℝ) * augmentStepConst P B ≤ sepMatchNodeConst P B := le_max_left _ _
      simp only [SepTree.powSum_leaf]
      calc
        ((augmentLoopM hp P Tloc hN (fun i ↦ side (f i)) (fun i j ↦ wM (f i) (f j)) vs.length
            ⟨Vector.replicate vs.length none, Vector.replicate vs.length 0⟩).countQueries
              (RealOp.honest inp) : ℝ)
            ≤ (vs.length : ℝ) * (augmentStepConst P B * (vs.length : ℝ)) := hcost
        _ = ((vs.length : ℝ) * augmentStepConst P B) * (vs.length : ℝ) := by ring
        _ ≤ ((P.p₀ : ℝ) * augmentStepConst P B) * (vs.length : ℝ) := by gcongr
        _ ≤ sepMatchNodeConst P B * (vs.length : ℝ) :=
          mul_le_mul_of_nonneg_right hK_ge (Nat.cast_nonneg _)
        _ ≤ sepMatchNodeConst P B * (vs.length : ℝ) ^ (1 + P.c) :=
          mul_le_mul_of_nonneg_left hv_pow (sepMatchNodeConst_nonneg P B)
    · have hv0 : vs.length = 0 := by omega
      dsimp only [sepMatchRecM, treeVerts]
      rw [dite_eq_right hp]
      simp only [FreeM.eval_pure, FreeM.countQueries_pure, Nat.cast_zero]
      refine ⟨hst0_val, ⟨hst0_val.1, fun mate' _ ↦ ?_⟩, hpos0, ?_⟩
      · have hle : matchCard (fun i ↦ side (f i)) mate' ≤ vs.length := by
          refine (matchCard_le_side_false _ _).trans ?_
          simpa [Fintype.card_fin] using
            (Finset.card_le_univ (Finset.univ.filter fun u : Fin vs.length ↦ side (f u) = false))
        exact (hle.trans (by omega : vs.length ≤ 0)).trans (Nat.zero_le _)
      · exact mul_nonneg (sepMatchNodeConst_nonneg P B) (SepTree.powSum_nonneg _)
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    intro pos hpos0
    have hfull := IsSepHierarchyOn.node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig
      hl_le hr_le hs_le htl htr
    have hp : 0 < vs.length := by have := P.hp₀; omega
    set f : Fin vs.length → Fin n := fun i ↦ vs[i.val]'i.isLt
    obtain ⟨hvalL, hmaxL, hpos1, hcostL⟩ := ihl pos hpos0
    set resL := (sepMatchRecM P side wM tl pos).eval (RealOp.honest inp)
    obtain ⟨hvalR, hmaxR, hpos2, hcostR⟩ := ihr resL.2 hpos1
    set resR := (sepMatchRecM P side wM tr resL.2).eval (RealOp.honest inp)
    set pos3 := (markPosM (R := ℝ) (Q := Q) vs resR.2).eval (RealOp.honest inp)
    obtain ⟨hpos3_in, hpos3_out⟩ := eval_markPosM inp vs hnd resR.2 hpos2
    set g : Fin n → Fin vs.length := lookupPos hp pos3
    have hgf : ∀ i : Fin vs.length, g (f i) = i := fun i ↦ by
      exact lookupPos_eq_some (hpos3_in i) i.isLt
    have hfU : ∀ i : Fin vs.length, f i ∈ U := fun i ↦ by
      rw [← hset]; exact List.mem_toFinset.mpr (List.getElem_mem i.isLt)
    have hfg : ∀ v ∈ U, f (g v) = v := fun v hv ↦ by
      have hv' : v ∈ vs := List.mem_toFinset.mp (hset ▸ hv)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv'
      exact congrArg f (hgf ⟨k, hk⟩)
    set Tloc := (remapSepTreeM (R := ℝ) (Q := Q) hp pos3 (.node vs l r s tl tr)).eval
      (RealOp.honest inp)
    have hTloc_eq : Tloc = (SepTree.node vs l r s tl tr).map g :=
      eval_remapSepTreeM inp hp pos3 (.node vs l r s tl tr)
    have hTloc : IsSepHierarchy (G.comap f) P Tloc := by
      rw [hTloc_eq]
      exact isSepHierarchy_map_subset hfull f g hfU hgf hfg
    have hN : 0 < Tloc.cloneCount := by
      rw [hTloc_eq, cloneCount_map]
      exact cloneCount_pos_of_size_pos hfull (by rw [SepTree.size_node]; exact hp)
    obtain ⟨hval0, hdef0⟩ := eval_reconcileSepM_spec_eq inp hfull hp pos3 hpos3_in hBip hw_supp
      (treeVerts_eq tl) (treeVerts_eq tr) hvalL hmaxL hvalR hmaxR
    set st0 := (reconcileSepM (Q := Q) hp pos3 (treeVerts tl) resL.1 (treeVerts tr) resR.1).eval
      (RealOp.honest inp)
    have hpos4 : ∀ x, vget ((clearPosM (R := ℝ) (Q := Q) vs pos3).eval (RealOp.honest inp)) x =
        none := eval_clearPosM inp vs pos3 hpos3_out
    have hBip_loc : ∀ i j, (G.comap f).Adj i j → side (f i) ≠ side (f j) :=
      fun i j h ↦ hBip (f i) (f j) h
    have hw_symm_loc : ∀ i j, w (f i) (f j) = w (f j) (f i) := fun i j ↦ hw_symm (f i) (f j)
    have hw_adj_loc : ∀ i j, (G.comap f).Adj i j → (w (f i) (f j)).isSome :=
      fun i j h ↦ hw_adj (f i) (f j) h
    have hw_supp_loc : ∀ i j d, w (f i) (f j) = some d → (G.comap f).Adj i j :=
      fun i j d h ↦ hw_supp (f i) (f j) d h
    obtain ⟨hvalF, hmaxOr⟩ := augmentLoopM_spec inp hp hTloc hN hBip_loc hw_symm_loc hw_adj_loc
      hw_supp_loc (fun i j ↦ wM (f i) (f j)) (fun i j ↦ hw_eval (f i) (f j)) s.length st0 hval0
    have hcostAug := augmentLoopM_cost inp hp hTloc hN hBip_loc hw_symm_loc hw_adj_loc hw_supp_loc
      (fun i j ↦ wM (f i) (f j)) (fun i j ↦ hw_eval (f i) (f j))
      (fun i j ↦ hwB (f i) (f j)) s.length st0 hval0
    have heval_node : (sepMatchRecM P side wM (.node vs l r s tl tr) pos).eval
        (RealOp.honest inp) =
        ((augmentLoopM hp P Tloc hN (fun i ↦ side (f i)) (fun i j ↦ wM (f i) (f j)) s.length
            st0).eval (RealOp.honest inp),
         (clearPosM (R := ℝ) (Q := Q) vs pos3).eval (RealOp.honest inp)) := by
      dsimp only [sepMatchRecM]
      rw [FreeM.eval_bind, FreeM.eval_bind, dite_eq_left hp, FreeM.eval_bind, FreeM.eval_bind,
        FreeM.eval_bind, FreeM.eval_bind, dite_eq_left hN, FreeM.eval_bind, FreeM.eval_pure]
      rfl
    have hmaxF : IsMaxCardMatching (G.comap f) (fun i ↦ side (f i))
        ((augmentLoopM hp P Tloc hN (fun i ↦ side (f i)) (fun i j ↦ wM (f i) (f j)) s.length
            st0).eval (RealOp.honest inp)).mate := by
      rcases hmaxOr with hmax | hcard
      · exact hmax
      · refine ⟨hvalF.1, fun mate' hmate' ↦ ?_⟩
        exact (hdef0 mate' hmate').trans (by rw [← hcard])
    have hcost_eq :
        (sepMatchRecM P side wM (.node vs l r s tl tr) pos).countQueries (RealOp.honest inp) =
          (sepMatchRecM P side wM tl pos).countQueries (RealOp.honest inp) +
          (sepMatchRecM P side wM tr resL.2).countQueries (RealOp.honest inp) +
          (markPosM (R := ℝ) (Q := Q) vs resR.2).countQueries (RealOp.honest inp) +
          (remapSepTreeM (R := ℝ) (Q := Q) hp pos3 (.node vs l r s tl tr)).countQueries
            (RealOp.honest inp) +
          (reconcileSepM (Q := Q) hp pos3 (treeVerts tl) resL.1 (treeVerts tr) resR.1).countQueries
            (RealOp.honest inp) +
          (clearPosM (R := ℝ) (Q := Q) vs pos3).countQueries (RealOp.honest inp) +
          (augmentLoopM hp P Tloc hN (fun i ↦ side (f i)) (fun i j ↦ wM (f i) (f j)) s.length
            st0).countQueries (RealOp.honest inp) := by
      dsimp only [sepMatchRecM]
      rw [FreeM.countQueries_bind, FreeM.countQueries_bind, dite_eq_left hp,
        FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_bind,
        FreeM.countQueries_bind, dite_eq_left hN, FreeM.countQueries_bind,
        FreeM.countQueries_pure]
      ring
    have hL_le_v : (treeVerts tl).length ≤ vs.length := by
      rw [treeVerts_eq]
      have hsub : tl.verts.toFinset ⊆ vs.toFinset := by
        rw [htl.verts_toFinset, hset, ← hunion]
        intro x hx
        rcases Finset.mem_union.mp hx with hl | hs
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hl)
        · exact Finset.mem_union_right _ hs
      have hc := Finset.card_le_card hsub
      rwa [List.toFinset_card_of_nodup htl.verts_nodup, List.toFinset_card_of_nodup hnd] at hc
    have hR_le_v : (treeVerts tr).length ≤ vs.length := by
      rw [treeVerts_eq]
      have hsub : tr.verts.toFinset ⊆ vs.toFinset := by
        rw [htr.verts_toFinset, hset, ← hunion]
        intro x hx
        rcases Finset.mem_union.mp hx with hr | hs
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
        · exact Finset.mem_union_right _ hs
      have hc := Finset.card_le_card hsub
      rwa [List.toFinset_card_of_nodup htr.verts_nodup, List.toFinset_card_of_nodup hnd] at hc
    have hcMark := cost_markPosM inp vs resR.2
    have hcClear := cost_clearPosM inp vs pos3
    have hcRec := cost_reconcileSepM inp hp pos3 (treeVerts tl) resL.1 (treeVerts tr) resR.1
    have hcRemap := cost_remapSepTreeM inp hp pos3 (.node vs l r s tl tr)
    have hcRemap_le : ((SepTree.node vs l r s tl tr).listSizeSum : ℝ) ≤
        2 * P.powSumConst * (vs.length : ℝ) ^ (1 + P.c) := by
      have h1 := sepTree_listSizeSum_le_two_powSum hfull
      have h2 := sepTree_powSum_le hfull
      rw [SepTree.size_node] at h2
      linarith
    have hcAug_le : (s.length : ℝ) * (augmentStepConst P B * (vs.length : ℝ)) ≤
        P.α * augmentStepConst P B * (vs.length : ℝ) ^ (1 + P.c) := by
      have hstep_nn : 0 ≤ augmentStepConst P B := augmentStepConst_nonneg P B
      have hv_nn : (0 : ℝ) ≤ (vs.length : ℝ) := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_right hs_le (mul_nonneg hstep_nn hv_nn)
      have hsplit : (vs.length : ℝ) ^ P.c * (vs.length : ℝ) = (vs.length : ℝ) ^ (1 + P.c) := by
        rw [mul_comm, Real.rpow_one_add' hv_nn (by linarith [P.hc0])]
      calc
        (s.length : ℝ) * (augmentStepConst P B * (vs.length : ℝ))
            ≤ (P.α * (vs.length : ℝ) ^ P.c) * (augmentStepConst P B * (vs.length : ℝ)) := h1
        _ = P.α * augmentStepConst P B * ((vs.length : ℝ) ^ P.c * (vs.length : ℝ)) := by ring
        _ = P.α * augmentStepConst P B * (vs.length : ℝ) ^ (1 + P.c) := by rw [hsplit]
    have hv_pow := nat_cast_le_rpow_one_add P.hc0.le vs.length
    have hlin_sum : ((markPosM (R := ℝ) (Q := Q) vs resR.2).countQueries (RealOp.honest inp) : ℝ) +
        ((reconcileSepM (Q := Q) hp pos3 (treeVerts tl) resL.1 (treeVerts tr) resR.1).countQueries
          (RealOp.honest inp) : ℝ) +
        ((clearPosM (R := ℝ) (Q := Q) vs pos3).countQueries (RealOp.honest inp) : ℝ) ≤
        7 * (vs.length : ℝ) ^ (1 + P.c) := by
      have hnat : (markPosM (R := ℝ) (Q := Q) vs resR.2).countQueries (RealOp.honest inp) +
          (reconcileSepM (Q := Q) hp pos3 (treeVerts tl) resL.1 (treeVerts tr) resR.1).countQueries
            (RealOp.honest inp) +
          (clearPosM (R := ℝ) (Q := Q) vs pos3).countQueries (RealOp.honest inp) ≤
          7 * vs.length := by omega
      have hr : ((markPosM (R := ℝ) (Q := Q) vs resR.2).countQueries (RealOp.honest inp) : ℝ) +
          ((reconcileSepM (Q := Q) hp pos3 (treeVerts tl) resL.1 (treeVerts tr) resR.1).countQueries
            (RealOp.honest inp) : ℝ) +
          ((clearPosM (R := ℝ) (Q := Q) vs pos3).countQueries (RealOp.honest inp) : ℝ) ≤
          7 * (vs.length : ℝ) := by exact_mod_cast hnat
      linarith
    have hK_ge : 7 + 2 * P.powSumConst + P.α * augmentStepConst P B ≤ sepMatchNodeConst P B :=
      le_max_right _ _
    have hpow_nn : 0 ≤ (vs.length : ℝ) ^ (1 + P.c) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hself_le : (7 + 2 * P.powSumConst + P.α * augmentStepConst P B) *
        (vs.length : ℝ) ^ (1 + P.c) ≤ sepMatchNodeConst P B * (vs.length : ℝ) ^ (1 + P.c) :=
      mul_le_mul_of_nonneg_right hK_ge hpow_nn
    refine ⟨?_, ?_, ?_, ?_⟩
    · change MatchDualValid _ _ ((sepMatchRecM P side wM (.node vs l r s tl tr) pos).eval
        (RealOp.honest inp)).1
      rw [heval_node]; exact hvalF
    · change IsMaxCardMatching _ _ ((sepMatchRecM P side wM (.node vs l r s tl tr) pos).eval
        (RealOp.honest inp)).1.mate
      rw [heval_node]; exact hmaxF
    · change ∀ x, vget ((sepMatchRecM P side wM (.node vs l r s tl tr) pos).eval
        (RealOp.honest inp)).2 x = none
      rw [heval_node]; exact hpos4
    · rw [hcost_eq]; push_cast
      rw [hcRemap]
      simp only [SepTree.powSum_node]
      linarith

private theorem eval_unpackMatchM {n : ℕ} (vs : List (Fin n)) (hnd : vs.Nodup)
    (st : BipartiteMatchState ℝ vs.length) :
    let out := (unpackMatchM (Q := Q) vs st 0).eval (RealOp.honest inp)
    (∀ i : Fin vs.length, vget out.dual (vs[i.val]'i.isLt) = vget st.dual i) ∧
    (∀ i : Fin vs.length, vget out.mate (vs[i.val]'i.isLt) =
      (vget st.mate i).map fun j ↦ vs[j.val]'j.isLt) := by
  set res := (forFinM (Q := Q) vs.length (Vector.replicate n none, Vector.replicate n (0 : ℝ))
    (unpackMatchStepM vs st)).eval (RealOp.honest inp)
  have hinv :
      (∀ i : Fin vs.length, i.val < vs.length → vget res.2 (vs[i.val]'i.isLt) = vget st.dual i) ∧
      (∀ i : Fin vs.length, i.val < vs.length → vget res.1 (vs[i.val]'i.isLt) =
        (vget st.mate i).map fun j ↦ vs[j.val]'j.isLt) ∧
      (∀ i : Fin vs.length, vs.length ≤ i.val → vget res.1 (vs[i.val]'i.isLt) = none) :=
    eval_forFinM_inv (Q := Q) inp (init := (Vector.replicate n none, Vector.replicate n (0 : ℝ)))
      (f := unpackMatchStepM vs st)
      (P := fun k acc ↦
        (∀ i : Fin vs.length, i.val < k → vget acc.2 (vs[i.val]'i.isLt) = vget st.dual i) ∧
        (∀ i : Fin vs.length, i.val < k → vget acc.1 (vs[i.val]'i.isLt) =
          (vget st.mate i).map fun j ↦ vs[j.val]'j.isLt) ∧
        (∀ i : Fin vs.length, k ≤ i.val → vget acc.1 (vs[i.val]'i.isLt) = none))
      ⟨fun _ h0 ↦ by omega, fun _ h0 ↦ by omega, fun _ _ ↦ by simp⟩
      (fun j acc ih ↦ by
        dsimp only [unpackMatchStepM]; rw [FreeM.eval_pure]
        obtain ⟨ihD, ihM, ihN⟩ := ih
        refine ⟨fun i hik ↦ ?_, fun i hik ↦ ?_, fun i hge ↦ ?_⟩
        · by_cases hij : i = j
          · subst hij; exact vget_vset_self _ _ _
          · have hne : vs[j.val]'j.isLt ≠ vs[i.val]'i.isLt := fun h ↦
              hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h).symm)
            rw [vget_vset_ne _ _ hne]
            exact ihD i (by have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); omega)
        · by_cases hij : i = j
          · subst hij
            cases hm : vget st.mate i with
            | none => dsimp only; exact ihN i le_rfl
            | some i' => dsimp only; exact vget_vset_self _ _ _
          · have hne : vs[j.val]'j.isLt ≠ vs[i.val]'i.isLt := fun h ↦
              hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h).symm)
            have hlt : i.val < j.val := by have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); omega
            cases hm : vget st.mate j with
            | none => dsimp only; exact ihM i hlt
            | some j' => dsimp only; rw [vget_vset_ne _ _ hne]; exact ihM i hlt
        · have hij : i ≠ j := fun h ↦ by subst h; omega
          have hne : vs[j.val]'j.isLt ≠ vs[i.val]'i.isLt := fun h ↦
            hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h).symm)
          cases hm : vget st.mate j with
          | none => dsimp only; exact ihN i (by omega)
          | some j' => dsimp only; rw [vget_vset_ne _ _ hne]; exact ihN i (by omega))
  dsimp only [unpackMatchM]
  rw [FreeM.eval_bind, FreeM.eval_pure]
  exact ⟨fun i ↦ hinv.1 i i.isLt, fun i ↦ hinv.2.1 i i.isLt⟩

/-- Full correctness of `sepMatchingM`: returns a valid matching and tight feasible dual system
achieving maximum cardinality, and whenever `G` admits a perfect matching it returns a
minimum-weight perfect matching with tight feasible duals (`lem:sparse-bipartite-matching`,
`main.tex:434-437`). -/
theorem sepMatchingM_spec {n : ℕ} {G : SimpleGraph (Fin n)} {P : SepParams}
    {T : SepTree (Fin n)} (hT : IsSepHierarchy G P T)
    {side : Fin n → Bool} (hBip : ∀ u v, G.Adj u v → side u ≠ side v)
    {w : Fin n → Fin n → Option ℝ} (hw_symm : ∀ u v, w u v = w v u)
    (hw_nn : ∀ u v d, w u v = some d → 0 ≤ d)
    (hw_adj : ∀ u v, G.Adj u v → (w u v).isSome)
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v) :
    let st := (sepMatchingM P T side wM).eval (RealOp.honest inp)
    MatchDualValid G w st ∧
    IsMaxCardMatching G side st.mate ∧
    ((∃ mateP, IsPerfectBipartiteMatching G mateP) →
      IsPerfectBipartiteMatching G st.mate ∧
      ∀ mateP, IsPerfectBipartiteMatching G mateP →
        bipartiteMatchWeight side w st.mate ≤ bipartiteMatchWeight side w mateP) := by
  classical
  have hT' : IsSepHierarchyOn G P Finset.univ T := (isSepHierarchy_iff).mp hT
  let Bmax : ℕ := Finset.univ.sup fun q : Fin n × Fin n ↦
    (wM q.1 q.2).countQueries (RealOp.honest inp)
  have hBmax : ∀ u v, (wM u v).countQueries (RealOp.honest inp) ≤ Bmax := fun u v ↦
    Finset.le_sup (f := fun q : Fin n × Fin n ↦ (wM q.1 q.2).countQueries (RealOp.honest inp))
      (Finset.mem_univ (u, v))
  obtain ⟨hvalR, hmaxR, _, _⟩ := sepMatchRecM_spec_and_cost inp (B := Bmax) hBip hw_symm hw_nn
    hw_adj hw_supp wM hw_eval hBmax hT' (Vector.replicate n none) (fun _ ↦ by simp)
  set stRoot := ((sepMatchRecM P side wM T (Vector.replicate n none)).eval (RealOp.honest inp)).1
  have hnd : (treeVerts T).Nodup := treeVerts_eq T ▸ hT'.verts_nodup
  have hset : (treeVerts T).toFinset = Finset.univ := treeVerts_eq T ▸ hT'.verts_toFinset
  obtain ⟨hdualU, hmateU⟩ := eval_unpackMatchM inp (treeVerts T) hnd stRoot
  set f : Fin (treeVerts T).length → Fin n := fun i ↦ (treeVerts T)[i.val]'i.isLt
  have hf_inj : Function.Injective f := fun i j h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
  have hf_surj : Function.Surjective f := fun x ↦ by
    have hx : x ∈ treeVerts T := List.mem_toFinset.mp (hset ▸ Finset.mem_univ x)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨k, hk⟩, rfl⟩
  set out := (unpackMatchM (Q := Q) (treeVerts T) stRoot 0).eval (RealOp.honest inp)
  have hout_eq : (sepMatchingM P T side wM).eval (RealOp.honest inp) = out := by
    simp [sepMatchingM, stRoot, out]
  dsimp only
  rw [hout_eq]
  have hval : MatchDualValid G w out := by
    refine ⟨⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩, fun u v d hwuv ↦ ?_, fun u v d huv hwuv ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := hf_surj u
      rw [hmateU i] at huv
      cases hm : vget stRoot.mate i with
      | none => simp [hm] at huv
      | some j =>
        simp only [hm, Option.map_some, Option.some.injEq] at huv
        subst huv; rw [hmateU j, hvalR.1.1 i j hm]; rfl
    · obtain ⟨i, rfl⟩ := hf_surj u
      rw [hmateU i] at huv
      cases hm : vget stRoot.mate i with
      | none => simp [hm] at huv
      | some j =>
        simp only [hm, Option.map_some, Option.some.injEq] at huv
        subst huv; exact hvalR.1.2 i j hm
    · obtain ⟨i, rfl⟩ := hf_surj u
      obtain ⟨j, rfl⟩ := hf_surj v
      rw [hdualU i, hdualU j]; exact hvalR.2.1 i j d hwuv
    · obtain ⟨i, rfl⟩ := hf_surj u
      rw [hmateU i] at huv
      cases hm : vget stRoot.mate i with
      | none => simp [hm] at huv
      | some j =>
        simp only [hm, Option.map_some, Option.some.injEq] at huv
        subst huv; rw [hdualU i, hdualU j]; exact hvalR.2.2 i j d hm hwuv
  have hmax : IsMaxCardMatching G side out.mate := by
    refine ⟨hval.1, fun mate' hmate' ↦ ?_⟩
    let e : Fin (treeVerts T).length ≃ Fin n := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    let mateL' : Vector (Option (Fin (treeVerts T).length)) (treeVerts T).length :=
      Vector.ofFn fun i ↦ (vget mate' (e i)).map e.symm
    have hmateL'_val : IsValidMatching (G.comap f) mateL' := by
      refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
      · dsimp only [mateL'] at hij ⊢
        rw [vget, Vector.getElem_ofFn] at hij ⊢
        cases hm : vget mate' (e i) with
        | none => rw [hm] at hij; simp at hij
        | some v =>
          rw [hm] at hij; simp only [Option.map_some, Option.some.injEq] at hij
          have hv : e j = v := by rw [← hij, Equiv.apply_symm_apply]
          rw [hv, hmate'.1 (e i) v hm]; simp
      · dsimp only [mateL'] at hij
        rw [vget, Vector.getElem_ofFn] at hij
        cases hm : vget mate' (e i) with
        | none => rw [hm] at hij; simp at hij
        | some v =>
          rw [hm] at hij; simp only [Option.map_some, Option.some.injEq] at hij
          have hv : e j = v := by rw [← hij, Equiv.apply_symm_apply]
          have hadj := hmate'.2 (e i) v hm
          rw [← hv] at hadj; exact hadj
    have hcard_eq1 : matchCard side mate' = matchCard (fun i ↦ side (f i)) mateL' := by
      rw [matchCard_eq]
      refine Finset.card_bij (fun u _ ↦ e.symm u) (fun u hu ↦ ?_)
        (fun u₁ _ u₂ _ h ↦ e.symm.injective h) (fun i hi ↦ ?_)
      · obtain ⟨_, hsu, hms⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · change side (e (e.symm u)) = false; simpa using hsu
        · dsimp only [mateL']; rw [vget, Vector.getElem_ofFn, Equiv.apply_symm_apply,
            Option.isSome_map]; exact hms
      · obtain ⟨_, hsi, hms⟩ := Finset.mem_filter.mp hi
        refine ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi, ?_⟩, e.symm_apply_apply i⟩
        dsimp only [mateL'] at hms; rw [vget, Vector.getElem_ofFn, Option.isSome_map] at hms
        exact hms
    have hcard_eq2 : matchCard side out.mate = matchCard (fun i ↦ side (f i)) stRoot.mate := by
      rw [matchCard_eq]
      refine Finset.card_bij (fun u _ ↦ e.symm u) (fun u hu ↦ ?_)
        (fun u₁ _ u₂ _ h ↦ e.symm.injective h) (fun i hi ↦ ?_)
      · obtain ⟨_, hsu, hms⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · change side (e (e.symm u)) = false; simpa using hsu
        · have hm := hmateU (e.symm u)
          change vget out.mate (e (e.symm u)) = _ at hm
          rw [Equiv.apply_symm_apply] at hm
          rw [hm, Option.isSome_map] at hms; exact hms
      · obtain ⟨_, hsi, hms⟩ := Finset.mem_filter.mp hi
        refine ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi, ?_⟩, e.symm_apply_apply i⟩
        change (vget out.mate (f i)).isSome
        rw [hmateU i, Option.isSome_map]; exact hms
    rw [hcard_eq1, hcard_eq2]
    exact hmaxR.2 mateL' hmateL'_val
  refine ⟨hval, hmax, fun ⟨mateP, hP⟩ ↦ ?_⟩
  have hperf : IsPerfectBipartiteMatching G out.mate :=
    isPerfect_of_isMaxCard_of_exists_perfect hBip hmax hP
  refine ⟨hperf, fun mateP' hP' ↦ ?_⟩
  exact isMinWeightPerfectMatching_of_matchDualValid hBip hw_adj hval hperf mateP' hP'

/-- Exact `O(n^{1+c})` Real-RAM query-cost bound for `sepMatchingM`. -/
theorem sepMatchingM_cost {n B : ℕ} {G : SimpleGraph (Fin n)} {P : SepParams}
    {T : SepTree (Fin n)} (hT : IsSepHierarchy G P T)
    {side : Fin n → Bool} (hBip : ∀ u v, G.Adj u v → side u ≠ side v)
    {w : Fin n → Fin n → Option ℝ} (hw_symm : ∀ u v, w u v = w v u)
    (hw_nn : ∀ u v d, w u v = some d → 0 ≤ d)
    (hw_adj : ∀ u v, G.Adj u v → (w u v).isSome)
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v)
    (hwB : ∀ u v, (wM u v).countQueries (RealOp.honest inp) ≤ B) :
    ((sepMatchingM P T side wM).countQueries (RealOp.honest inp) : ℝ) ≤
      sepMatchingConst P B * (n : ℝ) ^ (1 + P.c) := by
  have hT' : IsSepHierarchyOn G P Finset.univ T := (isSepHierarchy_iff).mp hT
  have hsz : T.size = n := by simpa [Fintype.card_fin] using hT'.size_eq_card
  obtain ⟨_, _, _, hcRec⟩ := sepMatchRecM_spec_and_cost inp hBip hw_symm hw_nn hw_adj hw_supp
    wM hw_eval hwB hT' (Vector.replicate n none) (fun _ ↦ by simp)
  have hpow := sepTree_powSum_le hT'
  rw [hsz] at hpow
  have hcUnpack : ∀ st, (unpackMatchM (Q := Q) (treeVerts T) st 0).countQueries
      (RealOp.honest inp) ≤ (treeVerts T).length := fun st ↦ by
    unfold unpackMatchM
    rw [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    simpa using cost_forFinM_le (Q := Q) inp (B := 0)
      (init := (Vector.replicate n none, Vector.replicate n (0 : ℝ)))
      (f := unpackMatchStepM (treeVerts T) st) (fun _ _ ↦ by simp [unpackMatchStepM])
  set stRoot := ((sepMatchRecM P side wM T (Vector.replicate n none)).eval (RealOp.honest inp)).1
  have hcost_unfold : (sepMatchingM P T side wM).countQueries (RealOp.honest inp) =
      (sepMatchRecM P side wM T (Vector.replicate n none)).countQueries (RealOp.honest inp) +
      (unpackMatchM (Q := Q) (treeVerts T) stRoot 0).countQueries (RealOp.honest inp) := by
    unfold sepMatchingM; rw [FreeM.countQueries_bind]
  rw [hcost_unfold, Nat.cast_add]
  have hlen_eq : (treeVerts T).length = n := by
    rw [treeVerts_eq]
    cases T with
    | leaf vs => rw [SepTree.verts_leaf]; rw [SepTree.size_leaf] at hsz; exact hsz
    | node vs _ _ _ _ _ => rw [SepTree.verts_node]; rw [SepTree.size_node] at hsz; exact hsz
  have hu : ((unpackMatchM (Q := Q) (treeVerts T) stRoot 0).countQueries
      (RealOp.honest inp) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hlen_eq ▸ hcUnpack stRoot
  have hn_pow := nat_cast_le_rpow_one_add P.hc0.le n
  have hnode_nn := sepMatchNodeConst_nonneg P B
  have hmul : sepMatchNodeConst P B * T.powSum P.c ≤
      sepMatchNodeConst P B * (P.powSumConst * (n : ℝ) ^ (1 + P.c)) :=
    mul_le_mul_of_nonneg_left hpow hnode_nn
  unfold sepMatchingConst
  linarith

/-- Input instance bundle for the asymptotic complexity statement of Lemma 17. -/
structure SparseBipMatchInstance (P : SepParams) where
  /-- Number of vertices of the bipartite graph. -/
  n : ℕ
  /-- Underlying simple graph on `Fin n`. -/
  G : SimpleGraph (Fin n)
  /-- Valid separator hierarchy `T` for `G` with parameters `P`. -/
  T : SepTree (Fin n)
  hT : IsSepHierarchy G P T
  /-- Bipartition side indicator (`false` vs `true`). -/
  side : Fin n → Bool
  hBip : ∀ u v, G.Adj u v → side u ≠ side v
  /-- Nonnegative edge-weight table supported on edges of `G`. -/
  w : Fin n → Fin n → Option ℝ
  hw_symm : ∀ u v, w u v = w v u
  hw_nn : ∀ u v d, w u v = some d → 0 ≤ d
  hw_adj : ∀ u v, G.Adj u v → (w u v).isSome
  hw_supp : ∀ u v d, w u v = some d → G.Adj u v

/-- **Lemma 17** (`lem:sparse-bipartite-matching`, `main.tex:434-437`):
For any bipartite graph `G` with nonnegative edge weights given together with an `O(p^c)` separator
hierarchy (`0 < c < 1`), `sepMatchingM` computes a minimum-weight perfect matching (whenever one
exists) together with its feasible tight dual variables in `O(n^{1+c})` Real-RAM operations. -/
theorem lemma_sparse_bipartite_matching (P : SepParams) :
    (∀ inst : SparseBipMatchInstance P,
      let inp : Fin inst.n × Fin inst.n → ℝ := fun q ↦ (inst.w q.1 q.2).getD 0
      let wM : Fin inst.n → Fin inst.n → RealM ℝ (Fin inst.n × Fin inst.n) (Option ℝ) :=
        fun u v ↦ if (inst.w u v).isSome then rQuery (u, v) >>= fun d ↦ pure (some d) else pure none
      let st := (sepMatchingM P inst.T inst.side wM).eval (RealOp.honest inp)
      MatchDualValid inst.G inst.w st ∧
      IsMaxCardMatching inst.G inst.side st.mate ∧
      ((∃ mateP, IsPerfectBipartiteMatching inst.G mateP) →
        IsPerfectBipartiteMatching inst.G st.mate ∧
        ∀ mateP, IsPerfectBipartiteMatching inst.G mateP →
          bipartiteMatchWeight inst.side inst.w st.mate ≤
            bipartiteMatchWeight inst.side inst.w mateP)) ∧
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) ^ (1 + P.c))
      (fun inst : SparseBipMatchInstance P ↦ inst.n)
      (fun inst ↦
        let inp : Fin inst.n × Fin inst.n → ℝ := fun q ↦ (inst.w q.1 q.2).getD 0
        let wM : Fin inst.n → Fin inst.n → RealM ℝ (Fin inst.n × Fin inst.n) (Option ℝ) :=
          fun u v ↦
            if (inst.w u v).isSome then rQuery (u, v) >>= fun d ↦ pure (some d) else pure none
        (sepMatchingM P inst.T inst.side wM).countQueries (RealOp.honest inp)) := by
  have hw_eval_fn : ∀ (inst : SparseBipMatchInstance P) (u v : Fin inst.n),
      ((if (inst.w u v).isSome then rQuery (u, v) >>= fun d ↦ pure (some d) else pure none :
          RealM ℝ (Fin inst.n × Fin inst.n) (Option ℝ)).eval
        (RealOp.honest fun q ↦ (inst.w q.1 q.2).getD 0)) = inst.w u v := by
    intro inst u v
    cases hw : inst.w u v with
    | none => simp
    | some d => simp [hw]
  have hw_cost_fn : ∀ (inst : SparseBipMatchInstance P) (u v : Fin inst.n),
      ((if (inst.w u v).isSome then rQuery (u, v) >>= fun d ↦ pure (some d) else pure none :
          RealM ℝ (Fin inst.n × Fin inst.n) (Option ℝ)).countQueries
        (RealOp.honest fun q ↦ (inst.w q.1 q.2).getD 0)) ≤ 1 := by
    intro inst u v
    cases hw : inst.w u v with
    | none => simp
    | some d => simp
  refine ⟨fun inst ↦ sepMatchingM_spec (fun q : Fin inst.n × Fin inst.n ↦ (inst.w q.1 q.2).getD 0)
    inst.hT inst.hBip inst.hw_symm inst.hw_nn inst.hw_adj inst.hw_supp _ (hw_eval_fn inst), ?_⟩
  let C : ℝ := max 0 (sepMatchingConst P 1)
  have hC0 : 0 ≤ C := le_max_left _ _
  have hC_ge : sepMatchingConst P 1 ≤ C := le_max_right _ _
  refine ⟨fun n ↦ C * (n : ℝ) ^ (1 + P.c), ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) (by linarith [P.hc0])) hC0
  · intro n
    exact mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg n) _)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  · intro inst
    have hc := sepMatchingM_cost (fun q : Fin inst.n × Fin inst.n ↦ (inst.w q.1 q.2).getD 0)
      inst.hT inst.hBip inst.hw_symm inst.hw_nn inst.hw_adj inst.hw_supp _ (hw_eval_fn inst)
      (hw_cost_fn inst)
    exact hc.trans (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end SeparatorMatchingProofs

/-! ### Bipartite Double Cover Interface (`2G`) -/

section DoubleCoverMatching

/-- Counted `RealM` map of a list via a pure function `f`, charging `L.length` steps. -/
def mapListStepM {R Q V W : Type} (f : V → W) : List V → RealM R Q (List W)
  | [] => pure []
  | v :: rest => do
    let _ ← rStep
    let rest' ← mapListStepM f rest
    pure (f v :: rest')

/-- Counted `RealM` map of a separator tree via `f`, charging `T.listSizeSum` steps. -/
def mapSepTreeM {R Q V W : Type} (f : V → W) : SepTree V → RealM R Q (SepTree W)
  | .leaf vs => do
    let vs' ← mapListStepM f vs
    pure (.leaf vs')
  | .node vs l r s tl tr => do
    let vs' ← mapListStepM f vs
    let l' ← mapListStepM f l
    let r' ← mapListStepM f r
    let s' ← mapListStepM f s
    let tl' ← mapSepTreeM f tl
    let tr' ← mapSepTreeM f tr
    pure (.node vs' l' r' s' tl' tr')

/-- Edge-weight query for the bipartite double cover `2G` encoded on `Fin (2 * n)` via
`finDoubleEquiv n`. -/
def doubleCoverWeightM {Q : Type} {n : ℕ}
    (adjM : Fin n → Fin n → RealM ℝ Q Bool)
    (distM : Fin n → Fin n → RealM ℝ Q ℝ)
    (x y : Fin (2 * n)) : RealM ℝ Q (Option ℝ) :=
  if hx : x.val < n then
    if hy : y.val < n then pure none
    else do
      let b ← adjM ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩
      if b then do
        let d ← distM ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩
        pure (some d)
      else pure none
  else
    if hy : y.val < n then do
      let b ← adjM ⟨y.val, hy⟩ ⟨x.val - n, by omega⟩
      if b then do
        let d ← distM ⟨y.val, hy⟩ ⟨x.val - n, by omega⟩
        pure (some d)
      else pure none
    else pure none

/-- Single extraction step turning a matching on `Fin (2 * n)` into `(perm, a, b)` on `Fin n`. -/
def extractDoubleCoverStepM {Q : Type} {n : ℕ} (st : BipartiteMatchState ℝ (2 * n)) (i : Fin n)
    (acc : Vector (Fin n) n × Vector ℝ n × Vector ℝ n) :
    RealM ℝ Q (Vector (Fin n) n × Vector ℝ n × Vector ℝ n) :=
  let li : Fin (2 * n) := ⟨i.val, by omega⟩
  let ri : Fin (2 * n) := ⟨n + i.val, by omega⟩
  let img : Fin n := match vget st.mate li with
    | some y => if h : n ≤ y.val then ⟨y.val - n, by omega⟩ else i
    | none => i
  pure (vset acc.1 i img, vset acc.2.1 i (vget st.dual li), vset acc.2.2 i (vget st.dual ri))

/-- Reducible equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` used inside `doubleCoverMatchingM`. -/
def fin2Equiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr i => ⟨n + i.val, by omega⟩
  invFun j := if h : j.val < n then .inl ⟨j.val, h⟩ else .inr ⟨j.val - n, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr i =>
      have h : ¬ (n + i.val < n) := by omega
      simp [h]
  right_inv j := by
    by_cases h : j.val < n
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]; ext; dsimp only; omega

/-- `O(n^{1+c})` minimum-weight perfect matching and dual-variable solver on the bipartite double
cover `2G` (`main.tex:382, 434-437, 493`), returning `(permVec, aVec, bVec)` ready for
`clampedAvgRadiiM`. -/
noncomputable def doubleCoverMatchingM {Q : Type} {n : ℕ} (P : SepParams) (T : SepTree (Fin n))
    (adjM : Fin n → Fin n → RealM ℝ Q Bool)
    (distM : Fin n → Fin n → RealM ℝ Q ℝ) :
    RealM ℝ Q (Vector (Fin n) n × Vector ℝ n × Vector ℝ n) := do
  let Td ← doubleSepTreeM T
  let T2 ← mapSepTreeM (fin2Equiv n) Td
  let side2 : Fin (2 * n) → Bool := fun x ↦ decide (n ≤ x.val)
  let st ← sepMatchingM P.double T2 side2 (doubleCoverWeightM adjM distM)
  forFinM n (Vector.ofFn (fun i : Fin n ↦ i), Vector.replicate n (0 : ℝ),
    Vector.replicate n (0 : ℝ)) (extractDoubleCoverStepM st)

/-- Universal `O(n^{1+c})` cost constant for `doubleCoverMatchingM`. -/
noncomputable def doubleCoverMatchConst (P : SepParams) (B : ℕ) : ℝ :=
  (P.linConst 1 0 1 + 1) + 4 * P.powSumConst +
    sepMatchingConst P.double B * (2 : ℝ) ^ (1 + P.c) + 1

private theorem eval_mapListStepM {Q V W : Type} (inp : Q → ℝ) (f : V → W) (L : List V) :
    (mapListStepM (R := ℝ) (Q := Q) f L).eval (RealOp.honest inp) = L.map f := by
  induction L with
  | nil => simp [mapListStepM]
  | cons _ _ ih => simp [mapListStepM, ih]

private theorem cost_mapListStepM {Q V W : Type} (inp : Q → ℝ) (f : V → W) (L : List V) :
    (mapListStepM (R := ℝ) (Q := Q) f L).countQueries (RealOp.honest inp) = L.length := by
  induction L with
  | nil => simp [mapListStepM]
  | cons _ _ ih =>
    simp only [mapListStepM, FreeM.countQueries_bind, cost_rStep, FreeM.countQueries_pure,
      List.length_cons, ih]
    omega

private theorem eval_mapSepTreeM {Q V W : Type} (inp : Q → ℝ) (f : V → W) (T : SepTree V) :
    (mapSepTreeM (R := ℝ) (Q := Q) f T).eval (RealOp.honest inp) = T.map f := by
  induction T with
  | leaf vs => simp [mapSepTreeM, eval_mapListStepM]
  | node vs l r s tl tr ihl ihr => simp [mapSepTreeM, eval_mapListStepM, ihl, ihr]

private theorem cost_mapSepTreeM {Q V W : Type} (inp : Q → ℝ) (f : V → W) (T : SepTree V) :
    (mapSepTreeM (R := ℝ) (Q := Q) f T).countQueries (RealOp.honest inp) = T.listSizeSum := by
  induction T with
  | leaf vs => simp [mapSepTreeM, SepTree.listSizeSum_leaf, cost_mapListStepM]
  | node vs l r s tl tr ihl ihr =>
    simp only [mapSepTreeM, SepTree.listSizeSum_node, FreeM.countQueries_bind,
      FreeM.countQueries_pure, cost_mapListStepM, ihl, ihr]
    omega

private theorem listSizeSum_double {V : Type} (T : SepTree V) :
    T.double.listSizeSum = 2 * T.listSizeSum := by
  induction T with
  | leaf vs =>
    simp only [SepTree.double_leaf, SepTree.listSizeSum_leaf, List.length_append, List.length_map]
    omega
  | node vs l r s tl tr ihl ihr =>
    simp only [SepTree.double_node, SepTree.listSizeSum_node, List.length_append, List.length_map,
      ihl, ihr]
    omega

private theorem doubleCover_graph_props {Q : Type} (inp : Q → ℝ) {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {P : SepParams} {T : SepTree (Fin n)}
    (hT : IsSepHierarchy G P T) {d : Fin n → Fin n → ℝ} (hd_nn : ∀ i j, 0 ≤ d i j)
    (adjM : Fin n → Fin n → RealM ℝ Q Bool)
    (hadj : ∀ i j, (adjM i j).eval (RealOp.honest inp) = decide (G.Adj i j))
    (distM : Fin n → Fin n → RealM ℝ Q ℝ)
    (hdist : ∀ i j, (distM i j).eval (RealOp.honest inp) = d i j) :
    let e := fin2Equiv n
    let G2 : SimpleGraph (Fin (2 * n)) := (bipartiteDoubleCover G).comap e.symm
    let side2 : Fin (2 * n) → Bool := fun x ↦ decide (n ≤ x.val)
    let w2 : Fin (2 * n) → Fin (2 * n) → Option ℝ := fun x y ↦
      if hx : x.val < n then
        if hy : y.val < n then none
        else if G.Adj ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩ then
          some (d ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩) else none
      else
        if hy : y.val < n then
          if G.Adj ⟨y.val, hy⟩ ⟨x.val - n, by omega⟩ then
            some (d ⟨y.val, hy⟩ ⟨x.val - n, by omega⟩) else none
        else none
    IsSepHierarchy G2 P.double (T.double.map e) ∧
    (∀ x y : Fin (2 * n), G2.Adj x y ↔
      ((x.val < n ∧ n ≤ y.val ∧ ∃ (hx : x.val < n) (hy : y.val - n < n),
          G.Adj ⟨x.val, hx⟩ ⟨y.val - n, hy⟩) ∨
       (n ≤ x.val ∧ y.val < n ∧ ∃ (hy : y.val < n) (hx : x.val - n < n),
          G.Adj ⟨y.val, hy⟩ ⟨x.val - n, hx⟩))) ∧
    (∀ x y, G2.Adj x y → side2 x ≠ side2 y) ∧
    (∀ x y, w2 x y = w2 y x) ∧
    (∀ x y r, w2 x y = some r → 0 ≤ r) ∧
    (∀ x y, G2.Adj x y → (w2 x y).isSome) ∧
    (∀ x y r, w2 x y = some r → G2.Adj x y) ∧
    (∀ x y, (doubleCoverWeightM adjM distM x y).eval (RealOp.honest inp) = w2 x y) := by
  let e := fin2Equiv n
  let G2 : SimpleGraph (Fin (2 * n)) := (bipartiteDoubleCover G).comap e.symm
  let side2 : Fin (2 * n) → Bool := fun x ↦ decide (n ≤ x.val)
  let w2 : Fin (2 * n) → Fin (2 * n) → Option ℝ := fun x y ↦
    if hx : x.val < n then
      if hy : y.val < n then none
      else if G.Adj ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩ then
        some (d ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩) else none
    else
      if hy : y.val < n then
        if G.Adj ⟨y.val, hy⟩ ⟨x.val - n, by omega⟩ then
          some (d ⟨y.val, hy⟩ ⟨x.val - n, by omega⟩) else none
      else none
  have hT2 : IsSepHierarchy G2 P.double (T.double.map e) :=
    isSepHierarchy_map e (fun u v ↦ by simp [G2, SimpleGraph.comap_adj]) (isSepHierarchy_double hT)
  have hG2_adj : ∀ x y : Fin (2 * n), G2.Adj x y ↔
      ((x.val < n ∧ n ≤ y.val ∧ ∃ (hx : x.val < n) (hy : y.val - n < n),
          G.Adj ⟨x.val, hx⟩ ⟨y.val - n, hy⟩) ∨
       (n ≤ x.val ∧ y.val < n ∧ ∃ (hy : y.val < n) (hx : x.val - n < n),
          G.Adj ⟨y.val, hy⟩ ⟨x.val - n, hx⟩)) := by
    intro x y
    simp only [G2, SimpleGraph.comap_adj, e, fin2Equiv, Equiv.coe_fn_symm_mk]
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · simp only [dite_eq_left hx, dite_eq_left hy, bipartiteDoubleCover_adj_inl_inl, false_iff]
      rintro (⟨_, hny, _⟩ | ⟨hnx, _, _⟩) <;> omega
    · simp only [dite_eq_left hx, dite_eq_right hy, bipartiteDoubleCover_adj_inl_inr]
      constructor
      · intro h; exact Or.inl ⟨hx, by omega, hx, by omega, h⟩
      · rintro (⟨_, _, _, _, h⟩ | ⟨h1, _, _⟩)
        · exact h
        · omega
    · simp only [dite_eq_right hx, dite_eq_left hy, bipartiteDoubleCover_adj_inr_inl]
      constructor
      · intro h; exact Or.inr ⟨by omega, hy, hy, by omega, h.symm⟩
      · rintro (⟨h1, _, _⟩ | ⟨_, _, _, _, h⟩)
        · omega
        · exact h.symm
    · simp only [dite_eq_right hx, dite_eq_right hy, bipartiteDoubleCover_adj_inr_inr, false_iff]
      rintro (⟨h1, _⟩ | ⟨_, h2, _⟩) <;> omega
  refine ⟨hT2, hG2_adj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y ha; rw [hG2_adj] at ha
    rcases ha with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩
    · simp only [decide_eq_false (show ¬ n ≤ x.val by omega), decide_eq_true hy]
      decide
    · simp only [decide_eq_true hx, decide_eq_false (show ¬ n ≤ y.val by omega)]
      decide
  · intro x y; dsimp only [w2]
    by_cases hx : x.val < n <;> by_cases hy : y.val < n <;> simp [hx, hy]
  · intro x y r h; dsimp only [w2] at h
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · simp [hx, hy] at h
    · simp only [dite_eq_left hx, dite_eq_right hy] at h
      split_ifs at h with ha
      · cases Option.some.inj h; exact hd_nn _ _
    · simp only [dite_eq_right hx, dite_eq_left hy] at h
      split_ifs at h with ha
      · cases Option.some.inj h; exact hd_nn _ _
    · simp [hx, hy] at h
  · intro x y ha; rw [hG2_adj] at ha; dsimp only [w2]
    rcases ha with ⟨hx, _, _, _, h⟩ | ⟨_, hy, _, _, h⟩
    · simp [hx, show ¬ y.val < n by omega, h]
    · simp [show ¬ x.val < n by omega, hy, h]
  · intro x y r h; rw [hG2_adj]; dsimp only [w2] at h
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · simp [hx, hy] at h
    · simp only [dite_eq_left hx, dite_eq_right hy] at h
      split_ifs at h with ha
      · exact Or.inl ⟨hx, by omega, hx, by omega, ha⟩
    · simp only [dite_eq_right hx, dite_eq_left hy] at h
      split_ifs at h with ha
      · exact Or.inr ⟨by omega, hy, hy, by omega, ha⟩
    · simp [hx, hy] at h
  · intro x y; unfold doubleCoverWeightM; dsimp only [w2]
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · simp [hx, hy]
    · simp only [dite_eq_left hx, dite_eq_right hy, FreeM.eval_bind, hadj]
      by_cases ha : G.Adj ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩ <;> simp [ha, hdist]
    · simp only [dite_eq_right hx, dite_eq_left hy, FreeM.eval_bind, hadj]
      by_cases ha : G.Adj ⟨y.val, hy⟩ ⟨x.val - n, by omega⟩ <;> simp [ha, hdist]
    · simp [hx, hy]

/-- Specification of `doubleCoverMatchingM`: whenever `G` has a cycle cover, returns a permutation
`σ₀ : Equiv.Perm (Fin n)` and feasible tight duals `(a,
  b)` for `2G` ready for `clampedAvgRadiiM`. -/
theorem doubleCoverMatchingM_spec {Q : Type} (inp : Q → ℝ) {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {P : SepParams} {T : SepTree (Fin n)}
    (hT : IsSepHierarchy G P T) {d : Fin n → Fin n → ℝ} (hd_nn : ∀ i j, 0 ≤ d i j)
    (adjM : Fin n → Fin n → RealM ℝ Q Bool)
    (hadj : ∀ i j, (adjM i j).eval (RealOp.honest inp) = decide (G.Adj i j))
    (distM : Fin n → Fin n → RealM ℝ Q ℝ)
    (hdist : ∀ i j, (distM i j).eval (RealOp.honest inp) = d i j)
    (hcov : ∃ σ : Equiv.Perm (Fin n), ∀ i, G.Adj i (σ i)) :
    let out := (doubleCoverMatchingM P T adjM distM).eval (RealOp.honest inp)
    ∃ σ₀ : Equiv.Perm (Fin n),
      (∀ i, vget out.1 i = σ₀ i) ∧
      IsPerfectMatching (bipartiteDoubleCoverAdj G) (permMatching σ₀) ∧
      IsFeasiblePotential (bipartiteDoubleCoverAdj G) (fun q ↦ d q.1 q.2)
        (vget out.2.1) (vget out.2.2) ∧
      (∀ e ∈ permMatching σ₀, vget out.2.1 e.1 + vget out.2.2 e.2 = d e.1 e.2) := by
  classical
  obtain ⟨hT2, hG2_adj, hBip2, hw2_symm, hw2_nn, hw2_adj, hw2_supp, hw2_eval⟩ :=
    doubleCover_graph_props inp hT hd_nn adjM hadj distM hdist
  set e := fin2Equiv n
  set G2 : SimpleGraph (Fin (2 * n)) := (bipartiteDoubleCover G).comap e.symm
  set side2 : Fin (2 * n) → Bool := fun x ↦ decide (n ≤ x.val)
  set w2 : Fin (2 * n) → Fin (2 * n) → Option ℝ := fun x y ↦
    if hx : x.val < n then
      if hy : y.val < n then none
      else if G.Adj ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩ then
        some (d ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩) else none
    else
      if hy : y.val < n then
        if G.Adj ⟨y.val, hy⟩ ⟨x.val - n, by omega⟩ then
          some (d ⟨y.val, hy⟩ ⟨x.val - n, by omega⟩) else none
      else none
  obtain ⟨hval, _, hperf_imp⟩ := sepMatchingM_spec inp hT2 hBip2 hw2_symm hw2_nn hw2_adj
    hw2_supp (doubleCoverWeightM adjM distM) hw2_eval
  have hexP : ∃ mateP, IsPerfectBipartiteMatching G2 mateP := by
    obtain ⟨σ, hσ⟩ := hcov
    let mateP : Vector (Option (Fin (2 * n))) (2 * n) := Vector.ofFn fun x ↦
      if hx : x.val < n then some ⟨n + (σ ⟨x.val, hx⟩).val, by omega⟩
      else some ⟨(σ⁻¹ ⟨x.val - n, by omega⟩).val, by omega⟩
    refine ⟨mateP, ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩, fun x ↦ ?_⟩
    · simp only [mateP, vget, Vector.getElem_ofFn] at hxy ⊢
      by_cases hx : x.val < n
      · rw [dite_eq_left hx] at hxy; cases Option.some.inj hxy
        have hny : ¬ (n + (σ ⟨x.val, hx⟩).val < n) := by omega
        rw [dite_eq_right hny]
        congr 1; ext; dsimp only
        have heq : (⟨n + (σ ⟨x.val, hx⟩).val - n, by
            have := (σ ⟨x.val, hx⟩).isLt; omega⟩ : Fin n) = σ ⟨x.val, hx⟩ :=
          Fin.ext (Nat.add_sub_cancel_left n _)
        rw [heq]; simp
      · rw [dite_eq_right hx] at hxy; cases Option.some.inj hxy
        have hy : (σ⁻¹ ⟨x.val - n, by omega⟩).val < n := (σ⁻¹ _).isLt
        rw [dite_eq_left hy]
        congr 1; ext; dsimp only
        have heq : (⟨(σ⁻¹ ⟨x.val - n, by omega⟩).val, hy⟩ : Fin n) = σ⁻¹ ⟨x.val - n, by omega⟩ :=
          Fin.ext rfl
        rw [heq]; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; omega
    · simp only [mateP, vget, Vector.getElem_ofFn] at hxy
      rw [hG2_adj]
      by_cases hx : x.val < n
      · rw [dite_eq_left hx] at hxy; cases Option.some.inj hxy
        have hlt : (σ ⟨x.val, hx⟩).val < n := (σ _).isLt
        refine Or.inl ⟨hx, by dsimp only; omega, hx, by dsimp only; omega, ?_⟩
        convert hσ ⟨x.val, hx⟩ using 1; ext; dsimp only; omega
      · rw [dite_eq_right hx] at hxy; cases Option.some.inj hxy
        refine Or.inr ⟨by omega, (σ⁻¹ _).isLt, (σ⁻¹ _).isLt, by omega, ?_⟩
        have h1 := hσ (σ⁻¹ ⟨x.val - n, by omega⟩)
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1; exact h1
    · simp only [mateP, vget, Vector.getElem_ofFn]; split_ifs <;> rfl
  obtain ⟨hperf, _⟩ := hperf_imp hexP
  set st := (sepMatchingM P.double (T.double.map e) side2
    (doubleCoverWeightM adjM distM)).eval (RealOp.honest inp)
  set initOut := (Vector.ofFn (fun i : Fin n ↦ i), Vector.replicate n (0 : ℝ),
    Vector.replicate n (0 : ℝ))
  have hout_eq : (doubleCoverMatchingM P T adjM distM).eval (RealOp.honest inp) =
      (forFinM n initOut (extractDoubleCoverStepM st)).eval (RealOp.honest inp) := by
    simp [doubleCoverMatchingM, eval_doubleSepTreeM, eval_mapSepTreeM, st, e, side2, initOut]
  set out := (doubleCoverMatchingM P T adjM distM).eval (RealOp.honest inp)
  have hout_at : ∀ i : Fin n,
      vget out.1 i = (match vget st.mate ⟨i.val, by omega⟩ with
        | some y => if h : n ≤ y.val then ⟨y.val - n, by omega⟩ else i
        | none => i) ∧
      vget out.2.1 i = vget st.dual ⟨i.val, by omega⟩ ∧
      vget out.2.2 i = vget st.dual ⟨n + i.val, by omega⟩ := by
    have hinv : ∀ i : Fin n, i.val < n →
        vget ((forFinM (Q := Q) n initOut (extractDoubleCoverStepM st)).eval
          (RealOp.honest inp)).1 i = (match vget st.mate ⟨i.val, by omega⟩ with
          | some y => if h : n ≤ y.val then ⟨y.val - n, by omega⟩ else i
          | none => i) ∧
        vget ((forFinM (Q := Q) n initOut (extractDoubleCoverStepM st)).eval
          (RealOp.honest inp)).2.1 i = vget st.dual ⟨i.val, by omega⟩ ∧
        vget ((forFinM (Q := Q) n initOut (extractDoubleCoverStepM st)).eval
          (RealOp.honest inp)).2.2 i = vget st.dual ⟨n + i.val, by omega⟩ :=
      eval_forFinM_inv (Q := Q) inp (init := initOut) (f := extractDoubleCoverStepM st)
        (P := fun k acc ↦ ∀ i : Fin n, i.val < k →
          vget acc.1 i = (match vget st.mate ⟨i.val, by omega⟩ with
            | some y => if h : n ≤ y.val then ⟨y.val - n, by omega⟩ else i
            | none => i) ∧
          vget acc.2.1 i = vget st.dual ⟨i.val, by omega⟩ ∧
          vget acc.2.2 i = vget st.dual ⟨n + i.val, by omega⟩)
        (fun _ h0 ↦ by omega)
        (fun j acc ih i hik ↦ by
          dsimp only [extractDoubleCoverStepM]; rw [FreeM.eval_pure]
          by_cases hij : i = j
          · subst hij; exact ⟨vget_vset_self _ _ _, vget_vset_self _ _ _, vget_vset_self _ _ _⟩
          · rw [vget_vset_ne _ _ (Ne.symm hij), vget_vset_ne _ _ (Ne.symm hij),
              vget_vset_ne _ _ (Ne.symm hij)]
            exact ih i (by have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); omega))
    intro i
    rw [hout_eq]
    exact hinv i i.isLt
  have hmate_left : ∀ i : Fin n,
      vget st.mate ⟨i.val, by omega⟩ = some ⟨n + (vget out.1 i).val, by omega⟩ ∧
      G.Adj i (vget out.1 i) := by
    intro i
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hperf.2 ⟨i.val, by omega⟩)
    have hadj := hperf.1.2 ⟨i.val, by omega⟩ y hy
    rw [hG2_adj] at hadj
    rcases hadj with ⟨_, hny, _, _, hG⟩ | ⟨hbad, _, _⟩
    · have h1 := (hout_at i).1
      rw [hy] at h1; dsimp only at h1; rw [dite_eq_left hny] at h1
      have hval_eq : (vget out.1 i).val = y.val - n := by rw [h1]
      have hyeq : y = ⟨n + (vget out.1 i).val, by omega⟩ := Fin.ext (by dsimp only; omega)
      refine ⟨hyeq ▸ hy, ?_⟩
      rw [h1]; exact hG
    · dsimp only at hbad; have := i.isLt; omega
  have hinj : Function.Injective (vget out.1) := by
    intro i₁ i₂ heq
    have h1 := (hmate_left i₁).1
    have h2 := (hmate_left i₂).1
    have h1' : vget st.mate ⟨i₁.val, by omega⟩ =
        some ⟨n + (vget out.1 i₂).val, by omega⟩ := by
      convert h1 using 2; exact Fin.ext (by dsimp only; rw [heq])
    have hs1 := hperf.1.1 _ _ h1'
    have hs2 := hperf.1.1 _ _ h2
    rw [hs1] at hs2
    exact Fin.ext (by simpa using congrArg Fin.val (Option.some.inj hs2))
  let σ₀ : Equiv.Perm (Fin n) := Equiv.ofBijective (vget out.1)
    ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨σ₀, fun i ↦ rfl, ?_, ?_, ?_⟩
  · refine ⟨⟨fun q hq ↦ ?_, (isPerfectMatching_permMatching σ₀).1.2⟩,
      (isPerfectMatching_permMatching σ₀).2⟩
    rw [mem_permMatching] at hq
    rw [bipartiteDoubleCoverAdj_eq_true_iff_adj, ← hq]
    exact (hmate_left q.1).2
  · intro i j hij
    rw [bipartiteDoubleCoverAdj_eq_true_iff_adj] at hij
    rw [(hout_at i).2.1, (hout_at j).2.2]
    have hw : w2 ⟨i.val, by omega⟩ ⟨n + j.val, by omega⟩ = some (d i j) := by
      dsimp only [w2]
      rw [dite_eq_left i.isLt, dite_eq_right (show ¬ (n + j.val < n) by omega)]
      have hi : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
      have hj : (⟨n + j.val - n, by have := j.isLt; omega⟩ : Fin n) = j :=
        Fin.ext (Nat.add_sub_cancel_left n _)
      rw [hi, hj, ite_eq_left hij]
    exact hval.2.1 ⟨i.val, by omega⟩ ⟨n + j.val, by omega⟩ (d i j) hw
  · intro q hq
    rw [mem_permMatching] at hq
    obtain ⟨i, j⟩ := q; dsimp only at hq ⊢; subst hq
    rw [(hout_at i).2.1, (hout_at (σ₀ i)).2.2]
    have hm := (hmate_left i).1
    have hadj := (hmate_left i).2
    have hw : w2 ⟨i.val, by omega⟩ ⟨n + (σ₀ i).val, by omega⟩ = some (d i (σ₀ i)) := by
      dsimp only [w2]
      rw [dite_eq_left i.isLt, dite_eq_right (show ¬ (n + (σ₀ i).val < n) by omega)]
      have hi : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
      have hj : (⟨n + (σ₀ i).val - n, by have := (σ₀ i).isLt; omega⟩ : Fin n) = σ₀ i :=
        Fin.ext (Nat.add_sub_cancel_left n _)
      have hadj' : G.Adj i (σ₀ i) := hadj
      rw [hi, hj, ite_eq_left hadj']
    exact hval.2.2 ⟨i.val, by omega⟩ ⟨n + (σ₀ i).val, by omega⟩ (d i (σ₀ i)) hm hw

/-- Exact `O(n^{1+c})` Real-RAM query-cost bound for `doubleCoverMatchingM`. -/
theorem doubleCoverMatchingM_cost {Q : Type} (inp : Q → ℝ) {n B : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {P : SepParams} {T : SepTree (Fin n)}
    (hT : IsSepHierarchy G P T) {d : Fin n → Fin n → ℝ} (hd_nn : ∀ i j, 0 ≤ d i j)
    (adjM : Fin n → Fin n → RealM ℝ Q Bool)
    (hadj : ∀ i j, (adjM i j).eval (RealOp.honest inp) = decide (G.Adj i j))
    (distM : Fin n → Fin n → RealM ℝ Q ℝ)
    (hdist : ∀ i j, (distM i j).eval (RealOp.honest inp) = d i j)
    (hB : ∀ i j, (adjM i j).countQueries (RealOp.honest inp) +
      (distM i j).countQueries (RealOp.honest inp) ≤ B) (hn : 1 ≤ n) :
    ((doubleCoverMatchingM P T adjM distM).countQueries (RealOp.honest inp) : ℝ) ≤
      doubleCoverMatchConst P B * (n : ℝ) ^ (1 + P.c) := by
  classical
  obtain ⟨hT2, _, hBip2, hw2_symm, hw2_nn, hw2_adj, hw2_supp, hw2_eval⟩ :=
    doubleCover_graph_props inp hT hd_nn adjM hadj distM hdist
  have hT' : IsSepHierarchyOn G P Finset.univ T := (isSepHierarchy_iff).mp hT
  have hsz : T.size = n := by simpa [Fintype.card_fin] using hT'.size_eq_card
  have hw2_B : ∀ x y, (doubleCoverWeightM adjM distM x y).countQueries (RealOp.honest inp) ≤ B := by
    intro x y; unfold doubleCoverWeightM
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · simp [hx, hy]
    · simp only [dite_eq_left hx, dite_eq_right hy, FreeM.countQueries_bind]
      have h1 := hB ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩
      cases (adjM ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩).eval (RealOp.honest inp) <;>
        simp [FreeM.countQueries_pure] <;> omega
    · simp only [dite_eq_right hx, dite_eq_left hy, FreeM.countQueries_bind]
      have h1 := hB ⟨y.val, hy⟩ ⟨x.val - n, by omega⟩
      cases (adjM ⟨y.val, hy⟩ ⟨x.val - n, by omega⟩).eval (RealOp.honest inp) <;>
        simp [FreeM.countQueries_pure] <;> omega
    · simp [hx, hy]
  have hcMatch := sepMatchingM_cost inp hT2 hBip2 hw2_symm hw2_nn hw2_adj hw2_supp
    (doubleCoverWeightM adjM distM) hw2_eval hw2_B
  unfold doubleCoverMatchingM
  simp only [FreeM.countQueries_bind, eval_doubleSepTreeM, eval_mapSepTreeM, cost_doubleSepTreeM,
    cost_mapSepTreeM, listSizeSum_double]
  set st := (sepMatchingM P.double (T.double.map (fin2Equiv n))
    (fun x : Fin (2 * n) ↦ decide (n ≤ x.val)) (doubleCoverWeightM adjM distM)).eval
      (RealOp.honest inp)
  have hcOut : (forFinM (Q := Q) n (Vector.ofFn (fun i : Fin n ↦ i), Vector.replicate n (0 : ℝ),
      Vector.replicate n (0 : ℝ)) (extractDoubleCoverStepM st)).countQueries
        (RealOp.honest inp) ≤ n := by
    simpa using cost_forFinM_le (Q := Q) inp (B := 0)
      (init := (Vector.ofFn (fun i : Fin n ↦ i), Vector.replicate n (0 : ℝ),
        Vector.replicate n (0 : ℝ)))
      (f := extractDoubleCoverStepM st) (fun _ _ ↦ by simp [extractDoubleCoverStepM])
  have hcNode := sepTree_nodeCount_le hT'
  rw [hsz] at hcNode
  have hcList : (T.listSizeSum : ℝ) ≤ 2 * P.powSumConst * (n : ℝ) ^ (1 + P.c) := by
    have h1 := sepTree_listSizeSum_le_two_powSum hT'
    have h2 := sepTree_powSum_le hT'
    rw [hsz] at h2; linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pow := nat_cast_le_rpow_one_add P.hc0.le n
  have h2n_pow : ((2 * n : ℕ) : ℝ) ^ (1 + P.double.c) =
      (2 : ℝ) ^ (1 + P.c) * (n : ℝ) ^ (1 + P.c) := by
    rw [SepParams.double_c, Nat.cast_mul, Nat.cast_ofNat,
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  rw [h2n_pow] at hcMatch
  have hcOut_r : ((forFinM (Q := Q) n (Vector.ofFn (fun i : Fin n ↦ i), Vector.replicate n (0 : ℝ),
      Vector.replicate n (0 : ℝ)) (extractDoubleCoverStepM st)).countQueries
        (RealOp.honest inp) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcOut
  have hcNode_r : (T.nodeCount : ℝ) ≤ (P.linConst 1 0 1 + 1) * (n : ℝ) ^ (1 + P.c) := by
    have hlin_nn := P.linConst_nonneg (by norm_num : (0 : ℝ) ≤ 1) le_rfl (by norm_num : (0 : ℝ) ≤ 1)
    have h1 : (T.nodeCount : ℝ) ≤ (P.linConst 1 0 1 + 1) * (n : ℝ) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hn_pow (by linarith))
  push_cast
  unfold doubleCoverMatchConst
  linarith

end DoubleCoverMatching

end Papers.arxiv_1607_02184
