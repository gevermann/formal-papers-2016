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

public import Papers.arxiv_1607_02184.LinearSSSPCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Time Multi-Source Shortest Paths on Separator Hierarchies

Combines the separator-aligned degree-`≤ 3` clone graph (`CloneGraph`, `CloneGraphSpec`),
the `K`-level nested division (`NestedDivision`), and the multi-level HKRS priority-queue
shortest-path algorithm (`LinearSSSPDef`–`LinearSSSPCost`) into a single `O(n)` Real-RAM
routine `linearSSSPOnSepTreeM` that computes exact multi-source shortest-path distances
and decodes a simple shortest tight path to the minimum-distance reachable target.

## Main definitions

* `IsTightPath`: predicate asserting that every consecutive pair `(u, v)` in a vertex list
  is an edge of `w` tight with respect to `dist` (`dist[u] + w(u, v) = dist[v]`).
* `LinearSSSPResult`: output bundle containing exact distances, minimum-distance target,
  and decoded simple tight shortest path.
* `linearSSSPOnSepTreeM`, `linearSSSPConst`: linear-time multi-source SSSP algorithm and its
  explicit `(P, B)`-only linear cost constant.

## Main results

* `linearSSSPOnSepTreeM_spec`: exactness of all distances, optimality of the selected target,
  and simplicity (`Nodup`), endpoint validity, and edge tightness of the decoded shortest path.
* `linearSSSPOnSepTreeM_cost`: unconditional `O(n)` Real-RAM query-cost bound.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Path Predicates & Linear-Time Path Decoding in `RealM` -/

section PathDecoding

variable {R Q : Type}

/-- Consecutive clone predecessor chain along valid `dist`-tightened edges of `g`. -/
@[expose] def IsPredChain {N : ℕ} (g : AdjDigraph ℝ N) (dist : Vector (Option ℝ) N) :
    List (Fin N) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
    (∃ da db wt, vget dist a = some da ∧ vget dist b = some db ∧ g.HasEdge a b wt ∧
      da + wt ≤ db) ∧ IsPredChain g dist (b :: rest)

/-- Consecutive vertex path whose every step is an exact shortest-path-tight edge of `w`. -/
@[expose] def IsTightPath {n : ℕ} (w : Fin n → Fin n → Option ℝ) (dist : Vector (Option ℝ) n) :
    List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
    (∃ da db wt, vget dist a = some da ∧ vget dist b = some db ∧ w a b = some wt ∧
      da + wt = db) ∧ IsTightPath w dist (b :: rest)

/-- Trace predecessor pointers backward in the clone graph for at most `fuel` steps. -/
def traceClonePredM {N : ℕ} (isSource : Vector Bool N) (pred : Vector (Option (Fin N)) N) :
    ℕ → Fin N → List (Fin N) → RealM R Q (List (Fin N))
  | 0, cur, acc => pure (cur :: acc)
  | fuel + 1, cur, acc => do
    let _ ← rStep
    if vget isSource cur then pure (cur :: acc)
    else match vget pred cur with
      | none => pure (cur :: acc)
      | some prev => traceClonePredM isSource pred fuel prev (cur :: acc)

/-- Collapse consecutive duplicate vertices produced by 0-weight clone-to-clone links. -/
def collapseDupM {n : ℕ} : List (Fin n) → RealM R Q (List (Fin n))
  | [] => pure []
  | [x] => pure [x]
  | x :: y :: rest => do
    let _ ← rStep
    if x = y then collapseDupM (y :: rest)
    else do
      let tl ← collapseDupM (y :: rest)
      pure (x :: tl)

/-- Pop a stack of vertices until `x` reaches the top, clearing `inStk` flags along the way. -/
def popUntilM {n : ℕ} (x : Fin n) :
    List (Fin n) → Vector Bool n → RealM R Q (List (Fin n) × Vector Bool n)
  | [], inStk => pure ([], inStk)
  | y :: ys, inStk => do
    let _ ← rStep
    if y = x then pure (y :: ys, inStk)
    else popUntilM x ys (vset inStk y false)

/-- Linear-time cycle shortcutting turning any walk into a simple (`Nodup`) path with identical
endpoints and a subsequence of tight edges. -/
def shortcutWalkAuxM {n : ℕ} :
    List (Fin n) → List (Fin n) → Vector Bool n → RealM R Q (List (Fin n))
  | [], stk, _ => pure stk.reverse
  | x :: xs, stk, inStk => do
    let _ ← rStep
    if vget inStk x then do
      let (stk', inStk') ← popUntilM x stk inStk
      shortcutWalkAuxM xs stk' inStk'
    else
      shortcutWalkAuxM xs (x :: stk) (vset inStk x true)

/-- Decode a simple shortest path in `origDigraph w` from a source to `t` via clone predecessors. -/
def decodeClonePathM {n N : ℕ} (cloneSt : CloneBuildState R n N) (cloneIsSrc : Vector Bool N)
    (pred : Vector (Option (Fin N)) N) (t : Fin n) : RealM R Q (List (Fin n)) :=
  match vget cloneSt.lastClone t with
  | none => pure []
  | some ct => do
    let cs ← traceClonePredM cloneIsSrc pred N ct []
    let ws ← collapseDupM (cs.map (vget cloneSt.origVert))
    shortcutWalkAuxM ws [] (Vector.replicate n false)

end PathDecoding

section PathDecodingProofs

variable {Q : Type} (inp : Q → ℝ)

private theorem cost_traceClonePredM {N : ℕ} (isSource : Vector Bool N)
    (pred : Vector (Option (Fin N)) N) :
    ∀ (fuel : ℕ) (cur : Fin N) (acc : List (Fin N)),
      (traceClonePredM (R := ℝ) (Q := Q) isSource pred fuel cur acc).countQueries
        (RealOp.honest inp) ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro _ _; simp [traceClonePredM]
  | succ fuel ih =>
    intro cur acc
    simp only [traceClonePredM, FreeM.countQueries_bind, cost_rStep]
    by_cases hs : vget isSource cur = true
    · rw [ite_eq_left hs, FreeM.countQueries_pure]; omega
    · rw [ite_eq_right hs]
      cases hpr : vget pred cur with
      | none => rw [FreeM.countQueries_pure]; omega
      | some prev =>
        dsimp only
        have h := ih prev (cur :: acc)
        omega

private theorem length_eval_traceClonePredM {N : ℕ} (isSource : Vector Bool N)
    (pred : Vector (Option (Fin N)) N) :
    ∀ (fuel : ℕ) (cur : Fin N) (acc : List (Fin N)),
      ((traceClonePredM (R := ℝ) (Q := Q) isSource pred fuel cur acc).eval
        (RealOp.honest inp)).length ≤ fuel + 1 + acc.length := by
  intro fuel
  induction fuel with
  | zero => intro _ _; simp [traceClonePredM]
  | succ fuel ih =>
    intro cur acc
    simp only [traceClonePredM, FreeM.eval_bind]
    by_cases hs : vget isSource cur = true
    · rw [ite_eq_left hs, FreeM.eval_pure]; simp
    · rw [ite_eq_right hs]
      cases hpr : vget pred cur with
      | none => rw [FreeM.eval_pure]; simp
      | some prev =>
        dsimp only
        have h := ih prev (cur :: acc)
        simp only [List.length_cons] at h
        omega

private theorem cost_collapseDupM {n : ℕ} :
    ∀ (L : List (Fin n)),
      (collapseDupM (R := ℝ) (Q := Q) L).countQueries (RealOp.honest inp) ≤ L.length := by
  intro L
  induction L with
  | nil => simp [collapseDupM]
  | cons x rest ih =>
    cases rest with
    | nil => simp [collapseDupM]
    | cons y tl =>
      simp only [collapseDupM, FreeM.countQueries_bind, cost_rStep, List.length_cons]
      by_cases hxy : x = y
      · rw [ite_eq_left hxy]; simp only [List.length_cons] at ih; omega
      · rw [ite_eq_right hxy, FreeM.countQueries_bind, FreeM.countQueries_pure]
        simp only [List.length_cons] at ih; omega

private theorem length_eval_collapseDupM {n : ℕ} :
    ∀ (L : List (Fin n)),
      ((collapseDupM (R := ℝ) (Q := Q) L).eval (RealOp.honest inp)).length ≤ L.length := by
  intro L
  induction L with
  | nil => simp [collapseDupM]
  | cons x rest ih =>
    cases rest with
    | nil => simp [collapseDupM]
    | cons y tl =>
      simp only [collapseDupM, FreeM.eval_bind, List.length_cons]
      by_cases hxy : x = y
      · rw [ite_eq_left hxy]; simp only [List.length_cons] at ih; omega
      · rw [ite_eq_right hxy, FreeM.eval_bind, FreeM.eval_pure, List.length_cons]
        simp only [List.length_cons] at ih; omega

private theorem cost_popUntilM {n : ℕ} (x : Fin n) :
    ∀ (stk : List (Fin n)) (inStk : Vector Bool n),
      (popUntilM (R := ℝ) (Q := Q) x stk inStk).countQueries (RealOp.honest inp) +
        ((popUntilM (R := ℝ) (Q := Q) x stk inStk).eval (RealOp.honest inp)).1.length ≤
      1 + stk.length := by
  intro stk
  induction stk with
  | nil => intro inStk; simp [popUntilM]
  | cons y ys ih =>
    intro inStk
    simp only [popUntilM, FreeM.countQueries_bind, cost_rStep, FreeM.eval_bind, List.length_cons]
    by_cases hyx : y = x
    · rw [ite_eq_left hyx, FreeM.countQueries_pure, FreeM.eval_pure]; simp
    · rw [ite_eq_right hyx]
      have h := ih (vset inStk y false)
      omega

private theorem cost_shortcutWalkAuxM {n : ℕ} :
    ∀ (xs stk : List (Fin n)) (inStk : Vector Bool n),
      (shortcutWalkAuxM (R := ℝ) (Q := Q) xs stk inStk).countQueries (RealOp.honest inp) ≤
        2 * xs.length + stk.length := by
  intro xs
  induction xs with
  | nil => intro stk _; simp [shortcutWalkAuxM]
  | cons x rest ih =>
    intro stk inStk
    simp only [shortcutWalkAuxM, FreeM.countQueries_bind, cost_rStep, List.length_cons]
    by_cases hmem : vget inStk x = true
    · rw [ite_eq_left hmem, FreeM.countQueries_bind]
      have hpop := cost_popUntilM inp x stk inStk
      set p := (popUntilM (R := ℝ) (Q := Q) x stk inStk).eval (RealOp.honest inp)
      change (popUntilM (R := ℝ) (Q := Q) x stk inStk).countQueries (RealOp.honest inp) +
        p.1.length ≤ 1 + stk.length at hpop
      have hrec := ih p.1 p.2
      omega
    · rw [ite_eq_right hmem]
      have hrec := ih (x :: stk) (vset inStk x true)
      simp only [List.length_cons] at hrec
      omega

private theorem cost_decodeClonePathM {n N : ℕ} (cloneSt : CloneBuildState ℝ n N)
    (cloneIsSrc : Vector Bool N) (pred : Vector (Option (Fin N)) N) (t : Fin n) :
    (decodeClonePathM (Q := Q) cloneSt cloneIsSrc pred t).countQueries (RealOp.honest inp) ≤
      4 * N + 3 := by
  unfold decodeClonePathM
  cases vget cloneSt.lastClone t with
  | none => simp
  | some ct =>
    rw [FreeM.countQueries_bind, FreeM.countQueries_bind]
    have h1 := cost_traceClonePredM inp cloneIsSrc pred N ct []
    have hlen1 := length_eval_traceClonePredM inp cloneIsSrc pred N ct []
    set cs := (traceClonePredM (R := ℝ) (Q := Q) cloneIsSrc pred N ct []).eval (RealOp.honest inp)
    change cs.length ≤ N + 1 + ([] : List (Fin N)).length at hlen1
    simp only [List.length_nil, add_zero] at hlen1
    have h2 := cost_collapseDupM inp (cs.map (vget cloneSt.origVert))
    simp only [List.length_map] at h2
    have hlen2 := length_eval_collapseDupM inp (cs.map (vget cloneSt.origVert))
    set ws := (collapseDupM (R := ℝ) (Q := Q) (cs.map (vget cloneSt.origVert))).eval
      (RealOp.honest inp)
    change ws.length ≤ (cs.map (vget cloneSt.origVert)).length at hlen2
    simp only [List.length_map] at hlen2
    have h3 := cost_shortcutWalkAuxM inp ws [] (Vector.replicate n false)
    simp only [List.length_nil, add_zero] at h3
    omega

private theorem eval_traceClonePredM {N : ℕ} {g : AdjDigraph ℝ N} {isSource : Vector Bool N}
    {dist : Vector (Option ℝ) N} {pred : Vector (Option (Fin N)) N} {active : Vector Bool N}
    (hdv : DistValid g isSource dist pred active)
    {ct : Fin N} {dt : ℝ} (hdt : vget dist ct = some dt) :
    let cs := (traceClonePredM (R := ℝ) (Q := Q) isSource pred N ct []).eval (RealOp.honest inp)
    (∃ c0, cs.head? = some c0 ∧ vget isSource c0 = true) ∧
    cs.getLast? = some ct ∧
    IsPredChain g dist cs := by
  classical
  obtain ⟨ts, hts⟩ := hdv.pred_acyclic
  let smaller (x : Fin N) (dx : ℝ) : Finset (Fin N) :=
    Finset.univ.filter fun y : Fin N ↦
      ∃ dy, vget dist y = some dy ∧ (dy < dx ∨ (dy = dx ∧ ts y < ts x))
  have haux : ∀ k fuel (cur : Fin N) (dcur : ℝ) (acc : List (Fin N)),
      vget dist cur = some dcur →
      (smaller cur dcur).card ≤ k →
      k ≤ fuel →
      IsPredChain g dist (cur :: acc) →
      let res := (traceClonePredM (R := ℝ) (Q := Q) isSource pred fuel cur acc).eval
        (RealOp.honest inp)
      (∃ c0, res.head? = some c0 ∧ vget isSource c0 = true) ∧
      res.getLast? = (cur :: acc).getLast? ∧
      IsPredChain g dist res := by
    intro k
    induction k with
    | zero =>
      intro fuel cur dcur acc hcur hcard hkf hch
      have hsrc : vget isSource cur = true := by
        rcases hts cur dcur hcur with hs | ⟨u, du, _, _, hdu, _, _, hord⟩
        · exact hs
        · exfalso
          have hu : u ∈ smaller cur dcur :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, du, hdu, hord⟩
          have hpos : 0 < (smaller cur dcur).card := Finset.card_pos.mpr ⟨u, hu⟩
          omega
      cases fuel with
      | zero =>
        dsimp only [traceClonePredM]
        rw [FreeM.eval_pure]
        exact ⟨⟨cur, rfl, hsrc⟩, rfl, hch⟩
      | succ fuel =>
        dsimp only [traceClonePredM]
        rw [FreeM.eval_bind, ite_eq_left hsrc, FreeM.eval_pure]
        exact ⟨⟨cur, rfl, hsrc⟩, rfl, hch⟩
    | succ k ih =>
      intro fuel cur dcur acc hcur hcard hkf hch
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [traceClonePredM, FreeM.eval_bind]
        by_cases hsrc : vget isSource cur = true
        · rw [ite_eq_left hsrc, FreeM.eval_pure]
          exact ⟨⟨cur, rfl, hsrc⟩, rfl, hch⟩
        · rw [ite_eq_right hsrc]
          rcases hts cur dcur hcur with hs | ⟨u, du, wt, hpr, hdu, he, hle, hord⟩
          · exact absurd hs hsrc
          · rw [hpr]
            have hss : smaller u du ⊂ smaller cur dcur := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
              · obtain ⟨dy, hdy, hlt⟩ := (Finset.mem_filter.mp hy).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, dy, hdy, ?_⟩
                rcases hlt with h1 | ⟨rfl, h2⟩
                · rcases hord with h3 | ⟨rfl, _⟩
                  · exact Or.inl (h1.trans h3)
                  · exact Or.inl h1
                · rcases hord with h3 | ⟨rfl, h4⟩
                  · exact Or.inl h3
                  · exact Or.inr ⟨rfl, h2.trans h4⟩
              · have hu_in : u ∈ smaller cur dcur :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ u, du, hdu, hord⟩
                rw [← heq] at hu_in
                obtain ⟨du', hdu', hself⟩ := (Finset.mem_filter.mp hu_in).2
                rw [hdu] at hdu'; cases hdu'
                rcases hself with hlt | ⟨_, hlt⟩
                · exact lt_irrefl du hlt
                · exact lt_irrefl (ts u) hlt
            have hcard_u : (smaller u du).card ≤ k := by
              have := Finset.card_lt_card hss; omega
            have hch' : IsPredChain g dist (u :: cur :: acc) :=
              ⟨⟨du, dcur, wt, hdu, hcur, he, hle⟩, hch⟩
            obtain ⟨h1, h2, h3⟩ := ih fuel u du (cur :: acc) hdu hcard_u (by omega) hch'
            refine ⟨h1, ?_, h3⟩
            rw [h2]; simp
  have hltN : (smaller ct dt).card < N := by
    have hss : smaller ct dt ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
      have hct : ct ∈ smaller ct dt := by rw [heq]; exact Finset.mem_univ ct
      obtain ⟨dt', hdt', hself⟩ := (Finset.mem_filter.mp hct).2
      rw [hdt] at hdt'; cases hdt'
      rcases hself with hlt | ⟨_, hlt⟩
      · exact lt_irrefl dt hlt
      · exact lt_irrefl (ts ct) hlt
    simpa [Fintype.card_fin] using Finset.card_lt_card hss
  exact haux (smaller ct dt).card N ct dt [] hdt le_rfl (by omega) trivial

private theorem eval_collapseDupM {n N : ℕ}
    {w : Fin n → Fin n → Option ℝ}
    {cloneSt : CloneBuildState ℝ n N}
    (hEdgeSound : ∀ a b d, cloneSt.graph.HasEdge a b d →
      (d = 0 ∧ vget cloneSt.origVert a = vget cloneSt.origVert b) ∨
        w (vget cloneSt.origVert a) (vget cloneSt.origVert b) = some d)
    {origDist : Vector (Option ℝ) n} {cloneDist : Vector (Option ℝ) N}
    (hdist_match : ∀ x : Fin N, vget cloneDist x = vget origDist (vget cloneSt.origVert x))
    (hdist_tri : ∀ u v du dv wt, vget origDist u = some du → vget origDist v = some dv →
      w u v = some wt → dv ≤ du + wt) :
    ∀ cs : List (Fin N), IsPredChain cloneSt.graph cloneDist cs →
      let ws := (collapseDupM (R := ℝ) (Q := Q) (cs.map (vget cloneSt.origVert))).eval
        (RealOp.honest inp)
      ws.head? = cs.head?.map (vget cloneSt.origVert) ∧
      ws.getLast? = cs.getLast?.map (vget cloneSt.origVert) ∧
      IsTightPath w origDist ws := by
  intro cs
  induction cs with
  | nil => intro _; simp [collapseDupM, IsTightPath]
  | cons a rest ih =>
    cases rest with
    | nil => intro _; simp [collapseDupM, IsTightPath]
    | cons b tl =>
      rintro ⟨⟨da, db, wt, hda, hdb, he, hle⟩, hch_rest⟩
      obtain ⟨hhead, hlast, htight⟩ := ih hch_rest
      simp only [List.map_cons] at hhead hlast htight
      simp only [List.map_cons, collapseDupM, FreeM.eval_bind]
      by_cases hab : vget cloneSt.origVert a = vget cloneSt.origVert b
      · rw [ite_eq_left hab]
        refine ⟨?_, ?_, htight⟩
        · rw [hhead]; simp [hab]
        · rw [hlast]; simp
      · rw [ite_eq_right hab, FreeM.eval_bind, FreeM.eval_pure]
        rcases hEdgeSound a b wt he with ⟨_, hsame⟩ | hwav
        · exact absurd hsame hab
        · rw [hdist_match a] at hda
          rw [hdist_match b] at hdb
          have hge := hdist_tri _ _ da db wt hda hdb hwav
          have heq : da + wt = db := le_antisymm hle hge
          set wsRest := (collapseDupM (R := ℝ) (Q := Q)
            (vget cloneSt.origVert b :: tl.map (vget cloneSt.origVert))).eval (RealOp.honest inp)
          have hwsRest_cons : ∃ rest', wsRest = vget cloneSt.origVert b :: rest' := by
            cases hws : wsRest with
            | nil => rw [hws] at hhead; simp at hhead
            | cons x xs =>
              rw [hws] at hhead
              simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
              exact ⟨xs, by rw [hhead]⟩
          obtain ⟨rest', hrest'⟩ := hwsRest_cons
          rw [hrest']
          refine ⟨rfl, ?_, ⟨⟨da, db, wt, hda, hdb, hwav, heq⟩, hrest' ▸ htight⟩⟩
          rw [List.getLast?_cons_cons, ← hrest', hlast]
          simp

private theorem isTightPath_append_singleton {n : ℕ} {w : Fin n → Fin n → Option ℝ}
    {dist : Vector (Option ℝ) n} {L : List (Fin n)} {x : Fin n}
    (hL : IsTightPath w dist L)
    (hlink : ∀ u, L.getLast? = some u →
      ∃ du dx wt, vget dist u = some du ∧ vget dist x = some dx ∧ w u x = some wt ∧ du + wt = dx) :
    IsTightPath w dist (L ++ [x]) := by
  induction L with
  | nil => simp [IsTightPath]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IsTightPath]
      exact ⟨hlink a rfl, trivial⟩
    | cons b tl =>
      simp only [List.cons_append, IsTightPath] at hL ⊢
      refine ⟨hL.1, ih hL.2 fun u hu ↦ hlink u ?_⟩
      simpa using hu

private theorem isTightPath_prefix {n : ℕ} {w : Fin n → Fin n → Option ℝ}
    {dist : Vector (Option ℝ) n} :
    ∀ {L1 L2 : List (Fin n)}, IsTightPath w dist (L1 ++ L2) → IsTightPath w dist L1 := by
  intro L1
  induction L1 with
  | nil => intro _ _; trivial
  | cons a rest ih =>
    cases rest with
    | nil => intro _ _; trivial
    | cons b tl =>
      intro L2 h
      simp only [List.cons_append, IsTightPath] at h ⊢
      exact ⟨h.1, ih h.2⟩

private theorem eval_popUntilM {n : ℕ} (x : Fin n) :
    ∀ (stk : List (Fin n)) (inStk : Vector Bool n),
      stk.Nodup →
      (∀ v, vget inStk v = true ↔ v ∈ stk) →
      x ∈ stk →
      let p := (popUntilM (R := ℝ) (Q := Q) x stk inStk).eval (RealOp.honest inp)
      ∃ pref, stk = pref ++ p.1 ∧ p.1.head? = some x ∧ p.1.Nodup ∧
        (∀ v, vget p.2 v = true ↔ v ∈ p.1) := by
  intro stk
  induction stk with
  | nil => intro _ _ _ hmem; cases hmem
  | cons y ys ih =>
    intro inStk hnd hinv hmem
    simp only [popUntilM, FreeM.eval_bind]
    by_cases hyx : y = x
    · rw [ite_eq_left hyx, FreeM.eval_pure]
      exact ⟨[], rfl, by simp [hyx], hnd, hinv⟩
    · rw [ite_eq_right hyx]
      have hnd_ys : ys.Nodup := (List.nodup_cons.mp hnd).2
      have hy_not_ys : y ∉ ys := (List.nodup_cons.mp hnd).1
      have hmem_ys : x ∈ ys := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hyx
        · exact h
      have hinv' : ∀ v, vget (vset inStk y false) v = true ↔ v ∈ ys := by
        intro v
        by_cases hvy : v = y
        · subst hvy; rw [vget_vset_self]; simp [hy_not_ys]
        · rw [vget_vset_ne _ _ (Ne.symm hvy), hinv v, List.mem_cons]
          exact ⟨fun h ↦ h.resolve_left hvy, Or.inr⟩
      obtain ⟨pref, hstk, hhd, hnd', hinvp⟩ := ih (vset inStk y false) hnd_ys hinv' hmem_ys
      exact ⟨y :: pref, by rw [List.cons_append]; exact congrArg (y :: ·) hstk, hhd, hnd', hinvp⟩

private theorem eval_shortcutWalkAuxM {n : ℕ} {w : Fin n → Fin n → Option ℝ}
    {dist : Vector (Option ℝ) n} :
    ∀ (xs stk : List (Fin n)) (inStk : Vector Bool n),
      stk.Nodup →
      (∀ v, vget inStk v = true ↔ v ∈ stk) →
      IsTightPath w dist stk.reverse →
      IsTightPath w dist xs →
      (∀ u x, stk.head? = some u → xs.head? = some x →
        ∃ du dx wt, vget dist u = some du ∧ vget dist x = some dx ∧ w u x = some wt ∧
          du + wt = dx) →
      let out := (shortcutWalkAuxM (R := ℝ) (Q := Q) xs stk inStk).eval (RealOp.honest inp)
      out.Nodup ∧
      IsTightPath w dist out ∧
      out.head? = (stk.reverse ++ xs).head? ∧
      out.getLast? = (stk.reverse ++ xs).getLast? := by
  intro xs
  induction xs with
  | nil =>
    intro stk inStk hnd _ htight _ _
    dsimp only [shortcutWalkAuxM]
    rw [FreeM.eval_pure, List.append_nil]
    exact ⟨List.nodup_reverse.mpr hnd, htight, rfl, rfl⟩
  | cons x rest ih =>
    intro stk inStk hnd hinv htight_stk htight_xs hlink
    simp only [shortcutWalkAuxM, FreeM.eval_bind]
    have htight_rest : IsTightPath w dist rest := by
      cases rest with
      | nil => trivial
      | cons y tl => exact htight_xs.2
    have hlink_next : ∀ y, rest.head? = some y →
        ∃ dx dy wt, vget dist x = some dx ∧ vget dist y = some dy ∧ w x y = some wt ∧
          dx + wt = dy := by
      intro y hy
      cases rest with
      | nil => cases hy
      | cons y' tl =>
        simp only [List.head?_cons, Option.some.injEq] at hy; subst hy; exact htight_xs.1
    by_cases hmem : vget inStk x = true
    · rw [ite_eq_left hmem, FreeM.eval_bind]
      have hx_in : x ∈ stk := (hinv x).mp hmem
      obtain ⟨pref, hstk_eq, hhd', hnd', hinv'⟩ := eval_popUntilM inp x stk inStk hnd hinv hx_in
      set p := (popUntilM (R := ℝ) (Q := Q) x stk inStk).eval (RealOp.honest inp)
      have htight_p : IsTightPath w dist p.1.reverse := by
        rw [hstk_eq, List.reverse_append] at htight_stk
        exact isTightPath_prefix htight_stk
      have hp_ne : p.1 ≠ [] := by intro h; rw [h] at hhd'; cases hhd'
      have hhd_rev : p.1.reverse.head? = stk.reverse.head? := by
        rw [hstk_eq, List.reverse_append, List.head?_append_of_ne_nil _ (by simp [hp_ne])]
      obtain ⟨hnd_out, htight_out, hhd_out, hlast_out⟩ :=
        ih p.1 p.2 hnd' hinv' htight_p htight_rest (fun u y hu hy ↦ by
          rw [hhd'] at hu; cases hu; exact hlink_next y hy)
      refine ⟨hnd_out, htight_out, ?_, ?_⟩
      · rw [hhd_out]
        have hpr_ne : p.1.reverse ≠ [] := by simp [hp_ne]
        have hstk_ne : stk.reverse ≠ [] := by
          intro h; rw [List.reverse_eq_nil_iff] at h; rw [h] at hx_in; cases hx_in
        rw [List.head?_append_of_ne_nil _ hpr_ne, List.head?_append_of_ne_nil _ hstk_ne, hhd_rev]
      · rw [hlast_out]
        cases rest with
        | nil =>
          simp only [List.append_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, List.getLast?_reverse, hhd']
        | cons y tl =>
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_cons_cons]
    · rw [ite_eq_right hmem]
      have hx_not : x ∉ stk := fun h ↦ hmem ((hinv x).mpr h)
      have hnd' : (x :: stk).Nodup := List.nodup_cons.mpr ⟨hx_not, hnd⟩
      have hinv' : ∀ v, vget (vset inStk x true) v = true ↔ v ∈ x :: stk := by
        intro v
        by_cases hvx : v = x
        · subst hvx; simp [vget_vset_self]
        · rw [vget_vset_ne _ _ (Ne.symm hvx), hinv v, List.mem_cons]
          exact ⟨Or.inr, fun h ↦ h.resolve_left hvx⟩
      have htight' : IsTightPath w dist (x :: stk).reverse := by
        rw [List.reverse_cons]
        exact isTightPath_append_singleton htight_stk fun u hu ↦
          hlink u x (by simpa [List.getLast?_reverse] using hu) rfl
      obtain ⟨hnd_out, htight_out, hhd_out, hlast_out⟩ :=
        ih (x :: stk) (vset inStk x true) hnd' hinv' htight' htight_rest (fun u y hu hy ↦ by
          simp only [List.head?_cons, Option.some.injEq] at hu; subst hu; exact hlink_next y hy)
      refine ⟨hnd_out, htight_out, ?_, ?_⟩
      · rw [hhd_out, List.reverse_cons, List.append_assoc, List.singleton_append]
      · rw [hlast_out, List.reverse_cons, List.append_assoc, List.singleton_append]

end PathDecodingProofs

/-! ### Top-Level Linear-Time Multi-Source SSSP on Separator Hierarchies -/

section TopLevelSSSP

variable {R Q : Type}

/-- Result returned by `linearSSSPOnSepTreeM`: exact shortest-path distances to every vertex,
the minimum-distance reachable target (if any), and a decoded simple tight shortest path. -/
structure LinearSSSPResult (R : Type) (n : ℕ) where
  /-- Exact shortest-path distance (or `none` if unreachable) from the source set to each vertex. -/
  dist : Vector (Option R) n
  /-- Minimum-distance reachable target vertex together with its distance, if any exists. -/
  bestTarget : Option (Fin n × R)
  /-- Decoded simple tight shortest path from a source to `bestTarget` (empty if unreachable). -/
  bestPath : List (Fin n)

/-- Build the clone-level source mask from the original-graph source mask `isSource`. -/
def buildCloneSourcesM {n N : ℕ} (lastClone : Vector (Option (Fin N)) n)
    (isSource : Vector Bool n) : RealM R Q (Vector Bool N) :=
  forFinM n (Vector.replicate N false) fun u acc ↦
    if vget isSource u then
      match vget lastClone u with
      | none => pure acc
      | some c => pure (vset acc c true)
    else pure acc

/-- Read original-graph distances from clone distances at each vertex's `lastClone`. -/
def extractOrigDistM {n N : ℕ} (lastClone : Vector (Option (Fin N)) n)
    (cloneDist : Vector (Option R) N) : RealM R Q (Vector (Option R) n) :=
  forFinM n (Vector.replicate n none) fun u acc ↦
    match vget lastClone u with
    | none => pure acc
    | some c => pure (vset acc u (vget cloneDist c))

/-- Find the minimum-distance reachable vertex satisfying `isTarget`. -/
def findBestTargetM {n : ℕ} (isTarget : Vector Bool n) (dist : Vector (Option R) n) :
    RealM R Q (Option (Fin n × R)) :=
  forFinM n none fun v best ↦
    if vget isTarget v then
      match vget dist v with
      | none => pure best
      | some dv =>
        match best with
        | none => pure (some (v, dv))
        | some (_, db) => do
          let lt ← rLt dv db
          pure (if lt then some (v, dv) else best)
    else pure best

/-- Helper decoding the shortest path for `best` (when reachable) and packaging the SSSP result. -/
def ssspBranchM {n N : ℕ} (cloneSt : CloneBuildState R n N) (cloneIsSrc : Vector Bool N)
    (pred : Vector (Option (Fin N)) N) (origDist : Vector (Option R) n)
    (best : Option (Fin n × R)) : RealM R Q (LinearSSSPResult R n) :=
  match best with
  | none => pure { dist := origDist, bestTarget := none, bestPath := [] }
  | some (t, dt) => do
    let path ← decodeClonePathM cloneSt cloneIsSrc pred t
    pure { dist := origDist, bestTarget := some (t, dt), bestPath := path }

/-- Linear-time multi-source shortest-path algorithm on any graph `G` equipped with a separator
hierarchy `T : SepTree (Fin n)` (`O(n)` Real-RAM queries). -/
noncomputable def linearSSSPOnSepTreeM {n : ℕ} (hn : 0 < n) (P : SepParams) (T : SepTree (Fin n))
    (hNpos : 0 < T.cloneCount) (wM : Fin n → Fin n → RealM R Q (Option R))
    (isSource isTarget : Vector Bool n) : RealM R Q (LinearSSSPResult R n) := do
  let cloneSt ← buildCloneGraphM hn wM T
  let H ← buildRegionHierarchyM P T hNpos
  if hN0 : H.numRegions 0 = T.cloneCount then
    if hTop : H.numRegions ⟨H.K, Nat.lt_succ_self _⟩ = 1 then do
      let cloneIsSrc ← buildCloneSourcesM cloneSt.lastClone isSource
      let stF ← hkrsSSSPM cloneSt.graph H hN0 hTop cloneIsSrc (T.cloneCount + 1)
      let origDist ← extractOrigDistM cloneSt.lastClone stF.dist
      let best ← findBestTargetM isTarget origDist
      ssspBranchM cloneSt cloneIsSrc stF.pred origDist best
    else
      pure { dist := Vector.replicate n none, bestTarget := none, bestPath := [] }
  else
    pure { dist := Vector.replicate n none, bestTarget := none, bestPath := [] }

/-- Explicit linear-time cost constant for `linearSSSPOnSepTreeM`, depending only on `(P, B)`. -/
noncomputable def linearSSSPConst (P : SepParams) (B : ℕ) : ℝ :=
  (P.linConst 1 0 1 + 2 * P.linConst 0 P.α 0 +
      (2 + ((B : ℝ) + 1) * (P.p₀ : ℝ)) * P.linConst 1 0 0 + 2) +
    hkrsBuildConst P +
    hkrsRunConst P (hkrsDivConst P) (hkrsRegConst P) * (P.cloneConst + 2) +
    4 * P.cloneConst + 7

end TopLevelSSSP

section TopLevelProofs

variable {Q : Type} (inp : Q → ℝ)

private theorem eval_buildCloneSourcesM {n : ℕ} {G : SimpleGraph (Fin n)}
    {w : Fin n → Fin n → Option ℝ} {T : SepTree (Fin n)}
    {cloneSt : CloneBuildState ℝ n T.cloneCount} (_hspec : CloneGraphSpec G w T cloneSt)
    (isSource : Vector Bool n) (x : Fin T.cloneCount) :
    vget ((buildCloneSourcesM (R := ℝ) (Q := Q) cloneSt.lastClone isSource).eval
        (RealOp.honest inp)) x = true ↔
      ∃ u : Fin n, vget isSource u = true ∧ vget cloneSt.lastClone u = some x := by
  have hinv : ∀ y : Fin T.cloneCount,
      vget ((buildCloneSourcesM (R := ℝ) (Q := Q) cloneSt.lastClone isSource).eval
        (RealOp.honest inp)) y = true ↔
      ∃ u : Fin n, u.val < n ∧ vget isSource u = true ∧ vget cloneSt.lastClone u = some y := by
    unfold buildCloneSourcesM
    refine eval_forFinM_inv (Q := Q) inp (P := fun k acc ↦ ∀ y : Fin T.cloneCount,
      vget acc y = true ↔ ∃ u : Fin n, u.val < k ∧ vget isSource u = true ∧
        vget cloneSt.lastClone u = some y) (fun y ↦ by simp) (fun i acc ih y ↦ ?_)
    by_cases hsi : vget isSource i = true
    · rw [ite_eq_left hsi]
      cases hlc : vget cloneSt.lastClone i with
      | none =>
        rw [FreeM.eval_pure, ih y]
        constructor
        · rintro ⟨u, hlt, hu, hcu⟩; exact ⟨u, by omega, hu, hcu⟩
        · rintro ⟨u, hlt, hu, hcu⟩
          have hne : u ≠ i := fun h ↦ by subst h; rw [hlc] at hcu; cases hcu
          exact ⟨u, by have : u.val ≠ i.val := fun h ↦ hne (Fin.ext h); omega, hu, hcu⟩
      | some c =>
        rw [FreeM.eval_pure]
        by_cases hyc : y = c
        · subst hyc; rw [vget_vset_self]
          exact ⟨fun _ ↦ ⟨i, by omega, hsi, hlc⟩, fun _ ↦ rfl⟩
        · rw [vget_vset_ne _ _ (Ne.symm hyc), ih y]
          constructor
          · rintro ⟨u, hlt, hu, hcu⟩; exact ⟨u, by omega, hu, hcu⟩
          · rintro ⟨u, hlt, hu, hcu⟩
            have hne : u ≠ i := fun h ↦ by
              subst h; rw [hlc] at hcu; cases hcu; exact hyc rfl
            exact ⟨u, by have : u.val ≠ i.val := fun h ↦ hne (Fin.ext h); omega, hu, hcu⟩
    · rw [ite_eq_right hsi, FreeM.eval_pure, ih y]
      constructor
      · rintro ⟨u, hlt, hu, hcu⟩; exact ⟨u, by omega, hu, hcu⟩
      · rintro ⟨u, hlt, hu, hcu⟩
        have hne : u ≠ i := fun h ↦ by subst h; exact hsi hu
        exact ⟨u, by have : u.val ≠ i.val := fun h ↦ hne (Fin.ext h); omega, hu, hcu⟩
  rw [hinv x]
  constructor
  · rintro ⟨u, _, hu, hcu⟩; exact ⟨u, hu, hcu⟩
  · rintro ⟨u, hu, hcu⟩; exact ⟨u, u.isLt, hu, hcu⟩

private theorem eval_extractOrigDistM {n N : ℕ} (lastClone : Vector (Option (Fin N)) n)
    (cloneDist : Vector (Option ℝ) N) (u : Fin n) :
    vget ((extractOrigDistM (Q := Q) lastClone cloneDist).eval (RealOp.honest inp)) u =
      match vget lastClone u with
      | none => none
      | some c => vget cloneDist c := by
  unfold extractOrigDistM
  have hinv := eval_forFinM_inv (Q := Q) inp (n := n)
    (init := Vector.replicate n none)
    (f := fun i acc ↦
      match vget lastClone i with
      | none => pure acc
      | some c => pure (vset acc i (vget cloneDist c)))
    (P := fun k acc ↦ ∀ v : Fin n,
      vget acc v = if v.val < k then
        match vget lastClone v with | none => none | some c => vget cloneDist c
      else none)
    (fun v ↦ by simp)
    (fun i acc ih v ↦ by
      cases hlc : vget lastClone i with
      | none =>
        rw [FreeM.eval_pure, ih v]
        by_cases hvi : v = i
        · subst hvi; simp [hlc]
        · have hne : v.val ≠ i.val := fun h ↦ hvi (Fin.ext h)
          by_cases hlt : v.val < i.val
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      | some c =>
        rw [FreeM.eval_pure]
        by_cases hvi : v = i
        · subst hvi; rw [vget_vset_self, ite_eq_left (by omega), hlc]
        · rw [vget_vset_ne _ _ (Ne.symm hvi), ih v]
          have hne : v.val ≠ i.val := fun h ↦ hvi (Fin.ext h)
          by_cases hlt : v.val < i.val
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)])
  simpa [u.isLt] using hinv u

private theorem eval_findBestTargetM {n : ℕ} (isTarget : Vector Bool n)
    (dist : Vector (Option ℝ) n) :
    let best := (findBestTargetM (Q := Q) isTarget dist).eval (RealOp.honest inp)
    (best = none ↔ ∀ v : Fin n, vget isTarget v = true → vget dist v = none) ∧
    (∀ t dt, best = some (t, dt) →
      vget isTarget t = true ∧ vget dist t = some dt ∧
      ∀ v dv, vget isTarget v = true → vget dist v = some dv → dt ≤ dv) := by
  have hinv :
      let best := (findBestTargetM (Q := Q) isTarget dist).eval (RealOp.honest inp)
      (best = none ↔ ∀ v : Fin n, v.val < n → vget isTarget v = true → vget dist v = none) ∧
      (∀ t dt, best = some (t, dt) →
        t.val < n ∧ vget isTarget t = true ∧ vget dist t = some dt ∧
        ∀ v dv, v.val < n → vget isTarget v = true → vget dist v = some dv → dt ≤ dv) := by
    unfold findBestTargetM
    refine eval_forFinM_inv (Q := Q) inp
      (P := fun k best ↦
        (best = none ↔ ∀ v : Fin n, v.val < k → vget isTarget v = true → vget dist v = none) ∧
        (∀ t dt, best = some (t, dt) →
          t.val < k ∧ vget isTarget t = true ∧ vget dist t = some dt ∧
          ∀ v dv, v.val < k → vget isTarget v = true → vget dist v = some dv → dt ≤ dv))
      ⟨⟨fun _ _ hv _ ↦ by omega, fun _ ↦ rfl⟩, fun _ _ h ↦ by cases h⟩
      (fun i best ih ↦ ?_)
    rcases ih with ⟨ihNone, ihSome⟩
    by_cases ht : vget isTarget i = true
    · rw [ite_eq_left ht]
      cases hdi : vget dist i with
      | none =>
        rw [FreeM.eval_pure]
        refine ⟨⟨fun h v hv htv ↦ ?_, fun h ↦ ihNone.mpr fun v hv htv ↦ h v (by omega) htv⟩,
          fun t dt h ↦ ?_⟩
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hlt | heq
          · exact ihNone.mp h v hlt htv
          · have : v = i := Fin.ext heq; subst this; exact hdi
        · obtain ⟨htk, hti, htd, hmin⟩ := ihSome t dt h
          refine ⟨by omega, hti, htd, fun v dv hv htv hdv ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hlt | heq
          · exact hmin v dv hlt htv hdv
          · have : v = i := Fin.ext heq; subst this; rw [hdi] at hdv; cases hdv
      | some di =>
        cases hbest : best with
        | none =>
          rw [FreeM.eval_pure]
          refine ⟨⟨fun h ↦ (by cases h), fun h ↦ (by
              have := h i (by omega) ht; rw [hdi] at this; cases this)⟩,
            fun t dt h ↦ ?_⟩
          cases h
          refine ⟨by omega, ht, hdi, fun v dv hv htv hdv ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hlt | heq
          · have := ihNone.mp hbest v hlt htv; rw [hdv] at this; cases this
          · have : v = i := Fin.ext heq; subst this; rw [hdi] at hdv; cases hdv; exact le_rfl
        | some p =>
          rcases p with ⟨b, db⟩
          rw [FreeM.eval_bind, eval_rLt, FreeM.eval_pure]
          obtain ⟨hbk, hbt, hbd, hbmin⟩ := ihSome b db hbest
          by_cases hlt : di < db
          · simp only [decide_eq_true_eq, hlt, ite_true]
            refine ⟨⟨fun h ↦ (by cases h), fun h ↦ (by
                have := h i (by omega) ht; rw [hdi] at this; cases this)⟩,
              fun t dt h ↦ ?_⟩
            cases h
            refine ⟨by omega, ht, hdi, fun v dv hv htv hdv ↦ ?_⟩
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hvk | heq
            · exact le_trans hlt.le (hbmin v dv hvk htv hdv)
            · have : v = i := Fin.ext heq; subst this; rw [hdi] at hdv; cases hdv; exact le_rfl
          · simp only [decide_eq_true_eq, hlt, ite_false]
            refine ⟨⟨fun h ↦ (by cases h), fun h ↦ (by
                have := h i (by omega) ht; rw [hdi] at this; cases this)⟩,
              fun t dt h ↦ ?_⟩
            cases h
            refine ⟨by omega, hbt, hbd, fun v dv hv htv hdv ↦ ?_⟩
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hvk | heq
            · exact hbmin v dv hvk htv hdv
            · have : v = i := Fin.ext heq; subst this
              rw [hdi] at hdv; cases hdv; exact not_lt.mp hlt
    · rw [ite_eq_right ht, FreeM.eval_pure]
      refine ⟨⟨fun h v hv htv ↦ ?_, fun h ↦ ihNone.mpr fun v hv htv ↦ h v (by omega) htv⟩,
        fun t dt h ↦ ?_⟩
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hlt | heq
        · exact ihNone.mp h v hlt htv
        · have : v = i := Fin.ext heq; subst this; exact absurd htv ht
      · obtain ⟨htk, hti, htd, hmin⟩ := ihSome t dt h
        refine ⟨by omega, hti, htd, fun v dv hv htv hdv ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hlt | heq
        · exact hmin v dv hlt htv hdv
        · have : v = i := Fin.ext heq; subst this; exact absurd htv ht
  refine ⟨⟨fun h v htv ↦ hinv.1.mp h v v.isLt htv, fun h ↦ hinv.1.mpr fun v _ htv ↦ h v htv⟩,
    fun t dt h ↦ ?_⟩
  obtain ⟨_, h1, h2, h3⟩ := hinv.2 t dt h
  exact ⟨h1, h2, fun v dv htv hdv ↦ h3 v dv v.isLt htv hdv⟩

private theorem cost_buildCloneSourcesM {n N : ℕ} (lastClone : Vector (Option (Fin N)) n)
    (isSource : Vector Bool n) :
    (buildCloneSourcesM (R := ℝ) (Q := Q) lastClone isSource).countQueries (RealOp.honest inp) ≤
      n := by
  unfold buildCloneSourcesM
  have h := cost_forFinM_le (Q := Q) inp (n := n) (init := Vector.replicate N false)
    (f := fun u acc ↦
      if vget isSource u then
        match vget lastClone u with
        | none => pure acc
        | some c => pure (vset acc c true)
      else pure acc) (B := 0) (fun u acc ↦ by
        split_ifs
        · cases vget lastClone u <;> simp
        · simp)
  simpa using h

private theorem cost_extractOrigDistM {n N : ℕ} (lastClone : Vector (Option (Fin N)) n)
    (cloneDist : Vector (Option ℝ) N) :
    (extractOrigDistM (Q := Q) lastClone cloneDist).countQueries (RealOp.honest inp) ≤ n := by
  unfold extractOrigDistM
  have h := cost_forFinM_le (Q := Q) inp (n := n) (init := Vector.replicate n none)
    (f := fun u acc ↦
      match vget lastClone u with
      | none => pure acc
      | some c => pure (vset acc u (vget cloneDist c))) (B := 0)
    (fun u acc ↦ by cases vget lastClone u <;> simp)
  simpa using h

private theorem cost_findBestTargetM {n : ℕ} (isTarget : Vector Bool n)
    (dist : Vector (Option ℝ) n) :
    (findBestTargetM (Q := Q) isTarget dist).countQueries (RealOp.honest inp) ≤ 2 * n := by
  unfold findBestTargetM
  refine (cost_forFinM_le (Q := Q) inp (B := 1) (fun v best ↦ ?_)).trans (by omega)
  split_ifs
  · cases vget dist v with
    | none => simp
    | some dv =>
      cases best with
      | none => simp
      | some p => simp [cost_rLt]
  · simp

private theorem eval_ssspBranchM_none {n N : ℕ} (cloneSt : CloneBuildState ℝ n N)
    (cloneIsSrc : Vector Bool N) (pred : Vector (Option (Fin N)) N)
    (origDist : Vector (Option ℝ) n) :
    (ssspBranchM (Q := Q) cloneSt cloneIsSrc pred origDist none).eval (RealOp.honest inp) =
      { dist := origDist, bestTarget := none, bestPath := [] } := by
  simp [ssspBranchM]

private theorem eval_ssspBranchM_some {n N : ℕ} (cloneSt : CloneBuildState ℝ n N)
    (cloneIsSrc : Vector Bool N) (pred : Vector (Option (Fin N)) N)
    (origDist : Vector (Option ℝ) n) (t : Fin n) (dt : ℝ) :
    (ssspBranchM (Q := Q) cloneSt cloneIsSrc pred origDist (some (t, dt))).eval
        (RealOp.honest inp) =
      { dist := origDist
        bestTarget := some (t, dt)
        bestPath := (decodeClonePathM (Q := Q) cloneSt cloneIsSrc pred t).eval
          (RealOp.honest inp) } := by
  simp [ssspBranchM]

private theorem cost_ssspBranchM {n N : ℕ} (cloneSt : CloneBuildState ℝ n N)
    (cloneIsSrc : Vector Bool N) (pred : Vector (Option (Fin N)) N)
    (origDist : Vector (Option ℝ) n) (b : Option (Fin n × ℝ)) :
    (ssspBranchM (Q := Q) cloneSt cloneIsSrc pred origDist b).countQueries (RealOp.honest inp) ≤
      4 * N + 3 := by
  cases b with
  | none => simp [ssspBranchM]
  | some p =>
    simp only [ssspBranchM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    exact cost_decodeClonePathM inp cloneSt cloneIsSrc pred p.1

/-- Exact specification of `linearSSSPOnSepTreeM`: exact multi-source shortest-path distances,
minimum-distance reachable target, and a simple (`Nodup`) shortest tight path from a source. -/
theorem linearSSSPOnSepTreeM_spec {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} {P : SepParams}
    {T : SepTree (Fin n)} (hT : IsSepHierarchy G P T) (hNpos : 0 < T.cloneCount)
    {w : Fin n → Fin n → Option ℝ} (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v)
    (hw_nonneg : ∀ u v d, w u v = some d → 0 ≤ d)
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    (isSource isTarget : Vector Bool n) :
    let res := (linearSSSPOnSepTreeM (Q := Q) hn P T hNpos wM isSource isTarget).eval
      (RealOp.honest inp)
    (∀ v : Fin n, optToEReal (vget res.dist v) =
      digraphDist (origDigraph w) (maskSources isSource) v) ∧
    (res.bestTarget = none ↔ ∀ v : Fin n, vget isTarget v = true → vget res.dist v = none) ∧
    (∀ t dt, res.bestTarget = some (t, dt) →
      vget isTarget t = true ∧
      vget res.dist t = some dt ∧
      (∀ v dv, vget isTarget v = true → vget res.dist v = some dv → dt ≤ dv) ∧
      res.bestPath.Nodup ∧
      (∃ s, vget isSource s = true ∧ res.bestPath.head? = some s) ∧
      res.bestPath.getLast? = some t ∧
      IsTightPath w res.dist res.bestPath) := by
  classical
  have hspec := buildCloneGraphM_spec inp hn hT wM hw_eval hw_nonneg
  set cloneSt := (buildCloneGraphM hn wM T).eval (RealOp.honest inp)
  have hV := buildRegionHierarchyM_valid (Q := Q) inp hn hT hspec
  set H := (buildRegionHierarchyM (R := ℝ) (Q := Q) P T hNpos).eval (RealOp.honest inp)
  have hN0 : H.numRegions 0 = T.cloneCount := hV.numRegions_zero
  have hTop : H.numRegions ⟨H.K, Nat.lt_succ_self _⟩ = 1 := hV.numRegions_top
  set cloneIsSrc := (buildCloneSourcesM (R := ℝ) (Q := Q) cloneSt.lastClone isSource).eval
    (RealOp.honest inp)
  have hcloneDist_eq : ∀ x : Fin T.cloneCount,
      digraphDist cloneSt.graph (maskSources cloneIsSrc) x =
        digraphDist (origDigraph w) (maskSources isSource) (vget cloneSt.origVert x) := by
    intro x
    apply le_antisymm
    · apply le_digraphDist
      intro u q hu
      obtain ⟨sc, hsc_eq, hsc_ov⟩ := hspec.lastClone_exists u
      obtain ⟨p, hp⟩ := walk_orig_to_clone hw_supp hspec q hsc_ov rfl
      rw [← hp]
      have hsc_src : maskSources cloneIsSrc sc :=
        (eval_buildCloneSourcesM inp hspec isSource sc).mpr ⟨u, hu, hsc_eq⟩
      exact digraphDist_le_weight hsc_src p
    · apply le_digraphDist
      intro sc p hsc_src
      obtain ⟨u, hu, hsc_eq⟩ := (eval_buildCloneSourcesM inp hspec isSource sc).mp hsc_src
      obtain ⟨c', hc'_eq, hc'_ov⟩ := hspec.lastClone_exists u
      rw [hsc_eq] at hc'_eq; cases hc'_eq
      obtain ⟨q, hq⟩ := walk_clone_to_orig hspec p
      rw [← hq]
      exact digraphDist_le_weight (hc'_ov.symm ▸ hu) q
  obtain ⟨hdvF, _, hexactF, _⟩ := hkrsSSSPM_correct (Q := Q) inp hspec.nonneg_weights hV cloneIsSrc
  set stF := (hkrsSSSPM (R := ℝ) (Q := Q) cloneSt.graph H hN0 hTop cloneIsSrc
    (T.cloneCount + 1)).eval (RealOp.honest inp)
  set origDist := (extractOrigDistM (Q := Q) cloneSt.lastClone stF.dist).eval (RealOp.honest inp)
  have horig_eq : ∀ v : Fin n,
      optToEReal (vget origDist v) = digraphDist (origDigraph w) (maskSources isSource) v := by
    intro v
    obtain ⟨c, hlc, hov⟩ := hspec.lastClone_exists v
    have hget : vget origDist v = vget stF.dist c := by
      rw [eval_extractOrigDistM inp cloneSt.lastClone stF.dist v, hlc]
    rw [hget, hexactF c, hcloneDist_eq c, hov]
  have hdist_match : ∀ x : Fin T.cloneCount,
      vget stF.dist x = vget origDist (vget cloneSt.origVert x) := by
    intro x
    have hE : optToEReal (vget stF.dist x) =
      optToEReal (vget origDist (vget cloneSt.origVert x)) := by
      rw [hexactF x, hcloneDist_eq x, horig_eq]
    cases h1 : vget stF.dist x <;> cases h2 : vget origDist (vget cloneSt.origVert x) <;>
      rw [h1, h2] at hE
    · simp only [optToEReal_none, optToEReal_some] at hE; exact absurd hE (EReal.coe_ne_top _).symm
    · simp only [optToEReal_none, optToEReal_some] at hE; exact absurd hE (EReal.coe_ne_top _)
    · simp only [optToEReal_some, EReal.coe_eq_coe_iff] at hE; rw [hE]
  have hdist_tri : ∀ u v du dv wt, vget origDist u = some du → vget origDist v = some dv →
      w u v = some wt → dv ≤ du + wt := by
    intro u v du dv wt hdu hdv hwav
    have htri := digraphDist_le_add (g := origDigraph w) (sources := maskSources isSource)
      ((hasEdge_origDigraph w u v wt).mpr hwav)
    rw [← horig_eq u, ← horig_eq v, hdu, hdv, optToEReal_some, optToEReal_some,
      ← EReal.coe_add] at htri
    exact_mod_cast htri
  obtain ⟨hbest_none, hbest_some⟩ := eval_findBestTargetM inp isTarget origDist
  set best := (findBestTargetM (Q := Q) isTarget origDist).eval (RealOp.honest inp)
  have hres_eq : (linearSSSPOnSepTreeM (Q := Q) hn P T hNpos wM isSource isTarget).eval
      (RealOp.honest inp) =
      (ssspBranchM (Q := Q) cloneSt cloneIsSrc stF.pred origDist best).eval
        (RealOp.honest inp) := by
    unfold linearSSSPOnSepTreeM
    rw [FreeM.eval_bind, FreeM.eval_bind]
    have hN0' : ((buildRegionHierarchyM (R := ℝ) (Q := Q) P T hNpos).eval
        (RealOp.honest inp)).numRegions 0 = T.cloneCount := hN0
    have hTop' : ((buildRegionHierarchyM (R := ℝ) (Q := Q) P T hNpos).eval
        (RealOp.honest inp)).numRegions ⟨H.K, Nat.lt_succ_self _⟩ = 1 := hTop
    rw [dite_eq_left hN0', dite_eq_left hTop', FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind,
      FreeM.eval_bind]
  dsimp only
  rw [hres_eq]
  rcases Option.eq_none_or_eq_some best with hbest | ⟨⟨t0, dt0⟩, hbest⟩
  · rw [hbest, eval_ssspBranchM_none]
    refine ⟨horig_eq, ⟨fun _ ↦ hbest_none.mp hbest, fun _ ↦ rfl⟩, fun _ _ h ↦ by cases h⟩
  · rw [hbest, eval_ssspBranchM_some]
    refine ⟨horig_eq, ⟨fun h ↦ (by cases h), fun h ↦ (by
        have := hbest_none.mpr h; rw [hbest] at this; cases this)⟩, fun t dt ht ↦ ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl⟩
    obtain ⟨ht_tgt, ht_dist, ht_min⟩ := hbest_some t0 dt0 hbest
    obtain ⟨ct, hlc_t, hov_t⟩ := hspec.lastClone_exists t0
    have hct_dist : vget stF.dist ct = some dt0 := by
      rw [hdist_match ct, hov_t, ht_dist]
    dsimp only
    unfold decodeClonePathM
    rw [hlc_t, FreeM.eval_bind, FreeM.eval_bind]
    obtain ⟨⟨c0, hcs_hd, hc0_src⟩, hcs_last, hcs_chain⟩ := eval_traceClonePredM inp hdvF hct_dist
    set cs := (traceClonePredM (R := ℝ) (Q := Q) cloneIsSrc stF.pred T.cloneCount ct []).eval
      (RealOp.honest inp)
    obtain ⟨hws_hd, hws_last, hws_tight⟩ :=
      eval_collapseDupM inp hspec.edge_sound hdist_match hdist_tri cs hcs_chain
    set ws := (collapseDupM (R := ℝ) (Q := Q) (cs.map (vget cloneSt.origVert))).eval
      (RealOp.honest inp)
    obtain ⟨hnd, htight, hhd, hlast⟩ := eval_shortcutWalkAuxM inp ws [] (Vector.replicate n false)
      List.nodup_nil (fun _ ↦ by simp) trivial hws_tight (fun _ _ h _ ↦ by cases h)
    simp only [List.reverse_nil, List.nil_append] at hhd hlast
    obtain ⟨s, hs_src, hslc⟩ := (eval_buildCloneSourcesM inp hspec isSource c0).mp hc0_src
    obtain ⟨c0', hc0'_lc, hc0'_ov⟩ := hspec.lastClone_exists s
    rw [hslc] at hc0'_lc; cases hc0'_lc
    refine ⟨ht_tgt, ht_dist, ht_min, hnd, ⟨s, hs_src, ?_⟩, ?_, htight⟩
    · rw [hhd, hws_hd, hcs_hd, Option.map_some, hc0'_ov]
    · rw [hlast, hws_last, hcs_last, Option.map_some, hov_t]

/-- Unconditional `O(n)` Real-RAM query-cost bound for `linearSSSPOnSepTreeM`. -/
theorem linearSSSPOnSepTreeM_cost {n B : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} {P : SepParams}
    {T : SepTree (Fin n)} (hT : IsSepHierarchy G P T) (hNpos : 0 < T.cloneCount)
    {w : Fin n → Fin n → Option ℝ} (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v)
    (hw_nonneg : ∀ u v d, w u v = some d → 0 ≤ d)
    (hwB : ∀ u v, (wM u v).countQueries (RealOp.honest inp) ≤ B)
    (isSource isTarget : Vector Bool n) :
    ((linearSSSPOnSepTreeM (Q := Q) hn P T hNpos wM isSource isTarget).countQueries
        (RealOp.honest inp) : ℝ) ≤
      linearSSSPConst P B * (n : ℝ) := by
  classical
  have hT' : IsSepHierarchyOn G P Finset.univ T := (isSepHierarchy_iff).mp hT
  have hsz : T.size = n := by rw [hT'.size_eq_card, Finset.card_univ, Fintype.card_fin]
  have hcl : (T.cloneCount : ℝ) ≤ P.cloneConst * (n : ℝ) := by
    have := cloneCount_le hT'; rwa [hsz] at this
  have hspec := buildCloneGraphM_spec inp hn hT wM hw_eval hw_nonneg
  set cloneSt := (buildCloneGraphM hn wM T).eval (RealOp.honest inp)
  have hV := buildRegionHierarchyM_valid (Q := Q) inp hn hT hspec
  set H := (buildRegionHierarchyM (R := ℝ) (Q := Q) P T hNpos).eval (RealOp.honest inp)
  have hN0 : H.numRegions 0 = T.cloneCount := hV.numRegions_zero
  have hTop : H.numRegions ⟨H.K, Nat.lt_succ_self _⟩ = 1 := hV.numRegions_top
  set cloneIsSrc := (buildCloneSourcesM (R := ℝ) (Q := Q) cloneSt.lastClone isSource).eval
    (RealOp.honest inp)
  set stF := (hkrsSSSPM (R := ℝ) (Q := Q) cloneSt.graph H hN0 hTop cloneIsSrc
    (T.cloneCount + 1)).eval (RealOp.honest inp)
  set origDist := (extractOrigDistM (Q := Q) cloneSt.lastClone stF.dist).eval (RealOp.honest inp)
  set best := (findBestTargetM (Q := Q) isTarget origDist).eval (RealOp.honest inp)
  have hcost_eq :
      (linearSSSPOnSepTreeM (Q := Q) hn P T hNpos wM isSource isTarget).countQueries
        (RealOp.honest inp) =
      (buildCloneGraphM hn wM T).countQueries (RealOp.honest inp) +
      ((buildRegionHierarchyM (R := ℝ) (Q := Q) P T hNpos).countQueries (RealOp.honest inp) +
      ((buildCloneSourcesM (R := ℝ) (Q := Q) cloneSt.lastClone isSource).countQueries
          (RealOp.honest inp) +
      ((hkrsSSSPM (R := ℝ) (Q := Q) cloneSt.graph H hN0 hTop cloneIsSrc
          (T.cloneCount + 1)).countQueries (RealOp.honest inp) +
      ((extractOrigDistM (Q := Q) cloneSt.lastClone stF.dist).countQueries (RealOp.honest inp) +
      ((findBestTargetM (Q := Q) isTarget origDist).countQueries (RealOp.honest inp) +
      (ssspBranchM (Q := Q) cloneSt cloneIsSrc stF.pred origDist best).countQueries
        (RealOp.honest inp)))))) := by
    unfold linearSSSPOnSepTreeM
    rw [FreeM.countQueries_bind, FreeM.countQueries_bind]
    congr 1; congr 1
    have hN0' : ((buildRegionHierarchyM (R := ℝ) (Q := Q) P T hNpos).eval
        (RealOp.honest inp)).numRegions 0 = T.cloneCount := hN0
    have hTop' : ((buildRegionHierarchyM (R := ℝ) (Q := Q) P T hNpos).eval
        (RealOp.honest inp)).numRegions ⟨H.K, Nat.lt_succ_self _⟩ = 1 := hTop
    rw [dite_eq_left hN0', dite_eq_left hTop', FreeM.countQueries_bind, FreeM.countQueries_bind,
      FreeM.countQueries_bind, FreeM.countQueries_bind]
  rw [hcost_eq]
  have hc1 := buildCloneGraphM_cost inp hn hT wM hwB
  have hc2 : ((buildRegionHierarchyM (R := ℝ) (Q := Q) P T hNpos).countQueries
      (RealOp.honest inp) : ℝ) ≤ hkrsBuildConst P * (n : ℝ) :=
    buildRegionHierarchyM_cost (Q := Q) inp hn hT
  have hc3 : ((buildCloneSourcesM (R := ℝ) (Q := Q) cloneSt.lastClone isSource).countQueries
      (RealOp.honest inp) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast cost_buildCloneSourcesM inp cloneSt.lastClone isSource
  have hc4 : ((hkrsSSSPM (R := ℝ) (Q := Q) cloneSt.graph H hN0 hTop cloneIsSrc
      (T.cloneCount + 1)).countQueries (RealOp.honest inp) : ℝ) ≤
      hkrsRunConst P (hkrsDivConst P) (hkrsRegConst P) * ((T.cloneCount : ℝ) + (n : ℝ) + 1) :=
    hkrsSSSPM_cost (Q := Q) inp hspec.nonneg_weights
      (fun x ↦ (hspec.deg_le_three x).1) (fun y ↦ (hspec.deg_le_three y).2) hV cloneIsSrc
  have hc5 : ((extractOrigDistM (Q := Q) cloneSt.lastClone stF.dist).countQueries
      (RealOp.honest inp) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast cost_extractOrigDistM inp cloneSt.lastClone stF.dist
  have hc6 : ((findBestTargetM (Q := Q) isTarget origDist).countQueries
      (RealOp.honest inp) : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast cost_findBestTargetM inp isTarget origDist
  have hc7 : ((ssspBranchM (Q := Q) cloneSt cloneIsSrc stF.pred origDist best).countQueries
      (RealOp.honest inp) : ℝ) ≤ 4 * (T.cloneCount : ℝ) + 3 := by
    exact_mod_cast cost_ssspBranchM inp cloneSt cloneIsSrc stF.pred origDist best
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrun_nn : 0 ≤ hkrsRunConst P (hkrsDivConst P) (hkrsRegConst P) := by
    have hnn : (0 : ℝ) ≤ ((hkrsSSSPM (R := ℝ) (Q := Q) cloneSt.graph H hN0 hTop cloneIsSrc
        (T.cloneCount + 1)).countQueries (RealOp.honest inp) : ℝ) := Nat.cast_nonneg _
    have hpos : (0 : ℝ) < (T.cloneCount : ℝ) + (n : ℝ) + 1 := by positivity
    nlinarith
  have hc4' : hkrsRunConst P (hkrsDivConst P) (hkrsRegConst P) *
        ((T.cloneCount : ℝ) + (n : ℝ) + 1) ≤
      hkrsRunConst P (hkrsDivConst P) (hkrsRegConst P) * (P.cloneConst + 2) * (n : ℝ) := by
    have hsum : (T.cloneCount : ℝ) + (n : ℝ) + 1 ≤ (P.cloneConst + 2) * (n : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left hsum hrun_nn
    linarith
  unfold linearSSSPConst
  push_cast
  linarith

end TopLevelProofs

end Papers.arxiv_1607_02184
