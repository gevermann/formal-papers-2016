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

public import CslibFrontier.Algorithms.Lean.MaxFlow.HopcroftKarp
public import CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching
public import Papers.arxiv_1607_02184.RealRAM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Valued `O(n^3)` Hungarian Algorithm in `RealM`

Provides a strongly-polynomial `O(n^3)` real-valued Hungarian algorithm `hungarianRealM` in the
polymorphic Real-RAM computation monad `RealM R Q`, adapting the alternating-tree / column-slack
architecture of `CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian` to arbitrary real cost oracles
with `O(n)` predecessor-pointer path augmentation.

## Main definitions

* `RHgExecState`: executable Real-RAM state of one Hungarian phase.
* `hungarianRealM`: strongly-polynomial `O(n^3)` real-valued Hungarian algorithm returning a
  minimum-cost perfect matching (as a mate table) and feasible tight dual potentials `(y, z)`.

## Main results

* `hungarianRealM_correct`: optimality of the returned matching and feasibility/tightness of duals.
* `hungarianRealM_cost`: exact `O(n^3)` Real-RAM query/step bound.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow Finset

/-! ### Pure Real-Valued Hungarian Specification -/

section RealHungarianPure

variable {n : ℕ}

private noncomputable def rhgRowMinAux (c : Fin n × Fin n → ℝ) (u : Fin n) :
    (k : ℕ) → k ≤ n → ℝ
  | 0, _ => c (u, u)
  | k + 1, hk => min (rhgRowMinAux c u k (Nat.le_of_succ_le hk)) (c (u, ⟨k, hk⟩))

private noncomputable def rhgRowMin (c : Fin n × Fin n → ℝ) (u : Fin n) : ℝ :=
  rhgRowMinAux c u n le_rfl

private noncomputable def rhgRed (c : Fin n × Fin n → ℝ) (y z : Vector ℝ n) (u v : Fin n) : ℝ :=
  c (u, v) - vget y u - vget z v

private structure RHgState (n : ℕ) where
  y : Vector ℝ n
  z : Vector ℝ n
  mate : Vector (Option (Fin n)) n
  used : Vector Bool n
  tree : Vector Bool n
  minv : Vector ℝ n
  path : Vector (List (Fin n × Fin n)) n
  pred : Vector (Fin n × Option (Fin n)) n

private def reconstructPred : ℕ → Vector (Fin n × Option (Fin n)) n → Fin n →
    List (Fin n × Fin n)
  | 0, _, _ => []
  | fuel + 1, pred, j =>
    match vget pred j with
    | (i, none) => [(i, j)]
    | (i, some j') => (i, j) :: reconstructPred fuel pred j'

private def rhgApplyEdges (mate : Vector (Option (Fin n)) n) (es : List (Fin n × Fin n)) :
    Vector (Option (Fin n)) n :=
  es.foldl (fun mt e ↦ vset mt e.2 (some e.1)) mate

private noncomputable def rhgArgminStep (s : RHgState n) (b : Option (Fin n)) (j : Fin n) :
    Option (Fin n) :=
  if vget s.used j then b
  else match b with
    | none => some j
    | some k => if vget s.minv j < vget s.minv k then some j else some k

private noncomputable def rhgArgminAux (s : RHgState n) : (k : ℕ) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk => rhgArgminStep s (rhgArgminAux s k (Nat.le_of_succ_le hk)) ⟨k, hk⟩

private noncomputable def rhgArgmin (s : RHgState n) : Option (Fin n) :=
  rhgArgminAux s n le_rfl

private noncomputable def rhgDual (s : RHgState n) (δ : ℝ) : RHgState n :=
  { s with
    y := Vector.ofFn fun i ↦ if vget s.tree i then vget s.y i + δ else vget s.y i
    z := Vector.ofFn fun j ↦ if vget s.used j then vget s.z j - δ else vget s.z j
    minv := Vector.ofFn fun j ↦ if vget s.used j then vget s.minv j else vget s.minv j - δ }

private noncomputable def rhgRelax (s : RHgState n) (c : Fin n × Fin n → ℝ) (i j₁ : Fin n) :
    RHgState n :=
  { s with
    minv := Vector.ofFn fun j ↦
      if vget s.used j then vget s.minv j else min (vget s.minv j) (rhgRed c s.y s.z i j)
    path := Vector.ofFn fun j ↦
      if !vget s.used j && decide (rhgRed c s.y s.z i j < vget s.minv j) then
        (i, j) :: vget s.path j₁
      else vget s.path j
    pred := Vector.ofFn fun j ↦
      if !vget s.used j && decide (rhgRed c s.y s.z i j < vget s.minv j) then
        (i, some j₁)
      else vget s.pred j }

private noncomputable def rhgInit (c : Fin n × Fin n → ℝ) (y z : Vector ℝ n)
    (mate : Vector (Option (Fin n)) n) (r : Fin n) : RHgState n :=
  ⟨y, z, mate, Vector.replicate n false, Vector.ofFn fun i ↦ decide (i = r),
    Vector.ofFn fun j ↦ rhgRed c y z r j, Vector.ofFn fun j ↦ [(r, j)],
    Vector.replicate n (r, none)⟩

private noncomputable def rhgExtend (c : Fin n × Fin n → ℝ) (s : RHgState n) (j₁ i₀ : Fin n) :
    RHgState n :=
  rhgRelax { s with used := vset s.used j₁ true, tree := vset s.tree i₀ true } c i₀ j₁

private noncomputable def rhgLoop (c : Fin n × Fin n → ℝ) : ℕ → RHgState n → RHgState n
  | 0, s => s
  | fuel + 1, s =>
    match rhgArgmin s with
    | none => s
    | some j₁ =>
      let s := rhgDual s (vget s.minv j₁)
      match vget s.mate j₁ with
      | none => { s with mate := rhgApplyEdges s.mate (vget s.path j₁) }
      | some i₀ => rhgLoop c fuel (rhgExtend c s j₁ i₀)

private noncomputable def rhgPhase (c : Fin n × Fin n → ℝ) (y z : Vector ℝ n)
    (mate : Vector (Option (Fin n)) n) (r : Fin n) : RHgState n :=
  rhgLoop c n (rhgInit c y z mate r)

private noncomputable def rhgRowsAux (c : Fin n × Fin n → ℝ) :
    (k : ℕ) → k ≤ n → RHgState n → RHgState n
  | 0, _, s => s
  | k + 1, hk, s =>
    let prev := rhgRowsAux c k (Nat.le_of_succ_le hk) s
    rhgPhase c prev.y prev.z prev.mate ⟨k, hk⟩

private noncomputable def rhgStartState (c : Fin n × Fin n → ℝ) (r0 : Fin n) : RHgState n :=
  ⟨Vector.ofFn (rhgRowMin c), Vector.replicate n 0, Vector.replicate n none,
    Vector.replicate n false, Vector.replicate n false, Vector.replicate n 0,
    Vector.replicate n [], Vector.replicate n (r0, none)⟩

private theorem rhgRowMinAux_le (c : Fin n × Fin n → ℝ) (u : Fin n) :
    ∀ k (hk : k ≤ n), rhgRowMinAux c u k hk ≤ c (u, u) ∧
      ∀ j : Fin n, j.val < k → rhgRowMinAux c u k hk ≤ c (u, j) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨le_rfl, fun j hj ↦ by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨h0, hall⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨(min_le_left _ _).trans h0, fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact (min_le_left _ _).trans (hall j hlt)
    · have hjEq : j = ⟨k, hk⟩ := Fin.ext heq
      rw [hjEq]; exact min_le_right _ _

private theorem rhgRowMin_le (c : Fin n × Fin n → ℝ) (u v : Fin n) :
    rhgRowMin c u ≤ c (u, v) :=
  (rhgRowMinAux_le c u n le_rfl).2 v v.2

private theorem rhgArgminAux_spec (s : RHgState n) :
    ∀ k (hk : k ≤ n),
      (rhgArgminAux s k hk = none → ∀ j : Fin n, j.val < k → vget s.used j = true) ∧
      (∀ m, rhgArgminAux s k hk = some m → vget s.used m = false ∧
        ∀ j : Fin n, j.val < k → vget s.used j = false → vget s.minv m ≤ vget s.minv j) := by
  classical
  intro k
  induction k with
  | zero => intro _; exact ⟨fun _ j hj ↦ by omega, fun _ h ↦ nomatch h⟩
  | succ k ih =>
    intro hk
    obtain ⟨hnone, hsome⟩ := ih (Nat.le_of_succ_le hk)
    simp only [rhgArgminAux, rhgArgminStep]
    set x : Fin n := ⟨k, hk⟩
    by_cases hx : vget s.used x = true
    · simp only [hx, ↓reduceIte]
      refine ⟨fun hb j hj ↦ ?_, fun m hm ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hnone hb j hlt
        · exact (Fin.ext heq : j = x) ▸ hx
      · obtain ⟨hm1, hm2⟩ := hsome m hm
        refine ⟨hm1, fun j hj hju ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hm2 j hlt hju
        · exact (Bool.false_ne_true (((Fin.ext heq : j = x) ▸ hju).symm.trans hx)).elim
    · have hx' : vget s.used x = false := Bool.eq_false_iff.mpr hx
      simp only [hx', Bool.false_eq_true, ↓reduceIte]
      cases hprev : rhgArgminAux s k (Nat.le_of_succ_le hk) with
      | none =>
        refine ⟨(fun h ↦ nomatch h), fun m hm ↦ ?_⟩
        cases hm
        refine ⟨hx', fun j hj hju ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact (Bool.false_ne_true (hju.symm.trans (hnone hprev j hlt))).elim
        · have hjx : j = x := Fin.ext heq; rw [hjx]
      | some m₀ =>
        obtain ⟨hm1, hm2⟩ := hsome m₀ hprev
        dsimp only
        split_ifs with hlt
        · refine ⟨(fun h ↦ nomatch h), fun m hm ↦ ?_⟩
          cases hm
          refine ⟨hx', fun j hj hju ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | heq
          · exact hlt.le.trans (hm2 j hj' hju)
          · have hjx : j = x := Fin.ext heq; rw [hjx]
        · refine ⟨(fun h ↦ nomatch h), fun m hm ↦ ?_⟩
          cases hm
          refine ⟨hm1, fun j hj hju ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | heq
          · exact hm2 j hj' hju
          · have hjx : j = x := Fin.ext heq; rw [hjx]; exact not_lt.mp hlt

private theorem rhgArgmin_none {s : RHgState n} (h : rhgArgmin s = none) :
    ∀ j, vget s.used j = true :=
  fun j ↦ (rhgArgminAux_spec s n le_rfl).1 h j j.2

private theorem rhgArgmin_some {s : RHgState n} {k : Fin n} (h : rhgArgmin s = some k) :
    vget s.used k = false ∧ ∀ j, vget s.used j = false → vget s.minv k ≤ vget s.minv j := by
  obtain ⟨h1, h2⟩ := (rhgArgminAux_spec s n le_rfl).2 k h
  exact ⟨h1, fun j hj ↦ h2 j j.2 hj⟩

/-! #### Invariants for Pure Real-Valued Hungarian -/

private structure RHgPath (c : Fin n × Fin n → ℝ) (y z : Vector ℝ n)
    (mate : Vector (Option (Fin n)) n) (used tree : Vector Bool n) (minv : Vector ℝ n)
    (r j : Fin n) (q : List (Fin n × Fin n)) : Prop where
  ne_nil : q ≠ []
  head : ∀ e ∈ q.head?, e.2 = j ∧
    rhgRed c y z e.1 e.2 = if vget used j = true then 0 else vget minv j
  last : ∀ e ∈ q.getLast?, e.1 = r
  chain : q.IsChain fun a b ↦ vget mate b.2 = some a.1
  nodup_fst : (q.map Prod.fst).Nodup
  nodup_snd : (q.map Prod.snd).Nodup
  tail : ∀ e ∈ q.tail, rhgRed c y z e.1 e.2 = 0 ∧ vget used e.2 = true
  tree : ∀ e ∈ q, vget tree e.1 = true

private def PredOk (pred : Vector (Fin n × Option (Fin n)) n)
    (path : Vector (List (Fin n × Fin n)) n) : Prop :=
  ∀ j : Fin n, match vget path j with
    | [] => True
    | [(i, _)] => vget pred j = (i, none)
    | (i, _) :: b :: rest => vget pred j = (i, some b.2) ∧ vget path b.2 = b :: rest

private structure RHgInv (c : Fin n × Fin n → ℝ) (r : Fin n) (s : RHgState n) : Prop where
  matching : IsMatching (fun _ ↦ true) (mateMatching s.mate)
  feas : ∀ i j, 0 ≤ rhgRed c s.y s.z i j
  tight : ∀ i j, vget s.mate j = some i → rhgRed c s.y s.z i j = 0
  root_free : ∀ j, vget s.mate j ≠ some r
  used_mate : ∀ j, vget s.used j = true → ∃ i, vget s.mate j = some i
  tree_iff : ∀ i, vget s.tree i = true ↔ i = r ∨ ∃ j, vget s.used j = true ∧ vget s.mate j = some i
  minv_le : ∀ i j, vget s.tree i = true → vget s.used j = false →
    vget s.minv j ≤ rhgRed c s.y s.z i j
  path_ok : ∀ j, RHgPath c s.y s.z s.mate s.used s.tree s.minv r j (vget s.path j)
  pred_ok : PredOk s.pred s.path

private structure RHgOuter (c : Fin n × Fin n → ℝ) (y z : Vector ℝ n)
    (mate : Vector (Option (Fin n)) n) : Prop where
  matching : IsMatching (fun _ ↦ true) (mateMatching mate)
  feas : ∀ i j, 0 ≤ rhgRed c y z i j
  tight : ∀ i j, vget mate j = some i → rhgRed c y z i j = 0

private theorem reconstructPred_eq_path {c : Fin n × Fin n → ℝ} {r : Fin n} {s : RHgState n}
    (h : RHgInv c r s) :
    ∀ (m : ℕ) (fuel : ℕ) (j : Fin n),
      (vget s.path j).length = m → m ≤ fuel → reconstructPred fuel s.pred j = vget s.path j := by
  intro m
  induction m with
  | zero =>
    intro fuel j hlen _
    exact ((h.path_ok j).ne_nil (List.eq_nil_of_length_eq_zero hlen)).elim
  | succ m ih =>
    intro fuel j hlen hfuel
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hpok := h.pred_ok j
    have hhd := (h.path_ok j).head
    cases hq : vget s.path j with
    | nil => simp [hq] at hlen
    | cons a l =>
      have ha2 : a.2 = j := (hhd a (by simp [hq])).1
      cases l with
      | nil =>
        rw [hq] at hpok
        simp only [reconstructPred, hpok]
        rcases a with ⟨i, j'⟩
        dsimp only at ha2; subst ha2; rfl
      | cons b rest =>
        rw [hq] at hpok hlen
        obtain ⟨hpred, hpb⟩ := hpok
        have hblen : (vget s.path b.2).length = m := by rw [hpb]; simp at hlen; omega
        simp only [reconstructPred, hpred]
        rw [ih fuel' b.2 hblen (by omega), hpb]
        rcases a with ⟨i, j'⟩
        dsimp only at ha2; subst ha2; rfl

private theorem rhgInv_reconstructPred_n {c : Fin n × Fin n → ℝ} {r : Fin n} {s : RHgState n}
    (h : RHgInv c r s) (j : Fin n) :
    reconstructPred n s.pred j = vget s.path j := by
  have hle : (vget s.path j).length ≤ n := by
    have hnd := (h.path_ok j).nodup_snd
    have h1 : ((vget s.path j).map Prod.snd).length ≤ Fintype.card (Fin n) := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_univ _
    simpa using h1
  exact reconstructPred_eq_path h (vget s.path j).length n j rfl hle

private theorem rmate_inj {mate : Vector (Option (Fin n)) n}
    (hM : IsMatching (fun _ ↦ true) (mateMatching mate)) {i j j' : Fin n}
    (h : vget mate j = some i) (h' : vget mate j' = some i) : j = j' :=
  hM.2.1 i j j' (mem_mateMatching.mpr h) (mem_mateMatching.mpr h')

private theorem RHgInv.tree_iff_used {c : Fin n × Fin n → ℝ} {r : Fin n} {s : RHgState n}
    (h : RHgInv c r s) {i j : Fin n} (hm : vget s.mate j = some i) :
    vget s.tree i = true ↔ vget s.used j = true := by
  rw [h.tree_iff]
  refine ⟨?_, fun hj ↦ .inr ⟨j, hj, hm⟩⟩
  rintro (rfl | ⟨j', hj', hm'⟩)
  · exact absurd hm (h.root_free j)
  · rwa [rmate_inj h.matching hm hm']

private theorem RHgInv.minv_nonneg {c : Fin n × Fin n → ℝ} {r : Fin n} {s : RHgState n}
    (h : RHgInv c r s) {j : Fin n} (hj : vget s.used j = false) : 0 ≤ vget s.minv j := by
  obtain ⟨e, l, hq⟩ := List.exists_cons_of_ne_nil (h.path_ok j).ne_nil
  obtain ⟨_, h2⟩ := (h.path_ok j).head e (by simp [hq])
  rw [hj, ite_eq_right Bool.false_ne_true] at h2
  exact h2 ▸ h.feas _ _

private theorem RHgPath.mem_cases {c : Fin n × Fin n → ℝ} {y z : Vector ℝ n}
    {mate : Vector (Option (Fin n)) n} {used tree : Vector Bool n} {minv : Vector ℝ n}
    {r j : Fin n} {q : List (Fin n × Fin n)}
    (hp : RHgPath c y z mate used tree minv r j q) {e : Fin n × Fin n} (he : e ∈ q) :
    e.2 = j ∨ vget used e.2 = true := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hp.ne_nil
  rcases List.mem_cons.mp he with rfl | he
  · exact .inl (hp.head e rfl).1
  · exact .inr (hp.tail e he).2

private theorem rhgDual_y (s : RHgState n) (δ : ℝ) (i : Fin n) :
    vget (rhgDual s δ).y i = if vget s.tree i = true then vget s.y i + δ else vget s.y i := by
  simp [rhgDual, vget]

private theorem rhgDual_z (s : RHgState n) (δ : ℝ) (j : Fin n) :
    vget (rhgDual s δ).z j = if vget s.used j = true then vget s.z j - δ else vget s.z j := by
  simp [rhgDual, vget]

private theorem rhgDual_minv (s : RHgState n) (δ : ℝ) (j : Fin n) :
    vget (rhgDual s δ).minv j =
      if vget s.used j = true then vget s.minv j else vget s.minv j - δ := by
  simp [rhgDual, vget]

private theorem rhgRed_dual {c : Fin n × Fin n → ℝ} (s : RHgState n) (δ : ℝ) (i j : Fin n) :
    rhgRed c (rhgDual s δ).y (rhgDual s δ).z i j =
      rhgRed c s.y s.z i j - (if vget s.tree i = true then δ else 0) +
        (if vget s.used j = true then δ else 0) := by
  unfold rhgRed
  rw [rhgDual_y, rhgDual_z]
  split_ifs <;> ring

private theorem rhgInv_dual {c : Fin n × Fin n → ℝ} {r : Fin n} {s : RHgState n}
    (h : RHgInv c r s) {j₁ : Fin n} (hj₁ : vget s.used j₁ = false)
    (hmin : ∀ j, vget s.used j = false → vget s.minv j₁ ≤ vget s.minv j) :
    RHgInv c r (rhgDual s (vget s.minv j₁)) := by
  have hδ : 0 ≤ vget s.minv j₁ := h.minv_nonneg hj₁
  refine ⟨h.matching, fun i j ↦ ?_, fun i j hm ↦ ?_, h.root_free, h.used_mate, h.tree_iff,
    fun i j hi hj ↦ ?_, fun j ↦ ?_, h.pred_ok⟩
  · rw [rhgRed_dual]
    have := h.feas i j
    split_ifs with hi hj
    · linarith
    · have h1 := h.minv_le i j hi (Bool.eq_false_iff.mpr hj)
      have h2 := hmin j (Bool.eq_false_iff.mpr hj)
      linarith
    · linarith
    · linarith
  · rw [rhgRed_dual, h.tight i j hm, if_congr (h.tree_iff_used hm) rfl rfl]
    split_ifs <;> ring
  · change vget s.tree i = true at hi
    change vget s.used j = false at hj
    simp only [rhgDual_minv, rhgRed_dual, hi, hj, ↓reduceIte, Bool.false_eq_true]
    linarith [h.minv_le i j hi hj]
  · have hp := h.path_ok j
    refine ⟨hp.ne_nil, fun e he ↦ ?_, hp.last, hp.chain, hp.nodup_fst, hp.nodup_snd,
      fun e he ↦ ?_, hp.tree⟩
    · obtain ⟨h1, h2⟩ := hp.head e he
      refine ⟨h1, ?_⟩
      have het := hp.tree e (List.mem_of_mem_head? he)
      rw [rhgRed_dual, h2, ite_eq_left het, rhgDual_minv, h1]
      change _ = if vget s.used j = true then 0 else
        if vget s.used j = true then vget s.minv j else vget s.minv j - vget s.minv j₁
      split_ifs <;> ring
    · obtain ⟨h1, h2⟩ := hp.tail e he
      refine ⟨?_, h2⟩
      rw [rhgRed_dual, h1, ite_eq_left (hp.tree e (List.mem_of_mem_tail he)), ite_eq_left h2]
      ring

private theorem rminv_dual_self (s : RHgState n) {j₁ : Fin n} (hj₁ : vget s.used j₁ = false) :
    vget (rhgDual s (vget s.minv j₁)).minv j₁ = 0 := by
  rw [rhgDual_minv, hj₁, ite_eq_right Bool.false_ne_true, sub_self]

private theorem rhgAugment {c : Fin n × Fin n → ℝ} {r : Fin n} {s : RHgState n}
    (h : RHgInv c r s) {j₁ : Fin n} (hj₁ : vget s.used j₁ = false)
    (hz : vget s.minv j₁ = 0) (hfree : vget s.mate j₁ = none) :
    RHgOuter c s.y s.z (rhgApplyEdges s.mate (vget s.path j₁)) ∧
      matchedLeft (mateMatching (rhgApplyEdges s.mate (vget s.path j₁))) =
        insert r (matchedLeft (mateMatching s.mate)) := by
  have hq := h.path_ok j₁
  have hp : IsAugmentingPath (fun _ ↦ true) (mateMatching s.mate) (vget s.path j₁).reverse := by
    refine ⟨List.reverse_ne_nil_iff.mpr hq.ne_nil, fun _ _ ↦ rfl,
      by simpa only [List.map_reverse, List.nodup_reverse] using hq.nodup_fst,
      by simpa only [List.map_reverse, List.nodup_reverse] using hq.nodup_snd,
      fun e he hr ↦ ?_, fun e he hv ↦ ?_, ?_⟩
    · rw [List.head?_reverse] at he
      obtain ⟨v, hv⟩ := mem_matchedLeft.mp (hq.last e he ▸ hr)
      exact h.root_free v (mem_mateMatching.mp hv)
    · rw [List.getLast?_reverse] at he
      obtain ⟨u, hu⟩ := mem_matchedRight.mp ((hq.head e he).1 ▸ hv)
      simp [mem_mateMatching, hfree] at hu
    · rw [List.isChain_reverse]
      exact hq.chain.imp fun a b hab ↦ mem_mateMatching.mpr hab
  have hcompat : ∀ u v, (u, v) ∈ mateMatching s.mate →
      (u ∈ matchedLeft (vget s.path j₁).toFinset ↔ v ∈ matchedRight (vget s.path j₁).toFinset) := by
    simpa only [List.toFinset_reverse] using hp.compat_iff h.matching
  have hmatch : mateMatching (rhgApplyEdges s.mate (vget s.path j₁)) =
      augment (mateMatching s.mate) (vget s.path j₁).toFinset :=
    mateMatching_applyEdges s.mate _ hq.nodup_snd hcompat
  have hM' : IsMatching (fun _ ↦ true)
      (augment (mateMatching s.mate) (vget s.path j₁).toFinset) := by
    simpa only [List.toFinset_reverse] using hp.isMatching_augment h.matching
  refine ⟨⟨hmatch ▸ hM', h.feas, fun i j hm ↦ ?_⟩, ?_⟩
  · rw [rhgApplyEdges, vget_foldl_apply s.mate _ hq.nodup_snd] at hm
    rcases hm with hm | ⟨_, hm⟩
    · obtain ⟨e, l, hql⟩ := List.exists_cons_of_ne_nil hq.ne_nil
      rw [hql] at hm
      rcases List.mem_cons.mp hm with rfl | he
      · simpa [hj₁, hz] using (hq.head (i, j) (by simp [hql])).2
      · exact (hq.tail (i, j) (by simp [hql, he])).1
    · exact h.tight i j hm
  · rw [hmatch, matchedLeft_augment]
    ext u
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (hu | hu)
      · rcases hp.matchedLeft_toFinset_subset u (by rwa [List.toFinset_reverse]) with
          ⟨e, he, hue⟩ | hu
        · rw [List.head?_reverse] at he
          exact .inl (hue.symm.trans (hq.last e he))
        · exact .inr hu
      · exact .inr hu
    · rintro (rfl | hu)
      · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp
          (mt List.getLast?_eq_none_iff.mp hq.ne_nil)
        exact .inl (mem_matchedLeft.mpr ⟨e.2, List.mem_toFinset.mpr (hq.last e he ▸
          List.mem_of_getLast? he)⟩)
      · exact .inr hu

private theorem rvget_vset_true {t : Vector Bool n} {j i : Fin n} :
    vget (vset t j true) i = true ↔ i = j ∨ vget t i = true := by
  by_cases h : i = j
  · simp [h]
  · simp [h, vget_vset_ne _ _ (Ne.symm h)]

private theorem rhgRelax_minv {c : Fin n × Fin n → ℝ} (s : RHgState n) (i j₁ j : Fin n) :
    vget (rhgRelax s c i j₁).minv j =
      if vget s.used j = true then vget s.minv j
      else min (vget s.minv j) (rhgRed c s.y s.z i j) := by
  simp [rhgRelax, vget]

private theorem rhgRelax_path {c : Fin n × Fin n → ℝ} (s : RHgState n) (i j₁ j : Fin n) :
    vget (rhgRelax s c i j₁).path j =
      if vget s.used j = false ∧ rhgRed c s.y s.z i j < vget s.minv j then
        (i, j) :: vget s.path j₁
      else vget s.path j := by
  simp only [rhgRelax, vget, Vector.getElem_ofFn, Fin.eta]
  exact if_congr ((Bool.and_eq_true _ _).to_iff.trans (and_congr (Bool.not_eq_true' _).to_iff
    decide_eq_true_iff)) rfl rfl

private theorem rhgRelax_pred {c : Fin n × Fin n → ℝ} (s : RHgState n) (i j₁ j : Fin n) :
    vget (rhgRelax s c i j₁).pred j =
      if vget s.used j = false ∧ rhgRed c s.y s.z i j < vget s.minv j then
        (i, some j₁)
      else vget s.pred j := by
  simp only [rhgRelax, vget, Vector.getElem_ofFn, Fin.eta]
  exact if_congr ((Bool.and_eq_true _ _).to_iff.trans (and_congr (Bool.not_eq_true' _).to_iff
    decide_eq_true_iff)) rfl rfl

private theorem rhgInv_extend {c : Fin n × Fin n → ℝ} {r : Fin n} {s : RHgState n}
    (h : RHgInv c r s) {j₁ i₀ : Fin n}
    (hj₁ : vget s.used j₁ = false) (hz : vget s.minv j₁ = 0) (hm : vget s.mate j₁ = some i₀) :
    RHgInv c r (rhgExtend c s j₁ i₀) := by
  classical
  have hi₀ : vget s.tree i₀ = false := by
    simpa only [hj₁, Bool.false_eq_true, iff_false, Bool.not_eq_true] using h.tree_iff_used hm
  have hU' : ∀ j, j ≠ j₁ → vget (vset s.used j₁ true) j = vget s.used j := fun j hj ↦
    vget_vset_ne _ _ (Ne.symm hj)
  have hp₁ := h.path_ok j₁
  have htight : ∀ e ∈ vget s.path j₁,
      rhgRed c s.y s.z e.1 e.2 = 0 ∧ vget (vset s.used j₁ true) e.2 = true := by
    intro e he
    obtain ⟨b, l, hql⟩ := List.exists_cons_of_ne_nil hp₁.ne_nil
    rw [hql] at he
    rcases List.mem_cons.mp he with rfl | he
    · have hb := hp₁.head e (by simp [hql])
      rw [hj₁, hz, ite_self] at hb
      exact ⟨hb.2, rvget_vset_true.mpr (.inl hb.1)⟩
    · have := hp₁.tail e (by simp [hql, he])
      exact ⟨this.1, rvget_vset_true.mpr (.inr this.2)⟩
  let s1 : RHgState n := { s with used := vset s.used j₁ true, tree := vset s.tree i₀ true }
  have hused_keep : ∀ k, vget s1.used k = true →
      vget (rhgRelax s1 c i₀ j₁).path k = vget s.path k ∧
      vget (rhgRelax s1 c i₀ j₁).pred k = vget s.pred k := fun k hk ↦ by
    rw [rhgRelax_path, rhgRelax_pred]
    have hnot : ¬ (vget s1.used k = false ∧ rhgRed c s1.y s1.z i₀ k < vget s1.minv k) := by
      rintro ⟨hf, _⟩; exact Bool.false_ne_true (hf.symm.trans hk)
    simp [hnot, s1]
  refine ⟨h.matching, h.feas, h.tight, h.root_free, fun j hj ↦ ?_, fun i ↦ ?_,
    fun i j hi hj ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rcases rvget_vset_true.mp hj with rfl | hj
    · exact ⟨i₀, hm⟩
    · exact h.used_mate j hj
  · simp only [rhgExtend, rhgRelax, rvget_vset_true, h.tree_iff, or_and_right, exists_or,
      exists_eq_left, hm, Option.some.injEq, @eq_comm _ i₀ i]
    exact or_left_comm
  · have hjj : j ≠ j₁ := fun hjj ↦ by simp [rhgExtend, rhgRelax, hjj] at hj
    simp only [rhgExtend, rhgRelax_minv] at hj ⊢
    change vget (vset s.used j₁ true) j = false at hj
    rw [hj, ite_eq_right Bool.false_ne_true]
    change vget (vset s.tree i₀ true) i = true at hi
    rcases rvget_vset_true.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h.minv_le i j hi (by rwa [← hU' j hjj]))
  · change RHgPath c s.y s.z s.mate s1.used s1.tree (rhgRelax s1 c i₀ j₁).minv r j
      (vget (rhgRelax s1 c i₀ j₁).path j)
    rw [rhgRelax_path]
    split_ifs with hc
    · have hjj : j ≠ j₁ := fun hjj ↦ by simp [s1, hjj] at hc
      have hjs : vget s.used j = false := by rw [← hU' j hjj]; exact hc.1
      obtain ⟨b, l, hql⟩ := List.exists_cons_of_ne_nil hp₁.ne_nil
      refine ⟨List.cons_ne_nil _ _, fun e he ↦ ?_, fun e he ↦ ?_, ?_, ?_, ?_,
        fun e he ↦ htight e he, fun e he ↦ ?_⟩
      · cases he
        simp only [rhgRelax_minv, hc.1, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, (min_eq_right hc.2.le).symm⟩
      · exact hp₁.last e (by rwa [hql, List.getLast?_cons_cons, ← hql] at he)
      · rw [hql]
        exact List.IsChain.cons_cons ((hp₁.head b (by simp [hql])).1.symm ▸ hm) (hql ▸ hp₁.chain)
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, hp₁.nodup_fst⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        exact Bool.false_ne_true (hi₀.symm.trans (hp₁.tree e he))
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, hp₁.nodup_snd⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        rcases hp₁.mem_cases he with h1 | h1
        · exact hjj h1
        · exact Bool.false_ne_true (hjs.symm.trans h1)
      · exact rvget_vset_true.mpr ((List.mem_cons.mp he).imp (congrArg Prod.fst) (hp₁.tree e))
    · have hp := h.path_ok j
      refine ⟨hp.ne_nil, fun e he ↦ ?_, hp.last, hp.chain, hp.nodup_fst, hp.nodup_snd,
        fun e he ↦ ?_, fun e he ↦ rvget_vset_true.mpr (.inr (hp.tree e he))⟩
      · obtain ⟨h1, h2⟩ := hp.head e he
        refine ⟨h1, ?_⟩
        rw [rhgRelax_minv]
        dsimp only [s1]
        obtain rfl | hjj := eq_or_ne j j₁
        · rw [vget_vset_self, ite_eq_left rfl, h2, hj₁, hz, ite_self]
        · rw [hU' j hjj] at hc ⊢
          cases hju : vget s.used j <;>
            simp only [hju, ite_true, Bool.false_eq_true, ite_false, true_and, not_lt] at h2 hc ⊢
          · rw [h2, min_eq_left hc]
          · exact h2
      · obtain ⟨h1, h2⟩ := hp.tail e he
        exact ⟨h1, rvget_vset_true.mpr (.inr h2)⟩
  · change match vget (rhgRelax s1 c i₀ j₁).path j with
      | [] => True
      | [(i, _)] => vget (rhgRelax s1 c i₀ j₁).pred j = (i, none)
      | (i, _) :: b :: rest => vget (rhgRelax s1 c i₀ j₁).pred j = (i, some b.2) ∧
          vget (rhgRelax s1 c i₀ j₁).path b.2 = b :: rest
    rw [rhgRelax_path, rhgRelax_pred]
    split_ifs with hc
    · obtain ⟨b, l, hql⟩ := List.exists_cons_of_ne_nil hp₁.ne_nil
      have hb2 : b.2 = j₁ := (hp₁.head b (by simp [hql])).1
      rw [hql]
      refine ⟨by rw [hb2], ?_⟩
      rw [hb2, (hused_keep j₁ (by simp [s1])).1, hql]
    · have hpok := h.pred_ok j
      have hp := h.path_ok j
      cases hq : vget s.path j with
      | nil => trivial
      | cons a l =>
        cases l with
        | nil => simpa [hq] using hpok
        | cons b rest =>
          rw [hq] at hpok
          have hb_used : vget s1.used b.2 = true :=
            rvget_vset_true.mpr (.inr (hp.tail b (by simp [hq])).2)
          exact ⟨hpok.1, by rw [(hused_keep b.2 hb_used).1, hpok.2]⟩

private def rusedCount (used : Vector Bool n) : ℕ :=
  (univ.filter fun j ↦ vget used j = true).card

private theorem rusedCount_le {mate : Vector (Option (Fin n)) n} {used : Vector Bool n}
    (hM : IsMatching (fun _ ↦ true) (mateMatching mate))
    (hu : ∀ j, vget used j = true → ∃ i, vget mate j = some i) :
    rusedCount used ≤ (mateMatching mate).card := by
  rw [← card_matchedRight hM]
  refine Finset.card_le_card fun j hj ↦ ?_
  obtain ⟨i, hi⟩ := hu j (Finset.mem_filter.mp hj).2
  exact mem_matchedRight.mpr ⟨i, mem_mateMatching.mpr hi⟩

private theorem rusedCount_vset {used : Vector Bool n} {j₁ : Fin n}
    (hj₁ : vget used j₁ = false) : rusedCount (vset used j₁ true) = rusedCount used + 1 := by
  unfold rusedCount
  rw [← Finset.card_insert_of_notMem (s := univ.filter fun j ↦ vget used j = true)
    (a := j₁) (by simp [hj₁])]
  congr 1; ext j; simp [rvget_vset_true]

private theorem rusedCount_all {used : Vector Bool n} (h : ∀ j, vget used j = true) :
    rusedCount used = n := by
  simp [rusedCount, Finset.filter_true_of_mem fun j _ ↦ h j]

private theorem rcard_lt_of_root_free {mate : Vector (Option (Fin n)) n}
    (hM : IsMatching (fun _ ↦ true) (mateMatching mate)) {r : Fin n}
    (hr : ∀ j, vget mate j ≠ some r) : (mateMatching mate).card < n := by
  rw [← card_matchedLeft hM]
  have : r ∉ matchedLeft (mateMatching mate) := fun h ↦
    (mem_matchedLeft.mp h).elim fun v hv ↦ hr v (mem_mateMatching.mp hv)
  simpa using Finset.card_lt_univ_of_notMem this

private theorem rhgLoop_spec {c : Fin n × Fin n → ℝ} {r : Fin n} :
    ∀ (fuel : ℕ) (s : RHgState n), RHgInv c r s →
      (mateMatching s.mate).card < fuel + rusedCount s.used →
      RHgOuter c (rhgLoop c fuel s).y (rhgLoop c fuel s).z (rhgLoop c fuel s).mate ∧
        matchedLeft (mateMatching (rhgLoop c fuel s).mate) =
          insert r (matchedLeft (mateMatching s.mate)) := by
  intro fuel s h hfuel
  induction fuel generalizing s with
  | zero =>
    have := rusedCount_le h.matching h.used_mate
    omega
  | succ fuel ih =>
    simp only [rhgLoop]
    cases ha : rhgArgmin s with
    | none =>
      have h1 := rusedCount_all (rhgArgmin_none ha)
      have h2 := rusedCount_le h.matching h.used_mate
      have h3 := rcard_lt_of_root_free h.matching h.root_free
      omega
    | some j₁ =>
      dsimp only
      obtain ⟨hj₁, hmin⟩ := rhgArgmin_some ha
      have hD := rhgInv_dual h hj₁ hmin
      have hz := rminv_dual_self s hj₁
      cases hm : vget s.mate j₁ with
      | none =>
        have hm' : vget (rhgDual s (vget s.minv j₁)).mate j₁ = none := hm
        simp only [hm']
        exact rhgAugment hD hj₁ hz hm'
      | some i₀ =>
        have hm' : vget (rhgDual s (vget s.minv j₁)).mate j₁ = some i₀ := hm
        simp only [hm']
        refine ih _ (rhgInv_extend hD hj₁ hz hm') ?_
        change (mateMatching s.mate).card < fuel + rusedCount (vset s.used j₁ true)
        rw [rusedCount_vset hj₁]
        omega

private theorem rhgInv_init {c : Fin n × Fin n → ℝ} {y z : Vector ℝ n}
    {mate : Vector (Option (Fin n)) n} {r : Fin n}
    (h : RHgOuter c y z mate) (hr : r ∉ matchedLeft (mateMatching mate)) :
    RHgInv c r (rhgInit c y z mate r) := by
  refine ⟨h.matching, h.feas, h.tight, fun j hj ↦ hr ?_, fun j hj ↦ ?_, fun i ↦ ?_,
    fun i j hi _ ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · exact mem_matchedLeft.mpr ⟨j, mem_mateMatching.mpr hj⟩
  · simp [rhgInit, vget] at hj
  · simp [rhgInit, vget]
  · simp only [rhgInit, vget, Vector.getElem_ofFn, Fin.eta, decide_eq_true_eq] at hi ⊢
    rw [hi]
  · simp only [rhgInit, vget, Vector.getElem_ofFn]
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, List.isChain_singleton _, ?_, ?_, ?_, ?_⟩ <;>
      simp [vget]
  · simp [rhgInit, vget]

private theorem rhgPhase_spec {c : Fin n × Fin n → ℝ} {y z : Vector ℝ n}
    {mate : Vector (Option (Fin n)) n} {r : Fin n}
    (h : RHgOuter c y z mate) (hr : r ∉ matchedLeft (mateMatching mate)) :
    RHgOuter c (rhgPhase c y z mate r).y (rhgPhase c y z mate r).z (rhgPhase c y z mate r).mate ∧
      matchedLeft (mateMatching (rhgPhase c y z mate r).mate) =
        insert r (matchedLeft (mateMatching mate)) := by
  have hI := rhgInv_init h hr
  have hlt := rcard_lt_of_root_free h.matching (r := r) (fun j hj ↦ hr
    (mem_matchedLeft.mpr ⟨j, mem_mateMatching.mpr hj⟩))
  have h0 : rusedCount (rhgInit c y z mate r).used = 0 := by simp [rusedCount, rhgInit, vget]
  exact rhgLoop_spec n _ hI (by rw [h0]; simpa [rhgInit] using hlt)

private theorem rhgOuter_start (c : Fin n × Fin n → ℝ) :
    RHgOuter c (Vector.ofFn (rhgRowMin c)) (Vector.replicate n 0) (Vector.replicate n none) := by
  refine ⟨⟨fun _ _ ↦ rfl, fun u v₁ v₂ h₁ _ ↦ ?_, fun u₁ u₂ v h₁ _ ↦ ?_⟩,
    fun i j ↦ ?_, fun i j hm ↦ ?_⟩
  · simp [vget_replicate] at h₁
  · simp [vget_replicate] at h₁
  · have := rhgRowMin_le c i j
    simp only [rhgRed, vget, Vector.getElem_ofFn, Fin.eta, Vector.getElem_replicate]
    linarith
  · simp [vget_replicate] at hm

private theorem rhgRowsAux_spec (c : Fin n × Fin n → ℝ) (r0 : Fin n) :
    ∀ k (hk : k ≤ n),
      let s := rhgRowsAux c k hk (rhgStartState c r0)
      RHgOuter c s.y s.z s.mate ∧
      matchedLeft (mateMatching s.mate) = univ.filter fun i : Fin n ↦ i.val < k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rhgOuter_start c, ?_⟩
    ext u
    simp [rhgRowsAux, rhgStartState, mem_matchedLeft, mem_mateMatching, vget_replicate]
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    obtain ⟨hO, hL⟩ := ih hk'
    have hr : (⟨k, hk⟩ : Fin n) ∉
        matchedLeft (mateMatching (rhgRowsAux c k hk' (rhgStartState c r0)).mate) := by
      rw [hL]; simp
    obtain ⟨hO', hL'⟩ := rhgPhase_spec hO hr
    refine ⟨hO', ?_⟩
    rw [rhgRowsAux, hL', hL]
    ext i
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | hlt)
      · simp
      · omega
    · intro hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
      · exact Or.inr h1
      · exact Or.inl (Fin.ext h2)

end RealHungarianPure

/-! ### Counted Real-RAM Hungarian Algorithm (`hungarianRealM`, `O(n^3)`) -/

section RealHungarianM

variable {R Q : Type} {n : ℕ}

/-- Executable Real-RAM state of one Hungarian phase (storing predecessor pointers so each
relaxation step runs in `O(n)` time). -/
structure RHgExecState (R : Type) (n : ℕ) where
  /-- Row dual potentials `y`. -/
  y : Vector R n
  /-- Column dual potentials `z`. -/
  z : Vector R n
  /-- Column-indexed matching mate table (`mate[j] = some i` iff `(i, j)` is matched). -/
  mate : Vector (Option (Fin n)) n
  /-- Columns already added to the alternating tree. -/
  used : Vector Bool n
  /-- Rows already added to the alternating tree. -/
  tree : Vector Bool n
  /-- Current column slack `minv[j]`. -/
  minv : Vector R n
  /-- Predecessor `(row, prevCol)` for `O(n)` alternating-path augmentation. -/
  pred : Vector (Fin n × Option (Fin n)) n

private def rhgRowMinStepM (costM : Fin n → Fin n → RealM R Q R) (u v : Fin n) (acc : R) :
    RealM R Q R := do
  let cuv ← costM u v
  rMin acc cuv

/-- Counted row minimum `min_v cost(u, v)` in `O(n)` queries. -/
def rhgRowMinM (costM : Fin n → Fin n → RealM R Q R) (u : Fin n) : RealM R Q R := do
  let c0 ← costM u u
  forFinM n c0 (rhgRowMinStepM costM u)

/-- Counted reduced cost `cost(i, j) - y[i] - z[j]`. -/
def rhgRedM (costM : Fin n → Fin n → RealM R Q R) (y z : Vector R n) (i j : Fin n) :
    RealM R Q R := do
  let c ← costM i j
  let d1 ← rSub c (vget y i)
  rSub d1 (vget z j)

private def rhgArgminStepM (s : RHgExecState R n) (j : Fin n) (b : Option (Fin n)) :
    RealM R Q (Option (Fin n)) :=
  if vget s.used j then pure b
  else match b with
    | none => pure (some j)
    | some k => do
      let lt ← rLt (vget s.minv j) (vget s.minv k)
      pure (if lt then some j else some k)

/-- Counted minimum-slack unused-column scan in `O(n)` comparisons. -/
def rhgArgminM (s : RHgExecState R n) : RealM R Q (Option (Fin n)) :=
  forFinM n none (rhgArgminStepM s)

private def rhgDualYStepM (tree : Vector Bool n) (δ : R) (i : Fin n) (acc : Vector R n) :
    RealM R Q (Vector R n) :=
  if vget tree i then do
    let v ← rAdd (vget acc i) δ
    pure (vset acc i v)
  else pure acc

private def rhgDualZStepM (used : Vector Bool n) (δ : R) (j : Fin n) (acc : Vector R n) :
    RealM R Q (Vector R n) :=
  if vget used j then do
    let v ← rSub (vget acc j) δ
    pure (vset acc j v)
  else pure acc

private def rhgDualMinvStepM (used : Vector Bool n) (δ : R) (j : Fin n) (acc : Vector R n) :
    RealM R Q (Vector R n) :=
  if vget used j then pure acc
  else do
    let v ← rSub (vget acc j) δ
    pure (vset acc j v)

/-- Counted dual update by `δ` in `O(n)` scalar operations. -/
def rhgDualM (s : RHgExecState R n) (δ : R) : RealM R Q (RHgExecState R n) := do
  let y' ← forFinM n s.y (rhgDualYStepM s.tree δ)
  let z' ← forFinM n s.z (rhgDualZStepM s.used δ)
  let minv' ← forFinM n s.minv (rhgDualMinvStepM s.used δ)
  pure { s with y := y', z := z', minv := minv' }

private def rhgRelaxStepM (costM : Fin n → Fin n → RealM R Q R) (s : RHgExecState R n)
    (i₀ j₁ j : Fin n) (acc : Vector R n × Vector (Fin n × Option (Fin n)) n) :
    RealM R Q (Vector R n × Vector (Fin n × Option (Fin n)) n) :=
  if vget s.used j then pure acc
  else do
    let red ← rhgRedM costM s.y s.z i₀ j
    let lt ← rLt red (vget acc.1 j)
    if lt then pure (vset acc.1 j red, vset acc.2 j (i₀, some j₁))
    else pure acc

/-- Counted slack relaxation through newly added tree row `i₀` (mate of `j₁`) in `O(n)` queries. -/
def rhgRelaxM (costM : Fin n → Fin n → RealM R Q R) (s : RHgExecState R n) (i₀ j₁ : Fin n) :
    RealM R Q (RHgExecState R n) := do
  let (minv', pred') ← forFinM n (s.minv, s.pred) (rhgRelaxStepM costM s i₀ j₁)
  pure { s with minv := minv', pred := pred' }

/-- Counted `O(n)` path augmentation walking predecessor pointers backward from `j₁`. -/
def rhgApplyPredM : ℕ → Vector (Option (Fin n)) n → Vector (Fin n × Option (Fin n)) n → Fin n →
    RealM R Q (Vector (Option (Fin n)) n)
  | 0, mate, _, _ => pure mate
  | fuel + 1, mate, pred, j => do
    let _ ← rStep
    let (i, prev) := vget pred j
    let mate' := vset mate j (some i)
    match prev with
    | none => pure mate'
    | some j' => rhgApplyPredM fuel mate' pred j'

private def rhgInitStepM (costM : Fin n → Fin n → RealM R Q R) (y z : Vector R n) (r j : Fin n)
    (acc : Vector R n) : RealM R Q (Vector R n) := do
  let red ← rhgRedM costM y z r j
  pure (vset acc j red)

/-- Counted initialization of one Hungarian phase rooted at row `r`. -/
def rhgInitM (costM : Fin n → Fin n → RealM R Q R) (y z : Vector R n)
    (mate : Vector (Option (Fin n)) n) (r : Fin n) : RealM R Q (RHgExecState R n) := do
  let z0 ← rOfNat 0
  let minv ← forFinM n (Vector.replicate n z0) (rhgInitStepM costM y z r)
  pure ⟨y, z, mate, Vector.replicate n false, Vector.ofFn fun i ↦ decide (i = r), minv,
    Vector.replicate n (r, none)⟩

/-- Counted alternating-tree loop for one phase (`≤ n` iterations). -/
def rhgLoopM (costM : Fin n → Fin n → RealM R Q R) :
    ℕ → RHgExecState R n → RealM R Q (RHgExecState R n)
  | 0, s => pure s
  | fuel + 1, s => do
    let opt ← rhgArgminM s
    match opt with
    | none => pure s
    | some j₁ =>
      let s ← rhgDualM s (vget s.minv j₁)
      match vget s.mate j₁ with
      | none =>
        let mate' ← rhgApplyPredM n s.mate s.pred j₁
        pure { s with mate := mate' }
      | some i₀ =>
        let s' ← rhgRelaxM costM
          { s with used := vset s.used j₁ true, tree := vset s.tree i₀ true } i₀ j₁
        rhgLoopM costM fuel s'

/-- Counted single phase of the real-valued Hungarian algorithm. -/
def rhgPhaseM (costM : Fin n → Fin n → RealM R Q R) (y z : Vector R n)
    (mate : Vector (Option (Fin n)) n) (r : Fin n) : RealM R Q (RHgExecState R n) := do
  let init ← rhgInitM costM y z mate r
  rhgLoopM costM n init

private def rhgFillRowMinStepM (costM : Fin n → Fin n → RealM R Q R) (u : Fin n)
    (acc : Vector R n) : RealM R Q (Vector R n) := do
  let rmin ← rhgRowMinM costM u
  pure (vset acc u rmin)

private def rhgRowPhaseStepM (costM : Fin n → Fin n → RealM R Q R) (r : Fin n)
    (s : RHgExecState R n) : RealM R Q (RHgExecState R n) :=
  rhgPhaseM costM s.y s.z s.mate r

/-- Counted real-valued Hungarian algorithm returning `(mate, y, z)` in `O(n^3)` operations. -/
def hungarianRealM : {n : ℕ} → (Fin n → Fin n → RealM R Q R) →
    RealM R Q (Vector (Option (Fin n)) n × Vector R n × Vector R n)
  | 0, _ => do
    let z0 ← rOfNat 0
    pure (Vector.replicate 0 none, Vector.replicate 0 z0, Vector.replicate 0 z0)
  | m + 1, costM => do
    let z0 ← rOfNat 0
    let y0 ← forFinM (m + 1) (Vector.replicate (m + 1) z0) (rhgFillRowMinStepM costM)
    let start : RHgExecState R (m + 1) :=
      ⟨y0, Vector.replicate (m + 1) z0, Vector.replicate (m + 1) none,
        Vector.replicate (m + 1) false, Vector.replicate (m + 1) false,
        Vector.replicate (m + 1) z0, Vector.replicate (m + 1) (⟨0, Nat.succ_pos m⟩, none)⟩
    let fin ← forFinM (m + 1) start (rhgRowPhaseStepM costM)
    pure (fin.mate, fin.y, fin.z)

end RealHungarianM

/-! ### Correctness and `O(n^3)` Cost of `hungarianRealM` -/

section RealHungarianMProofs

variable {Q : Type} (inp : Q → ℝ) {n : ℕ}

private def RHgState.toExec (s : RHgState n) : RHgExecState ℝ n :=
  ⟨s.y, s.z, s.mate, s.used, s.tree, s.minv, s.pred⟩

private theorem rhgRowMinM_eval {costM : Fin n → Fin n → RealM ℝ Q ℝ} {c : Fin n × Fin n → ℝ}
    (hc : ∀ i j, (costM i j).eval (RealOp.honest inp) = c (i, j)) (u : Fin n) :
    (rhgRowMinM costM u).eval (RealOp.honest inp) = rhgRowMin c u := by
  have haux : ∀ k (hk : k ≤ n),
      (forFinAux n (rhgRowMinStepM costM u) k hk (c (u, u))).eval (RealOp.honest inp) =
        rhgRowMinAux c u k hk := by
    intro k
    induction k with
    | zero => intro _; simp [rhgRowMinAux]
    | succ k ih =>
      intro hk
      simp only [eval_forFinAux_succ, rhgRowMinStepM, FreeM.eval_bind, hc, eval_rMin, rhgRowMinAux]
      rw [ih (Nat.le_of_succ_le hk)]
  simp only [rhgRowMinM, FreeM.eval_bind, hc, eval_forFinM]
  exact haux n le_rfl

private theorem rhgRowMinM_cost {B : ℕ} {costM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hB : ∀ i j, (costM i j).countQueries (RealOp.honest inp) ≤ B) (u : Fin n) :
    (rhgRowMinM costM u).countQueries (RealOp.honest inp) ≤ n * (B + 2) + B := by
  simp only [rhgRowMinM, FreeM.countQueries_bind, countQueries_forFinM]
  have h0 := hB u u
  have h1 := cost_forFinAux_le inp (n := n) (B := B + 1) (f := rhgRowMinStepM costM u)
    (fun v acc ↦ by
      simp only [rhgRowMinStepM, FreeM.countQueries_bind, cost_rMin]
      have := hB u v; omega)
    n le_rfl ((costM u u).eval (RealOp.honest inp))
  have h2 : B + 1 + 1 = B + 2 := by omega
  rw [h2] at h1
  omega

private theorem rhgRedM_eval {costM : Fin n → Fin n → RealM ℝ Q ℝ} {c : Fin n × Fin n → ℝ}
    (hc : ∀ i j, (costM i j).eval (RealOp.honest inp) = c (i, j))
    (y z : Vector ℝ n) (i j : Fin n) :
    (rhgRedM costM y z i j).eval (RealOp.honest inp) = rhgRed c y z i j := by
  simp [rhgRedM, rhgRed, hc]

private theorem rhgRedM_cost {B : ℕ} {costM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hB : ∀ i j, (costM i j).countQueries (RealOp.honest inp) ≤ B)
    (y z : Vector ℝ n) (i j : Fin n) :
    (rhgRedM costM y z i j).countQueries (RealOp.honest inp) ≤ B + 2 := by
  simp only [rhgRedM, FreeM.countQueries_bind, cost_rSub]
  have := hB i j; omega

private theorem rhgArgminM_eval (s : RHgState n) :
    (rhgArgminM (Q := Q) s.toExec).eval (RealOp.honest inp) = rhgArgmin s := by
  classical
  have haux : ∀ k (hk : k ≤ n),
      (forFinAux (Q := Q) n (rhgArgminStepM s.toExec) k hk none).eval (RealOp.honest inp) =
        rhgArgminAux s k hk := by
    intro k
    induction k with
    | zero => intro _; simp [rhgArgminAux]
    | succ k ih =>
      intro hk
      rw [eval_forFinAux_succ, ih (Nat.le_of_succ_le hk)]
      simp only [rhgArgminAux, rhgArgminStepM, rhgArgminStep, RHgState.toExec]
      by_cases h1 : vget s.used ⟨k, hk⟩ = true
      · simp [h1]
      · simp only [h1]
        cases rhgArgminAux s k (Nat.le_of_succ_le hk) with
        | none => simp
        | some m =>
          by_cases hlt : vget s.minv ⟨k, hk⟩ < vget s.minv m <;> simp [hlt]
  simp only [rhgArgminM, eval_forFinM]
  exact haux n le_rfl

private theorem rhgArgminM_cost (s : RHgExecState ℝ n) :
    (rhgArgminM (Q := Q) s).countQueries (RealOp.honest inp) ≤ 2 * n := by
  simp only [rhgArgminM, countQueries_forFinM]
  have h := cost_forFinAux_le inp (n := n) (B := 1) (f := rhgArgminStepM s)
    (fun j b ↦ by
      unfold rhgArgminStepM
      split_ifs
      · simp
      · cases b <;> simp) n le_rfl none
  omega

private theorem eval_forFinAux_vecUpdate {α : Type}
    {f : Fin n → Vector α n → RealM ℝ Q (Vector α n)} {g : Fin n → α → α}
    (hself : ∀ i acc, vget ((f i acc).eval (RealOp.honest inp)) i = g i (vget acc i))
    (hother : ∀ i j acc, j ≠ i → vget ((f i acc).eval (RealOp.honest inp)) j = vget acc j)
    (v₀ : Vector α n) :
    ∀ k (hk : k ≤ n) (i : Fin n),
      vget ((forFinAux n f k hk v₀).eval (RealOp.honest inp)) i =
        if i.val < k then g i (vget v₀ i) else vget v₀ i := by
  intro k
  induction k with
  | zero => intro _ i; simp
  | succ k ih =>
    intro hk i
    rw [eval_forFinAux_succ]
    by_cases hi : i = ⟨k, hk⟩
    · subst hi
      rw [hself, ih (Nat.le_of_succ_le hk) ⟨k, hk⟩]
      simp
    · rw [hother ⟨k, hk⟩ i _ hi, ih (Nat.le_of_succ_le hk) i]
      have hiff : i.val < k + 1 ↔ i.val < k := by
        have : i.val ≠ k := fun h ↦ hi (Fin.ext h); omega
      simp [hiff]

private theorem rhgDualM_eval (s : RHgState n) (δ : ℝ) :
    (rhgDualM (Q := Q) s.toExec δ).eval (RealOp.honest inp) = (rhgDual s δ).toExec := by
  have h1 := eval_forFinAux_vecUpdate inp (f := rhgDualYStepM s.tree δ)
    (g := fun i a ↦ if vget s.tree i = true then a + δ else a)
    (fun i acc ↦ by unfold rhgDualYStepM; split_ifs <;> simp)
    (fun i j acc hne ↦ by unfold rhgDualYStepM; split_ifs <;> simp [vget_vset_ne _ _ hne.symm])
    s.y n le_rfl
  have h2 := eval_forFinAux_vecUpdate inp (f := rhgDualZStepM s.used δ)
    (g := fun j a ↦ if vget s.used j = true then a - δ else a)
    (fun j acc ↦ by unfold rhgDualZStepM; split_ifs <;> simp)
    (fun i j acc hne ↦ by unfold rhgDualZStepM; split_ifs <;> simp [vget_vset_ne _ _ hne.symm])
    s.z n le_rfl
  have h3 := eval_forFinAux_vecUpdate inp (f := rhgDualMinvStepM s.used δ)
    (g := fun j a ↦ if vget s.used j = true then a else a - δ)
    (fun j acc ↦ by unfold rhgDualMinvStepM; split_ifs <;> simp)
    (fun i j acc hne ↦ by unfold rhgDualMinvStepM; split_ifs <;> simp [vget_vset_ne _ _ hne.symm])
    s.minv n le_rfl
  simp only [rhgDualM, FreeM.eval_bind, FreeM.eval_pure, eval_forFinM, RHgState.toExec, rhgDual]
  congr 1
  · apply Vector.ext fun i hi ↦ ?_
    change vget _ ⟨i, hi⟩ = vget _ ⟨i, hi⟩
    rw [h1 ⟨i, hi⟩]; simp [vget, hi]
  · apply Vector.ext fun j hj ↦ ?_
    change vget _ ⟨j, hj⟩ = vget _ ⟨j, hj⟩
    rw [h2 ⟨j, hj⟩]; simp [vget, hj]
  · apply Vector.ext fun j hj ↦ ?_
    change vget _ ⟨j, hj⟩ = vget _ ⟨j, hj⟩
    rw [h3 ⟨j, hj⟩]; simp [vget, hj]

private theorem rhgDualM_cost (s : RHgExecState ℝ n) (δ : ℝ) :
    (rhgDualM (Q := Q) s δ).countQueries (RealOp.honest inp) ≤ 6 * n := by
  simp only [rhgDualM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
    countQueries_forFinM]
  have h1 := cost_forFinAux_le inp (n := n) (B := 1) (f := rhgDualYStepM s.tree δ)
    (fun i acc ↦ by unfold rhgDualYStepM; split_ifs <;> simp) n le_rfl s.y
  have h2 := cost_forFinAux_le inp (n := n) (B := 1) (f := rhgDualZStepM s.used δ)
    (fun j acc ↦ by unfold rhgDualZStepM; split_ifs <;> simp) n le_rfl s.z
  have h3 := cost_forFinAux_le inp (n := n) (B := 1) (f := rhgDualMinvStepM s.used δ)
    (fun j acc ↦ by unfold rhgDualMinvStepM; split_ifs <;> simp) n le_rfl s.minv
  omega

private theorem rhgRelaxM_eval {costM : Fin n → Fin n → RealM ℝ Q ℝ} {c : Fin n × Fin n → ℝ}
    (hc : ∀ i j, (costM i j).eval (RealOp.honest inp) = c (i, j))
    (s : RHgState n) (i₀ j₁ : Fin n) :
    (rhgRelaxM costM s.toExec i₀ j₁).eval (RealOp.honest inp) = (rhgRelax s c i₀ j₁).toExec := by
  classical
  have haux : ∀ k (hk : k ≤ n) (j : Fin n),
      let res := (forFinAux n (rhgRelaxStepM costM s.toExec i₀ j₁) k hk
        (s.minv, s.pred)).eval (RealOp.honest inp)
      vget res.1 j = (if j.val < k then vget (rhgRelax s c i₀ j₁).minv j else vget s.minv j) ∧
      vget res.2 j = (if j.val < k then vget (rhgRelax s c i₀ j₁).pred j else vget s.pred j) := by
    intro k
    induction k with
    | zero => intro _ j; simp
    | succ k ih =>
      intro hk j
      rw [eval_forFinAux_succ]
      set prev := (forFinAux n (rhgRelaxStepM costM s.toExec i₀ j₁) k
        (Nat.le_of_succ_le hk) (s.minv, s.pred)).eval (RealOp.honest inp)
      by_cases hj : j = ⟨k, hk⟩
      · subst hj
        have hprev : vget prev.1 ⟨k, hk⟩ = vget s.minv ⟨k, hk⟩ ∧
            vget prev.2 ⟨k, hk⟩ = vget s.pred ⟨k, hk⟩ := by
          simpa using ih (Nat.le_of_succ_le hk) ⟨k, hk⟩
        simp only [Nat.lt_succ_self, ↓reduceIte, rhgRelax_minv, rhgRelax_pred, rhgRelaxStepM,
          RHgState.toExec]
        by_cases hu : vget s.used ⟨k, hk⟩ = true
        · simp [hu, hprev.1, hprev.2]
        · have hu' : vget s.used ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hu
          simp only [hu', Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, rhgRedM_eval inp hc,
            eval_rLt, hprev.1, true_and]
          by_cases hlt : rhgRed c s.y s.z i₀ ⟨k, hk⟩ < vget s.minv ⟨k, hk⟩
          · simp [hlt, min_eq_right hlt.le]
          · simp [hlt, min_eq_left (not_lt.mp hlt), hprev.1, hprev.2]
      · have hpres :
            let cur := (rhgRelaxStepM costM s.toExec i₀ j₁ ⟨k, hk⟩ prev).eval (RealOp.honest inp)
            vget cur.1 j = vget prev.1 j ∧ vget cur.2 j = vget prev.2 j := by
          unfold rhgRelaxStepM
          split_ifs
          · simp
          · simp only [FreeM.eval_bind, eval_rLt]
            split_ifs
            · simp [vget_vset_ne _ _ (Ne.symm hj)]
            · simp
        dsimp only
        rw [hpres.1, hpres.2]
        have hih := ih (Nat.le_of_succ_le hk) j
        have hiff : j.val < k + 1 ↔ j.val < k := by
          have : j.val ≠ k := fun h ↦ hj (Fin.ext h); omega
        simpa [hiff] using hih
  simp only [rhgRelaxM, FreeM.eval_bind, FreeM.eval_pure, eval_forFinM]
  change ({ s.toExec with
      minv := ((forFinAux n (rhgRelaxStepM costM s.toExec i₀ j₁) n le_rfl
        (s.minv, s.pred)).eval (RealOp.honest inp)).1
      pred := ((forFinAux n (rhgRelaxStepM costM s.toExec i₀ j₁) n le_rfl
        (s.minv, s.pred)).eval (RealOp.honest inp)).2 } : RHgExecState ℝ n) =
    { s.toExec with
      minv := (rhgRelax s c i₀ j₁).minv
      pred := (rhgRelax s c i₀ j₁).pred }
  dsimp only
  congr 1
  · apply Vector.ext fun j hj ↦ ?_
    change vget _ ⟨j, hj⟩ = vget _ ⟨j, hj⟩
    simpa [hj] using (haux n le_rfl ⟨j, hj⟩).1
  · apply Vector.ext fun j hj ↦ ?_
    change vget _ ⟨j, hj⟩ = vget _ ⟨j, hj⟩
    simpa [hj] using (haux n le_rfl ⟨j, hj⟩).2

private theorem rhgRelaxM_cost {B : ℕ} {costM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hB : ∀ i j, (costM i j).countQueries (RealOp.honest inp) ≤ B)
    (s : RHgExecState ℝ n) (i₀ j₁ : Fin n) :
    (rhgRelaxM costM s i₀ j₁).countQueries (RealOp.honest inp) ≤ n * (B + 4) := by
  simp only [rhgRelaxM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
    countQueries_forFinM]
  exact cost_forFinAux_le inp (n := n) (B := B + 3) (f := rhgRelaxStepM costM s i₀ j₁)
    (fun j acc ↦ by
      unfold rhgRelaxStepM
      split_ifs
      · simp
      · simp only [FreeM.countQueries_bind, cost_rLt]
        have hr := rhgRedM_cost inp hB s.y s.z i₀ j
        split_ifs <;> simp <;> omega) n le_rfl (s.minv, s.pred)

private theorem rhgApplyPredM_eval :
    ∀ (fuel : ℕ) (mate : Vector (Option (Fin n)) n) (pred : Vector (Fin n × Option (Fin n)) n)
      (j : Fin n),
      (rhgApplyPredM (Q := Q) fuel mate pred j).eval (RealOp.honest inp) =
        rhgApplyEdges mate (reconstructPred fuel pred j)
  | 0, mate, _, _ => by simp [rhgApplyPredM, reconstructPred, rhgApplyEdges]
  | fuel + 1, mate, pred, j => by
    simp only [rhgApplyPredM, FreeM.eval_bind, reconstructPred]
    cases hp : vget pred j with
    | mk i prev =>
      cases prev with
      | none => simp [rhgApplyEdges]
      | some j' =>
        simp only [rhgApplyEdges, List.foldl_cons]
        exact rhgApplyPredM_eval fuel (vset mate j (some i)) pred j'

private theorem rhgApplyPredM_cost :
    ∀ (fuel : ℕ) (mate : Vector (Option (Fin n)) n) (pred : Vector (Fin n × Option (Fin n)) n)
      (j : Fin n),
      (rhgApplyPredM (Q := Q) fuel mate pred j).countQueries (RealOp.honest inp) ≤ fuel
  | 0, _, _, _ => by simp [rhgApplyPredM]
  | fuel + 1, mate, pred, j => by
    simp only [rhgApplyPredM, FreeM.countQueries_bind, cost_rStep]
    cases hp : vget pred j with
    | mk i prev =>
      cases prev with
      | none => simp
      | some j' =>
        dsimp only
        have h := rhgApplyPredM_cost fuel (vset mate j (some i)) pred j'
        omega

private theorem rhgInitM_eval {costM : Fin n → Fin n → RealM ℝ Q ℝ} {c : Fin n × Fin n → ℝ}
    (hc : ∀ i j, (costM i j).eval (RealOp.honest inp) = c (i, j))
    (y z : Vector ℝ n) (mate : Vector (Option (Fin n)) n) (r : Fin n) :
    (rhgInitM costM y z mate r).eval (RealOp.honest inp) = (rhgInit c y z mate r).toExec := by
  have haux : ∀ k (hk : k ≤ n) (j : Fin n),
      vget ((forFinAux n (rhgInitStepM costM y z r) k hk
        (Vector.replicate n (0 : ℝ))).eval (RealOp.honest inp)) j =
        if j.val < k then rhgRed c y z r j else 0 := by
    intro k
    induction k with
    | zero => intro _ j; simp [vget_replicate]
    | succ k ih =>
      intro hk j
      simp only [eval_forFinAux_succ, rhgInitStepM, FreeM.eval_bind, rhgRedM_eval inp hc,
        FreeM.eval_pure]
      by_cases hj : j = ⟨k, hk⟩
      · subst hj; simp
      · rw [vget_vset_ne _ _ (Ne.symm hj), ih (Nat.le_of_succ_le hk) j]
        have hiff : j.val < k + 1 ↔ j.val < k := by
          have : j.val ≠ k := fun h ↦ hj (Fin.ext h); omega
        simp [hiff]
  simp only [rhgInitM, FreeM.eval_bind, eval_rOfNat, Nat.cast_zero, eval_forFinM, FreeM.eval_pure,
    RHgState.toExec, rhgInit]
  congr 1
  apply Vector.ext fun j hj ↦ ?_
  simpa [vget, hj] using haux n le_rfl ⟨j, hj⟩

private theorem rhgInitM_cost {B : ℕ} {costM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hB : ∀ i j, (costM i j).countQueries (RealOp.honest inp) ≤ B)
    (y z : Vector ℝ n) (mate : Vector (Option (Fin n)) n) (r : Fin n) :
    (rhgInitM costM y z mate r).countQueries (RealOp.honest inp) ≤ n * (B + 3) + 1 := by
  simp only [rhgInitM, FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_zero,
    countQueries_forFinM, FreeM.countQueries_pure, add_zero]
  have h := cost_forFinAux_le inp (n := n) (B := B + 2) (f := rhgInitStepM costM y z r)
    (fun j acc ↦ by
      simp only [rhgInitStepM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
      exact rhgRedM_cost inp hB y z r j) n le_rfl (Vector.replicate n 0)
  have h2 : B + 2 + 1 = B + 3 := by omega
  rw [h2] at h
  omega

private theorem rhgLoopM_eval {costM : Fin n → Fin n → RealM ℝ Q ℝ} {c : Fin n × Fin n → ℝ}
    (hc : ∀ i j, (costM i j).eval (RealOp.honest inp) = c (i, j)) {r : Fin n} :
    ∀ (fuel : ℕ) (s : RHgState n), RHgInv c r s →
      (rhgLoopM costM fuel s.toExec).eval (RealOp.honest inp) = (rhgLoop c fuel s).toExec := by
  intro fuel
  induction fuel with
  | zero => intro s _; simp [rhgLoopM, rhgLoop]
  | succ fuel ih =>
    intro s hs
    simp only [rhgLoopM, rhgLoop, FreeM.eval_bind, rhgArgminM_eval inp s]
    cases ha : rhgArgmin s with
    | none => simp
    | some j₁ =>
      dsimp only
      obtain ⟨hj₁, hmin⟩ := rhgArgmin_some ha
      have hD := rhgInv_dual hs hj₁ hmin
      have hz := rminv_dual_self s hj₁
      have hdual_val : (rhgDualM (Q := Q) s.toExec (vget s.toExec.minv j₁)).eval
          (RealOp.honest inp) = (rhgDual s (vget s.minv j₁)).toExec :=
        rhgDualM_eval inp s (vget s.minv j₁)
      rw [FreeM.eval_bind, hdual_val]
      cases hm : vget s.mate j₁ with
      | none =>
        have hm' : vget (rhgDual s (vget s.minv j₁)).mate j₁ = none := hm
        have hm'' : vget (rhgDual s (vget s.minv j₁)).toExec.mate j₁ = none := hm
        simp only [hm', hm'', FreeM.eval_bind, FreeM.eval_pure, rhgApplyPredM_eval]
        have hrec := rhgInv_reconstructPred_n hD j₁
        simp only [RHgState.toExec] at hrec ⊢
        rw [hrec]
      | some i₀ =>
        have hm' : vget (rhgDual s (vget s.minv j₁)).mate j₁ = some i₀ := hm
        have hm'' : vget (rhgDual s (vget s.minv j₁)).toExec.mate j₁ = some i₀ := hm
        simp only [hm', hm'', FreeM.eval_bind]
        let s1 : RHgState n :=
          { rhgDual s (vget s.minv j₁) with
            used := vset s.used j₁ true, tree := vset s.tree i₀ true }
        have hrel := rhgRelaxM_eval inp hc s1 i₀ j₁
        change (rhgLoopM costM fuel
          ((rhgRelaxM costM s1.toExec i₀ j₁).eval (RealOp.honest inp))).eval
          (RealOp.honest inp) = _
        rw [hrel]
        exact ih (rhgExtend c (rhgDual s (vget s.minv j₁)) j₁ i₀)
          (rhgInv_extend hD hj₁ hz hm')

private theorem rhgLoopM_cost {B : ℕ} {costM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hB : ∀ i j, (costM i j).countQueries (RealOp.honest inp) ≤ B) :
    ∀ (fuel : ℕ) (s : RHgExecState ℝ n),
      (rhgLoopM costM fuel s).countQueries (RealOp.honest inp) ≤ fuel * (n * (B + 13)) := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [rhgLoopM]
  | succ fuel ih =>
    intro s
    simp only [rhgLoopM, FreeM.countQueries_bind]
    have harg := rhgArgminM_cost inp s
    cases (rhgArgminM (Q := Q) s).eval (RealOp.honest inp) with
    | none =>
      simp only [FreeM.countQueries_pure, add_zero]
      have hmul : (fuel + 1) * (n * (B + 13)) = fuel * (n * (B + 13)) + n * B + 13 * n := by ring
      omega
    | some j₁ =>
      simp only [FreeM.countQueries_bind]
      have hdual := rhgDualM_cost inp s (vget s.minv j₁)
      set sD := (rhgDualM (Q := Q) s (vget s.minv j₁)).eval (RealOp.honest inp)
      cases vget sD.mate j₁ with
      | none =>
        simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
        have happ := rhgApplyPredM_cost inp n sD.mate sD.pred j₁
        have hmul : (fuel + 1) * (n * (B + 13)) = fuel * (n * (B + 13)) + n * B + 13 * n := by ring
        omega
      | some i₀ =>
        simp only [FreeM.countQueries_bind]
        set s1 : RHgExecState ℝ n :=
          { sD with used := vset sD.used j₁ true, tree := vset sD.tree i₀ true }
        have hrel := rhgRelaxM_cost inp hB s1 i₀ j₁
        have hrec := ih ((rhgRelaxM costM s1 i₀ j₁).eval (RealOp.honest inp))
        have hmul1 : (fuel + 1) * (n * (B + 13)) =
            fuel * (n * (B + 13)) + n * (B + 4) + 9 * n := by ring
        omega

private theorem rhgPhaseM_cost {B : ℕ} {costM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hB : ∀ i j, (costM i j).countQueries (RealOp.honest inp) ≤ B)
    (y z : Vector ℝ n) (mate : Vector (Option (Fin n)) n) (r : Fin n) :
    (rhgPhaseM costM y z mate r).countQueries (RealOp.honest inp) ≤
      n * n * (B + 13) + n * (B + 3) + 1 := by
  simp only [rhgPhaseM, FreeM.countQueries_bind]
  have h1 := rhgInitM_cost inp hB y z mate r
  have h2 := rhgLoopM_cost inp hB n ((rhgInitM costM y z mate r).eval (RealOp.honest inp))
  have : n * (n * (B + 13)) = n * n * (B + 13) := by ring
  omega

/-- Exact `O(n^3)` query/step bound for `hungarianRealM`. -/
theorem hungarianRealM_cost {B : ℕ} {costM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hB : ∀ i j, (costM i j).countQueries (RealOp.honest inp) ≤ B) :
    (hungarianRealM costM).countQueries (RealOp.honest inp) ≤
      (B + 13) * n ^ 3 + (2 * B + 7) * n ^ 2 + (B + 3) * n + 1 := by
  cases n with
  | zero =>
    simp [hungarianRealM]
  | succ m =>
    simp only [hungarianRealM, FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_zero,
      countQueries_forFinM, eval_forFinM, FreeM.countQueries_pure, add_zero]
    have hy0 := cost_forFinAux_le inp (n := m + 1) (B := (m + 1) * (B + 2) + B)
      (f := rhgFillRowMinStepM costM)
      (fun u acc ↦ by
        simp only [rhgFillRowMinStepM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
        exact rhgRowMinM_cost inp hB u) (m + 1) le_rfl (Vector.replicate (m + 1) 0)
    have hrows := cost_forFinAux_le inp (n := m + 1)
      (B := (m + 1) * (m + 1) * (B + 13) + (m + 1) * (B + 3) + 1)
      (f := rhgRowPhaseStepM costM)
      (fun r s ↦ rhgPhaseM_cost inp hB s.y s.z s.mate r) (m + 1) le_rfl
      ⟨(forFinAux (m + 1) (rhgFillRowMinStepM costM) (m + 1) le_rfl
          (Vector.replicate (m + 1) 0)).eval (RealOp.honest inp),
        Vector.replicate (m + 1) 0, Vector.replicate (m + 1) none,
        Vector.replicate (m + 1) false, Vector.replicate (m + 1) false,
        Vector.replicate (m + 1) 0, Vector.replicate (m + 1) (⟨0, Nat.succ_pos m⟩, none)⟩
    have hexp :
        (m + 1) * ((m + 1) * (B + 2) + B + 1) +
        (m + 1) * ((m + 1) * (m + 1) * (B + 13) + (m + 1) * (B + 3) + 1 + 1) + 1 =
        (B + 13) * (m + 1) ^ 3 + (2 * B + 5) * (m + 1) ^ 2 + (B + 3) * (m + 1) + 1 := by ring
    have hle2 : (2 * B + 5) * (m + 1) ^ 2 ≤ (2 * B + 7) * (m + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- **Correctness of `hungarianRealM`**: for any real cost oracle `costM` evaluating to
`c : Fin n × Fin n → ℝ`, `hungarianRealM costM` returns a minimum-cost perfect matching of
`Fin n × Fin n` together with feasible tight dual potentials `(y, z)`. -/
theorem hungarianRealM_correct {costM : Fin n → Fin n → RealM ℝ Q ℝ} {c : Fin n × Fin n → ℝ}
    (hc : ∀ i j, (costM i j).eval (RealOp.honest inp) = c (i, j)) :
    let res := (hungarianRealM costM).eval (RealOp.honest inp)
    IsMinCostPerfectMatching (fun _ ↦ true) c (mateMatching res.1) ∧
    IsFeasiblePotential (fun _ ↦ true) c (vget res.2.1) (vget res.2.2) ∧
    ∀ e ∈ mateMatching res.1, vget res.2.1 e.1 + vget res.2.2 e.2 = c e := by
  cases n with
  | zero =>
    refine ⟨⟨⟨⟨fun _ _ ↦ rfl, fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u⟩,
        by ext x; exact Fin.elim0 x, by ext x; exact Fin.elim0 x⟩, fun M' _ ↦ ?_⟩,
      fun u ↦ Fin.elim0 u, fun e _ ↦ Fin.elim0 e.1⟩
    have h1 : mateMatching (#v[] : Vector (Option (Fin 0)) 0) = ∅ := by
      ext x; exact Fin.elim0 x.1
    have h2 : M' = ∅ := by ext x; exact Fin.elim0 x.1
    simp [hungarianRealM, h1, h2, matchingCost]
  | succ m =>
    let r0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    have hy0_eq : (forFinAux (m + 1) (rhgFillRowMinStepM costM) (m + 1) le_rfl
        (Vector.replicate (m + 1) (0 : ℝ))).eval (RealOp.honest inp) =
        Vector.ofFn (rhgRowMin c) := by
      have haux : ∀ t (ht : t ≤ m + 1) (u : Fin (m + 1)),
          vget ((forFinAux (m + 1) (rhgFillRowMinStepM costM) t ht
            (Vector.replicate (m + 1) (0 : ℝ))).eval (RealOp.honest inp)) u =
            if u.val < t then rhgRowMin c u else 0 := by
        intro t
        induction t with
        | zero => intro _ u; simp [vget_replicate]
        | succ t iht =>
          intro ht u
          simp only [eval_forFinAux_succ, rhgFillRowMinStepM, FreeM.eval_bind,
            rhgRowMinM_eval inp hc, FreeM.eval_pure]
          by_cases hu : u = ⟨t, ht⟩
          · subst hu; simp
          · rw [vget_vset_ne _ _ (Ne.symm hu), iht (Nat.le_of_succ_le ht) u]
            have hiff : u.val < t + 1 ↔ u.val < t := by
              have : u.val ≠ t := fun h ↦ hu (Fin.ext h); omega
            simp [hiff]
      apply Vector.ext fun i hi ↦ ?_
      simpa [vget, hi] using haux (m + 1) le_rfl ⟨i, hi⟩
    have hrows_eq : ∀ t (ht : t ≤ m + 1),
        (forFinAux (m + 1) (rhgRowPhaseStepM costM) t ht
          (rhgStartState c r0).toExec).eval (RealOp.honest inp) =
        (rhgRowsAux c t ht (rhgStartState c r0)).toExec := by
      intro t
      induction t with
      | zero => intro _; simp [rhgRowsAux]
      | succ t iht =>
        intro ht
        have ht' : t ≤ m + 1 := Nat.le_of_succ_le ht
        simp only [eval_forFinAux_succ, iht ht', rhgRowsAux, rhgRowPhaseStepM]
        obtain ⟨hO, hL⟩ := rhgRowsAux_spec c r0 t ht'
        have hr : (⟨t, ht⟩ : Fin (m + 1)) ∉
            matchedLeft (mateMatching (rhgRowsAux c t ht' (rhgStartState c r0)).mate) := by
          rw [hL]; simp
        have hI := rhgInv_init hO hr
        simp only [rhgPhaseM, rhgPhase, FreeM.eval_bind, RHgState.toExec]
        rw [rhgInitM_eval inp hc, rhgLoopM_eval inp hc (m + 1) _ hI]
        rfl
    have hfinal_eq : (hungarianRealM costM).eval (RealOp.honest inp) =
        let s := rhgRowsAux c (m + 1) le_rfl (rhgStartState c r0)
        (s.mate, s.y, s.z) := by
      simp only [hungarianRealM, FreeM.eval_bind, eval_rOfNat, Nat.cast_zero, eval_forFinM,
        FreeM.eval_pure]
      rw [hy0_eq]
      change (let fin := (forFinAux (m + 1) (rhgRowPhaseStepM costM) (m + 1) le_rfl
        (rhgStartState c r0).toExec).eval (RealOp.honest inp); (fin.mate, fin.y, fin.z)) = _
      rw [hrows_eq (m + 1) le_rfl]
      rfl
    dsimp only
    rw [hfinal_eq]
    obtain ⟨hO, hL⟩ := rhgRowsAux_spec c r0 (m + 1) le_rfl
    set s := rhgRowsAux c (m + 1) le_rfl (rhgStartState c r0)
    have hL' : matchedLeft (mateMatching s.mate) = univ := by
      rw [hL]; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact i.2
    have hR : matchedRight (mateMatching s.mate) = univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [card_matchedRight hO.matching, ← card_matchedLeft hO.matching, hL', Finset.card_univ]
    have hP : IsPerfectMatching (fun _ ↦ true) (mateMatching s.mate) := ⟨hO.matching, hL', hR⟩
    have hf : IsFeasiblePotential (fun _ ↦ true) c (vget s.y) (vget s.z) := fun u v _ ↦ by
      have := hO.feas u v; unfold rhgRed at this; linarith
    have ht : ∀ e ∈ mateMatching s.mate, vget s.y e.1 + vget s.z e.2 = c e := fun ⟨u, v⟩ he ↦ by
      have := hO.tight u v (mem_mateMatching.mp he); unfold rhgRed at this; linarith
    exact ⟨hP.isMinCostPerfectMatching_of_tight hf ht, hf, ht⟩

end RealHungarianMProofs

end Papers.arxiv_1607_02184
