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

public import Papers.arxiv_1607_02184.LinearSSSPTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging Lemmas and Cut-Edge Bounds for HKRS Multi-Level Dijkstra

Completes the HKRS charging proof on `HKRSCall` execution traces (`LinearSSSPTrace.lean`),
proving Lemma 1 (per-region `Cross` bound), Lemma 2 (subset upward-propagation bound), degree-`≤ 3`
cut-tail cardinality bounds, algebraic unrolling across scales `r_m`, and the unconditional
linear-time Real-RAM query bound `hkrsSSSPM_cost`.

## Main definitions

* `OverStart`, `EndBad`, `Cross`: per-call boundary classification.
* `CutVert`: vertices incident to an outgoing level-`m` cut edge.

## Main results

* `cross_region_le`: `X_m(R) ≤ 1 + |TailIn(m, R)| + O_m(R)`.
* `overStart_subset_le`: `O_m(S) ≤ α_{m+1} * (O_{m+1}(par(S)) + X_{m+1}(par(S)))`.
* `card_cutVert_le`: degree-`≤ 3` bound `|CutVert(m)| ≤ 4 * N_m`.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### `OverStart` / `Cross` Classification, Lemma 1, and Lemma 2 -/

section ChargingLemmas

/-- Call starts with an unsettled tree-boundary vertex strictly closer than its internal min. -/
@[expose] def OverStart {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) {m : ℕ} {hm : m ≤ H.K}
    (c : HKRSCall H m hm) : Prop :=
  TrueBdyMin g isSource H hN0 m hm c.reg c.stStart < MinIn H hN0 m hm c.reg c.stStart

/-- Call ends either with an unsettled tree-boundary vertex strictly closer than its internal min
or with its region completely empty of active vertices. -/
@[expose] def EndBad {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) {m : ℕ} {hm : m ≤ H.K}
    (c : HKRSCall H m hm) : Prop :=
  TrueBdyMin g isSource H hN0 m hm c.reg c.stEnd < MinIn H hN0 m hm c.reg c.stEnd ∨
  ∀ x : Fin N, H.anc hN0 m hm x = c.reg → vget c.stEnd.active x = false

/-- Crossing call: starts good (`¬ OverStart`) and ends bad (`EndBad`). -/
@[expose] def Cross {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) {m : ℕ} {hm : m ≤ H.K}
    (c : HKRSCall H m hm) : Prop :=
  ¬ OverStart g isSource H hN0 c ∧ EndBad g isSource H hN0 c

private theorem list_split_first_filter {α : Type*} (p : α → Bool) :
    ∀ (L : List α) (a : α) (rest : List α), L.filter p = a :: rest →
      ∃ pre suf, L = pre ++ a :: suf ∧ (∀ x ∈ pre, p x = false) ∧ p a = true ∧
        suf.filter p = rest := by
  intro L
  induction L with
  | nil => intro a rest h; simp at h
  | cons x xs ih =>
    intro a rest h
    rw [List.filter_cons] at h
    cases hpx : p x with
    | true =>
      rw [hpx] at h; simp only [ite_true, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], xs, rfl, (fun _ hm ↦ by cases hm), hpx, rfl⟩
    | false =>
      rw [hpx] at h; simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨pre, suf, heq, hpre, hpa, hsuf⟩ := ih a rest h
      refine ⟨x :: pre, suf, by rw [heq]; rfl, fun y hy ↦ ?_, hpa, hsuf⟩
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hpx
      · exact hpre y hy'

private theorem list_countP_le_length {α : Type*} (p : α → Bool) (L : List α) :
    L.countP p ≤ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem list_countP_disjoint_or {α : Type*} (p q : α → Bool)
    (hdisj : ∀ x, p x = true → q x = false) (L : List α) :
    L.countP (fun x ↦ p x || q x) = L.countP p + L.countP q := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    cases hp : p x with
    | true => rw [hdisj x hp]; simp; omega
    | false => cases q x <;> simp; omega

private theorem list_countP_flatten {α : Type*} (p : α → Bool) (LL : List (List α)) :
    LL.flatten.countP p = (LL.map (List.countP p)).sum := by
  induction LL with
  | nil => simp
  | cons L rest ih =>
    simp only [List.flatten_cons, List.countP_append, List.map_cons, List.sum_cons, ih]

/-- Every vertex `v : Fin N` has at most ONE `¬ OverStart` level-0 call across any execution. -/
theorem settled_leaf_at_most_one {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {isSource : Vector Bool N} {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ}
    {H : RegionHierarchy N} {hV : H.Valid g P n C_div C_reg}
    {topLimit : ℕ} (rootCall : HKRSCall H H.K le_rfl)
    (hroot : rootCall.Valid g isSource P n C_div C_reg hV topLimit) (v : Fin N)
    [DecidablePred fun c : HKRSCall H 0 (Nat.zero_le _) ↦
      OverStart g isSource H hV.numRegions_zero c] :
    ((rootCall.callsAtLevel 0 (Nat.zero_le _)).countP fun c ↦
        decide (Fin.cast hV.numRegions_zero c.reg = v ∧
          ¬ OverStart g isSource H hV.numRegions_zero c)) ≤ 1 := by
  obtain ⟨hval, hclc⟩ := HKRSCall.Valid.callsAtLevel_chain rootCall hroot 0 (Nat.zero_le _)
  have hK0 : 0 < H.K := by have := H.hK; omega
  have hnone_after : ∀ (L : List (HKRSCall H 0 (Nat.zero_le _))) (s1 s2 : HKRSState ℝ N H),
      (∀ u ∈ L, u.Valid g isSource P n C_div C_reg hV (H.alpha ⟨0, hK0⟩)) →
      HKRSCall.CallListChain g isSource H hV.numRegions_zero L s1 s2 →
      Settled g isSource s1 v →
      (L.countP fun c ↦ decide (Fin.cast hV.numRegions_zero c.reg = v ∧
        ¬ OverStart g isSource H hV.numRegions_zero c)) = 0 := by
    intro L
    induction L with
    | nil => intro _ _ _ _ _; simp
    | cons u rest ih =>
      intro s1 s2 hvs ⟨hs, hev, hrest⟩ hsv
      have hvu := hvs u (List.mem_cons_self ..)
      have hsv_u : Settled g isSource u.stStart v :=
        ⟨by rw [← hs.1]; exact hsv.1, by rw [← hs.2]; exact hsv.2⟩
      have hne_v : Fin.cast hV.numRegions_zero u.reg ≠ v := by
        intro heq
        rcases u with ⟨r, sA, sB, co, _⟩
        have hactA : vget sA.active (Fin.cast hV.numRegions_zero r) = true := hvu.1.1.actBefore
        rw [HKRSCall.reg_mk_zero] at heq
        rw [HKRSCall.stStart_mk_zero] at hsv_u
        rw [heq, hsv_u.2] at hactA; cases hactA
      have hsv_end : Settled g isSource u.stEnd v :=
        hev.settled_preserved hvu.distValid_end hsv_u
      rw [List.countP_cons, decide_eq_false (fun h ↦ hne_v h.1)]
      simpa using ih u.stEnd s2 (fun c hc ↦ hvs c (List.mem_cons_of_mem _ hc)) hrest hsv_end
  have hmain : ∀ (L : List (HKRSCall H 0 (Nat.zero_le _))) (s1 s2 : HKRSState ℝ N H),
      (∀ u ∈ L, u.Valid g isSource P n C_div C_reg hV (H.alpha ⟨0, hK0⟩)) →
      HKRSCall.CallListChain g isSource H hV.numRegions_zero L s1 s2 →
      (L.countP fun c ↦ decide (Fin.cast hV.numRegions_zero c.reg = v ∧
        ¬ OverStart g isSource H hV.numRegions_zero c)) ≤ 1 := by
    intro L
    induction L with
    | nil => intro _ _ _ _; simp
    | cons u rest ih =>
      intro s1 s2 hvs ⟨hs, hev, hrest⟩
      have hvu := hvs u (List.mem_cons_self ..)
      have hvr : ∀ c ∈ rest, c.Valid g isSource P n C_div C_reg hV (H.alpha ⟨0, hK0⟩) :=
        fun c hc ↦ hvs c (List.mem_cons_of_mem _ hc)
      rw [List.countP_cons]
      by_cases hhit : Fin.cast hV.numRegions_zero u.reg = v ∧
          ¬ OverStart g isSource H hV.numRegions_zero u
      · rw [decide_eq_true hhit]
        have hset : Settled g isSource u.stEnd v := by
          rcases u with ⟨r, sA, sB, co, _⟩
          rw [HKRSCall.reg_mk_zero] at hhit
          rw [HKRSCall.stEnd_mk_zero]
          rcases hhit with ⟨hrv, hnot⟩
          have hv_anc : H.anc hV.numRegions_zero 0 (Nat.zero_le _) v = r := by
            rw [RegionHierarchy.anc_zero, ← hrv]; exact Fin.cast_cast _ _
          have hva : vget sA.active v = true := by rw [← hrv]; exact hvu.1.1.actBefore
          have hmin : optToEReal (vget sA.dist v) =
              MinIn H hV.numRegions_zero 0 (Nat.zero_le _) r sA := by
            apply le_antisymm _ (minIn_le hv_anc hva)
            apply le_minIn
            intro y hyr _
            rw [RegionHierarchy.anc_zero] at hyr
            have hyv : y = v := by
              rw [← hrv]
              have hval := congrArg Fin.val hyr; exact Fin.ext hval
            subst hyv; exact le_rfl
          have hle : MinIn H hV.numRegions_zero 0 (Nat.zero_le _) r sA ≤
              TrueBdyMin g isSource H hV.numRegions_zero 0 (Nat.zero_le _) r sA := not_lt.mp hnot
          have hexact := exact_of_minIn_le_trueBdyMin hg hvu.1.1.dvBefore hv_anc hva hmin hle
          have hds : vget sB.dist (Fin.cast hV.numRegions_zero r) =
              vget sA.dist (Fin.cast hV.numRegions_zero r) := hvu.1.1.distSelf
          refine ⟨?_, ?_⟩
          · rw [← hrv, hds, hrv]; exact hexact
          · rw [← hrv]; exact hvu.1.1.actAfter
        rw [hnone_after rest u.stEnd s2 hvr hrest hset]; simp
      · rw [decide_eq_false hhit]
        simpa using ih u.stEnd s2 hvr hrest
  exact hmain _ rootCall.stStart rootCall.stEnd
    (fun u hu ↦ by simpa [hK0] using (hval u hu).1) hclc

/-- Number of level-0 calls on vertices in `S` is at most `S.card` plus the number of `OverStart`
level-0 calls in `S`. -/
theorem level0_count_subset_le {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {isSource : Vector Bool N} {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ}
    {H : RegionHierarchy N} {hV : H.Valid g P n C_div C_reg}
    {topLimit : ℕ} (rootCall : HKRSCall H H.K le_rfl)
    (hroot : rootCall.Valid g isSource P n C_div C_reg hV topLimit) (S : Finset (Fin N))
    [DecidablePred fun c : HKRSCall H 0 (Nat.zero_le _) ↦
      OverStart g isSource H hV.numRegions_zero c] :
    ((rootCall.callsAtLevel 0 (Nat.zero_le _)).countP fun c ↦
        decide (Fin.cast hV.numRegions_zero c.reg ∈ S)) ≤
      S.card + ((rootCall.callsAtLevel 0 (Nat.zero_le _)).countP fun c ↦
        decide (Fin.cast hV.numRegions_zero c.reg ∈ S ∧
          OverStart g isSource H hV.numRegions_zero c)) := by
  set L := rootCall.callsAtLevel 0 (Nat.zero_le _)
  have hsplit : L.countP (fun c ↦ decide (Fin.cast hV.numRegions_zero c.reg ∈ S)) =
      L.countP (fun c ↦ decide (Fin.cast hV.numRegions_zero c.reg ∈ S ∧
        ¬ OverStart g isSource H hV.numRegions_zero c)) +
      L.countP (fun c ↦ decide (Fin.cast hV.numRegions_zero c.reg ∈ S ∧
        OverStart g isSource H hV.numRegions_zero c)) := by
    have hdisj : ∀ c : HKRSCall H 0 (Nat.zero_le _),
        decide (Fin.cast hV.numRegions_zero c.reg ∈ S ∧
          ¬ OverStart g isSource H hV.numRegions_zero c) = true →
        decide (Fin.cast hV.numRegions_zero c.reg ∈ S ∧
          OverStart g isSource H hV.numRegions_zero c) = false := by
      intro c h1; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢
      exact fun h2 ↦ h1.2 h2.2
    rw [← list_countP_disjoint_or _ _ hdisj L]
    congr 1; funext c
    by_cases h1 : Fin.cast hV.numRegions_zero c.reg ∈ S <;>
    by_cases h2 : OverStart g isSource H hV.numRegions_zero c <;> simp [h1, h2]
  have hset_sum : L.countP (fun c ↦ decide (Fin.cast hV.numRegions_zero c.reg ∈ S ∧
        ¬ OverStart g isSource H hV.numRegions_zero c)) =
      ∑ v ∈ S, L.countP (fun c ↦ decide (Fin.cast hV.numRegions_zero c.reg = v ∧
        ¬ OverStart g isSource H hV.numRegions_zero c)) := by
    induction L with
    | nil => simp
    | cons u rest ih =>
      simp only [List.countP_cons, ih]
      by_cases hno : ¬ OverStart g isSource H hV.numRegions_zero u
      · by_cases hmem : Fin.cast hV.numRegions_zero u.reg ∈ S
        · rw [decide_eq_true ⟨hmem, hno⟩]
          have h1 : ∑ v ∈ S, (if decide (Fin.cast hV.numRegions_zero u.reg = v ∧
                ¬ OverStart g isSource H hV.numRegions_zero u) = true then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single (Fin.cast hV.numRegions_zero u.reg)]
            · simp [hno]
            · intro b _ hb; simp [hb.symm]
            · intro habs; exact False.elim (habs hmem)
          rw [Finset.sum_add_distrib, h1]; simp [Nat.add_comm]
        · rw [decide_eq_false (fun h ↦ hmem h.1)]
          have h0 : ∑ v ∈ S, (if decide (Fin.cast hV.numRegions_zero u.reg = v ∧
                ¬ OverStart g isSource H hV.numRegions_zero u) = true then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro b hb
            have hne : Fin.cast hV.numRegions_zero u.reg ≠ b := fun heq ↦ hmem (heq ▸ hb)
            simp [hne]
          rw [Finset.sum_add_distrib, h0]; simp
      · rw [decide_eq_false (fun h ↦ hno h.2)]
        have h0 : ∑ v ∈ S, (if decide (Fin.cast hV.numRegions_zero u.reg = v ∧
              ¬ OverStart g isSource H hV.numRegions_zero u) = true then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [hno]
        rw [Finset.sum_add_distrib, h0]; simp
  have hle_S : L.countP (fun c ↦ decide (Fin.cast hV.numRegions_zero c.reg ∈ S ∧
        ¬ OverStart g isSource H hV.numRegions_zero c)) ≤ S.card := by
    rw [hset_sum]
    calc
      ∑ v ∈ S, L.countP (fun c ↦ decide (Fin.cast hV.numRegions_zero c.reg = v ∧
          ¬ OverStart g isSource H hV.numRegions_zero c))
          ≤ ∑ _v ∈ S, 1 := Finset.sum_le_sum fun v _ ↦ settled_leaf_at_most_one hg rootCall hroot v
      _ = S.card := by simp
  omega

/-- Master Lemma 1 (Per-Region Crossing Bound): for any level `m < H.K` and region `R`,
`X_m(R) ≤ 1 + |TailIn(m, R)| + O_m(R)`. -/
theorem cross_region_le {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {isSource : Vector Bool N} {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ}
    {H : RegionHierarchy N} {hV : H.Valid g P n C_div C_reg}
    {topLimit : ℕ} (rootCall : HKRSCall H H.K le_rfl)
    (hroot : rootCall.Valid g isSource P n C_div C_reg hV topLimit)
    (m : ℕ) (hmK : m < H.K) (R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩))
    [DecidablePred fun c : HKRSCall H m hmK.le ↦ Cross g isSource H hV.numRegions_zero c]
    [DecidablePred fun c : HKRSCall H m hmK.le ↦ OverStart g isSource H hV.numRegions_zero c] :
    let L := (rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)
    (L.countP fun c ↦ decide (Cross g isSource H hV.numRegions_zero c)) ≤
      1 + (TailIn g H hV.numRegions_zero m hmK.le R).card +
      (L.countP fun c ↦ decide (OverStart g isSource H hV.numRegions_zero c)) := by
  classical
  obtain ⟨hval, hclc⟩ := HKRSCall.Valid.callsAtLevel_chain rootCall hroot m hmK.le
  let pR (c : HKRSCall H m hmK.le) : Bool := decide (c.reg = R)
  let overRest (F : List (HKRSCall H m hmK.le)) : ℕ :=
    match F with
    | [] => 0
    | _ :: tail => tail.countP fun c ↦ decide (OverStart g isSource H hV.numRegions_zero c)
  let unsTails (st : HKRSState ℝ N H) : Finset (Fin N) :=
    (TailIn g H hV.numRegions_zero m hmK.le R).filter fun x ↦ Unsettled g isSource st x
  -- Gap witness between any two consecutive calls `c1, c2` on `R`.
  have hgap : ∀ (mid : List (HKRSCall H m hmK.le)) (c1 c2 : HKRSCall H m hmK.le),
      c1.reg = R → c2.reg = R →
      (∀ u ∈ mid, u.reg ≠ R) →
      (∀ u ∈ mid, u.Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hmK⟩)) →
      c1.Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hmK⟩) →
      c2.Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hmK⟩) →
      (∃ x : Fin N, H.anc hV.numRegions_zero m hmK.le x = c2.reg ∧
        vget c2.stStart.active x = true) →
      HKRSCall.CallListChain g isSource H hV.numRegions_zero mid c1.stEnd c2.stStart →
      Cross g isSource H hV.numRegions_zero c1 →
      ¬ OverStart g isSource H hV.numRegions_zero c2 →
      ∃ x ∈ TailIn g H hV.numRegions_zero m hmK.le R,
        Unsettled g isSource c1.stEnd x ∧ Settled g isSource c2.stStart x := by
    intro mid c1 c2 hreg1 hreg2 hmid_ne hmid_val hv1 hv2 hex2 hclc_mid hcross1 hnot2
    have hev_mid := hclc_mid.toEventChain
    have hout : ∀ e ∈ (mid.map (HKRSCall.events hV.numRegions_zero)).flatten,
        H.anc hV.numRegions_zero m hmK.le e.vertex ≠ R := by
      intro e he
      rw [List.mem_flatten] at he
      obtain ⟨ev, hev_m, he_in⟩ := he
      rw [List.mem_map] at hev_m
      obtain ⟨u, hu_mid, rfl⟩ := hev_m
      have hin := (hmid_val u hu_mid).eventChain_and_inRegion.2 e he_in
      rw [hin]; exact hmid_ne u hu_mid
    have hgood2 : MinIn H hV.numRegions_zero m hmK.le R c2.stStart ≤
        TrueBdyMin g isSource H hV.numRegions_zero m hmK.le R c2.stStart := by
      have := not_lt.mp hnot2
      rwa [hreg2] at this
    have hdv2 := hv2.distValid_start
    -- Either `MinIn` drops across `mid` or `TrueBdyMin` strictly increases across `mid`.
    have hmin2_lt_top : MinIn H hV.numRegions_zero m hmK.le R c2.stStart < ⊤ := by
      obtain ⟨y0, hy0, ha0⟩ := hex2
      rw [hreg2] at hy0
      obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp (hdv2.active_some y0 ha0)
      exact lt_of_le_of_lt (minIn_le hy0 ha0) (by
        rw [hd0, optToEReal_some]; exact EReal.coe_lt_top _)
    rcases hcross1.2 with hbdy1 | hemp1
    · rw [hreg1] at hbdy1
      by_cases hbdy_inc : TrueBdyMin g isSource H hV.numRegions_zero m hmK.le R c1.stEnd <
          TrueBdyMin g isSource H hV.numRegions_zero m hmK.le R c2.stStart
      · obtain ⟨x, y, hxne, hxu1, hyR, ht, htx, _⟩ := exists_trueBdyMin_attained hbdy1
        obtain ⟨heXY, _, _, _⟩ := spParent_spec hg ht.1 ht.2.1
        rw [ht.2.2] at heXY
        have hxTail : x ∈ TailIn g H hV.numRegions_zero m hmK.le R :=
          mem_tailIn_iff.mpr ⟨hxne, y, spWt g isSource y, hyR, heXY⟩
        have hxs2 : Settled g isSource c2.stStart x := by
          by_contra hxu2
          have hle := trueBdyMin_le hxne hxu2 hyR ht
          rw [htx] at hle
          exact not_lt_of_ge hle hbdy_inc
        exact ⟨x, hxTail, hxu1, hxs2⟩
      · have hdrop : MinIn H hV.numRegions_zero m hmK.le R c2.stStart <
            MinIn H hV.numRegions_zero m hmK.le R c1.stEnd :=
          lt_of_le_of_lt (hgood2.trans (not_lt.mp hbdy_inc)) hbdy1
        exact hev_mid.exists_settled_tail_of_minIn_drop hg hdv2 hout hdrop hgood2
    · rw [hreg1] at hemp1
      have htop1 : MinIn H hV.numRegions_zero m hmK.le R c1.stEnd = ⊤ := by
        apply le_antisymm le_top
        apply le_minIn
        intro y hyR hya
        rw [hemp1 y hyR] at hya; cases hya
      have hdrop : MinIn H hV.numRegions_zero m hmK.le R c2.stStart <
          MinIn H hV.numRegions_zero m hmK.le R c1.stEnd := htop1.symm ▸ hmin2_lt_top
      exact hev_mid.exists_settled_tail_of_minIn_drop hg hdv2 hout hdrop hgood2
  -- Prove the sharper `overRest` bound by strong induction on `(L.filter pR).length`.
  have hsharp : ∀ (k : ℕ) (L : List (HKRSCall H m hmK.le)) (s1 s2 : HKRSState ℝ N H),
      (L.filter pR).length = k →
      (∀ u ∈ L, u.Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hmK⟩) ∧
        ∃ x : Fin N, H.anc hV.numRegions_zero m hmK.le x = u.reg ∧
          vget u.stStart.active x = true) →
      HKRSCall.CallListChain g isSource H hV.numRegions_zero L s1 s2 →
      ((L.filter pR).countP fun c ↦ decide (Cross g isSource H hV.numRegions_zero c)) ≤
        1 + (unsTails s1).card + overRest (L.filter pR) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro L s1 s2 hlen hall hclcL
      cases hF : L.filter pR with
      | nil => simp [overRest]
      | cons c1 rest1 =>
        cases rest1 with
        | nil =>
          simp only [List.countP_cons, List.countP_nil, zero_add]
          cases decide (Cross g isSource H hV.numRegions_zero c1) <;> simp [overRest]
        | cons c2 rest2 =>
          obtain ⟨pre, suf, hL1, _, hp1, hsufF⟩ := list_split_first_filter pR L c1 (c2 :: rest2) hF
          obtain ⟨mid, post, hsuf2, hmidP, hp2, hpostF⟩ :=
            list_split_first_filter pR suf c2 rest2 hsufF
          have hL_eq : L = pre ++ c1 :: (mid ++ c2 :: post) := by rw [hL1, hsuf2]
          have hreg1 : c1.reg = R := of_decide_eq_true hp1
          have hreg2 : c2.reg = R := of_decide_eq_true hp2
          have hmid_ne : ∀ u ∈ mid, u.reg ≠ R := fun u hu heq ↦ by
            have := hmidP u hu; simp [pR, heq] at this
          rw [hL_eq] at hclcL
          obtain ⟨hclc_pre, hclc_after1⟩ := hclcL.split
          obtain ⟨hclc_mid, hclc_post⟩ := hclc_after1.split
          -- Build `CallListChain (c2 :: post) c2.stStart s2` and apply IH!
          have hall_c2post : ∀ u ∈ c2 :: post,
              u.Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hmK⟩) ∧
              ∃ x : Fin N, H.anc hV.numRegions_zero m hmK.le x = u.reg ∧
                vget u.stStart.active x = true := by
            intro u hu
            apply hall u
            rw [hL_eq]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hu))
          have hv2 := (hall_c2post c2 (List.mem_cons_self ..)).1
          have hex2 := (hall_c2post c2 (List.mem_cons_self ..)).2
          have hclc_c2post : HKRSCall.CallListChain g isSource H hV.numRegions_zero
              (c2 :: post) c2.stStart s2 :=
            ⟨StateDAEq.refl _, hv2.eventChain_and_inRegion.1, hclc_post⟩
          have hF2 : (c2 :: post).filter pR = c2 :: rest2 := by
            rw [List.filter_cons, hp2, hpostF]; rfl
          have hlen2 : ((c2 :: post).filter pR).length < k := by
            rw [hF2]; rw [hF] at hlen; simp only [List.length_cons] at hlen ⊢; omega
          have hih := ih _ hlen2 (c2 :: post) c2.stStart s2 rfl hall_c2post hclc_c2post
          rw [hF2] at hih
          -- Monotonicity of `unsTails`: `unsTails c2.stStart ⊆ unsTails s1`.
          have hclc_to_c2 : HKRSCall.CallListChain g isSource H hV.numRegions_zero
              (pre ++ c1 :: mid) s1 c2.stStart := by
            have hc1_mem : c1 ∈ L := by
              rw [hL_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
            have hv1 := (hall c1 hc1_mem).1
            exact hclc_pre.append ⟨StateDAEq.refl _, hv1.eventChain_and_inRegion.1, hclc_mid⟩
          have hsub_uns : unsTails c2.stStart ⊆ unsTails s1 := by
            intro x hx
            simp only [unsTails, Finset.mem_filter] at hx ⊢
            refine ⟨hx.1, fun hs1 ↦ hx.2 ?_⟩
            exact hclc_to_c2.toEventChain.settled_preserved hv2.distValid_start hs1
          have hcard_le : (unsTails c2.stStart).card ≤ (unsTails s1).card :=
            Finset.card_le_card hsub_uns
          have hover_step : overRest (c1 :: c2 :: rest2) =
              (if OverStart g isSource H hV.numRegions_zero c2 then 1 else 0) +
                overRest (c2 :: rest2) := by
            simp only [overRest, List.countP_cons]
            by_cases h : OverStart g isSource H hV.numRegions_zero c2 <;> simp [h, Nat.add_comm]
          rw [List.countP_cons, hover_step]
          by_cases hc1 : Cross g isSource H hV.numRegions_zero c1
          · rw [decide_eq_true hc1]
            by_cases ho2 : OverStart g isSource H hV.numRegions_zero c2
            · rw [ite_eq_left ho2]; simp only [ite_true]; omega
            · rw [ite_eq_right ho2]
              have hc1_in : c1 ∈ L := by
                rw [hL_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
              have hv1 := (hall c1 hc1_in).1
              have hmid_val : ∀ u ∈ mid, u.Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hmK⟩) :=
                fun u hu ↦ (hall u (by
                  rw [hL_eq]
                  exact List.mem_append_right _
                    (List.mem_cons_of_mem _ (List.mem_append_left _ hu)))).1
              obtain ⟨x, hxTail, hxu1, hxs2⟩ :=
                hgap mid c1 c2 hreg1 hreg2 hmid_ne hmid_val hv1 hv2 hex2 hclc_mid hc1 ho2
              have hxu_s1 : Unsettled g isSource s1 x := fun hs1 ↦ by
                have hclc_to_c1 : HKRSCall.CallListChain g isSource H hV.numRegions_zero
                    (pre ++ [c1]) s1 c1.stEnd :=
                  hclc_pre.append ⟨StateDAEq.refl _, hv1.eventChain_and_inRegion.1,
                    StateDAEq.refl _⟩
                exact hxu1 (hclc_to_c1.toEventChain.settled_preserved hv1.distValid_end hs1)
              have hss : unsTails c2.stStart ⊂ unsTails s1 := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨hsub_uns, fun heq ↦ ?_⟩
                have hx_in : x ∈ unsTails s1 := Finset.mem_filter.mpr ⟨hxTail, hxu_s1⟩
                rw [← heq] at hx_in
                exact (Finset.mem_filter.mp hx_in).2 hxs2
              have hcard_lt : (unsTails c2.stStart).card < (unsTails s1).card :=
                Finset.card_lt_card hss
              simp only [ite_true]; omega
          · rw [decide_eq_false hc1]; simp only [Bool.false_eq_true, ite_false]; omega
  have hallM : ∀ u ∈ rootCall.callsAtLevel m hmK.le,
      u.Valid g isSource P n C_div C_reg hV (H.alpha ⟨m, hmK⟩) ∧
      ∃ x : Fin N, H.anc hV.numRegions_zero m hmK.le x = u.reg ∧
        vget u.stStart.active x = true := by
    intro u hu
    obtain ⟨hvu, hexu⟩ := hval u hu
    exact ⟨by simpa [hmK] using hvu, hexu hmK⟩
  have h1 := hsharp _ (rootCall.callsAtLevel m hmK.le) rootCall.stStart rootCall.stEnd
    rfl hallM hclc
  have h2 : (unsTails rootCall.stStart).card ≤ (TailIn g H hV.numRegions_zero m hmK.le R).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h3 : overRest ((rootCall.callsAtLevel m hmK.le).filter pR) ≤
      ((rootCall.callsAtLevel m hmK.le).filter pR).countP
        (fun c ↦ decide (OverStart g isSource H hV.numRegions_zero c)) := by
    cases (rootCall.callsAtLevel m hmK.le).filter pR with
    | nil => simp [overRest]
    | cons a r =>
      simp only [overRest, List.countP_cons]
      cases decide (OverStart g isSource H hV.numRegions_zero a) <;> simp
  dsimp only [pR] at h1 h3
  exact h1.trans (by omega)

/-- Top-child calls at level `H.K - 1` NEVER start `OverStart` (since root has empty boundary). -/
theorem not_overStart_top_child {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {isSource : Vector Bool N} {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ}
    {H : RegionHierarchy N} {hV : H.Valid g P n C_div C_reg}
    {topLimit : ℕ} (rootCall : HKRSCall H H.K le_rfl)
    (hroot : rootCall.Valid g isSource P n C_div C_reg hV topLimit)
    (c : HKRSCall H (H.K - 1) (Nat.sub_le H.K 1))
    (hc : c ∈ rootCall.callsAtLevel (H.K - 1) (Nat.sub_le H.K 1)) :
    ¬ OverStart g isSource H hV.numRegions_zero c := by
  have haux : ∀ (k : ℕ) (hk : k ≤ H.K) (hk_pos : 0 < k) (rc : HKRSCall H k hk),
      rc.Valid g isSource P n C_div C_reg hV topLimit →
      (∀ x : Fin N, H.anc hV.numRegions_zero k hk x = rc.reg) →
      ∀ c' ∈ rc.callsAtLevel (k - 1) (Nat.sub_le k 1),
        ¬ OverStart g isSource H hV.numRegions_zero c' := by
    intro k
    cases k with
    | zero => intro _ h0; omega
    | succ m =>
      intro hm _ rc hrc hall c' hc'
      have hself : rc.callsAtLevel (m + 1) le_rfl = [rc] := HKRSCall.callsAtLevel_self rc
      have hst := rc.callsAtLevel_step (j := m) le_rfl
      rw [hself] at hst
      simp only [List.map_singleton, List.flatten_singleton] at hst
      have hch_mem : c' ∈ rc.children := by
        change c' ∈ rc.callsAtLevel m (Nat.le_succ m) at hc'
        rwa [hst] at hc'
      obtain ⟨hpar, hvc, hmin_eq, _, _⟩ :=
        (HKRSCall.ChildChain.stepProps_to_end hrc.2.2.2.2.2.2).2 c' hch_mem
      intro hover
      obtain ⟨x', _, hx'ne, _, _, _, _⟩ :=
        trueBdyMin_parent_lt_of_child_lt hg hpar hvc.distValid_start hmin_eq hover
      exact hx'ne (hall x')
  have hall_top : ∀ x : Fin N, H.anc hV.numRegions_zero H.K le_rfl x = rootCall.reg := by
    intro x
    apply Fin.ext
    have htop := hV.numRegions_top
    have h1 := (H.anc hV.numRegions_zero H.K le_rfl x).isLt
    have h2 := rootCall.reg.isLt
    omega
  exact haux H.K le_rfl H.hK rootCall hroot hall_top c hc

/-- Master Lemma 2 (Subset Upward-Propagation Bound): for `m + 1 < H.K` and any parent-closed
region predicates `Pred → PredP`,
`O_m(Pred) ≤ α_{m+1} * (O_{m+1}(PredP) + X_{m+1}(PredP))`. -/
theorem overStart_subset_le {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {isSource : Vector Bool N} {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ}
    {H : RegionHierarchy N} {hV : H.Valid g P n C_div C_reg}
    {topLimit : ℕ} (rootCall : HKRSCall H H.K le_rfl)
    (hroot : rootCall.Valid g isSource P n C_div C_reg hV topLimit)
    (m : ℕ) (hm1 : m + 1 < H.K)
    (Pred : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (by omega)⟩) → Prop)
    (PredP : Fin (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm1.le⟩) → Prop)
    (hclosed : ∀ r, Pred r → PredP (vget (H.parent ⟨m, by omega⟩) r))
    [DecidablePred Pred] [DecidablePred PredP]
    [DecidablePred fun c : HKRSCall H m (Nat.le_of_succ_le hm1.le) ↦
      OverStart g isSource H hV.numRegions_zero c]
    [DecidablePred fun p : HKRSCall H (m + 1) hm1.le ↦
      OverStart g isSource H hV.numRegions_zero p]
    [DecidablePred fun p : HKRSCall H (m + 1) hm1.le ↦
      Cross g isSource H hV.numRegions_zero p] :
    ((rootCall.callsAtLevel m (Nat.le_of_succ_le hm1.le)).countP fun c ↦
        decide (Pred c.reg ∧ OverStart g isSource H hV.numRegions_zero c)) ≤
      hkrsAlphaSeq P (m + 1) *
        (((rootCall.callsAtLevel (m + 1) hm1.le).countP fun p ↦
            decide (PredP p.reg ∧ OverStart g isSource H hV.numRegions_zero p)) +
         ((rootCall.callsAtLevel (m + 1) hm1.le).countP fun p ↦
            decide (PredP p.reg ∧ Cross g isSource H hV.numRegions_zero p))) := by
  rw [rootCall.callsAtLevel_step hm1.le, list_countP_flatten]
  obtain ⟨hvalP, _⟩ := HKRSCall.Valid.callsAtLevel_chain rootCall hroot (m + 1) hm1.le
  have hdisj : ∀ p : HKRSCall H (m + 1) hm1.le,
      decide (PredP p.reg ∧ OverStart g isSource H hV.numRegions_zero p) = true →
      decide (PredP p.reg ∧ Cross g isSource H hV.numRegions_zero p) = false := by
    intro p h1; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢
    exact fun h2 ↦ h2.2.1 h1.2
  rw [← list_countP_disjoint_or _ _ hdisj]
  have hper : ∀ p ∈ rootCall.callsAtLevel (m + 1) hm1.le,
      (p.children.countP fun c ↦
          decide (Pred c.reg ∧ OverStart g isSource H hV.numRegions_zero c)) ≤
        hkrsAlphaSeq P (m + 1) *
          if (decide (PredP p.reg ∧ OverStart g isSource H hV.numRegions_zero p) ||
              decide (PredP p.reg ∧
                Cross g isSource H hV.numRegions_zero p)) = true then 1 else 0 := by
    intro p hp
    by_cases hex : ∃ c ∈ p.children, Pred c.reg ∧ OverStart g isSource H hV.numRegions_zero c
    · obtain ⟨c, hc_mem, hc_pred, hc_over⟩ := hex
      have hvp := (hvalP p hp).1
      rw [dite_eq_left hm1] at hvp
      obtain ⟨hpar, hvc, hmin_eq, _, hsp_end⟩ :=
        (HKRSCall.ChildChain.stepProps_to_end hvp.2.2.2.2.2.2).2 c hc_mem
      have hpredP : PredP p.reg := hpar ▸ hclosed c.reg hc_pred
      obtain ⟨x', y', hx'ne, hy'P, ht', hx'u, hx'lt⟩ :=
        trueBdyMin_parent_lt_of_child_lt hg hpar hvc.distValid_start hmin_eq hc_over
      have hx'u_end : Unsettled g isSource p.stEnd x' :=
        unsettled_preserved_outside hsp_end hx'ne hx'u
      have hmin_le_end : MinIn H hV.numRegions_zero (m + 1) hm1.le p.reg c.stStart ≤
          MinIn H hV.numRegions_zero (m + 1) hm1.le p.reg p.stEnd := by
        apply le_minIn
        intro y hyP hya
        exact hsp_end.min_active_preserved
          (fun z ↦ H.anc hV.numRegions_zero (m + 1) hm1.le z = p.reg)
          (MinIn H hV.numRegions_zero (m + 1) hm1.le p.reg c.stStart)
          (fun _ hz ↦ hz) (fun z hz hza ↦ minIn_le hz hza) y hyP hya
      have hendBad : EndBad g isSource H hV.numRegions_zero p :=
        Or.inl (lt_of_le_of_lt (trueBdyMin_le hx'ne hx'u_end hy'P ht')
          (lt_of_lt_of_le hx'lt hmin_le_end))
      have hor : OverStart g isSource H hV.numRegions_zero p ∨
          Cross g isSource H hV.numRegions_zero p := by
        by_cases ho : OverStart g isSource H hV.numRegions_zero p
        · exact Or.inl ho
        · exact Or.inr ⟨ho, hendBad⟩
      have hcond : (decide (PredP p.reg ∧ OverStart g isSource H hV.numRegions_zero p) ||
          decide (PredP p.reg ∧ Cross g isSource H hV.numRegions_zero p)) = true := by
        rcases hor with ho | hc
        · simp [hpredP, ho]
        · simp [hpredP, hc]
      rw [ite_eq_left hcond, mul_one]
      have hlen := hvp.2.2.1
      rw [hV.alpha_eq ⟨m + 1, hm1⟩] at hlen
      exact (list_countP_le_length _ p.children).trans hlen
    · push Not at hex
      have h0 : p.children.countP (fun c ↦
          decide (Pred c.reg ∧ OverStart g isSource H hV.numRegions_zero c)) = 0 := by
        rw [List.countP_eq_zero]
        intro c hc hdec
        rw [decide_eq_true_eq] at hdec
        exact hex c hc hdec.1 hdec.2
      rw [h0]; exact Nat.zero_le _
  -- Sum `hper` over the list `rootCall.callsAtLevel (m + 1) hm1.le`.
  have hsum_le : ∀ (L : List (HKRSCall H (m + 1) hm1.le)) (f : HKRSCall H (m + 1) hm1.le → ℕ)
      (q : HKRSCall H (m + 1) hm1.le → Bool) (A : ℕ),
      (∀ p ∈ L, f p ≤ A * if q p = true then 1 else 0) →
      (L.map f).sum ≤ A * L.countP q := by
    intro L f q A
    induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      have h1 := h x (List.mem_cons_self ..)
      have h2 := ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
      cases hqx : q x <;> simp [hqx] at h1 ⊢ <;> nlinarith
  rw [List.map_map]
  exact hsum_le _ _ _ _ hper

end ChargingLemmas

/-! ### Degree-`≤ 3` Cut-Tail Cardinality Bounds -/

section DegreeCutBounds

/-- Vertices with at least one outgoing level-`m` cut edge in `g`. -/
noncomputable def CutVert {N : ℕ} (g : AdjDigraph ℝ N) (H : RegionHierarchy N)
    (hN0 : H.numRegions 0 = N) (m : ℕ) (hm : m ≤ H.K) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun v : Fin N ↦
    ∃ w wt, g.HasEdge v w wt ∧ H.anc hN0 m hm v ≠ H.anc hN0 m hm w

theorem mem_cutVert_iff {N : ℕ} {g : AdjDigraph ℝ N} {H : RegionHierarchy N}
    {hN0 : H.numRegions 0 = N} {m : ℕ} {hm : m ≤ H.K} {v : Fin N} :
    v ∈ CutVert g H hN0 m hm ↔
      ∃ w wt, g.HasEdge v w wt ∧ H.anc hN0 m hm v ≠ H.anc hN0 m hm w := by
  classical
  simp [CutVert]

theorem card_outNeighbors_le {N : ℕ} (g : AdjDigraph ℝ N) (x : Fin N)
    [DecidablePred fun y : Fin N ↦ ∃ wt, g.HasEdge x y wt] :
    (Finset.univ.filter fun y : Fin N ↦ ∃ wt, g.HasEdge x y wt).card ≤ g.outDeg x := by
  classical
  have hsub : (Finset.univ.filter fun y : Fin N ↦ ∃ wt, g.HasEdge x y wt) ⊆
      ((vget g.outAdj x).map Prod.fst).toFinset := by
    intro y hy
    obtain ⟨wt, he⟩ := (Finset.mem_filter.mp hy).2
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨(y, wt), (AdjDigraph.hasEdge_iff g x y wt).mp he, rfl⟩
  calc
    (Finset.univ.filter fun y : Fin N ↦ ∃ wt, g.HasEdge x y wt).card
        ≤ ((vget g.outAdj x).map Prod.fst).toFinset.card := Finset.card_le_card hsub
    _ ≤ ((vget g.outAdj x).map Prod.fst).length := List.toFinset_card_le _
    _ = g.outDeg x := by rw [List.length_map, AdjDigraph.outDeg_eq]

theorem card_inNeighbors_le {N : ℕ} (g : AdjDigraph ℝ N) (y : Fin N)
    [DecidablePred fun x : Fin N ↦ ∃ wt, g.HasEdge x y wt] :
    (Finset.univ.filter fun x : Fin N ↦ ∃ wt, g.HasEdge x y wt).card ≤ g.inDeg y := by
  classical
  rw [AdjDigraph.inDeg_eq]
  calc
    (Finset.univ.filter fun x : Fin N ↦ ∃ wt, g.HasEdge x y wt).card
        = ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ ∃ wt, g.HasEdge x y wt), 1 := by simp
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ ∃ wt, g.HasEdge x y wt),
          ((vget g.outAdj x).filter (fun e ↦ e.1 == y)).length := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨wt, he⟩ := (Finset.mem_filter.mp hx).2
        have hmem : (y, wt) ∈ (vget g.outAdj x).filter (fun e ↦ e.1 == y) :=
          List.mem_filter.mpr ⟨(AdjDigraph.hasEdge_iff g x y wt).mp he, by simp⟩
        exact List.length_pos_of_mem hmem
    _ ≤ ∑ x : Fin N, ((vget g.outAdj x).filter (fun e ↦ e.1 == y)).length :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

theorem card_tailIn_le_region {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) (hin : ∀ y, g.inDeg y ≤ 3)
    {m : ℕ} (hm1 : 1 ≤ m) (hmK : m < H.K)
    (R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩)) :
    (TailIn g H hV.numRegions_zero m hmK.le R).card ≤ 3 * C_reg * hkrsRSeq P m := by
  classical
  obtain ⟨B, hB_mem, hB_card⟩ := hV.region_size_le m hm1 hmK R
  have hsub : TailIn g H hV.numRegions_zero m hmK.le R ⊆
      B.biUnion fun y ↦ Finset.univ.filter fun x : Fin N ↦ ∃ wt, g.HasEdge x y wt := by
    intro x hx
    obtain ⟨_, y, wt, hyR, he⟩ := mem_tailIn_iff.mp hx
    exact Finset.mem_biUnion.mpr ⟨y, (hB_mem y).mpr hyR,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, wt, he⟩⟩
  rw [hV.rSeq_eq] at hB_card
  calc
    (TailIn g H hV.numRegions_zero m hmK.le R).card
        ≤ (B.biUnion fun y ↦ Finset.univ.filter fun x : Fin N ↦ ∃ wt, g.HasEdge x y wt).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ y ∈ B, (Finset.univ.filter fun x : Fin N ↦ ∃ wt, g.HasEdge x y wt).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ B, 3 := Finset.sum_le_sum fun y _ ↦ (card_inNeighbors_le g y).trans (hin y)
    _ = 3 * B.card := by simp [Nat.mul_comm]
    _ ≤ 3 * (C_reg * hkrsRSeq P m) := Nat.mul_le_mul_left 3 hB_card
    _ = 3 * C_reg * hkrsRSeq P m := by ring

theorem sum_card_tailIn_le {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) (hout : ∀ x, g.outDeg x ≤ 3) (hin : ∀ y, g.inDeg y ≤ 3)
    {m : ℕ} (hm1 : 1 ≤ m) (hmK : m < H.K) :
    ∑ R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩),
        (TailIn g H hV.numRegions_zero m hmK.le R).card ≤
      6 * H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ := by
  classical
  obtain ⟨S, hS_card, hS_cut⟩ := hV.cut_localized m hm1 hmK
  -- Count pairs `(R, x)` with `x ∈ TailIn m R` via `S`.
  let Pset : Finset (Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩) × Fin N) :=
    Finset.univ.biUnion fun R ↦ (TailIn g H hV.numRegions_zero m hmK.le R).map
      ⟨fun x ↦ (R, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hP_card : Pset.card = ∑ R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩),
      (TailIn g H hV.numRegions_zero m hmK.le R).card := by
    rw [Finset.card_biUnion]
    · simp
    · intro R1 _ R2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  let A : Finset (Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩) × Fin N) :=
    S.biUnion fun x ↦ (Finset.univ.filter fun y : Fin N ↦ ∃ wt, g.HasEdge x y wt).image
      fun y ↦ (H.anc hV.numRegions_zero m hmK.le y, x)
  let B : Finset (Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩) × Fin N) :=
    S.biUnion fun y ↦ (Finset.univ.filter fun x : Fin N ↦ ∃ wt, g.HasEdge x y wt).image
      fun x ↦ (H.anc hV.numRegions_zero m hmK.le y, x)
  have hsub : Pset ⊆ A ∪ B := by
    rintro ⟨R, x⟩ hmem
    simp only [Pset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map] at hmem
    obtain ⟨R', x', hx', heq⟩ := hmem
    have hR : R' = R := (Prod.mk.inj heq).1
    have hx : x' = x := (Prod.mk.inj heq).2
    cases hR; cases hx
    obtain ⟨hxne, y, wt, hyR, he⟩ := mem_tailIn_iff.mp hx'
    have hxy_ne : H.anc hV.numRegions_zero m hmK.le x ≠ H.anc hV.numRegions_zero m hmK.le y := by
      rw [hyR]; exact hxne
    rw [Finset.mem_union]
    rcases hS_cut x y wt he hxy_ne with hxS | hyS
    · left
      refine Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_image.mpr
        ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, wt, he⟩, by rw [hyR]⟩⟩
    · right
      refine Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, wt, he⟩, by rw [hyR]⟩⟩
  have hA_le : A.card ≤ 3 * S.card := by
    calc
      A.card ≤ ∑ x ∈ S, ((Finset.univ.filter fun y : Fin N ↦ ∃ wt, g.HasEdge x y wt).image
          fun y ↦ (H.anc hV.numRegions_zero m hmK.le y, x)).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ S, (Finset.univ.filter fun y : Fin N ↦ ∃ wt, g.HasEdge x y wt).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _x ∈ S, 3 := Finset.sum_le_sum fun x _ ↦ (card_outNeighbors_le g x).trans (hout x)
      _ = 3 * S.card := by simp [Nat.mul_comm]
  have hB_le : B.card ≤ 3 * S.card := by
    calc
      B.card ≤ ∑ y ∈ S, ((Finset.univ.filter fun x : Fin N ↦ ∃ wt, g.HasEdge x y wt).image
          fun x ↦ (H.anc hV.numRegions_zero m hmK.le y, x)).card := Finset.card_biUnion_le
      _ ≤ ∑ y ∈ S, (Finset.univ.filter fun x : Fin N ↦ ∃ wt, g.HasEdge x y wt).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _y ∈ S, 3 := Finset.sum_le_sum fun y _ ↦ (card_inNeighbors_le g y).trans (hin y)
      _ = 3 * S.card := by simp [Nat.mul_comm]
  rw [← hP_card]
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  omega

theorem card_cutVert_le {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) (hin : ∀ y, g.inDeg y ≤ 3)
    {m : ℕ} (hm1 : 1 ≤ m) (hmK : m < H.K) :
    (CutVert g H hV.numRegions_zero m hmK.le).card ≤
      4 * H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ := by
  classical
  obtain ⟨S, hS_card, hS_cut⟩ := hV.cut_localized m hm1 hmK
  have hsub : CutVert g H hV.numRegions_zero m hmK.le ⊆
      S ∪ S.biUnion fun w ↦ Finset.univ.filter fun v : Fin N ↦ ∃ wt, g.HasEdge v w wt := by
    intro v hv
    obtain ⟨w, wt, he, hne⟩ := mem_cutVert_iff.mp hv
    rw [Finset.mem_union]
    rcases hS_cut v w wt he hne with hvS | hwS
    · exact Or.inl hvS
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨w, hwS,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, wt, he⟩⟩)
  have hB : (S.biUnion fun w ↦ Finset.univ.filter fun v : Fin N ↦ ∃ wt, g.HasEdge v w wt).card ≤
      3 * S.card := by
    calc
      _ ≤ ∑ w ∈ S, (Finset.univ.filter fun v : Fin N ↦ ∃ wt, g.HasEdge v w wt).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ S, 3 := Finset.sum_le_sum fun w _ ↦ (card_inNeighbors_le g w).trans (hin w)
      _ = 3 * S.card := by simp [Nat.mul_comm]
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

end DegreeCutBounds

/-! ### Algebraic Scale Bounds & Final `O(N + n)` Query Bound (`hkrsSSSPM_cost`) -/

section ScaleHelpers

/-- Geometric helper `∑_{j=1}^{ℓ-1} r_j^2 ≤ 2 * r_ℓ^δ` for `ℓ ≥ 1`. -/
theorem hkrs_sum_sq_le_next_rpow (P : SepParams) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ j ∈ Finset.Icc 1 (ℓ - 1), (hkrsRSeq P j : ℝ) ^ 2 ≤
      2 * (hkrsRSeq P ℓ : ℝ) ^ hkrsDelta P := by
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    simp only [tsub_self, Order.lt_one_iff, Icc_eq_empty_of_lt, sum_empty]
    positivity
  · have hℓ2 : 1 ≤ ℓ - 1 := by omega
    -- Show by induction on `k` that `∑_{j=1}^k r_j^2 ≤ 2 * r_k^2` (since `2 * r_j ≤ r_{j+1}`).
    have hsum_sq : ∀ k, 1 ≤ k →
        ∑ j ∈ Finset.Icc 1 k, (hkrsRSeq P j : ℝ) ^ 2 ≤ 2 * (hkrsRSeq P k : ℝ) ^ 2 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          simp only [Finset.Icc_self, Finset.sum_singleton]
          nlinarith
        | succ k' =>
          have hIcc : Finset.Icc 1 (k' + 2) = insert (k' + 2) (Finset.Icc 1 (k' + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hprev := ih (by omega)
          have hdbl : 2 * (hkrsRSeq P (k' + 1) : ℝ) ≤ (hkrsRSeq P (k' + 2) : ℝ) := by
            exact_mod_cast hkrsRSeq_double P (m := k' + 1) (by omega)
          have hnn : (0 : ℝ) ≤ (hkrsRSeq P (k' + 1) : ℝ) := Nat.cast_nonneg _
          nlinarith
    have h1 := hsum_sq (ℓ - 1) hℓ2
    have h2 := hkrsRSeq_sq_le_next P (m := ℓ - 1) hℓ2
    have hsub : ℓ - 1 + 1 = ℓ := by omega
    rw [hsub] at h2
    linarith

/-- Sum of `countP (reg = R ∧ P)` over all `R : Fin M` equals `countP P`. -/
theorem sum_countP_by_reg {α : Type*} {M : ℕ} (f : α → Fin M) (p : α → Bool)
    (L : List α) :
    ∑ R : Fin M, (L.filter fun x ↦ decide (f x = R)).countP p = L.countP p := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons, ← ih]
    have h1 : ∀ R : Fin M,
        (if decide (f x = R) = true then x :: xs.filter (fun y ↦ decide (f y = R))
         else xs.filter (fun y ↦ decide (f y = R))).countP p =
        (xs.filter (fun y ↦ decide (f y = R))).countP p +
          if f x = R ∧ p x = true then 1 else 0 := by
      intro R
      by_cases hfx : f x = R
      · rw [decide_eq_true hfx, ite_eq_left rfl, List.countP_cons]
        cases hpx : p x <;> simp [hfx]
      · rw [decide_eq_false hfx, ite_eq_right Bool.false_ne_true]
        simp [hfx]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    cases hpx : p x with
    | true =>
      simp only [and_true]
      rw [Finset.sum_eq_single (f x)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    | false =>
      simp



theorem callsAtLevel_length_of_eq {N : ℕ} {H : RegionHierarchy N} {m1 m2 : ℕ}
    {hm2 : m2 ≤ H.K} (heq : m1 = m2) (hm1 : m1 ≤ m2) (c : HKRSCall H m2 hm2) :
    (c.callsAtLevel m1 hm1).length = 1 := by
  subst heq
  rw [HKRSCall.callsAtLevel_self]
  rfl

theorem hkrsGeom_pos (c : ℝ) (hc : 0 < c) : 0 < (1 - (2 : ℝ) ^ (-c))⁻¹ := by
  apply inv_pos.mpr
  have hlt : (2 : ℝ) ^ (-c) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hc)
  linarith

theorem hkrsNumRegions_le {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N} (hV : H.Valid g P n C_div C_reg)
    (m : ℕ) (hm1 : 1 ≤ m) (hmK : m < H.K) :
    (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ : ℝ) ≤
      max 0 C_div * (n : ℝ) / (hkrsRSeq P m : ℝ) ^ (1 - P.c) := by
  have h1 := hV.numRegions_le m hm1 hmK
  rw [hV.rSeq_eq] at h1
  have hr : (0 : ℝ) < (hkrsRSeq P m : ℝ) := by
    have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm1)
    exact_mod_cast (by omega : 0 < hkrsRSeq P m)
  have hden : 0 < (hkrsRSeq P m : ℝ) ^ (1 - P.c) := Real.rpow_pos_of_pos hr _
  have hmul : C_div * (n : ℝ) ≤ max 0 C_div * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  exact h1.trans (div_le_div_of_nonneg_right hmul hden.le)

/-- Total number of `extractRegionM` calls at level `m` inside `rootCall`. -/
@[expose] def hkrsE {N : ℕ} {H : RegionHierarchy N} (rootCall : HKRSCall H H.K le_rfl)
    (m : ℕ) : ℕ :=
  if hm : m ≤ H.K then (rootCall.callsAtLevel m hm).length else 0

theorem hkrsE_eq {N : ℕ} {H : RegionHierarchy N} (rootCall : HKRSCall H H.K le_rfl)
    {m : ℕ} (hm : m ≤ H.K) :
    hkrsE rootCall m = (rootCall.callsAtLevel m hm).length := by
  simp [hkrsE, hm]

/-- Number of over-start calls at level `m` inside `rootCall`. -/
noncomputable def hkrsO {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    {H : RegionHierarchy N} (hN0 : H.numRegions 0 = N) (rootCall : HKRSCall H H.K le_rfl)
    (m : ℕ) : ℕ := by
  classical
  exact if hm : m ≤ H.K then
    (rootCall.callsAtLevel m hm).countP fun c ↦ decide (OverStart g isSource H hN0 c)
  else 0

/-- Number of crossing calls at level `m` inside `rootCall`. -/
noncomputable def hkrsX {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    {H : RegionHierarchy N} (hN0 : H.numRegions 0 = N) (rootCall : HKRSCall H H.K le_rfl)
    (m : ℕ) : ℕ := by
  classical
  exact if hm : m ≤ H.K then
    (rootCall.callsAtLevel m hm).countP fun c ↦ decide (Cross g isSource H hN0 c)
  else 0


theorem hkrsO_eq {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    {H : RegionHierarchy N} (hN0 : H.numRegions 0 = N) (rootCall : HKRSCall H H.K le_rfl)
    {m : ℕ} (hm : m ≤ H.K)
    [DecidablePred fun c : HKRSCall H m hm ↦ OverStart g isSource H hN0 c] :
    hkrsO g isSource hN0 rootCall m =
      (rootCall.callsAtLevel m hm).countP fun c ↦ decide (OverStart g isSource H hN0 c) := by
  classical
  simp only [hkrsO, dite_eq_left hm]
  apply List.countP_congr
  intro c _
  simp

theorem hkrsX_eq {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    {H : RegionHierarchy N} (hN0 : H.numRegions 0 = N) (rootCall : HKRSCall H H.K le_rfl)
    {m : ℕ} (hm : m ≤ H.K)
    [DecidablePred fun c : HKRSCall H m hm ↦ Cross g isSource H hN0 c] :
    hkrsX g isSource hN0 rootCall m =
      (rootCall.callsAtLevel m hm).countP fun c ↦ decide (Cross g isSource H hN0 c) := by
  classical
  simp only [hkrsX, dite_eq_left hm]
  apply List.countP_congr
  intro c _
  simp

/-- Part 1: Global `X_m`, `O_m`, and level-0 `E_0` bounds across all levels. -/
theorem hkrs_overStart_bounds {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    (hout : ∀ x, g.outDeg x ≤ 3) (hin : ∀ y, g.inDeg y ≤ 3)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    {hV : H.Valid g P n C_div C_reg} {isSource : Vector Bool N} {topLimit : ℕ}
    (rootCall : HKRSCall H H.K le_rfl)
    (hroot : rootCall.Valid g isSource P n C_div C_reg hV topLimit) :
    let Cd := max 0 C_div
    let δ := hkrsDelta P
    let G3 := (1 - (2 : ℝ) ^ (-(3 * δ)))⁻¹
    let CO := 7 * Cd * G3
    (∀ m (_ : 1 ≤ m) (hmK : m < H.K),
      hkrsX g isSource hV.numRegions_zero rootCall m ≤
        7 * H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ +
          hkrsO g isSource hV.numRegions_zero rootCall m) ∧
    (∀ m (_ : m < H.K),
      (hkrsO g isSource hV.numRegions_zero rootCall m : ℝ) ≤
        CO * (n : ℝ) * ((hkrsRSeq P (m + 1) : ℝ) ^ (3 * δ))⁻¹) ∧
    (∀ m (_ : m < H.K), (hkrsO g isSource hV.numRegions_zero rootCall m : ℝ) ≤ CO * (n : ℝ)) ∧
    ((hkrsE rootCall 0 : ℝ) ≤ (N : ℝ) + CO * (n : ℝ)) := by
  classical
  set Cd := max 0 C_div
  set δ := hkrsDelta P
  have hδ : 0 < δ := hkrsDelta_pos P
  have hgeom_pos : ∀ c : ℝ, 0 < c → 0 < (1 - (2 : ℝ) ^ (-c))⁻¹ := hkrsGeom_pos
  set G1 := (1 - (2 : ℝ) ^ (-δ))⁻¹
  set G2 := (1 - (2 : ℝ) ^ (-(2 * δ)))⁻¹
  set G3 := (1 - (2 : ℝ) ^ (-(3 * δ)))⁻¹
  set G5 := (1 - (2 : ℝ) ^ (-(5 * δ)))⁻¹
  set G6 := (1 - (2 : ℝ) ^ (-(6 * δ)))⁻¹
  have hG1 : 0 < G1 := hkrsGeom_pos δ hδ
  have hG2 : 0 < G2 := hkrsGeom_pos (2 * δ) (by linarith)
  have hG3 : 0 < G3 := hkrsGeom_pos (3 * δ) (by linarith)
  have hG5 : 0 < G5 := hkrsGeom_pos (5 * δ) (by linarith)
  have hG6 : 0 < G6 := hkrsGeom_pos (6 * δ) (by linarith)
  set H0 := hkrsHeapOpCost P C_reg 0
  set HC := 3 * (Nat.clog 2 C_reg : ℝ) + 17
  set CO := 7 * Cd * G3
  set Cemp := 7 * Cd + 2 * CO
  set CE := 1 + CO + Cemp * G3 + Cemp
  have hCd_nn : 0 ≤ Cd := le_max_left _ _
  have hH0_pos : 0 < H0 := hkrsHeapOpCost_pos P C_reg 0
  have hHC_pos : 0 < HC := by positivity
  have hCO_nn : 0 ≤ CO := by positivity
  have hCemp_nn : 0 ≤ Cemp := by positivity
  have hCE_pos : 1 ≤ CE := by
    have : 0 ≤ CO + Cemp * G3 + Cemp := by positivity
    linarith
  have hr_ge16 : ∀ m, 1 ≤ m → (16 : ℝ) ≤ (hkrsRSeq P m : ℝ) := fun m hm ↦ by
    have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm)
    exact_mod_cast this
  have hr_pos : ∀ m, 1 ≤ m → (0 : ℝ) < (hkrsRSeq P m : ℝ) := fun m hm ↦ by
    linarith [hr_ge16 m hm]
  have hr_ge1 : ∀ m, 1 ≤ m → (1 : ℝ) ≤ (hkrsRSeq P m : ℝ) := fun m hm ↦ by
    linarith [hr_ge16 m hm]
  have hnum_le : ∀ m (hm1 : 1 ≤ m) (hmK : m < H.K),
      (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ : ℝ) ≤
        Cd * (n : ℝ) / (hkrsRSeq P m : ℝ) ^ (1 - P.c) := hkrsNumRegions_le hV
  have hX_global : ∀ m (hm1 : 1 ≤ m) (hmK : m < H.K),
      hkrsX g isSource hV.numRegions_zero rootCall m ≤
        7 * H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ +
          hkrsO g isSource hV.numRegions_zero rootCall m := by
    intro m hm1 hmK
    simp only [hkrsX, hkrsO, dite_eq_left hmK.le]
    rw [← sum_countP_by_reg HKRSCall.reg _ (rootCall.callsAtLevel m hmK.le),
      ← sum_countP_by_reg HKRSCall.reg _ (rootCall.callsAtLevel m hmK.le)]
    calc
      ∑ R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩),
          ((rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)).countP
            (fun c ↦ decide (Cross g isSource H hV.numRegions_zero c))
          ≤ ∑ R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩),
              (1 + (TailIn g H hV.numRegions_zero m hmK.le R).card +
                ((rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)).countP
                  (fun c ↦ decide (OverStart g isSource H hV.numRegions_zero c))) :=
        Finset.sum_le_sum fun R _ ↦ cross_region_le hg rootCall hroot m hmK R
      _ = H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ +
            (∑ R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩),
              (TailIn g H hV.numRegions_zero m hmK.le R).card) +
            ∑ R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩),
              ((rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)).countP
                (fun c ↦ decide (OverStart g isSource H hV.numRegions_zero c)) := by
        simp [Finset.sum_add_distrib]
      _ ≤ 7 * H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ +
            ∑ R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩),
              ((rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)).countP
                (fun c ↦ decide (OverStart g isSource H hV.numRegions_zero c)) := by
        have ht := sum_card_tailIn_le hV hout hin hm1 hmK
        omega
  -- Global `hkrsO g isSource hV.numRegions_zero rootCall (H.K - 1) = 0`.
  have hO_top : hkrsO g isSource hV.numRegions_zero rootCall (H.K - 1) = 0 := by
    simp only [hkrsO, dite_eq_left (Nat.sub_le H.K 1)]
    exact List.countP_eq_zero.mpr fun c hc hdec ↦ by
      rw [decide_eq_true_eq] at hdec
      exact not_overStart_top_child hg rootCall hroot c hc hdec
  -- Global recurrence: for `m + 1 < H.K`, `hkrsO g isSource hV.numRegions_zero rootCall m ≤ α_{m+1}
  -- * (2 * hkrsO g isSource hV.numRegions_zero rootCall (m+1) + 7 * N_{m+1})`.
  have hO_step : ∀ m (hm1 : m + 1 < H.K),
      hkrsO g isSource hV.numRegions_zero rootCall m ≤ hkrsAlphaSeq P (m + 1) *
        (2 * hkrsO g isSource hV.numRegions_zero rootCall (m + 1) + 7 * H.numRegions ⟨m +
          1, Nat.lt_succ_of_le hm1.le⟩) := by
    intro m hm1
    have hlem2 := overStart_subset_le hg rootCall hroot m hm1 (fun _ ↦ True) (fun _ ↦ True)
      (fun _ _ ↦ trivial)
    have hO_m : hkrsO g isSource hV.numRegions_zero rootCall m =
      (rootCall.callsAtLevel m (by omega)).countP
        (fun c ↦ decide (True ∧ OverStart g isSource H hV.numRegions_zero c)) := by
      simp [hkrsO, show m ≤ H.K by omega]
    have hO_m1 : hkrsO g isSource hV.numRegions_zero rootCall (m + 1) =
      (rootCall.callsAtLevel (m + 1) hm1.le).countP
        (fun c ↦ decide (True ∧ OverStart g isSource H hV.numRegions_zero c)) := by
      simp [hkrsO, hm1.le]
    have hX_m1 : hkrsX g isSource hV.numRegions_zero rootCall (m + 1) =
      (rootCall.callsAtLevel (m + 1) hm1.le).countP
        (fun c ↦ decide (True ∧ Cross g isSource H hV.numRegions_zero c)) := by
      simp [hkrsX, hm1.le]
    rw [← hO_m, ← hO_m1, ← hX_m1] at hlem2
    have hx := hX_global (m + 1) (by omega) hm1
    calc
      hkrsO g isSource hV.numRegions_zero rootCall m ≤
        hkrsAlphaSeq P (m + 1) * (hkrsO g isSource hV.numRegions_zero rootCall (m + 1) +
          hkrsX g isSource hV.numRegions_zero rootCall (m + 1)) := hlem2
      _ ≤ hkrsAlphaSeq P (m + 1) *
            (2 * hkrsO g isSource hV.numRegions_zero rootCall (m + 1) + 7 * H.numRegions ⟨m +
              1, Nat.lt_succ_of_le hm1.le⟩) :=
        Nat.mul_le_mul_left _ (by omega)
  -- Unroll `hkrsO g isSource hV.numRegions_zero rootCall m` downward from `H.K - 1` to `0`.
  have hO_unroll : ∀ d m (hmK : m < H.K), H.K - 1 - m = d →
      (hkrsO g isSource hV.numRegions_zero rootCall m : ℝ) ≤
        7 * Cd * (n : ℝ) * ∑ j ∈ Finset.Icc (m + 1) (H.K - 1),
          (∏ i ∈ Finset.Icc (m + 1) j, (2 * (hkrsAlphaSeq P i : ℝ))) /
            (hkrsRSeq P j : ℝ) ^ (1 - P.c) := by
    intro d
    induction d with
    | zero =>
      intro m hmK hd
      have hmeq : m = H.K - 1 := by omega
      subst hmeq
      rw [hO_top, Nat.cast_zero]
      have hemp : Finset.Icc (H.K - 1 + 1) (H.K - 1) = ∅ := by
        ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty, mul_zero]
    | succ d ih =>
      intro m hmK hd
      have hm1 : m + 1 < H.K := by omega
      have hst : (hkrsO g isSource hV.numRegions_zero rootCall m : ℝ) ≤
        (hkrsAlphaSeq P (m + 1) : ℝ) *
          (2 * (hkrsO g isSource hV.numRegions_zero rootCall (m + 1) : ℝ) +
            7 * (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm1.le⟩ : ℝ)) := by
        exact_mod_cast hO_step m hm1
      have hprev := ih (m + 1) hm1 (by omega)
      have hnum1 := hnum_le (m + 1) (by omega) hm1
      have hα_nn : (0 : ℝ) ≤ (hkrsAlphaSeq P (m + 1) : ℝ) := Nat.cast_nonneg _
      have hIcc : Finset.Icc (m + 1) (H.K - 1) =
          insert (m + 1) (Finset.Icc (m + 2) (H.K - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.Icc_self, Finset.prod_singleton]
      have hprod_mul : ∀ j ∈ Finset.Icc (m + 2) (H.K - 1),
          (2 * (hkrsAlphaSeq P (m + 1) : ℝ)) *
            ((∏ i ∈ Finset.Icc (m + 2) j, (2 * (hkrsAlphaSeq P i : ℝ))) /
              (hkrsRSeq P j : ℝ) ^ (1 - P.c)) =
          (∏ i ∈ Finset.Icc (m + 1) j, (2 * (hkrsAlphaSeq P i : ℝ))) /
            (hkrsRSeq P j : ℝ) ^ (1 - P.c) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hI : Finset.Icc (m + 1) j = insert (m + 1) (Finset.Icc (m + 2) j) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.prod_insert (by simp), mul_div_assoc]
      have h1 : (hkrsAlphaSeq P (m +
        1) : ℝ) * (2 * (hkrsO g isSource hV.numRegions_zero rootCall (m + 1) : ℝ)) ≤
          7 * Cd * (n : ℝ) * ∑ j ∈ Finset.Icc (m + 2) (H.K - 1),
            (∏ i ∈ Finset.Icc (m + 1) j, (2 * (hkrsAlphaSeq P i : ℝ))) /
              (hkrsRSeq P j : ℝ) ^ (1 - P.c) := by
        calc
          (hkrsAlphaSeq P (m + 1) : ℝ) * (2 * (hkrsO g isSource hV.numRegions_zero rootCall (m +
            1) : ℝ))
              = (2 * (hkrsAlphaSeq P (m +
                1) : ℝ)) * (hkrsO g isSource hV.numRegions_zero rootCall (m + 1) : ℝ) := by ring
          _ ≤ (2 * (hkrsAlphaSeq P (m + 1) : ℝ)) *
                (7 * Cd * (n : ℝ) * ∑ j ∈ Finset.Icc (m + 2) (H.K - 1),
                  (∏ i ∈ Finset.Icc (m + 2) j, (2 * (hkrsAlphaSeq P i : ℝ))) /
                    (hkrsRSeq P j : ℝ) ^ (1 - P.c)) :=
            mul_le_mul_of_nonneg_left hprev (by positivity)
          _ = 7 * Cd * (n : ℝ) * ∑ j ∈ Finset.Icc (m + 2) (H.K - 1),
                (2 * (hkrsAlphaSeq P (m + 1) : ℝ)) *
                  ((∏ i ∈ Finset.Icc (m + 2) j, (2 * (hkrsAlphaSeq P i : ℝ))) /
                    (hkrsRSeq P j : ℝ) ^ (1 - P.c)) := by rw [← Finset.mul_sum]; ring
          _ = _ := by congr 1; exact Finset.sum_congr rfl hprod_mul
      have h2 : (hkrsAlphaSeq P (m + 1) : ℝ) *
            (7 * (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm1.le⟩ : ℝ)) ≤
          7 * Cd * (n : ℝ) * ((2 * (hkrsAlphaSeq P (m + 1) : ℝ)) /
            (hkrsRSeq P (m + 1) : ℝ) ^ (1 - P.c)) := by
        have hden_nn : 0 ≤ (hkrsRSeq P (m + 1) : ℝ) ^ (1 - P.c) :=
          Real.rpow_nonneg (hr_pos (m + 1) (by omega)).le _
        have hstep : 7 * (hkrsAlphaSeq P (m + 1) : ℝ) *
              (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm1.le⟩ : ℝ) ≤
            7 * (hkrsAlphaSeq P (m + 1) : ℝ) *
              (Cd * (n : ℝ) / (hkrsRSeq P (m + 1) : ℝ) ^ (1 - P.c)) :=
          mul_le_mul_of_nonneg_left hnum1 (by positivity)
        have hhalf : (hkrsAlphaSeq P (m + 1) : ℝ) * (Cd * (n : ℝ) /
              (hkrsRSeq P (m + 1) : ℝ) ^ (1 - P.c)) ≤
            2 * (hkrsAlphaSeq P (m + 1) : ℝ) * (Cd * (n : ℝ) /
              (hkrsRSeq P (m + 1) : ℝ) ^ (1 - P.c)) := by
          have hnn : 0 ≤ (hkrsAlphaSeq P (m + 1) : ℝ) * (Cd * (n : ℝ) /
              (hkrsRSeq P (m + 1) : ℝ) ^ (1 - P.c)) := by positivity
          linarith
        have hrhs : 7 * Cd * (n : ℝ) * ((2 * (hkrsAlphaSeq P (m + 1) : ℝ)) /
              (hkrsRSeq P (m + 1) : ℝ) ^ (1 - P.c)) =
            7 * (2 * (hkrsAlphaSeq P (m + 1) : ℝ) * (Cd * (n : ℝ) /
              (hkrsRSeq P (m + 1) : ℝ) ^ (1 - P.c))) := by ring
        rw [hrhs]
        linarith
      linarith
  -- Clean closed-form bound on `hkrsO g isSource hV.numRegions_zero rootCall m`: `hkrsO g isSource
  -- hV.numRegions_zero rootCall m ≤ CO * n * (r_{m+1}^{3δ})⁻¹` (and `≤ CO * n`).
  have hO_bound : ∀ m (hmK : m < H.K),
      (hkrsO g isSource hV.numRegions_zero rootCall m : ℝ) ≤
        CO * (n : ℝ) * ((hkrsRSeq P (m + 1) : ℝ) ^ (3 * δ))⁻¹ := by
    intro m hmK
    have h1 := hO_unroll (H.K - 1 - m) m hmK rfl
    have hterm : ∀ j ∈ Finset.Icc (m + 1) (H.K - 1),
        (∏ i ∈ Finset.Icc (m + 1) j, (2 * (hkrsAlphaSeq P i : ℝ))) /
          (hkrsRSeq P j : ℝ) ^ (1 - P.c) ≤ ((hkrsRSeq P j : ℝ) ^ (3 * δ))⁻¹ := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : 1 ≤ j := by omega
      have hprod_sub : ∏ i ∈ Finset.Icc (m + 1) j, (2 * (hkrsAlphaSeq P i : ℝ)) ≤
          ∏ i ∈ Finset.Icc 1 j, (2 * (hkrsAlphaSeq P i : ℝ)) := by
        have hsub : Finset.Icc (m + 1) j ⊆ Finset.Icc 1 j := fun i hi ↦ by
          rw [Finset.mem_Icc] at hi ⊢; omega
        rw [← Finset.prod_sdiff hsub]
        have h1 : (1 : ℝ) ≤ ∏ i ∈ Finset.Icc 1 j \ Finset.Icc (m + 1) j,
            (2 * (hkrsAlphaSeq P i : ℝ)) := by
          refine Finset.induction_on (Finset.Icc 1 j \ Finset.Icc (m + 1) j) (by simp)
            (fun a s ha ih ↦ ?_)
          rw [Finset.prod_insert ha]
          have hα1 : (1 : ℝ) ≤ (hkrsAlphaSeq P a : ℝ) := by exact_mod_cast hkrsAlphaSeq_pos P a
          nlinarith
        have h2 : (0 : ℝ) ≤ ∏ i ∈ Finset.Icc (m + 1) j, (2 * (hkrsAlphaSeq P i : ℝ)) :=
          Finset.prod_nonneg fun i _ ↦ by positivity
        nlinarith
      have hprod_le := hprod_sub.trans (hkrsProdTwoAlpha_le P hj1)
      have hrp := hr_pos j hj1
      have hden_pos : 0 < (hkrsRSeq P j : ℝ) ^ (1 - P.c) := Real.rpow_pos_of_pos hrp _
      have hdiv := div_le_div_of_nonneg_right hprod_le hden_pos.le
      have hpow : (hkrsRSeq P j : ℝ) ^ (4 * δ) / (hkrsRSeq P j : ℝ) ^ (1 - P.c) =
          ((hkrsRSeq P j : ℝ) ^ (3 * δ))⁻¹ := by
        have hadd : 3 * δ + 4 * δ = 1 - P.c := by dsimp [δ]; rw [hkrsDelta_eq]; ring
        rw [← hadd, Real.rpow_add hrp, div_eq_mul_inv, mul_inv]
        have hne : (hkrsRSeq P j : ℝ) ^ (4 * δ) ≠ 0 := (Real.rpow_pos_of_pos hrp _).ne'
        field_simp [hne]
      rwa [hpow] at hdiv
    calc
      (hkrsO g isSource hV.numRegions_zero rootCall m : ℝ)
          ≤ 7 * Cd * (n : ℝ) * ∑ j ∈ Finset.Icc (m + 1) (H.K - 1),
              ((hkrsRSeq P j : ℝ) ^ (3 * δ))⁻¹ :=
        h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity))
      _ ≤ 7 * Cd * (n : ℝ) * (G3 * ((hkrsRSeq P (m + 1) : ℝ) ^ (3 * δ))⁻¹) :=
        mul_le_mul_of_nonneg_left (hkrsGeomSum_le P (by linarith) (by omega) (H.K - 1))
          (by positivity)
      _ = CO * (n : ℝ) * ((hkrsRSeq P (m + 1) : ℝ) ^ (3 * δ))⁻¹ := by dsimp [CO]; ring
  have hO_le_CO : ∀ m (hmK : m < H.K), (hkrsO g isSource hV.numRegions_zero rootCall m : ℝ) ≤
    CO * (n : ℝ) := by
    intro m hmK
    have hinv1 : ((hkrsRSeq P (m + 1) : ℝ) ^ (3 * δ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_rpow (hr_ge1 (m + 1) (by omega)) (by linarith))
    calc
      (hkrsO g isSource hV.numRegions_zero rootCall m : ℝ) ≤
        CO * (n : ℝ) * ((hkrsRSeq P (m + 1) : ℝ) ^ (3 * δ))⁻¹ := hO_bound m hmK
      _ ≤ CO * (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hinv1 (by positivity)
      _ = CO * (n : ℝ) := mul_one _
  -- Bound `hkrsE rootCall 0 ≤ N + CO * n`.
  have hE0_le : (hkrsE rootCall 0 : ℝ) ≤ (N : ℝ) + CO * (n : ℝ) := by
    have h0 := level0_count_subset_le hg rootCall hroot Finset.univ
    have hE0_eq : hkrsE rootCall 0 = (rootCall.callsAtLevel 0 (Nat.zero_le _)).countP
        (fun c ↦ decide (Fin.cast hV.numRegions_zero c.reg ∈ (Finset.univ : Finset (Fin N)))) := by
      simp [hkrsE]
    have hO0_eq : hkrsO g isSource hV.numRegions_zero rootCall 0 =
      (rootCall.callsAtLevel 0 (Nat.zero_le _)).countP
        (fun c ↦ decide (Fin.cast hV.numRegions_zero c.reg ∈ (Finset.univ : Finset (Fin N)) ∧
          OverStart g isSource H hV.numRegions_zero c)) := by
      simp [hkrsO]
    rw [← hE0_eq, ← hO0_eq] at h0
    have hcard : (Finset.univ : Finset (Fin N)).card = N := Fintype.card_fin N
    rw [hcard] at h0
    have h0R : (hkrsE rootCall 0 : ℝ) ≤
      (N : ℝ) + (hkrsO g isSource hV.numRegions_zero rootCall 0 : ℝ) := by exact_mod_cast h0
    linarith [hO_le_CO 0 (by have := H.hK; omega)]
  -- Bound `Empty_cnt m` and `hkrsE rootCall m` for `1 ≤ m < H.K`.
  exact ⟨hX_global, hO_bound, hO_le_CO, hE0_le⟩

end ScaleHelpers

end Papers.arxiv_1607_02184

end
