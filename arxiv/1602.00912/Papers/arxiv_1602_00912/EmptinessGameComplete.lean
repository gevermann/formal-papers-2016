module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fareed Arif, "From $\mu$-Calculus to
   Alternating Tree Automata using Parity Games", arXiv:1602.00912,
   https://arxiv.org/abs/1602.00912. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1602_00912.EmptinessGameDefs
public import Papers.arxiv_1602_00912.MuWordUP

import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Section 6: Completeness of the Finite Non-Emptiness Parity Game

Establishes the completeness direction of Section 6 Proposition (`main.tex:695-698`): if an
`n`-state alternating parity tree automaton `A` accepts some pointed transition system `(K, s₀)`,
then Player 0 wins the finite non-emptiness parity game `emptinessGame A` from `emptinessInit A`.

Given a memoryless winning strategy `μ` for Player 0 in `A.acceptanceGame K`, Player 0 simulates
the corresponding Kripke world along each play of `emptinessGame A`, playing the local choice
induced by `(K, s)` and `μ`. Any infinite play whose Piterman component fails to win yields an
accepting run of `badBranchNBA A`, which stitches together into an infinite `μ`-conforming play
of `A.acceptanceGame K` with odd maximum infinitely occurring priority, contradicting that `μ` wins.

## Main results

- `emptinessGame_complete`: `A.Accepts K s₀ → PlayerWinsOn (emptinessGame A).toGame .zero
  {emptinessInit A}`.
- Shared helper lemmas `ata_acceptance_prio_bdd`, `ata_maxParityWin_iff_prioA`,
  `exists_max_infOcc_of_le`, `maxParityWin_even_subseq`, `isConformPrefix_extend`,
  `ata_accepts_ulift_iff`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

/-! ### Part 1: Shared Parity, Prefix, and Universe-Lifting Helpers -/

theorem ata_acceptance_prio_bdd {P : Type*} {n : ℕ} {S : Type*}
    (A : AlternatingTreeAutomaton P (Fin n)) (K : TransitionSystem P S) :
    ∀ v, (A.acceptanceGame K).priority v ≤ Finset.univ.sup A.priority := fun ⟨q, _⟩ =>
  Finset.le_sup (f := A.priority) (Finset.mem_univ q)

theorem ata_maxParityWin_iff_prioA {P : Type*} {n : ℕ} {S : Type*}
    (A : AlternatingTreeAutomaton P (Fin n)) (K : TransitionSystem P S)
    (seq : ωSequence (Fin n × S)) :
    seq ∈ MaxParityWin (A.acceptanceGame K).priority ↔
      seq ∈ MaxParityWin (fun p : Fin n × S => prioA A p.1) := by
  have hbdd₁ := ata_acceptance_prio_bdd A K
  have hbdd₂ : ∀ p : Fin n × S, prioA A p.1 ≤ 2 * n := fun p => le_of_lt (prioA_lt A p.1)
  rw [mem_maxParityWin_iff_of_bdd hbdd₁, mem_maxParityWin_iff_of_bdd hbdd₂]
  constructor
  · rintro ⟨p, hp_ev, hfreq, hev⟩
    obtain ⟨N₀, _⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨i₀, _, hp₀⟩ := Filter.frequently_atTop.mp hfreq N₀
    have hp₀' : A.priority (seq i₀).1 = p := hp₀
    refine ⟨prioA A (seq i₀).1, (prioA_even_iff A (seq i₀).1).mpr (hp₀'.symm ▸ hp_ev), ?_, ?_⟩
    · exact hfreq.mono fun i hi => prioA_eq_of_eq A (hi.trans hp₀'.symm)
    · exact hev.mono fun i hi => (prioA_le_iff A).mpr (hp₀'.symm ▸ hi)
  · rintro ⟨p, hp_ev, hfreq, hev⟩
    obtain ⟨N₀, _⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨i₀, _, hp₀⟩ := Filter.frequently_atTop.mp hfreq N₀
    have hp₀' : prioA A (seq i₀).1 = p := hp₀
    refine ⟨A.priority (seq i₀).1, (prioA_even_iff A (seq i₀).1).mp (hp₀'.symm ▸ hp_ev), ?_, ?_⟩
    · exact hfreq.mono fun i hi => by
        by_contra hne
        have heq : prioA A (seq i).1 = prioA A (seq i₀).1 := hi.trans hp₀'.symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := prioA_lt_of_lt A hlt; omega
        · have := prioA_lt_of_lt A hgt; omega
    · exact hev.mono fun i hi => (prioA_le_iff A).mp (hp₀'.symm ▸ hi)

theorem exists_max_infOcc_of_le {M : ℕ} (f : ℕ → ℕ) (hf : ∀ k, f k ≤ M) :
    ∃ p, p ≤ M ∧ (∃ᶠ k in atTop, f k = p) ∧ (∀ᶠ k in atTop, f k ≤ p) := by
  classical
  have hmem : ∃ d ≤ M, ∃ᶠ k in atTop, M - f k = d := by
    by_contra hall
    push Not at hall
    have hfin : ∀ i ≤ M, ∃ N, ∀ k ≥ N, M - f k ≠ i := fun i hi =>
      Filter.eventually_atTop.mp (by simpa [Filter.not_frequently] using hall i hi)
    choose N hN using hfin
    let K := (Finset.range (M + 1)).sup fun i => if hi : i ≤ M then N i hi else 0
    have hK : ∀ i (hi : i ≤ M), N i hi ≤ K := fun i hi => by
      have hlt : i < M + 1 := by omega
      have hsup := Finset.le_sup (f := fun j => if hj : j ≤ M then N j hj else 0)
        (Finset.mem_range.mpr hlt)
      simpa [hi] using hsup
    have hle : M - f K ≤ M := Nat.sub_le _ _
    exact hN (M - f K) hle K (hK (M - f K) hle) rfl
  have hex : ∃ i, ∃ᶠ k in atTop, M - f k = i := let ⟨i, _, hi⟩ := hmem; ⟨i, hi⟩
  let d := Nat.find hex
  have hd_freq : ∃ᶠ k in atTop, M - f k = d := Nat.find_spec hex
  have hd_le : d ≤ M := by obtain ⟨k, hk⟩ := hd_freq.exists; rw [← hk]; exact Nat.sub_le _ _
  have hd_ev : ∀ᶠ k in atTop, d ≤ M - f k := by
    have hlt : ∀ i < d, ∀ᶠ k in atTop, M - f k ≠ i := fun i hi => by
      simpa [Filter.not_frequently] using Nat.find_min hex hi
    have hbound : ∀ r ≤ d, ∀ᶠ k in atTop, r ≤ M - f k := by
      intro r hr
      induction r with
      | zero => exact Filter.Eventually.of_forall fun _ => Nat.zero_le _
      | succ r ih =>
        refine ((ih (by omega)).and (hlt r (by omega))).mono fun k hk => ?_
        omega
    exact hbound d le_rfl
  refine ⟨M - d, Nat.sub_le _ _, hd_freq.mono fun k hk => ?_, hd_ev.mono fun k hk => ?_⟩
  · have := hf k; omega
  · have := hf k; omega

theorem maxParityWin_even_subseq {P : Type*} [DecidableEq P] {n : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (w : ℕ → LocalChoice n × Fin n)
    (seq : ωSequence (EmptinessVert n))
    (hodd : ∀ t, (emptinessGame A).priority (seq (2 * t + 1)) = 0)
    (heven : ∀ t, (emptinessGame A).priority (seq (2 * t + 2)) =
      pitermanCompMaxPrio (badBranchNBA A) w t) :
    seq ∈ MaxParityWin (emptinessGame A).priority ↔ ¬ (badBranchNBA A).Accepts w := by
  let subSeq : ωSequence (EmptinessVert n) := ⟨fun t => seq (2 * t + 2)⟩
  rw [piterman_not_accepts_iff_maxParity (badBranchNBA A) w (emptinessGame A).priority subSeq heven]
  have hbdd := emptinessGame_priority_le A
  rw [mem_maxParityWin_iff_of_bdd hbdd, mem_maxParityWin_iff_of_bdd hbdd]
  have hge2 : ∀ t, 2 ≤ (emptinessGame A).priority (subSeq t) := fun t => by
    change 2 ≤ (emptinessGame A).priority (seq (2 * t + 2))
    rw [heven t]
    have h := pitermanMinPrio_bounds (badBranchNBA A) (pitermanRun (badBranchNBA A) w t) (w t)
    rw [pitermanCompMaxPrio_eq, pitermanPrio_eq]; omega
  constructor
  · rintro ⟨p, hp_ev, hfreq, hev⟩
    have hp_ge2 : 2 ≤ p := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      have hle := hN (2 * N + 2) (by omega)
      have hge : 2 ≤ (emptinessGame A).priority (seq (2 * N + 2)) := hge2 N
      omega
    refine ⟨p, hp_ev, ?_, ?_⟩
    · rw [Filter.frequently_atTop] at hfreq ⊢
      intro N
      obtain ⟨k, hk_ge, hk_eq⟩ := hfreq (2 * N + 2)
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · refine ⟨r - 1, by omega, ?_⟩
        change (emptinessGame A).priority (seq (2 * (r - 1) + 2)) = p
        rwa [show 2 * (r - 1) + 2 = r + r by omega]
      · have := hodd r; omega
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      exact Filter.eventually_atTop.mpr ⟨N, fun t ht => hN (2 * t + 2) (by omega)⟩
  · rintro ⟨p, hp_ev, hfreq, hev⟩
    have hp_ge2 : 2 ≤ p := by
      obtain ⟨t, ht⟩ := hfreq.exists; rw [← ht]; exact hge2 t
    refine ⟨p, hp_ev, ?_, ?_⟩
    · rw [Filter.frequently_atTop] at hfreq ⊢
      intro N
      obtain ⟨t, ht_ge, ht_eq⟩ := hfreq N
      exact ⟨2 * t + 2, by omega, ht_eq⟩
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      refine Filter.eventually_atTop.mpr ⟨2 * N + 2, fun k hk => ?_⟩
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have h1 := hN (r - 1) (by omega)
        change (emptinessGame A).priority (seq (2 * (r - 1) + 2)) ≤ p at h1
        rwa [show 2 * (r - 1) + 2 = r + r by omega] at h1
      · rw [hodd r]; omega

theorem isConformPrefix_extend {V : Type*} {G : Arena V} {σ : Player}
    {f : Strategy V} {I : Set V} {hist : List V} {u v : V}
    (hp : IsConformPrefix G σ f I hist u)
    (hedge : G.edge u v)
    (hconf : G.owner u = σ → f hist u = some v) :
    IsConformPrefix G σ f I (hist ++ [u]) v := by
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < (hist ++ [u]).length := by simp
    rw [List.getElem_append_left hpos]
    exact hp.1
  · intro i hi
    have hi' : i + 1 < hist.length + 2 := by simpa using hi
    by_cases hlt : i + 1 < (hist ++ [u]).length
    · rw [List.getElem_append_left (by omega : i < (hist ++ [u]).length),
        List.getElem_append_left hlt]
      exact hp.2.1 i hlt
    · have hi_eq : i = hist.length := by simp at hlt; omega
      have hiu : i < (hist ++ [u]).length := by simp; omega
      have hge : (hist ++ [u]).length ≤ i + 1 := by simp; omega
      rw [List.getElem_append_left hiu, List.getElem_append_right hge]
      have h1 : (hist ++ [u])[i]'hiu = u := by simp [hi_eq]
      have h2 : [v][i + 1 - (hist ++ [u]).length]'(by simp; omega) = v := by simp
      rw [h1, h2]; exact hedge
  · intro i hi hoi
    have hi' : i + 1 < hist.length + 2 := by simpa using hi
    by_cases hlt : i + 1 < (hist ++ [u]).length
    · have hiu : i < (hist ++ [u]).length := by omega
      rw [List.getElem_append_left hiu] at hoi
      rw [List.getElem_append_left hiu, List.getElem_append_left hlt,
        List.take_append_of_le_length (by omega)]
      exact hp.2.2 i hlt hoi
    · have hi_eq : i = hist.length := by simp at hlt; omega
      have hiu : i < (hist ++ [u]).length := by simp; omega
      have hge : (hist ++ [u]).length ≤ i + 1 := by simp; omega
      rw [List.getElem_append_left hiu] at hoi
      have h1 : (hist ++ [u])[i]'hiu = u := by simp [hi_eq]
      rw [h1] at hoi
      rw [List.getElem_append_left hiu, List.getElem_append_right hge, h1]
      have h2 : [v][i + 1 - (hist ++ [u]).length]'(by simp; omega) = v := by simp
      have htk : (hist ++ [u] ++ [v]).take i = hist := by
        rw [hi_eq, List.append_assoc, List.take_left]
      rw [htk, h2]; exact hconf hoi

theorem ata_accepts_ulift_iff {P Q : Type*} {S : Type*}
    (A : AlternatingTreeAutomaton P Q) (K : TransitionSystem P S) (s : S) :
    let Ku : TransitionSystem P (ULift S) :=
      { rel := fun u v => K.rel u.down v.down
        label := fun u => K.label u.down }
    A.Accepts Ku (ULift.up s) ↔ A.Accepts K s := by
  intro Ku
  let e : Q × ULift S ≃ Q × S := (Equiv.refl Q).prodCongr Equiv.ulift
  refine (parityGame_equiv_playerWinsOn (A.acceptanceGame Ku) (A.acceptanceGame K) e
    (fun ⟨q, u⟩ => by
      simp only [e, AlternatingTreeAutomaton.acceptanceGame_arena_owner,
        AlternatingTreeAutomaton.acceptanceOwner_eq, Equiv.prodCongr_apply, Equiv.refl_apply,
        Prod.map_apply, Equiv.ulift_apply]
      cases A.trans q <;> rfl)
    (fun ⟨q, u⟩ ⟨q', u'⟩ => by
      simp only [e, AlternatingTreeAutomaton.acceptanceGame_arena_edge,
        AlternatingTreeAutomaton.acceptanceEdge_iff, Equiv.prodCongr_apply, Equiv.refl_apply,
        Prod.map_apply, Equiv.ulift_apply]
      cases A.trans q <;> simp [Ku])
    (fun ⟨q, u⟩ => rfl)
    (A.init, ULift.up s)).symm

/-! ### Part 2: Block Stitching and World Tracking Helpers -/

private def stitchBlocksGo {α : Type*} (blocks : ℕ → List α) (hne : ∀ t, blocks t ≠ [])
    (t rem : ℕ) : α :=
  if h : rem < (blocks t).length then
    (blocks t)[rem]'h
  else
    stitchBlocksGo blocks hne (t + 1) (rem - (blocks t).length)
termination_by rem
decreasing_by
  have hpos : 0 < (blocks t).length := List.length_pos_of_ne_nil (hne t)
  omega

private def stitchBlocks {α : Type*} (blocks : ℕ → List α) (hne : ∀ t, blocks t ≠ []) :
    ℕ → α :=
  stitchBlocksGo blocks hne 0

private def blockStart {α : Type*} (blocks : ℕ → List α) : ℕ → ℕ
  | 0 => 0
  | t + 1 => blockStart blocks t + (blocks t).length

private theorem blockStart_mono {α : Type*} (blocks : ℕ → List α) (hne : ∀ t, blocks t ≠ []) :
    ∀ t, blockStart blocks t < blockStart blocks (t + 1) := fun t => by
  have := List.length_pos_of_ne_nil (hne t)
  simp only [blockStart]; omega

private theorem blockStart_ge_idx {α : Type*} (blocks : ℕ → List α) (hne : ∀ t, blocks t ≠ []) :
    ∀ t, t ≤ blockStart blocks t := fun t => by
  induction t with
  | zero => exact le_rfl
  | succ t ih => have := blockStart_mono blocks hne t; omega

private theorem blockStart_head_le {α : Type*} (blocks : ℕ → List α) (a : ℕ) :
    ∀ r, (blocks a).length ≤ blockStart (fun i => blocks (a + i)) (r + 1) := by
  intro r
  induction r with
  | zero => simp [blockStart]
  | succ r ihr => rw [blockStart]; omega

private theorem blockStart_sub_head {α : Type*} (blocks : ℕ → List α) (a : ℕ) :
    ∀ r, blockStart (fun i => blocks (a + i)) (r + 1) - (blocks a).length =
      blockStart (fun i => blocks (a + 1 + i)) r := by
  intro r
  induction r with
  | zero => simp [blockStart]
  | succ r ihr =>
    change blockStart (fun i => blocks (a + i)) (r + 1) + (blocks (a + (r + 1))).length -
      (blocks a).length =
      blockStart (fun i => blocks (a + 1 + i)) r + (blocks (a + 1 + r)).length
    have hle := blockStart_head_le blocks a r
    rw [show a + (r + 1) = a + 1 + r by omega]
    omega

private theorem stitchBlocks_at {α : Type*} (blocks : ℕ → List α) (hne : ∀ t, blocks t ≠ [])
    (t j : ℕ) (hj : j < (blocks t).length) :
    stitchBlocks blocks hne (blockStart blocks t + j) = (blocks t)[j]'hj := by
  have hshift : ∀ t a j (hj : j < (blocks (a + t)).length),
      stitchBlocksGo blocks hne a (blockStart (fun i => blocks (a + i)) t + j) =
        (blocks (a + t))[j]'hj := by
    intro t
    induction t with
    | zero =>
      intro a j hj
      simp only [blockStart, Nat.zero_add, Nat.add_zero] at hj ⊢
      rw [stitchBlocksGo]; simp [hj]
    | succ t ih =>
      intro a j hj
      rw [stitchBlocksGo]
      have hle : (blocks a).length ≤ blockStart (fun i => blocks (a + i)) (t + 1) :=
        blockStart_head_le blocks a t
      have hnot : ¬ (blockStart (fun i => blocks (a + i)) (t + 1) + j < (blocks a).length) := by
        omega
      simp only [hnot, ↓reduceDIte]
      have harg : blockStart (fun i => blocks (a + i)) (t + 1) + j - (blocks a).length =
          blockStart (fun i => blocks (a + 1 + i)) t + j := by
        have := blockStart_sub_head blocks a t; omega
      rw [harg]
      have hrec := ih (a + 1) j (by simpa [show a + 1 + t = a + (t + 1) by omega] using hj)
      simpa [show a + 1 + t = a + (t + 1) by omega] using hrec
  have h0 := hshift t 0 j (by simpa using hj)
  simpa [stitchBlocks] using h0

private theorem exists_block_index {α : Type*} (blocks : ℕ → List α) (hne : ∀ t, blocks t ≠ [])
    (k : ℕ) : ∃ t j, j < (blocks t).length ∧ k = blockStart blocks t + j := by
  classical
  have hex : ∃ t, k < blockStart blocks (t + 1) :=
    ⟨k, lt_of_le_of_lt (blockStart_ge_idx blocks hne k) (blockStart_mono blocks hne k)⟩
  let t := Nat.find hex
  have hlt : k < blockStart blocks (t + 1) := Nat.find_spec hex
  have hge : blockStart blocks t ≤ k := by
    cases ht : t with
    | zero => simp [blockStart]
    | succ t' =>
      have := Nat.find_min hex (show t' < t by omega)
      omega
  refine ⟨t, k - blockStart blocks t, ?_, by omega⟩
  simp only [blockStart] at hlt; omega

/-- Track the simulated Kripke world along a reversed play prefix of `emptinessGame A`. -/
private noncomputable def worldOfRev {P : Type*} [DecidableEq P] {n : ℕ} {S : Type*}
    (A : AlternatingTreeAutomaton P (Fin n)) (s₀ : S) (μ : MemorylessStrategy (Fin n × S)) :
    List (EmptinessVert n) → S
  | [] => s₀
  | [_] => s₀
  | v :: .p1 T S_set c :: rest' =>
      @dite S (∃ d ∈ reachLocal A c S_set,
          isDiamond A d = true ∧ v = emptinessStepP0 A T S_set c d)
        (Classical.propDecidable _)
        (fun h =>
          let s := worldOfRev A s₀ μ (.p1 T S_set c :: rest')
          match μ (h.choose, s) with
          | some (_, s') => s'
          | none => s)
        (fun _ => worldOfRev A s₀ μ (.p1 T S_set c :: rest'))
  | _ :: .p0 T S_set prio :: rest' => worldOfRev A s₀ μ (.p0 T S_set prio :: rest')

/-! ### Part 3: Completeness Theorem (`A.Accepts K s₀ → Player 0 Wins emptinessGame A`) -/

/-- Completeness of `emptinessGame A`: if `A` accepts `(K, s₀)`, Player 0 wins `emptinessGame A`
from `emptinessInit A`. -/
theorem emptinessGame_complete {P : Type*} [DecidableEq P] {n : ℕ} {S : Type*}
    (A : AlternatingTreeAutomaton P (Fin n)) (K : TransitionSystem P S) (s₀ : S)
    (hacc : A.Accepts K s₀) :
    PlayerWinsOn (emptinessGame A).toGame .zero {emptinessInit A} := by
  classical
  -- Step 1: Extract a memoryless winning strategy `μ` for Player 0 on `A.acceptanceGame K`.
  have hmem0 : PlayerWinsMemorylessOn (A.acceptanceGame K).toGame .zero {(A.init, s₀)} :=
    (playerWinsOn_iff_memoryless_of_bdd (A.acceptanceGame K)
      (ata_acceptance_prio_bdd A K) .zero (A.init, s₀)).mp hacc
  obtain ⟨μ, hμS, hμW⟩ := hmem0
  let MuReach (q : Fin n) (s : S) : Prop :=
    ∃ hist, IsConformPrefix (A.acceptanceGame K).arena .zero μ.toStrategy {(A.init, s₀)} hist (q, s)
  have hMuReach_init : MuReach A.init s₀ :=
    ⟨[], by simp [isConformPrefix_iff]⟩
  have hMuReach_not_dead : ∀ q s, MuReach q s →
      (A.acceptanceGame K).arena.owner (q, s) = .zero →
      ¬ (A.acceptanceGame K).arena.IsDeadEnd (q, s) := by
    intro q s ⟨hist, hp⟩ ho hdead
    rw [isConformPrefix_iff] at hp
    have hwin := hμW (Play.finite (hist ++ [(q, s)]) (by simp) hp.2.1
      (by simpa using hdead))
      (by change (hist ++ [(q, s)]).head (by simp) ∈ {(A.init, s₀)}
          rw [List.head_eq_getElem_zero]; exact hp.1) hp.2.2
    have hwin' : (A.acceptanceGame K).arena.owner ((hist ++ [(q, s)]).getLast (by simp)) = .one :=
      hwin
    rw [List.getLast_append_singleton, ho] at hwin'; cases hwin'
  have hMuReach_zero_step : ∀ q s, MuReach q s →
      (A.acceptanceGame K).arena.owner (q, s) = .zero →
      ∃ v', μ (q, s) = some v' ∧ (A.acceptanceGame K).arena.edge (q, s) v' ∧
        MuReach v'.1 v'.2 := by
    intro q s ⟨hist, hp⟩ ho
    have hnd := hMuReach_not_dead q s ⟨hist, hp⟩ ho
    obtain ⟨v', hv', hedge⟩ := hμS hist (q, s) hp ho hnd
    exact ⟨v', hv', hedge, hist ++ [(q, s)],
      isConformPrefix_extend hp hedge (fun _ => hv')⟩
  have hMuReach_one_step : ∀ q s v', MuReach q s →
      (A.acceptanceGame K).arena.owner (q, s) = .one →
      (A.acceptanceGame K).arena.edge (q, s) v' → MuReach v'.1 v'.2 := by
    intro q s v' ⟨hist, hp⟩ ho hedge
    exact ⟨hist ++ [(q, s)],
      isConformPrefix_extend hp hedge (fun h0 => by rw [ho] at h0; cases h0)⟩
  -- Step 2: Local choice induced by `(K, s)` and `μ`.
  let localChoiceOf (s : S) : LocalChoice n :=
    (fun q => match propOf A q with | some p => decide (p ∈ K.label s) | none => false,
     fun q => match A.trans q with
       | .or _ q₂ => match μ (q, s) with | some (q', _) => decide (q' = q₂) | none => false
       | _ => false)
  have hlocalEdge_mu : ∀ q r s, MuReach q s → r ∈ localEdge A (localChoiceOf s) q →
      (A.acceptanceGame K).arena.edge (q, s) (r, s) ∧
      ((A.acceptanceGame K).arena.owner (q, s) = .zero → μ (q, s) = some (r, s)) ∧
      MuReach r s := by
    intro q r s hmr hr
    rw [localEdge_eq_match] at hr
    cases ht : A.trans q with
    | false | true | prop _ | negProp _ | box _ | diamond _ => rw [ht] at hr; simp at hr
    | state q₀ =>
      rw [ht] at hr; simp only [List.mem_singleton] at hr; subst hr
      have ho : (A.acceptanceGame K).arena.owner (q, s) = .zero := by
        simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
          AlternatingTreeAutomaton.acceptanceOwner_eq, ht]
      obtain ⟨v', hv', hedge, hmr'⟩ := hMuReach_zero_step q s hmr ho
      change A.acceptanceEdge K (q, s) (v'.1, v'.2) at hedge
      rw [AlternatingTreeAutomaton.acceptanceEdge_iff, ht] at hedge
      have hv_eq : v' = (r, s) := Prod.ext hedge.1 hedge.2
      subst hv_eq
      exact ⟨by simp [AlternatingTreeAutomaton.acceptanceEdge_iff, ht], fun _ => hv', hmr'⟩
    | and q₁ q₂ =>
      rw [ht] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have ho : (A.acceptanceGame K).arena.owner (q, s) = .one := by
        simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
          AlternatingTreeAutomaton.acceptanceOwner_eq, ht]
      have hedge : (A.acceptanceGame K).arena.edge (q, s) (r, s) := by
        simp only [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
          AlternatingTreeAutomaton.acceptanceEdge_iff,
          ht]
        exact ⟨hr, trivial⟩
      exact ⟨hedge, (fun h0 => by rw [ho] at h0; cases h0),
        hMuReach_one_step q s (r, s) hmr ho hedge⟩
    | or q₁ q₂ =>
      rw [ht] at hr; simp only [List.mem_singleton] at hr
      have ho : (A.acceptanceGame K).arena.owner (q, s) = .zero := by
        simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
          AlternatingTreeAutomaton.acceptanceOwner_eq, ht]
      obtain ⟨v', hv', hedge, hmr'⟩ := hMuReach_zero_step q s hmr ho
      change A.acceptanceEdge K (q, s) (v'.1, v'.2) at hedge
      rw [AlternatingTreeAutomaton.acceptanceEdge_iff, ht] at hedge
      have hr_eq : r = v'.1 := by
        simp only [localChoiceOf, ht, hv', decide_eq_true_eq] at hr
        rcases hedge.1 with h1 | h2
        · split_ifs at hr with h12
          · rw [hr, h12]
          · rw [hr, h1]
        · simp only [h2, ↓reduceIte] at hr; rw [hr, h2]
      have hv_eq : v' = (r, s) := Prod.ext hr_eq.symm hedge.2
      subst hv_eq
      exact ⟨by simp [AlternatingTreeAutomaton.acceptanceEdge_iff, ht, hedge.1], fun _ => hv', hmr'⟩
  have hreachLocal_mu : ∀ S_set s, (∀ q ∈ S_set, MuReach q s) →
      ∀ q ∈ reachLocal A (localChoiceOf s) S_set, MuReach q s := by
    intro S_set s hS q hq
    obtain ⟨q₀, hq₀, hrt⟩ := (mem_reachLocal_iff A (localChoiceOf s) S_set q).mp hq
    clear hq
    induction hrt with
    | refl => exact hS q₀ hq₀
    | tail _ hstep ih => exact (hlocalEdge_mu _ _ s ih hstep).2.2
  have hvalid_local : ∀ S_set s, (∀ q ∈ S_set, MuReach q s) →
      isValidLocal A S_set (localChoiceOf s) = true := by
    intro S_set s hS
    rw [isValidLocal_iff]
    refine ⟨fun q₁ q₂ p h1 h2 => by simp [localChoiceOf, h1, h2], fun q hq => ?_⟩
    have hmr := hreachLocal_mu S_set s hS q hq
    refine ⟨?_, fun hodd => ?_⟩
    · cases ht : A.trans q
      · exact hMuReach_not_dead q s hmr
          (by simp [AlternatingTreeAutomaton.acceptanceOwner_eq, ht])
          (fun ⟨_, _⟩ h => by simp [AlternatingTreeAutomaton.acceptanceEdge_iff, ht] at h)
      · trivial
      · rename_i p
        simp only [localChoiceOf, propOf_eq_match, ht, decide_eq_true_eq]
        by_contra hnp
        exact hMuReach_not_dead q s hmr
          (by simp [AlternatingTreeAutomaton.acceptanceOwner_eq, ht, hnp])
          (fun ⟨_, _⟩ h => by simp [AlternatingTreeAutomaton.acceptanceEdge_iff, ht] at h)
      · rename_i p
        simp only [localChoiceOf, propOf_eq_match, ht, decide_eq_false_iff_not]
        intro hp
        exact hMuReach_not_dead q s hmr
          (by simp [AlternatingTreeAutomaton.acceptanceOwner_eq, ht, hp])
          (fun ⟨_, _⟩ h => by simp [AlternatingTreeAutomaton.acceptanceEdge_iff, ht] at h)
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
    · by_contra htrue
      have hpos : canReachPosLe A (localChoiceOf s) (prioA A q) q q = true := by
        cases h : canReachPosLe A (localChoiceOf s) (prioA A q) q q <;> simp_all
      obtain ⟨l, hp, h2, hh, hl, hpb⟩ := (canReachPosLe_iff_exists_localPath _ _ _ _ _).mp hpos
      -- Build an infinite `μ`-conforming play reaching `(q, s)` then cycling `l.dropLast`.
      obtain ⟨hist, hhist⟩ := hmr
      let L := l.length - 1
      have hL_pos : 0 < L := by omega
      have hl0 : l[0]'(by omega) = q := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hh
        exact hh
      have hlL : l[L]'(by omega) = q := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hl
        exact hl
      have hl_mu : ∀ j (hj : j < l.length), MuReach (l[j]'hj) s := by
        intro j
        induction j with
        | zero => intro _; rw [hl0]; exact ⟨hist, hhist⟩
        | succ j ihj =>
          intro hj
          exact (hlocalEdge_mu _ _ s (ihj (by omega)) (hp.2 j hj)).2.2
      let seq : ωSequence (Fin n × S) := ⟨fun k =>
        if hk : k < hist.length then hist[k]'hk
        else (l[(k - hist.length) % L]'(lt_trans (Nat.mod_lt _ hL_pos) (by omega)), s)⟩
      have hseq_hist : ∀ k (hk : k < hist.length), seq k = hist[k]'hk := fun k hk => by
        simp [seq, hk]
      have hseq_cyc : ∀ r, seq (hist.length + r) =
          (l[r % L]'(lt_trans (Nat.mod_lt _ hL_pos) (by omega)), s) := fun r => by
        simp [seq]
      have hseq_at_h : seq hist.length = (q, s) := by
        have := hseq_cyc 0; simpa [hl0] using this
      have hnext_mod : ∀ r, l[(r + 1) % L]'(lt_trans (Nat.mod_lt _ hL_pos) (by omega)) =
          l[r % L + 1]'(by have := Nat.mod_lt r hL_pos; omega) := fun r => by
        let idx := r % L
        have hidx_lt : idx < L := Nat.mod_lt r hL_pos
        by_cases hlast : idx + 1 = L
        · have hmod : (r + 1) % L = 0 := by
            have hdiv := Nat.div_add_mod r L
            have : r + 1 = L * (r / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            rw [this, Nat.mul_mod_right]
          simp only [hmod, hl0, idx, hlast, hlL]
        · have hmod : (r + 1) % L = idx + 1 := by
            have hdiv := Nat.div_add_mod r L
            have : r + 1 = L * (r / L) + (idx + 1) := by omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod, idx]
      have hseq_step : ∀ k, (A.acceptanceGame K).arena.edge (seq k) (seq (k + 1)) := by
        intro k
        by_cases hk : k + 1 < hist.length
        · rw [hseq_hist k (by omega), hseq_hist (k + 1) hk]
          have := hhist.2.1 k (by simp; omega)
          simpa [List.getElem_append_left (by omega : k < hist.length),
            List.getElem_append_left hk] using this
        · by_cases hke : k + 1 = hist.length
          · rw [hseq_hist k (by omega), show k + 1 = hist.length from hke, hseq_at_h]
            have := hhist.2.1 k (by simp; omega)
            simpa [List.getElem_append_left (by omega : k < hist.length),
              show k + 1 = hist.length from hke] using this
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show hist.length ≤ k by omega)
            rw [hseq_cyc r, show hist.length + r + 1 = hist.length + (r + 1) by omega,
              hseq_cyc (r + 1), hnext_mod r]
            have hidx_lt : r % L < L := Nat.mod_lt r hL_pos
            exact (hlocalEdge_mu _ _ s (hl_mu (r % L) (by omega)) (hp.2 (r % L) (by omega))).1
      have hseq_conf : IsConformPlay (A.acceptanceGame K).arena .zero μ.toStrategy
          (Play.infinite seq hseq_step) := by
        intro k hok
        by_cases hk : k + 1 < hist.length
        · rw [hseq_hist k (by omega), hseq_hist (k + 1) hk]
          have hok' : (A.acceptanceGame K).arena.owner
              ((hist ++ [(q, s)])[k]'(by simp; omega)) = .zero := by
            simpa [List.getElem_append_left (by omega : k < hist.length),
              hseq_hist k (by omega)] using hok
          have := hhist.2.2 k (by simp; omega) hok'
          simpa [MemorylessStrategy.toStrategy_apply,
            List.getElem_append_left (by omega : k < hist.length),
            List.getElem_append_left hk] using this
        · by_cases hke : k + 1 = hist.length
          · rw [hseq_hist k (by omega), show k + 1 = hist.length from hke, hseq_at_h]
            have hok' : (A.acceptanceGame K).arena.owner
                ((hist ++ [(q, s)])[k]'(by simp; omega)) = .zero := by
              simpa [List.getElem_append_left (by omega : k < hist.length),
                hseq_hist k (by omega)] using hok
            have := hhist.2.2 k (by simp; omega) hok'
            simpa [MemorylessStrategy.toStrategy_apply,
              List.getElem_append_left (by omega : k < hist.length),
              show k + 1 = hist.length from hke] using this
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show hist.length ≤ k by omega)
            rw [hseq_cyc r] at hok
            rw [hseq_cyc r, show hist.length + r + 1 = hist.length + (r + 1) by omega,
              hseq_cyc (r + 1), hnext_mod r]
            have hidx_lt : r % L < L := Nat.mod_lt r hL_pos
            exact (hlocalEdge_mu _ _ s (hl_mu (r % L) (by omega)) (hp.2 (r % L) (by omega))).2.1 hok
      have hseq_start : (Play.infinite seq hseq_step).start = (A.init, s₀) := by
        cases hh_nil : hist with
        | nil =>
          change seq 0 = (A.init, s₀)
          have h0 : (hist ++ [(q, s)])[0]'(by simp) = (A.init, s₀) := hhist.1
          simp only [hh_nil, List.nil_append, List.getElem_cons_zero] at h0
          rw [← h0]; simpa [hh_nil] using hseq_at_h
        | cons v0 rest =>
          change seq 0 = (A.init, s₀)
          have h0 : (hist ++ [(q, s)])[0]'(by simp) = (A.init, s₀) := hhist.1
          simp only [hh_nil, List.cons_append, List.getElem_cons_zero] at h0
          rw [hseq_hist 0 (by simp [hh_nil])]; simpa [hh_nil] using h0
      have hwin := hμW (Play.infinite seq hseq_step) hseq_start hseq_conf
      change seq ∈ MaxParityWin (A.acceptanceGame K).priority at hwin
      rw [ata_maxParityWin_iff_prioA A K,
        mem_maxParityWin_iff_of_bdd (fun p : Fin n × S => le_of_lt (prioA_lt A p.1))] at hwin
      obtain ⟨p', hp'_ev, hp'_freq, hp'_ev_le⟩ := hwin
      have hfreq_q : ∃ᶠ k in atTop, prioA A (seq k).1 = prioA A q := by
        rw [Filter.frequently_atTop]
        intro N
        have hNL : N ≤ N * L := Nat.le_mul_of_pos_right N hL_pos
        refine ⟨hist.length + N * L, by omega, ?_⟩
        rw [hseq_cyc (N * L)]
        simp only [Nat.mul_mod_left, hl0]
      have hev_le_q : ∀ᶠ k in atTop, prioA A (seq k).1 ≤ prioA A q := by
        refine Filter.eventually_atTop.mpr ⟨hist.length, fun k hk => ?_⟩
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [hseq_cyc r]
        exact hpb _ (List.getElem_mem _)
      obtain ⟨k₁, h1, h2⟩ := (hfreq_q.and_eventually hp'_ev_le).exists
      obtain ⟨k₂, h3, h4⟩ := (hp'_freq.and_eventually hev_le_q).exists
      have hpeq : p' = prioA A q := by omega
      rw [hpeq] at hp'_ev
      exact Nat.not_even_iff_odd.mpr hodd hp'_ev
  -- Step 3: World-tracking strategy `f` for Player 0 on `emptinessGame A`.
  let worldOf (l : List (EmptinessVert n)) : S := worldOfRev A s₀ μ l.reverse
  let f : Strategy (EmptinessVert n) := fun hist v =>
    match v with
    | .p0 T S_set _ => some (.p1 T S_set (localChoiceOf (worldOf (hist ++ [v]))))
    | .p1 _ _ _ => none
  -- Invariant on every `f`-conforming prefix of `emptinessGame A`.
  have hprefix_inv : ∀ l : List (EmptinessVert n), ∀ hne : l ≠ [],
      l[0]'(List.length_pos_of_ne_nil hne) = emptinessInit A →
      (∀ i (hi : i + 1 < l.length), (emptinessGame A).arena.edge (l[i]'(by omega)) (l[i + 1]'hi)) →
      (∀ i (hi : i + 1 < l.length), (emptinessGame A).arena.owner (l[i]'(by omega)) = .zero →
        f (l.take i) (l[i]'(by omega)) = some (l[i + 1]'hi)) →
      match l.getLast hne with
      | .p0 _ S_set _ => ∀ q ∈ S_set, MuReach q (worldOf l)
      | .p1 _ S_set c => c = localChoiceOf (worldOf l) ∧ ∀ q ∈ S_set, MuReach q (worldOf l) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro h; exact absurd rfl h
    | append_singleton init v ih =>
      intro _ h0 hedge hconf
      cases init with
      | nil =>
        simp only [List.nil_append, List.getElem_cons_zero] at h0
        simp only [List.nil_append, List.getLast_singleton, h0, emptinessInit_eq, worldOf,
          List.reverse_cons, List.reverse_nil, List.nil_append, worldOfRev, Finset.mem_singleton]
        intro q hq; subst hq; exact hMuReach_init
      | cons a tl =>
        set pref := a :: tl
        have hpref_ne : pref ≠ [] := List.cons_ne_nil _ _
        have hpref_pos : 0 < pref.length := List.length_pos_of_ne_nil hpref_ne
        have h0_pref : pref[0]'hpref_pos = emptinessInit A := by
          rwa [List.getElem_append_left hpref_pos] at h0
        have hih := ih hpref_ne h0_pref
          (fun i hi => by
            have hlt : i + 1 < (pref ++ [v]).length := by
              rw [List.length_append, List.length_singleton]; omega
            have hst := hedge i hlt
            rw [List.getElem_append_left (by omega : i < pref.length),
              List.getElem_append_left hi] at hst
            exact hst)
          (fun i hi ho => by
            have hlt : i + 1 < (pref ++ [v]).length := by
              rw [List.length_append, List.length_singleton]; omega
            have ho' : (emptinessGame A).arena.owner ((pref ++ [v])[i]'(by omega)) = .zero := by
              rwa [List.getElem_append_left (by omega : i < pref.length)]
            have hcf := hconf i hlt ho'
            rw [List.take_append_of_le_length (by omega : i ≤ pref.length),
              List.getElem_append_left (by omega : i < pref.length),
              List.getElem_append_left hi] at hcf
            exact hcf)
        have hlast_idx : pref.length - 1 + 1 < (pref ++ [v]).length := by simp; omega
        have hgl_eq : pref[pref.length - 1]'(Nat.sub_lt hpref_pos Nat.one_pos) =
            pref.getLast hpref_ne := (List.getLast_eq_getElem hpref_ne).symm
        have hlast_edge : (emptinessGame A).arena.edge (pref.getLast hpref_ne) v := by
          have hst := hedge (pref.length - 1) hlast_idx
          rw [List.getElem_append_left (Nat.sub_lt hpref_pos Nat.one_pos), hgl_eq,
            List.getElem_append_right (by omega : pref.length ≤ pref.length - 1 + 1)] at hst
          have hv_at : [v][pref.length - 1 + 1 - pref.length]'(by simp; omega) = v := by simp
          rwa [hv_at] at hst
        have hrev_pref : pref.reverse = pref.getLast hpref_ne :: pref.dropLast.reverse := by
          conv_lhs => rw [← List.dropLast_append_getLast hpref_ne]
          simp
        cases hprev : pref.getLast hpref_ne with
        | p0 T S_set prio =>
          rw [hprev] at hih hlast_edge hrev_pref
          have hlast_conf : f pref.dropLast (.p0 T S_set prio) = some v := by
            have ho' : (emptinessGame A).arena.owner
                ((pref ++ [v])[pref.length - 1]'(by omega)) = .zero := by
              rw [List.getElem_append_left (Nat.sub_lt hpref_pos Nat.one_pos), hgl_eq, hprev]
              rfl
            have hcf := hconf (pref.length - 1) hlast_idx ho'
            have htk : (pref ++ [v]).take (pref.length - 1) = pref.dropLast := by
              rw [List.take_append_of_le_length (by omega), List.dropLast_eq_take]
            rw [htk, List.getElem_append_left (Nat.sub_lt hpref_pos Nat.one_pos), hgl_eq, hprev,
              List.getElem_append_right (by omega : pref.length ≤ pref.length - 1 + 1)] at hcf
            have hv_at : [v][pref.length - 1 + 1 - pref.length]'(by simp; omega) = v := by simp
            rwa [hv_at] at hcf
          simp only [f, Option.some.injEq] at hlast_conf
          have hpref_eq : pref.dropLast ++ [.p0 T S_set prio] = pref := by
            rw [← hprev]; exact List.dropLast_append_getLast hpref_ne
          rw [hpref_eq] at hlast_conf
          subst hlast_conf
          simp only [List.getLast_append_singleton]
          have hwo : worldOf (pref ++ [.p1 T S_set (localChoiceOf (worldOf pref))]) =
              worldOf pref := by
            simp only [worldOf, List.reverse_append, List.reverse_singleton, List.singleton_append,
              hrev_pref, worldOfRev]
          rw [hwo]
          exact ⟨rfl, hih⟩
        | p1 T S_set c =>
          rw [hprev] at hih hlast_edge hrev_pref
          obtain ⟨hc_eq, hS_mu⟩ := hih
          have hex : ∃ d ∈ reachLocal A c S_set,
              isDiamond A d = true ∧ v = emptinessStepP0 A T S_set c d := hlast_edge
          let d := hex.choose
          have hd_mem : d ∈ reachLocal A c S_set := hex.choose_spec.1
          have hd_dia : isDiamond A d = true := hex.choose_spec.2.1
          have hv_eq : v = emptinessStepP0 A T S_set c d := hex.choose_spec.2.2
          have hd_trans : ∃ qd, A.trans d = .diamond qd := by
            rw [isDiamond_eq_match] at hd_dia
            cases ht : A.trans d with
            | diamond qd => exact ⟨qd, rfl⟩
            | false | true | prop _ | negProp _ | state _ | box _ | and _ _ | or _ _ =>
              rw [ht] at hd_dia; cases hd_dia
          obtain ⟨qd, hqd⟩ := hd_trans
          have hd_mu : MuReach d (worldOf pref) :=
            hreachLocal_mu S_set (worldOf pref) hS_mu d (hc_eq ▸ hd_mem)
          have hd_own : (A.acceptanceGame K).arena.owner (d, worldOf pref) = .zero := by
            simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
              AlternatingTreeAutomaton.acceptanceOwner_eq,
              hqd]
          obtain ⟨v', hv', hedge', hmr'⟩ := hMuReach_zero_step d (worldOf pref) hd_mu hd_own
          change A.acceptanceEdge K (d, worldOf pref) (v'.1, v'.2) at hedge'
          rw [AlternatingTreeAutomaton.acceptanceEdge_iff, hqd] at hedge'
          have hwo : worldOf (pref ++ [v]) = v'.2 := by
            simp only [worldOf, List.reverse_append, List.reverse_singleton, List.singleton_append]
            rw [hrev_pref, worldOfRev]
            simp only [hex, ↓reduceDIte]
            have hwo_eq : worldOfRev A s₀ μ (.p1 T S_set c :: pref.dropLast.reverse) =
                worldOf pref := by
              simp only [worldOf, hrev_pref]
            rw [hwo_eq, hv']
          rw [hwo]
          simp only [List.getLast_append_singleton, hv_eq, emptinessStepP0_eq]
          intro q' hq'
          rw [mem_nextActive_iff] at hq'
          rcases hq' with hdia' | ⟨b, hb_mem, hbox⟩
          · rw [hqd, TransitionCond.diamond.injEq] at hdia'; subst hdia'
            rw [← hedge'.1]; exact hmr'
          · have hb_mu : MuReach b (worldOf pref) :=
              hreachLocal_mu S_set (worldOf pref) hS_mu b (hc_eq ▸ hb_mem)
            have hb_own : (A.acceptanceGame K).arena.owner (b, worldOf pref) = .one := by
              simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
                AlternatingTreeAutomaton.acceptanceOwner_eq, hbox]
            exact hMuReach_one_step b (worldOf pref) (q', v'.2) hb_mu hb_own
              (by simp [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
                AlternatingTreeAutomaton.acceptanceEdge_iff, hbox, hedge'.2])
  -- Step 4: Show `f` is a winning strategy on `{emptinessInit A}`.
  refine ⟨f, ?_, ?_⟩
  · intro hist v hp ho _
    cases v with
    | p1 _ _ _ => simp at ho
    | p0 T S_set prio =>
      have hinv := hprefix_inv (hist ++ [.p0 T S_set prio]) (by simp)
        (Set.mem_singleton_iff.mp hp.1) hp.2.1 hp.2.2
      simp only [List.getLast_append_singleton] at hinv
      refine ⟨.p1 T S_set (localChoiceOf (worldOf (hist ++ [.p0 T S_set prio]))), rfl, ?_⟩
      exact ⟨rfl, rfl, hvalid_local S_set _ hinv⟩
  · intro π hst hconf
    cases π with
    | finite verts hne hstep hdead =>
      change (emptinessGame A).arena.owner (verts.getLast hne) = .one
      cases hgl : verts.getLast hne with
      | p1 _ _ _ => rfl
      | p0 T S_set prio =>
        have hinv := hprefix_inv verts hne
          (by simpa [List.head_eq_getElem_zero] using hst) hstep hconf
        rw [hgl] at hinv
        have hed : (emptinessGame A).arena.edge (verts.getLast hne)
            (.p1 T S_set (localChoiceOf (worldOf verts))) := by
          rw [hgl]; exact ⟨rfl, rfl, hvalid_local S_set _ hinv⟩
        exact absurd hed (hdead _)
    | infinite seq hstep =>
      change seq ∈ MaxParityWin (emptinessGame A).priority
      have h0 : seq 0 = emptinessInit A := hst
      have htake_len : ∀ k, (seq.take k).length = k := fun k => by simp
      have htake_ne : ∀ k, seq.take (k + 1) ≠ [] := fun k => by
        intro h; have := congrArg List.length h; simp at this
      have htake_get : ∀ k i (hi : i < (seq.take k).length), (seq.take k)[i]'hi = seq i := by
        intro k i hi; simp
      have hpref_k : ∀ k, (seq.take (k + 1)).getLast (htake_ne k) = seq k ∧
          (match seq k with
           | .p0 _ S_set _ => ∀ q ∈ S_set, MuReach q (worldOf (seq.take (k + 1)))
           | .p1 _ S_set c => c = localChoiceOf (worldOf (seq.take (k + 1))) ∧
               ∀ q ∈ S_set, MuReach q (worldOf (seq.take (k + 1)))) := by
        intro k
        have hgl : (seq.take (k + 1)).getLast (htake_ne k) = seq k := by
          rw [List.getLast_eq_getElem, htake_get]; congr 1; simp
        refine ⟨hgl, ?_⟩
        have hinv := hprefix_inv (seq.take (k + 1)) (htake_ne k)
          (by rw [htake_get]; exact h0)
          (fun i hi => by
            rw [htake_get, htake_get]; exact hstep i)
          (fun i hi ho => by
            have hi' : i + 1 < k + 1 := by simpa [htake_len] using hi
            have htk : (seq.take (k + 1)).take i = seq.take i := by
              apply List.ext_getElem
              · simp [htake_len]; omega
              · intro j hj1 hj2
                rw [List.getElem_take, htake_get, htake_get]
            rw [htk, htake_get, htake_get]
            rw [htake_get] at ho
            exact hconf i ho)
        rwa [hgl] at hinv
      -- Every `seq (2 * t)` is `.p0`, and `seq (2 * t + 1)` is `.p1`.
      have hshape : ∀ t, ∃ T S_set prio, seq (2 * t) = .p0 T S_set prio ∧
          seq (2 * t + 1) = .p1 T S_set (localChoiceOf (worldOf (seq.take (2 * t + 1)))) := by
        intro t
        induction t with
        | zero =>
          refine ⟨PTree.ofInit (badBranchNBA A).init, {A.init}, ⟨0, by omega⟩, h0, ?_⟩
          have hc0 := hconf 0 (by rw [h0]; rfl)
          have htake0 : seq.take 0 = [] := rfl
          rw [h0, htake0] at hc0
          rw [emptinessInit_eq] at hc0
          simp only [f, List.nil_append, Option.some.injEq] at hc0
          have htk1 : seq.take 1 = [emptinessInit A] := by
            apply List.ext_getElem (by simp)
            intro j hj1 _
            have hj0 : j = 0 := by simp at hj1; omega
            subst hj0; rw [htake_get]; simpa using h0
          change seq 1 = EmptinessVert.p1 (PTree.ofInit (badBranchNBA A).init) {A.init}
            (localChoiceOf (worldOf (seq.take 1)))
          rw [htk1, emptinessInit_eq]; exact hc0.symm
        | succ t ih =>
          obtain ⟨T, S_set, prio, _, hodd⟩ := ih
          have hed := hstep (2 * t + 1)
          rw [hodd] at hed
          obtain ⟨d, _, _, hv⟩ := hed
          have h2t2 : seq (2 * (t + 1)) = emptinessStepP0 A T S_set
              (localChoiceOf (worldOf (seq.take (2 * t + 1)))) d := hv
          rw [emptinessStepP0_eq] at h2t2
          refine ⟨_, _, _, h2t2, ?_⟩
          have hc := hconf (2 * (t + 1)) (by rw [h2t2]; rfl)
          rw [h2t2] at hc
          simp only [f, Option.some.injEq] at hc
          have htk : seq.take (2 * (t + 1)) ++ [seq (2 * (t + 1))] =
              seq.take (2 * (t + 1) + 1) := by
            apply List.ext_getElem (by simp [htake_len])
            intro j hj1 hj2
            have hj1' : j < 2 * (t + 1) + 1 := by simpa [htake_len] using hj1
            rw [htake_get]
            by_cases hlt : j < 2 * (t + 1)
            · rw [List.getElem_append_left (by simp [htake_len]; omega), htake_get]
            · have hje : j = 2 * (t + 1) := by omega
              rw [List.getElem_append_right (by simp [htake_len]; omega)]
              simp [htake_len, hje]
          rw [← h2t2, htk] at hc
          exact hc.symm
      -- Extract the world sequence `sw t` and letter sequence `w t = (localChoiceOf (sw t), d_t)`.
      let sw : ℕ → S := fun t => worldOf (seq.take (2 * t + 1))
      have hstep_ex : ∀ t, ∃ d ∈ reachLocal A (localChoiceOf (sw t))
          (hshape t).choose_spec.choose,
          isDiamond A d = true ∧
          seq (2 * t + 2) = emptinessStepP0 A (hshape t).choose (hshape t).choose_spec.choose
            (localChoiceOf (sw t)) d := fun t => by
        have hed := hstep (2 * t + 1)
        rw [(hshape t).choose_spec.choose_spec.choose_spec.2] at hed
        exact hed
      let dSeq : ℕ → Fin n := fun t => (hstep_ex t).choose
      let w : ℕ → LocalChoice n × Fin n := fun t => (localChoiceOf (sw t), dSeq t)
      have htree_eq : ∀ t, (hshape t).choose = pitermanRun (badBranchNBA A) w t := by
        intro t
        induction t with
        | zero =>
          have h1 := (hshape 0).choose_spec.choose_spec.choose_spec.1
          have heq : EmptinessVert.p0 (hshape 0).choose (hshape 0).choose_spec.choose
              (hshape 0).choose_spec.choose_spec.choose = emptinessInit A := h1.symm.trans h0
          rw [emptinessInit_eq] at heq
          exact (EmptinessVert.p0.inj heq).1
        | succ t ih =>
          have h1 := (hshape (t + 1)).choose_spec.choose_spec.choose_spec.1
          have h2 := (hstep_ex t).choose_spec.2.2
          have h12 : seq (2 * t + 2) = EmptinessVert.p0 (hshape (t + 1)).choose
              (hshape (t + 1)).choose_spec.choose
              (hshape (t + 1)).choose_spec.choose_spec.choose := by
            have hidx : 2 * t + 2 = 2 * (t + 1) := by omega
            rw [hidx]; exact h1
          have heq := h12.symm.trans h2
          rw [emptinessStepP0_eq] at heq
          have hT := (EmptinessVert.p0.inj heq).1
          rw [hT, pitermanRun_succ]
          exact congrArg (fun T => pitermanNext (badBranchNBA A) T (w t)) ih
      have hsw_step : ∀ t, ∃ qd, A.trans (dSeq t) = .diamond qd ∧
          μ (dSeq t, sw t) = some (qd, sw (t + 1)) ∧ K.rel (sw t) (sw (t + 1)) := by
        intro t
        have hd_mem := (hstep_ex t).choose_spec.1
        have hd_dia : isDiamond A (dSeq t) = true := (hstep_ex t).choose_spec.2.1
        have hS_mu : ∀ q ∈ (hshape t).choose_spec.choose, MuReach q (sw t) := by
          have := (hpref_k (2 * t)).2
          rw [(hshape t).choose_spec.choose_spec.choose_spec.1] at this
          exact this
        have hd_mu : MuReach (dSeq t) (sw t) := hreachLocal_mu _ _ hS_mu (dSeq t) hd_mem
        have ⟨qd, hqd⟩ : ∃ qd, A.trans (dSeq t) = .diamond qd := by
          rw [isDiamond_eq_match] at hd_dia
          cases ht : A.trans (dSeq t) with
          | diamond qd => exact ⟨qd, rfl⟩
          | false | true | prop _ | negProp _ | state _ | box _ | and _ _ | or _ _ =>
            rw [ht] at hd_dia; cases hd_dia
        have hd_own : (A.acceptanceGame K).arena.owner (dSeq t, sw t) = .zero := by
          simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
            AlternatingTreeAutomaton.acceptanceOwner_eq,
            hqd]
        obtain ⟨v', hv', hedge', _⟩ := hMuReach_zero_step (dSeq t) (sw t) hd_mu hd_own
        change A.acceptanceEdge K (dSeq t, sw t) (v'.1, v'.2) at hedge'
        rw [AlternatingTreeAutomaton.acceptanceEdge_iff, hqd] at hedge'
        have hsw_eq : sw (t + 1) = v'.2 := by
          have htk2 : seq.take (2 * (t + 1) + 1) =
              seq.take (2 * t + 1) ++ [seq (2 * t + 1), seq (2 * t + 2)] := by
            apply List.ext_getElem (by simp [htake_len]; omega)
            intro j hj1 _
            have hj1' : j < 2 * (t + 1) + 1 := by simpa [htake_len] using hj1
            rw [htake_get]
            by_cases h1 : j < 2 * t + 1
            · rw [List.getElem_append_left (by simp [htake_len]; omega), htake_get]
            · rw [List.getElem_append_right (by simp [htake_len]; omega)]
              by_cases h2 : j = 2 * t + 1
              · simp [htake_len, h2]
              · have h3 : j = 2 * t + 2 := by omega
                simp [htake_len, h3]
          have hrev1 : (seq.take (2 * t + 1)).reverse =
              seq (2 * t) :: (seq.take (2 * t)).reverse := by
            have htk : seq.take (2 * t + 1) = seq.take (2 * t) ++ [seq (2 * t)] := by
              apply List.ext_getElem (by simp [htake_len])
              intro j hj1 _
              have hj1' : j < 2 * t + 1 := by simpa [htake_len] using hj1
              rw [htake_get]
              by_cases h1 : j < 2 * t
              · rw [List.getElem_append_left (by simp [htake_len]; omega), htake_get]
              · have h2 : j = 2 * t := by omega
                rw [List.getElem_append_right (by simp [htake_len]; omega)]
                simp [htake_len, h2]
            rw [htk, List.reverse_append]; rfl
          have hrev2 : (seq.take (2 * (t + 1) + 1)).reverse =
              seq (2 * t + 2) :: seq (2 * t + 1) :: (seq.take (2 * t + 1)).reverse := by
            rw [htk2, List.reverse_append]; rfl
          have hwo1 : worldOfRev A s₀ μ (.p1 (hshape t).choose (hshape t).choose_spec.choose
              (localChoiceOf (sw t)) :: (seq.take (2 * t + 1)).reverse) = sw t := by
            have h2t := (hshape t).choose_spec.choose_spec.choose_spec.1
            calc worldOfRev A s₀ μ (.p1 (hshape t).choose (hshape t).choose_spec.choose
                    (localChoiceOf (sw t)) :: (seq.take (2 * t + 1)).reverse)
                = worldOfRev A s₀ μ (.p1 (hshape t).choose (hshape t).choose_spec.choose
                    (localChoiceOf (sw t)) :: seq (2 * t) :: (seq.take (2 * t)).reverse) := by
                  rw [hrev1]
              _ = worldOfRev A s₀ μ (.p1 (hshape t).choose (hshape t).choose_spec.choose
                    (localChoiceOf (sw t)) ::
                    EmptinessVert.p0 (hshape t).choose (hshape t).choose_spec.choose
                      (hshape t).choose_spec.choose_spec.choose :: (seq.take (2 * t)).reverse) := by
                  exact congrArg (fun v => worldOfRev A s₀ μ (.p1 (hshape t).choose
                    (hshape t).choose_spec.choose (localChoiceOf (sw t)) :: v ::
                    (seq.take (2 * t)).reverse)) h2t
              _ = worldOfRev A s₀ μ (EmptinessVert.p0 (hshape t).choose
                    (hshape t).choose_spec.choose (hshape t).choose_spec.choose_spec.choose ::
                    (seq.take (2 * t)).reverse) := rfl
              _ = worldOfRev A s₀ μ (seq (2 * t) :: (seq.take (2 * t)).reverse) := by
                  exact congrArg (fun v => worldOfRev A s₀ μ (v :: (seq.take (2 * t)).reverse))
                    h2t.symm
              _ = sw t := by rw [← hrev1]
          change worldOfRev A s₀ μ (seq.take (2 * (t + 1) + 1)).reverse = v'.2
          rw [hrev2, (hshape t).choose_spec.choose_spec.choose_spec.2, worldOfRev]
          split_ifs with h'
          · rw [hwo1]
            change (match μ (dSeq t, sw t) with | some (_, s') => s' | none => sw t) = v'.2
            rw [hv']
          · exact absurd (hstep_ex t) h'
        refine ⟨qd, hqd, ?_, hsw_eq ▸ hedge'.2⟩
        rw [hsw_eq, ← hedge'.1]; exact hv'
      -- Apply `maxParityWin_even_subseq` and refute `(badBranchNBA A).Accepts w`.
      rw [maxParityWin_even_subseq A w seq
        (fun t => by rw [(hshape t).choose_spec.choose_spec.choose_spec.2]; rfl)
        (fun t => by
          rw [(hstep_ex t).choose_spec.2.2]
          simp only [emptinessStepP0_eq, emptinessGame_priority_p0, pitermanCompMaxPrio_eq,
            pitermanPrio_eq]
          exact congrArg
            (fun T => 2 * badBranchStates n + 3 - pitermanMinPrio (badBranchNBA A) T (w t))
            (htree_eq t))]
      rintro ⟨ρ, hρ0, hρstep, hρacc⟩
      have hq0 : badStateQ (ρ 0) = A.init := by
        simp only [badBranchNBA_init, Finset.mem_singleton] at hρ0
        rw [hρ0, badStateQ_encodeBadState]
      have hsw0 : sw 0 = s₀ := by
        have htk1 : seq.take 1 = [emptinessInit A] := by
          apply List.ext_getElem (by simp)
          intro j hj1 _
          have hj0 : j = 0 := by simp at hj1; omega
          subst hj0; rw [htake_get]; simpa using h0
        simp [sw, htk1, worldOf, worldOfRev]
      have hstep_unp : ∀ t, ∃ (x : Fin n) (p : ℕ) (l : List (Fin n)),
          p < 2 * n ∧
          ((x = dSeq t ∧ A.trans (dSeq t) = .diamond (badStateQ (ρ (t + 1)))) ∨
            A.trans x = .box (badStateQ (ρ (t + 1)))) ∧
          LocalPath A (localChoiceOf (sw t)) l ∧
          l.head? = some (badStateQ (ρ t)) ∧ l.getLast? = some x ∧
          (∀ u ∈ l, prioA A u ≤ p) ∧ (∃ u ∈ l, prioA A u = p) ∧
          (if (badStateMode (ρ t)).1 = 0 then
            (badStateMode (ρ (t + 1))).1 = 0 ∨
              (0 < (badStateMode (ρ (t + 1))).1 ∧ (badStateMode (ρ (t + 1))).1 % 2 = 1)
          else
            let k := ((badStateMode (ρ t)).1 - 1) / 2
            p ≤ 2 * k + 1 ∧
              (badStateMode (ρ (t + 1))).1 = if p = 2 * k + 1 then 2 * k + 2 else 2 * k + 1) := by
        intro t
        obtain ⟨x, hx, p, hp, hreach, hmode⟩ :=
          (mem_badBranchNBA_trans_iff A (ρ t) (ρ (t + 1)) (localChoiceOf (sw t)) (dSeq t)).mp
            (hρstep t)
        obtain ⟨l, hlp, hh, hl, hpb, hexp⟩ := (canReachEq_iff_exists_localPath _ _ _ _ _).mp hreach
        exact ⟨x, p, l, hp, hx, hlp, hh, hl, hpb, hexp, hmode⟩
      choose xSeq pSeq lSeq hstep_spec using hstep_unp
      have hρ_mu : ∀ t, MuReach (badStateQ (ρ t)) (sw t) := by
        intro t
        induction t with
        | zero => rw [hq0, hsw0]; exact hMuReach_init
        | succ t ih =>
          obtain ⟨_, hx, hlp, hh, hl, _, _, _⟩ := hstep_spec t
          have hreach_x : MuReach (xSeq t) (sw t) := by
            have hmr_i : ∀ i (hi : i < (lSeq t).length), MuReach ((lSeq t)[i]'hi) (sw t) := by
              intro i
              induction i with
              | zero =>
                intro hi
                rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, Option.some.injEq] at hh
                rw [hh]; exact ih
              | succ i ihi =>
                intro hi
                exact (hlocalEdge_mu _ _ (sw t) (ihi (by omega)) (hlp.2 i hi)).2.2
            have hpos := List.length_pos_of_ne_nil hlp.1
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.one_pos),
              Option.some.injEq] at hl
            rw [← hl]; exact hmr_i ((lSeq t).length - 1) (Nat.sub_lt hpos Nat.one_pos)
          obtain ⟨qd, hqd, hμd, hrel⟩ := hsw_step t
          rcases hx with ⟨hxd, hdia⟩ | hbox
          · rw [hqd, TransitionCond.diamond.injEq] at hdia; subst hdia
            have hd_own : (A.acceptanceGame K).arena.owner (dSeq t, sw t) = .zero := by
              simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
                AlternatingTreeAutomaton.acceptanceOwner_eq, hqd]
            have hreach_d : MuReach (dSeq t) (sw t) := hxd ▸ hreach_x
            obtain ⟨v', hv', _, hmr'⟩ := hMuReach_zero_step (dSeq t) (sw t) hreach_d hd_own
            rw [hμd, Option.some.injEq] at hv'; subst hv'; exact hmr'
          · have hb_own : (A.acceptanceGame K).arena.owner (xSeq t, sw t) = .one := by
              simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
                AlternatingTreeAutomaton.acceptanceOwner_eq, hbox]
            exact hMuReach_one_step (xSeq t) (sw t) (badStateQ (ρ (t + 1)), sw (t + 1)) hreach_x
              hb_own (by simp [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
                AlternatingTreeAutomaton.acceptanceEdge_iff, hbox, hrel])
      -- Stitch blocks into an infinite `μ`-conforming play `playSeq` in `A.acceptanceGame K`.
      let blocks : ℕ → List (Fin n × S) := fun t => (lSeq t).map fun q => (q, sw t)
      have hblocks_ne : ∀ t, blocks t ≠ [] := fun t => by
        simp [blocks, (hstep_spec t).2.2.1.1]
      have hblocks_mu : ∀ t j (hj : j < (lSeq t).length), MuReach ((lSeq t)[j]'hj) (sw t) := by
        intro t j
        have hlp := (hstep_spec t).2.2.1
        have hh := (hstep_spec t).2.2.2.1
        induction j with
        | zero =>
          intro hj
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj, Option.some.injEq] at hh
          rw [hh]; exact hρ_mu t
        | succ j ihj =>
          intro hj
          exact (hlocalEdge_mu _ _ (sw t) (ihj (by omega)) (hlp.2 j hj)).2.2
      let playSeq : ωSequence (Fin n × S) := ⟨stitchBlocks blocks hblocks_ne⟩
      have hplay_step_conf : ∀ k, (A.acceptanceGame K).arena.edge (playSeq k) (playSeq (k + 1)) ∧
          ((A.acceptanceGame K).arena.owner (playSeq k) = .zero →
            μ (playSeq k) = some (playSeq (k + 1))) := by
        intro k
        obtain ⟨t, j, hj, hk_eq⟩ := exists_block_index blocks hblocks_ne k
        have hj' : j < (lSeq t).length := by simpa [blocks] using hj
        have hcur : playSeq k = ((lSeq t)[j]'hj', sw t) := by
          change stitchBlocks blocks hblocks_ne k = _
          rw [hk_eq, stitchBlocks_at blocks hblocks_ne t j hj]; simp [blocks]
        by_cases hlt : j + 1 < (blocks t).length
        · have hlt' : j + 1 < (lSeq t).length := by simpa [blocks] using hlt
          have hnxt : playSeq (k + 1) = ((lSeq t)[j + 1]'hlt', sw t) := by
            change stitchBlocks blocks hblocks_ne (k + 1) = _
            rw [show k + 1 = blockStart blocks t + (j + 1) by omega,
              stitchBlocks_at blocks hblocks_ne t (j + 1) hlt]
            simp [blocks]
          rw [hcur, hnxt]
          have hlp := (hstep_spec t).2.2.1
          have hres := hlocalEdge_mu _ _ (sw t) (hblocks_mu t j hj') (hlp.2 j hlt')
          exact ⟨hres.1, hres.2.1⟩
        · have hje : j = (lSeq t).length - 1 := by simp [blocks] at hj hlt; omega
          have hnxt_idx : k + 1 = blockStart blocks (t + 1) + 0 := by
            simp only [blockStart, Nat.add_zero]; omega
          have h0lt : 0 < (blocks (t + 1)).length := List.length_pos_of_ne_nil (hblocks_ne (t + 1))
          have h0lt' : 0 < (lSeq (t + 1)).length := by simpa [blocks] using h0lt
          have hnxt : playSeq (k + 1) = (badStateQ (ρ (t + 1)), sw (t + 1)) := by
            change stitchBlocks blocks hblocks_ne (k + 1) = _
            rw [hnxt_idx, stitchBlocks_at blocks hblocks_ne (t + 1) 0 h0lt]
            have hh1 := (hstep_spec (t + 1)).2.2.2.1
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0lt', Option.some.injEq] at hh1
            simp [blocks, hh1]
          have hlast_eq : (lSeq t)[j]'hj' = xSeq t := by
            have hl := (hstep_spec t).2.2.2.2.1
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
              Option.some.injEq] at hl
            simpa [hje] using hl
          rw [hcur, hlast_eq, hnxt]
          obtain ⟨qd, hqd, hμd, hrel⟩ := hsw_step t
          have hx := (hstep_spec t).2.1
          rcases hx with ⟨hxd, hdia⟩ | hbox
          · rw [hxd]; rw [hqd, TransitionCond.diamond.injEq] at hdia; subst hdia
            exact ⟨by simp [AlternatingTreeAutomaton.acceptanceEdge_iff, hqd, hrel], fun _ => hμd⟩
          · exact ⟨by simp [AlternatingTreeAutomaton.acceptanceEdge_iff, hbox, hrel],
              fun ho => by simp [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
                AlternatingTreeAutomaton.acceptanceOwner_eq, hbox] at ho⟩
      have hplay_start : (Play.infinite playSeq (fun k => (hplay_step_conf k).1)).start =
          (A.init, s₀) := by
        change stitchBlocks blocks hblocks_ne 0 = (A.init, s₀)
        have h0lt : 0 < (blocks 0).length := List.length_pos_of_ne_nil (hblocks_ne 0)
        have h0lt' : 0 < (lSeq 0).length := by simpa [blocks] using h0lt
        have hst0 : stitchBlocks blocks hblocks_ne 0 = (blocks 0)[0]'h0lt :=
          stitchBlocks_at blocks hblocks_ne 0 0 h0lt
        have hh0 := (hstep_spec 0).2.2.2.1
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0lt', Option.some.injEq] at hh0
        rw [hst0]; simp [blocks, hh0, hq0, hsw0]
      have hplay_win := hμW (Play.infinite playSeq (fun k => (hplay_step_conf k).1))
        hplay_start (fun k ho => (hplay_step_conf k).2 ho)
      change playSeq ∈ MaxParityWin (A.acceptanceGame K).priority at hplay_win
      rw [ata_maxParityWin_iff_prioA A K,
        mem_maxParityWin_iff_of_bdd (fun p : Fin n × S => le_of_lt (prioA_lt A p.1))] at hplay_win
      -- Extract the locked odd priority `2 * k₀ + 1` from `hρacc`.
      obtain ⟨T₀, hT₀_acc⟩ := hρacc.exists
      have hT₀_mode : 0 < (badStateMode (ρ T₀)).1 ∧ (badStateMode (ρ T₀)).1 % 2 = 0 := by
        simpa using hT₀_acc
      let k₀ := ((badStateMode (ρ T₀)).1 - 1) / 2
      have hlock : ∀ t ≥ T₀, 0 < (badStateMode (ρ t)).1 ∧
          ((badStateMode (ρ t)).1 - 1) / 2 = k₀ ∧ pSeq t ≤ 2 * k₀ + 1 ∧
          (ρ (t + 1) ∈ (badBranchNBA A).acc → pSeq t = 2 * k₀ + 1) := by
        have hmode_stay : ∀ d, 0 < (badStateMode (ρ (T₀ + d))).1 ∧
            ((badStateMode (ρ (T₀ + d))).1 - 1) / 2 = k₀ := by
          intro d
          induction d with
          | zero => exact ⟨hT₀_mode.1, rfl⟩
          | succ d ih =>
            have hmd := (hstep_spec (T₀ + d)).2.2.2.2.2.2.2
            simp only [show (badStateMode (ρ (T₀ + d))).1 ≠ 0 by omega, ↓reduceIte, ih.2] at hmd
            rw [← Nat.add_assoc, hmd.2]
            split_ifs <;> omega
        intro t ht
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
        obtain ⟨hpos, hk_eq⟩ := hmode_stay d
        have hmd := (hstep_spec (T₀ + d)).2.2.2.2.2.2.2
        simp only [show (badStateMode (ρ (T₀ + d))).1 ≠ 0 by omega, ↓reduceIte, hk_eq] at hmd
        refine ⟨hpos, hk_eq, hmd.1, fun hacc' => ?_⟩
        have hmod : 0 < (badStateMode (ρ (T₀ + d + 1))).1 ∧
            (badStateMode (ρ (T₀ + d + 1))).1 % 2 = 0 := by
          simpa using hacc'
        rw [hmd.2] at hmod
        by_contra hne
        simp [hne] at hmod
      have hev_play : ∀ᶠ r in atTop, prioA A (playSeq r).1 ≤ 2 * k₀ + 1 := by
        refine Filter.eventually_atTop.mpr ⟨blockStart blocks T₀, fun r hr => ?_⟩
        obtain ⟨t, j, hj, hr_eq⟩ := exists_block_index blocks hblocks_ne r
        have ht_ge : T₀ ≤ t := by
          by_contra hlt
          have h1 : blockStart blocks (t + 1) ≤ blockStart blocks T₀ := by
            have hmono : ∀ a b, a ≤ b → blockStart blocks a ≤ blockStart blocks b := by
              intro a b hab
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
              induction d with
              | zero => exact le_rfl
              | succ d ihd =>
                exact (ihd (by omega)).trans (le_of_lt (blockStart_mono blocks hblocks_ne _))
            exact hmono (t + 1) T₀ (by omega)
          simp only [blockStart] at h1; omega
        have hj' : j < (lSeq t).length := by simpa [blocks] using hj
        change prioA A (stitchBlocks blocks hblocks_ne r).1 ≤ _
        rw [hr_eq, stitchBlocks_at blocks hblocks_ne t j hj]
        simp only [blocks, List.getElem_map]
        have hpb := (hstep_spec t).2.2.2.2.2.1
        exact (hpb _ (List.getElem_mem hj')).trans (hlock t ht_ge).2.2.1
      have hfreq_play : ∃ᶠ r in atTop, prioA A (playSeq r).1 = 2 * k₀ + 1 := by
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨t', ht'_ge, ht'_acc⟩ := (Filter.frequently_atTop.mp hρacc) (max (T₀ + 1) (N + 1))
        let t := t' - 1
        have ht_ge : T₀ ≤ t := by omega
        have hp_eq : pSeq t = 2 * k₀ + 1 :=
          (hlock t ht_ge).2.2.2 (by rwa [show t + 1 = t' by omega])
        obtain ⟨u, hu_mem, hu_eq⟩ := (hstep_spec t).2.2.2.2.2.2.1
        obtain ⟨j, hj', hj_eq⟩ := List.getElem_of_mem hu_mem
        have hj : j < (blocks t).length := by simpa [blocks] using hj'
        refine ⟨blockStart blocks t + j, ?_, ?_⟩
        · have := blockStart_ge_idx blocks hblocks_ne t; omega
        · change prioA A (stitchBlocks blocks hblocks_ne (blockStart blocks t + j)).1 = _
          rw [stitchBlocks_at blocks hblocks_ne t j hj]
          simp only [blocks, List.getElem_map, hj_eq, hu_eq, hp_eq]
      obtain ⟨p', hp'_ev, hp'_freq, hp'_le⟩ := hplay_win
      obtain ⟨r₁, h1, h2⟩ := (hfreq_play.and_eventually hp'_le).exists
      obtain ⟨r₂, h3, h4⟩ := (hp'_freq.and_eventually hev_play).exists
      have hpeq : p' = 2 * k₀ + 1 := by omega
      rw [hpeq] at hp'_ev
      obtain ⟨z, hz⟩ := hp'_ev; omega

end Papers.arxiv_1602_00912
