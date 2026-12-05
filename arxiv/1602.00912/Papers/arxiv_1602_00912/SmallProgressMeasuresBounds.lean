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

public import Papers.arxiv_1602_00912.SPMSCCSubgame
public import Papers.arxiv_1602_00912.Translation
public import Papers.arxiv_1602_00912.TranslationIndex
public import Mathlib.Logic.Equiv.Fin.Basic

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7: SCC-Decomposed Small Progress Measures and Complexity Time Bounds

Formalizes the Section 7 quantitative time-complexity bounds of arXiv:1602.00912 (following
Wilke 2000 and Jurdziński 2000):

1. An AM-GM bound `tupleMax_le_wilke_base` bounding `∏ j : Fin t, (cap j + 1)` by
   `(2 * n * k * n / b) ^ (b / 2)` when `t ≤ b / 2`, `∑ j, cap j ≤ k * n`, `b ≤ n`, and `1 ≤ k`.
2. An executable reverse-topological SCC-decomposed parity game solver `solveParityGameSCC` using
   `Cslib.Algorithms.Lean.DFS.sccs` with per-SCC polarity flipping (`min(#odd, #even) ≤ b / 2`)
   and linear-time resolution of trivial (cycle-free) singleton SCCs.
3. Executable finite acceptance parity games `acceptanceFinParityGame` for finite transition
   systems `FinTransitionSystem P k` and alternating tree automata on `Fin n`.
4. Verified time-complexity bounds for both the alternating tree automaton word problem
   (`main.tex:712-721`) and modal μ-calculus model checking (`main.tex:700-709`), including both
   the unconditional `O((l + k) * n * (2nkn / b) ^ ⌊b/2⌋)` bound and the literal
   `O(l * n * (2nkn / b) ^ ⌊b/2⌋)` corollary when `k ≤ l`.

## Main definitions

- `solveSCCCore`, `solveSCC`, `solveSCCSuffix`, `solveParityGameSCC`: SCC-decomposed SPM solver.
- `FinTransitionSystem`, `acceptanceFinParityGame`, `AlternatingTreeAutomaton.reindex`.

## Main results

- `tupleMax_le_wilke_base`: exact `ℕ` AM-GM bound on progress-measure space size.
- `solveParityGameSCC_correct`, `solveParityGameSCC_steps_le`: correctness and elementary step
  count of `solveParityGameSCC`.
- `ata_wordProblem_time_bound`, `ata_wordProblem_time_bound_of_le`: Section 7 Theorem
  (`main.tex:712` item 1) for the alternating tree automaton word problem.
- `muCalculus_modelChecking_time_bound`, `muCalculus_modelChecking_time_bound_of_le`: Section 7
  Theorem (`main.tex:700` item 1) for modal μ-calculus model checking.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib

/-! ### Part 1: AM-GM Bound on Progress-Measure Space Size -/

private theorem tupleMax_real_le_pow_div {t d S : ℕ} (cap : Fin t → ℕ)
    (ht : t ≤ d) (hd : 1 ≤ d) (hsum : (∑ j : Fin t, cap j) ≤ S) :
    ((tupleMax cap : ℕ) : ℝ) ≤ (((S + d : ℕ) : ℝ) / (d : ℝ)) ^ d := by
  let a : Fin d → ℝ := fun i =>
    if h : i.1 < t then ((cap ⟨i.1, h⟩ + 1 : ℕ) : ℝ) else 1
  have ha_nonneg : ∀ i : Fin d, 0 ≤ a i := fun i => by
    dsimp only [a]
    split_ifs <;> positivity
  have hsplit : (Finset.univ : Finset (Fin d)) =
      (Finset.univ.filter fun i : Fin d => i.1 < t) ∪
      (Finset.univ.filter fun i : Fin d => ¬ i.1 < t) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin d => i.1 < t)
      (Finset.univ.filter fun i : Fin d => ¬ i.1 < t) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hprod : ∏ i : Fin d, a i = ((tupleMax cap : ℕ) : ℝ) := by
    rw [hsplit, Finset.prod_union hdisj]
    have hones : ∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.1 < t), a i = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hnot : ¬ i.1 < t := (Finset.mem_filter.mp hi).2
      simp only [a, hnot, ↓reduceDIte]
    rw [hones, mul_one, tupleMax, Nat.cast_prod]
    refine Finset.prod_bij (fun (i : Fin d) hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin t))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
        rfl⟩)
      (fun i hi => ?_)
    have hlt : i.1 < t := (Finset.mem_filter.mp hi).2
    simp only [a, hlt, ↓reduceDIte]
  have hsum_a : ∑ i : Fin d, a i ≤ ((S + d : ℕ) : ℝ) := by
    have hdecomp : ∑ i : Fin d, a i = (∑ j : Fin t, (cap j : ℝ)) + (d : ℝ) := by
      have ha_eq : ∀ i : Fin d, a i =
          (if h : i.1 < t then (cap ⟨i.1, h⟩ : ℝ) else 0) + 1 := fun i => by
        dsimp only [a]
        split_ifs <;> push_cast <;> ring
      simp_rw [ha_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      congr 1
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.1 < t),
          (if h : i.1 < t then (cap ⟨i.1, h⟩ : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hnot : ¬ i.1 < t := (Finset.mem_filter.mp hi).2
        simp only [hnot, ↓reduceDIte]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun (i : Fin d) hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin t))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
          rfl⟩)
        (fun i hi => ?_)
      have hlt : i.1 < t := (Finset.mem_filter.mp hi).2
      simp only [hlt, ↓reduceDIte]
    rw [hdecomp]
    have hsumR : (∑ j : Fin t, (cap j : ℝ)) ≤ (S : ℝ) := by exact_mod_cast hsum
    push_cast
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ) ≤ (d : ℝ)⁻¹ := fun _ _ => by
    positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin d)), (d : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hd_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin d => (d : ℝ)⁻¹) a hw_nonneg hw_sum (fun i _ => ha_nonneg i)
  have hgeom_pow : (∏ i : Fin d, a i ^ (d : ℝ)⁻¹) ^ d = ∏ i : Fin d, a i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha_nonneg i), inv_mul_cancel₀ hd_ne, Real.rpow_one]
  have hgeom_nn : 0 ≤ ∏ i : Fin d, a i ^ (d : ℝ)⁻¹ :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (ha_nonneg i) _
  have hrhs_le : ∑ i : Fin d, (d : ℝ)⁻¹ * a i ≤ (((S + d : ℕ) : ℝ) / (d : ℝ)) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum_a (le_of_lt hd_pos)
  calc
    ((tupleMax cap : ℕ) : ℝ) = (∏ i : Fin d, a i ^ (d : ℝ)⁻¹) ^ d := by
      rw [hgeom_pow, hprod]
    _ ≤ (∑ i : Fin d, (d : ℝ)⁻¹ * a i) ^ d := pow_le_pow_left₀ hgeom_nn hamgm d
    _ ≤ (((S + d : ℕ) : ℝ) / (d : ℝ)) ^ d :=
      pow_le_pow_left₀ (le_trans hgeom_nn hamgm) hrhs_le d

/-- Exact `ℕ` Wilke/Arif base bound: if `t ≤ b / 2`, `b ≤ n`, `1 ≤ k`, and
`∑ j : Fin t, cap j ≤ k * n`, then `tupleMax cap ≤ (2 * n * k * n / b) ^ (b / 2)`. -/
theorem tupleMax_le_wilke_base {t b k n : ℕ} (cap : Fin t → ℕ)
    (ht : t ≤ b / 2) (hb : b ≤ n) (hk : 1 ≤ k) (hsum : (∑ j : Fin t, cap j) ≤ k * n) :
    tupleMax cap ≤ (2 * n * k * n / b) ^ (b / 2) := by
  by_cases hd0 : b / 2 = 0
  · have ht0 : t = 0 := by omega
    subst ht0
    simp [tupleMax_eq_prod, hd0]
  · set d := b / 2
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hb_pos : 0 < b := by omega
    have hdiv_ge : 2 * k * n ≤ 2 * n * k * n / b := by
      rw [Nat.le_div_iff_mul_le hb_pos]
      have hmul : 2 * k * n * b ≤ 2 * k * n * n := Nat.mul_le_mul_left (2 * k * n) hb
      calc
        2 * k * n * b ≤ 2 * k * n * n := hmul
        _ = 2 * n * k * n := by ring
    have hnum_le : k * n + d ≤ (2 * n * k * n / b) * d := by
      have hd_le_kn : d ≤ k * n := by
        have h1 : d ≤ n := by omega
        have h2 : n ≤ k * n := Nat.le_mul_of_pos_left n hk
        omega
      have h2kn_le : 2 * k * n ≤ (2 * n * k * n / b) * d := by
        have h1 : 2 * k * n ≤ 2 * k * n * d := Nat.le_mul_of_pos_right _ hd1
        have h2 : 2 * k * n * d ≤ (2 * n * k * n / b) * d := Nat.mul_le_mul_right d hdiv_ge
        omega
      linarith
    have hreal := tupleMax_real_le_pow_div cap ht hd1 hsum
    have hfrac_le : (((k * n + d : ℕ) : ℝ) / (d : ℝ)) ≤ ((2 * n * k * n / b : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))]
      exact_mod_cast hnum_le
    have hpow_le : ((tupleMax cap : ℕ) : ℝ) ≤ (((2 * n * k * n / b : ℕ) : ℝ) ^ d) :=
      hreal.trans (pow_le_pow_left₀ (by positivity) hfrac_le d)
    exact_mod_cast hpow_le

/-! ### Part 2: Reverse-Topological Per-SCC Parity Game Solver -/

/-- Polarity-flipping SPM solver on a nontrivial SCC `C`. -/
@[expose] def solveSCCCore {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) : (Fin N → Bool) × ℕ :=
  let oddsL := sortDescDedup ((C.map G.prio).filter (fun p => p % 2 = 1))
  let evensL := sortDescDedup ((C.map G.prio).filter (fun p => p % 2 = 0))
  if oddsL.length ≤ evensL.length then
    let odds : Fin oddsL.length → ℕ := fun j => oddsL[j]
    let cap : Fin oddsL.length → ℕ := fun j => (C.filter fun v => G.prio v = odds j).length
    let res := spmSolve (sccSubgame G win C) odds cap
    let win' : Fin N → Bool := fun v =>
      match lookupInList C v with
      | some j => decide (res.1 ⟨j.1, by omega⟩ ≠ .top)
      | none => win v
    (win', res.2)
  else
    let odds : Fin evensL.length → ℕ := fun j => evensL[j] + 1
    let cap : Fin evensL.length → ℕ := fun j => (C.filter fun v => G.prio v = evensL[j]).length
    let res := spmSolve (sccDualSubgame G win C) odds cap
    let win' : Fin N → Bool := fun v =>
      match lookupInList C v with
      | some j => decide (res.1 ⟨j.1, by omega⟩ = .top)
      | none => win v
    (win', res.2)

/-- Solve one SCC `C` given already-computed winners `win` for all strictly downstream SCCs.
Uses a single-pass adjacency scan on cycle-free singletons, and `solveSCCCore` on nontrivial
SCCs. Returns `(winC, stepsC)`. -/
@[expose] def solveSCC {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) : (Fin N → Bool) × ℕ :=
  match C with
  | [] => (win, 0)
  | [u] =>
      if u ∉ G.adj u then
        let wu : Bool :=
          match G.owner u with
          | .zero => (G.adj u).any win
          | .one => (G.adj u).all win
        (Function.update win u wu, (G.adj u).length + 1)
      else
        solveSCCCore G win [u]
  | u :: u₂ :: rest => solveSCCCore G win (u :: u₂ :: rest)

/-- Solve a suffix of a topological SCC condensation list in reverse topological order. -/
@[expose] def solveSCCSuffix {N : ℕ} (G : FinParityGame N) :
    List (List (Fin N)) → (Fin N → Bool) × ℕ
  | [] => (fun _ => false, 0)
  | C :: rest =>
      let (winRest, stepsRest) := solveSCCSuffix G rest
      let (winC, stepsC) := solveSCC G winRest C
      (winC, stepsRest + stepsC)

/-- Executable SCC-decomposed Small Progress Measures parity-game solver.
Computes SCCs via `Cslib.Algorithms.Lean.DFS.sccs`, solves components in reverse topological order
with per-SCC polarity flipping, and returns `(win, steps)`. -/
@[expose] def solveParityGameSCC {N : ℕ} (G : FinParityGame N) : (Fin N → Bool) × ℕ :=
  solveSCCSuffix G (Cslib.Algorithms.Lean.DFS.sccs G.adj (List.finRange N))

private theorem cap_count_le_sccSubgame {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (hnd : C.Nodup) (p : ℕ) (hp : Odd p) :
    (Finset.univ.filter fun v : Fin (C.length + 2) => (sccSubgame G win C).prio v = p).card ≤
      (C.filter fun u => G.prio u = p).length := by
  have hp0 : p ≠ 0 := by rcases hp with ⟨k, rfl⟩; omega
  cases C with
  | nil =>
    simp [hp0.symm]
  | cons c cs =>
    set C := c :: cs
    have hnd_f : (C.filter fun u => G.prio u = p).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    refine Finset.card_le_card_of_injOn (fun v : Fin (C.length + 2) =>
        if h : v.1 < C.length then C[v.1] else c) ?_ ?_
    · intro v hv
      have hpv : (sccSubgame G win C).prio v = p := (Finset.mem_filter.mp hv).2
      have hv_lt : v.1 < C.length := by
        by_contra hge
        simp only [sccSubgame_prio, hge, ↓reduceDIte] at hpv; exact hp0 hpv.symm
      have hpu : G.prio C[v.1] = p := by simpa [hv_lt] using hpv
      simp only [hv_lt, ↓reduceDIte, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨List.getElem_mem hv_lt, hpu⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have hv1_lt : v₁.1 < C.length := by
        by_contra hge
        have hpv := (Finset.mem_filter.mp hv₁).2
        simp only [sccSubgame_prio, hge, ↓reduceDIte] at hpv; exact hp0 hpv.symm
      have hv2_lt : v₂.1 < C.length := by
        by_contra hge
        have hpv := (Finset.mem_filter.mp hv₂).2
        simp only [sccSubgame_prio, hge, ↓reduceDIte] at hpv; exact hp0 hpv.symm
      simp only [hv1_lt, hv2_lt, ↓reduceDIte] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)

private theorem cap_count_le_sccDualSubgame {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (hnd : C.Nodup) (p : ℕ) :
    (Finset.univ.filter fun v : Fin (C.length + 2) =>
        (sccDualSubgame G win C).prio v = p + 1).card ≤
      (C.filter fun u => G.prio u = p).length := by
  cases C with
  | nil =>
    simp
  | cons c cs =>
    set C := c :: cs
    have hnd_f : (C.filter fun u => G.prio u = p).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    refine Finset.card_le_card_of_injOn (fun v : Fin (C.length + 2) =>
        if h : v.1 < C.length then C[v.1] else c) ?_ ?_
    · intro v hv
      have hpv : (sccDualSubgame G win C).prio v = p + 1 := (Finset.mem_filter.mp hv).2
      have hv_lt : v.1 < C.length := by
        by_contra hge
        simp only [sccDualSubgame_prio, hge, ↓reduceDIte] at hpv; omega
      have hpu : G.prio C[v.1] = p := by
        simp only [sccDualSubgame_prio, hv_lt, ↓reduceDIte] at hpv; omega
      simp only [hv_lt, ↓reduceDIte, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨List.getElem_mem hv_lt, hpu⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have hv1_lt : v₁.1 < C.length := by
        by_contra hge
        have hpv := (Finset.mem_filter.mp hv₁).2
        simp only [sccDualSubgame_prio, hge, ↓reduceDIte] at hpv; omega
      have hv2_lt : v₂.1 < C.length := by
        by_contra hge
        have hpv := (Finset.mem_filter.mp hv₂).2
        simp only [sccDualSubgame_prio, hge, ↓reduceDIte] at hpv; omega
      simp only [hv1_lt, hv2_lt, ↓reduceDIte] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)

private theorem sum_filter_length_le {N : ℕ} (G : FinParityGame N) (C : List (Fin N))
    (L : List ℕ) (hndL : L.Nodup) :
    (∑ j : Fin L.length, (C.filter fun v => G.prio v = L[j.1]).length) ≤ C.length := by
  induction C with
  | nil => simp
  | cons a as ih =>
    have hstep : ∀ j : Fin L.length,
        ((a :: as).filter fun v => G.prio v = L[j.1]).length =
          (if G.prio a = L[j.1] then 1 else 0) + (as.filter fun v => G.prio v = L[j.1]).length := by
      intro j
      simp only [List.filter_cons]
      by_cases h : G.prio a = L[j.1]
      · simp [h, Nat.add_comm]
      · simp [h]
    simp_rw [hstep, Finset.sum_add_distrib]
    have h1 : (∑ j : Fin L.length, if G.prio a = L[j.1] then 1 else 0) ≤ 1 := by
      rw [Finset.sum_boole, Nat.cast_id]
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      have hi' : G.prio a = L[i.1] := (Finset.mem_filter.mp hi).2
      have hj' : G.prio a = L[j.1] := (Finset.mem_filter.mp hj).2
      exact Fin.ext ((List.Nodup.getElem_inj_iff hndL).mp (hi'.symm.trans hj'))
    simp only [List.length_cons]
    omega

private theorem solveSCCCore_correct {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (hnd : C.Nodup)
    (hclosed : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C →
      (win w = true ↔ PlayerWinsOn G.toParityGame.toGame .zero {w}))
    (hno_reenter : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C →
      ∀ z, Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge G.adj) w z → z ∉ C) :
    (∀ v ∉ C, (solveSCCCore G win C).1 v = win v) ∧
    (∀ u ∈ C, (solveSCCCore G win C).1 u = true ↔
      PlayerWinsOn G.toParityGame.toGame .zero {u}) := by
  dsimp only [solveSCCCore]
  set oddsL := sortDescDedup ((C.map G.prio).filter (fun p => p % 2 = 1))
  set evensL := sortDescDedup ((C.map G.prio).filter (fun p => p % 2 = 0))
  split_ifs with hle
  · let odds : Fin oddsL.length → ℕ := fun j => oddsL[j]
    let cap : Fin oddsL.length → ℕ := fun j => (C.filter fun v => G.prio v = odds j).length
    have hanti : StrictAnti odds := strictAnti_sortDescDedup _
    have hodd : ∀ j, Odd (odds j) := fun j => by
      have hm : oddsL[j] ∈ (C.map G.prio).filter (fun p => p % 2 = 1) :=
        (mem_sortDescDedup _ _).mp (List.getElem_mem j.2)
      have hmod : oddsL[j] % 2 = 1 := by simpa [List.mem_filter] using (List.mem_filter.mp hm).2
      exact Nat.odd_iff.mpr hmod
    have hcov : ∀ v : Fin (C.length + 2), Odd ((sccSubgame G win C).prio v) →
        ∃ j, odds j = (sccSubgame G win C).prio v := by
      intro v hv
      have hv_lt : v.1 < C.length := by
        by_contra hge
        simp only [sccSubgame_prio, hge, ↓reduceDIte] at hv
        exact Nat.not_odd_zero hv
      have hpv : (sccSubgame G win C).prio v = G.prio C[v.1] := by simp [hv_lt]
      rw [hpv] at hv ⊢
      have hmem : G.prio C[v.1] ∈ oddsL := by
        rw [mem_sortDescDedup, List.mem_filter]
        exact ⟨List.mem_map_of_mem (List.getElem_mem hv_lt), by simp [Nat.odd_iff.mp hv]⟩
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨idx, hidx⟩, heq⟩
    have hcap : ∀ j, (Finset.univ.filter fun v : Fin (C.length + 2) =>
        (sccSubgame G win C).prio v = odds j).card ≤ cap j := fun j =>
      cap_count_le_sccSubgame G win C hnd (odds j) (hodd j)
    refine ⟨fun v hv => by simp [lookupInList_eq_none_iff.mpr hv], fun u hu => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
    have hlu : lookupInList C C[idx] = some ⟨idx, hidx⟩ := lookupInList_getElem hnd ⟨idx, hidx⟩
    simp only [hlu, decide_eq_true_eq]
    rw [spmSolve_correct (sccSubgame G win C) hanti hodd hcov hcap ⟨idx, by omega⟩]
    exact sccSubgame_player0Wins_iff G win C hnd hclosed hno_reenter ⟨idx, hidx⟩
  · let odds : Fin evensL.length → ℕ := fun j => evensL[j] + 1
    let cap : Fin evensL.length → ℕ := fun j => (C.filter fun v => G.prio v = evensL[j]).length
    have hanti : StrictAnti odds := fun i j hij =>
      Nat.add_lt_add_right (strictAnti_sortDescDedup _ hij) 1
    have hodd : ∀ j, Odd (odds j) := fun j => by
      have hm : evensL[j] ∈ (C.map G.prio).filter (fun p => p % 2 = 0) :=
        (mem_sortDescDedup _ _).mp (List.getElem_mem j.2)
      have hmod : evensL[j] % 2 = 0 := by simpa [List.mem_filter] using (List.mem_filter.mp hm).2
      change Odd (evensL[j] + 1)
      exact Nat.odd_iff.mpr (by omega)
    have hcov : ∀ v : Fin (C.length + 2), Odd ((sccDualSubgame G win C).prio v) →
        ∃ j, odds j = (sccDualSubgame G win C).prio v := by
      intro v hv
      have hv_lt : v.1 < C.length := by
        by_contra hge
        simp only [sccDualSubgame_prio, hge, ↓reduceDIte] at hv
        exact Nat.not_odd_zero hv
      have hpv : (sccDualSubgame G win C).prio v = G.prio C[v.1] + 1 := by
        simp [hv_lt]
      rw [hpv] at hv ⊢
      have hmod : G.prio C[v.1] % 2 = 0 := by rcases hv with ⟨k, hk⟩; omega
      have hmem : G.prio C[v.1] ∈ evensL := by
        rw [mem_sortDescDedup, List.mem_filter]
        exact ⟨List.mem_map_of_mem (List.getElem_mem hv_lt), by simp [hmod]⟩
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨idx, hidx⟩, congrArg (· + 1) heq⟩
    have hcap : ∀ j, (Finset.univ.filter fun v : Fin (C.length + 2) =>
        (sccDualSubgame G win C).prio v = odds j).card ≤ cap j := fun j =>
      cap_count_le_sccDualSubgame G win C hnd (evensL[j])
    refine ⟨fun v hv => by simp [lookupInList_eq_none_iff.mpr hv], fun u hu => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
    have hlu : lookupInList C C[idx] = some ⟨idx, hidx⟩ := lookupInList_getElem hnd ⟨idx, hidx⟩
    simp only [hlu, decide_eq_true_eq]
    have hcorr := spmSolve_correct (sccDualSubgame G win C) hanti hodd hcov hcap ⟨idx, by omega⟩
    rw [sccDualSubgame_player0Wins_iff] at hcorr
    rw [← sccSubgame_player0Wins_iff G win C hnd hclosed hno_reenter ⟨idx, hidx⟩]
    constructor
    · intro htop
      have hnot1 : ¬ PlayerWinsOn (sccSubgame G win C).toParityGame.toGame .one
          {⟨idx, by omega⟩} := fun h1 => hcorr.mpr h1 htop
      rcases parityGame_determined_vertex (sccSubgame G win C).toParityGame
          (sccSubgame G win C).prio_le_maxPrio ⟨idx, by omega⟩ with h0 | h1
      · exact h0
      · exact absurd h1 hnot1
    · intro h0
      by_contra hne_top
      exact not_both_playerWinsOn h0 (hcorr.mp hne_top)

private theorem solveSCC_correct {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (hnd : C.Nodup)
    (hclosed : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C →
      (win w = true ↔ PlayerWinsOn G.toParityGame.toGame .zero {w}))
    (hno_reenter : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C →
      ∀ z, Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge G.adj) w z → z ∉ C) :
    (∀ v ∉ C, (solveSCC G win C).1 v = win v) ∧
    (∀ u ∈ C, (solveSCC G win C).1 u = true ↔
      PlayerWinsOn G.toParityGame.toGame .zero {u}) := by
  cases C with
  | nil => simp [solveSCC]
  | cons u rest =>
    cases rest with
    | nil =>
      by_cases hloop : u ∉ G.adj u
      · refine ⟨fun v hv => ?_, fun x hx => ?_⟩
        · have hvu : v ≠ u := fun h => hv (by simp [h])
          simp [solveSCC, hloop, Function.update_of_ne hvu]
        · have hxu : x = u := by simpa using hx
          subst hxu
          have hval : (solveSCC G win [x]).1 x =
              (match G.owner x with | .zero => (G.adj x).any win | .one => (G.adj x).all win) := by
            simp [solveSCC, hloop]
          rw [hval]
          have hxw : ∀ w ∈ G.adj x,
              win w = true ↔ PlayerWinsOn G.toParityGame.toGame .zero {w} := fun w hw =>
            hclosed x (by simp) w hw
              (by simp only [List.mem_cons, List.not_mem_nil,
                or_false]; exact fun h => hloop (h ▸ hw))
          cases ho : G.owner x with
          | zero =>
            rw [List.any_eq_true]
            constructor
            · rintro ⟨w, hw, hwt⟩
              exact (player0_wins_step_own G.toParityGame G.prio_le_maxPrio x ho).mpr
                ⟨w, hw, (hxw w hw).mp hwt⟩
            · intro h0
              obtain ⟨w, hw, h0w⟩ :=
                (player0_wins_step_own G.toParityGame G.prio_le_maxPrio x ho).mp h0
              exact ⟨w, hw, (hxw w hw).mpr h0w⟩
          | one =>
            rw [List.all_eq_true]
            constructor
            · intro hall
              exact (player0_wins_step_opp G.toParityGame x ho).mpr
                fun w hw => (hxw w hw).mp (hall w hw)
            · intro h0 w hw
              exact (hxw w hw).mpr ((player0_wins_step_opp G.toParityGame x ho).mp h0 w hw)
      · simpa [solveSCC, hloop] using solveSCCCore_correct G win [u] hnd hclosed hno_reenter
    | cons u₂ rest' =>
      exact solveSCCCore_correct G win (u :: u₂ :: rest') hnd hclosed hno_reenter

/-- **Correctness of `solveParityGameSCC`**:
`(solveParityGameSCC G).1 v = true` iff Player 0 wins `G` from `v`. -/
theorem solveParityGameSCC_correct {N : ℕ} (G : FinParityGame N) (v : Fin N) :
    (solveParityGameSCC G).1 v = true ↔ PlayerWinsOn G.toParityGame.toGame .zero {v} := by
  set comps := Cslib.Algorithms.Lean.DFS.sccs G.adj (List.finRange N)
  have hcond : Cslib.Algorithms.Lean.DFS.IsSCCCondensation G.adj comps :=
    Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs (adj := G.adj)
      (vs := List.finRange N) (fun x => List.mem_finRange x)
  have hsuff : ∀ (pref suff : List (List (Fin N))),
      comps = pref ++ suff →
      ∀ x ∈ suff.flatten,
        (solveSCCSuffix G suff).1 x = true ↔ PlayerWinsOn G.toParityGame.toGame .zero {x} := by
    intro pref suff
    induction suff generalizing pref with
    | nil => intro _ x hx; simp at hx
    | cons C rest ih =>
      intro hsplit
      have hC_idx : pref.length < comps.length := by rw [hsplit]; simp
      have hC_eq : comps[pref.length]'hC_idx = C := by simp [hsplit]
      have hC_mem : C ∈ comps := hC_eq ▸ List.getElem_mem hC_idx
      have hnd_all : comps.flatten.Nodup := hcond.nodup_flatten
      have hnd_C : C.Nodup := (List.nodup_flatten.mp hnd_all).1 C hC_mem
      have hih := ih (pref ++ [C]) (by simp [hsplit])
      have hidx_C : ∀ u ∈ C, Cslib.Algorithms.Lean.DFS.indexComponents comps u = pref.length := by
        intro u hu
        exact Cslib.Algorithms.Lean.DFS.indexComponents_eq_of_mem hnd_all hC_idx (hC_eq.symm ▸ hu)
      have hnot_C_in_rest : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C → w ∈ rest.flatten := by
        intro u hu w hw hwnot
        have hnot_sc : ¬ Cslib.Algorithms.Lean.DFS.StronglyConnected G.adj u w := by
          intro hsc
          have heq := (hcond.indexComponents_eq_iff u w).mpr hsc
          rw [hidx_C u hu] at heq
          have hw_mem := hcond.mem_getElem_indexComponents w
          set iw := Cslib.Algorithms.Lean.DFS.indexComponents comps w
          have hget_eq : comps[iw]'(hcond.indexComponents_lt w) = C := by
            trans comps[pref.length]'hC_idx
            · congr 1; exact heq.symm
            · exact hC_eq
          rw [hget_eq] at hw_mem
          exact hwnot hw_mem
        have hlt : pref.length < Cslib.Algorithms.Lean.DFS.indexComponents comps w := by
          rw [← hidx_C u hu]
          exact hcond.indexComponents_lt_of_edge hw hnot_sc
        have hw_mem := hcond.mem_getElem_indexComponents w
        have hlt_w := hcond.indexComponents_lt w
        have hmem_rest : comps[Cslib.Algorithms.Lean.DFS.indexComponents comps w]'hlt_w ∈ rest := by
          have hlen_c : comps.length = pref.length + 1 + rest.length := by
            rw [hsplit]; simp; omega
          have hk : Cslib.Algorithms.Lean.DFS.indexComponents comps w - (pref.length + 1) <
              rest.length := by omega
          have heq_c : comps[Cslib.Algorithms.Lean.DFS.indexComponents comps w]'hlt_w =
              rest[Cslib.Algorithms.Lean.DFS.indexComponents comps w - (pref.length + 1)]'hk := by
            set iw := Cslib.Algorithms.Lean.DFS.indexComponents comps w
            have hge : pref.length ≤ iw := by omega
            have hpos : iw - pref.length = (iw - (pref.length + 1)) + 1 := by omega
            have hlist : ∀ (l₁ l₂ : List (List (Fin N))) (h : l₁ = l₂) (i : ℕ) (hi : i < l₁.length),
                l₁[i]'hi = l₂[i]'(h ▸ hi) := by rintro l _ rfl _ _; rfl
            rw [hlist comps (pref ++ C :: rest) hsplit iw hlt_w, List.getElem_append_right hge]
            simp only [hpos, List.getElem_cons_succ]
            rfl
          rw [heq_c]; exact List.getElem_mem hk
        exact List.mem_flatten.mpr ⟨_, hmem_rest, hw_mem⟩
      have hno_reenter : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C →
          ∀ z, Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge G.adj) w z → z ∉ C := by
        intro u hu w hw hwnot z hreach hzC
        have hnot_sc : ¬ Cslib.Algorithms.Lean.DFS.StronglyConnected G.adj u w := by
          intro hsc
          have heq := (hcond.indexComponents_eq_iff u w).mpr hsc
          rw [hidx_C u hu] at heq
          have hw_mem := hcond.mem_getElem_indexComponents w
          set iw := Cslib.Algorithms.Lean.DFS.indexComponents comps w
          have hget_eq : comps[iw]'(hcond.indexComponents_lt w) = C := by
            trans comps[pref.length]'hC_idx
            · congr 1; exact heq.symm
            · exact hC_eq
          rw [hget_eq] at hw_mem
          exact hwnot hw_mem
        have hlt : pref.length < Cslib.Algorithms.Lean.DFS.indexComponents comps w := by
          rw [← hidx_C u hu]
          exact hcond.indexComponents_lt_of_edge hw hnot_sc
        have hle := hcond.indexComponents_le_of_reach hreach
        rw [hidx_C z hzC] at hle
        omega
      have hclosed : ∀ u ∈ C, ∀ w ∈ G.adj u, w ∉ C →
          ((solveSCCSuffix G rest).1 w = true ↔ PlayerWinsOn G.toParityGame.toGame .zero {w}) :=
        fun u hu w hw hwnot => hih w (hnot_C_in_rest u hu w hw hwnot)
      have hsc_C := solveSCC_correct G (solveSCCSuffix G rest).1 C hnd_C hclosed hno_reenter
      have hdisj : ∀ x ∈ rest.flatten, x ∉ C := by
        intro x hx hxC
        have hnd_pr : (C ++ rest.flatten).Nodup := by
          have h1 : comps.flatten = pref.flatten ++ (C ++ rest.flatten) := by
            simp [hsplit, List.flatten_append]
          rw [h1] at hnd_all
          exact (List.nodup_append.mp hnd_all).2.1
        exact (List.nodup_append.mp hnd_pr).2.2 x hxC x hx rfl
      intro x hx
      simp only [solveSCCSuffix]
      rw [List.flatten_cons] at hx
      rcases List.mem_append.mp hx with hxC | hxR
      · exact hsc_C.2 x hxC
      · rw [hsc_C.1 x (hdisj x hxR)]
        exact hih x hxR
  exact hsuff [] comps rfl v (hcond.mem_flatten v)

private theorem solveSCCCore_steps_le {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (hne : 1 ≤ C.length) (M b : ℕ)
    (hcard_le : (C.map G.prio).toFinset.card ≤ b)
    (hbound : ∀ {t : ℕ} (cap : Fin t → ℕ), t ≤ b / 2 → (∑ j : Fin t, cap j) ≤ C.length →
      tupleMax cap ≤ M) :
    (solveSCCCore G win C).2 ≤
      15 * (C.length + (C.map fun u => (G.adj u).length).sum) * (M + 1) := by
  dsimp only [solveSCCCore]
  set oddsL := sortDescDedup ((C.map G.prio).filter (fun p => p % 2 = 1))
  set evensL := sortDescDedup ((C.map G.prio).filter (fun p => p % 2 = 0))
  have hsum_oe : oddsL.length + evensL.length = (C.map G.prio).toFinset.card := by
    rw [length_sortDescDedup_eq_card, length_sortDescDedup_eq_card]
    have hdisj : Disjoint ((C.map G.prio).filter (fun p => p % 2 = 1)).toFinset
        ((C.map G.prio).filter (fun p => p % 2 = 0)).toFinset := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp1 hp2
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext p
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hp : p % 2 = 1
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨h, by omega⟩
  have h1 : 5 * (C.length + 2 + (C.map fun x => (G.adj x).length).sum) ≤
      15 * (C.length + (C.map fun x => (G.adj x).length).sum) := by omega
  split_ifs with hle
  · have hle' : oddsL.length ≤ evensL.length := hle
    have ht : oddsL.length ≤ b / 2 := by omega
    let odds : Fin oddsL.length → ℕ := fun j => oddsL[j]
    let cap : Fin oddsL.length → ℕ := fun j => (C.filter fun v => G.prio v = odds j).length
    have htm : tupleMax cap ≤ M :=
      hbound cap ht (sum_filter_length_le G C oddsL (nodup_sortDescDedup _))
    have hs := spmSolve_steps_le (sccSubgame G win C) odds cap
    rw [sccSubgame_numEdges] at hs
    exact hs.trans (Nat.mul_le_mul h1 (Nat.add_le_add_right htm 1))
  · have hgt' : evensL.length < oddsL.length := not_le.mp hle
    have ht : evensL.length ≤ b / 2 := by omega
    let odds : Fin evensL.length → ℕ := fun j => evensL[j] + 1
    let cap : Fin evensL.length → ℕ := fun j => (C.filter fun v => G.prio v = evensL[j]).length
    have htm : tupleMax cap ≤ M :=
      hbound cap ht (sum_filter_length_le G C evensL (nodup_sortDescDedup _))
    have hs := spmSolve_steps_le (sccDualSubgame G win C) odds cap
    rw [sccDualSubgame_numEdges] at hs
    exact hs.trans (Nat.mul_le_mul h1 (Nat.add_le_add_right htm 1))

private theorem solveSCC_steps_le {N : ℕ} (G : FinParityGame N) (win : Fin N → Bool)
    (C : List (Fin N)) (M b : ℕ)
    (hprios : (C.length ≥ 2 ∨ ∃ u ∈ C, u ∈ G.adj u) → (C.map G.prio).toFinset.card ≤ b)
    (hbound : ∀ {t : ℕ} (cap : Fin t → ℕ), t ≤ b / 2 → (∑ j : Fin t, cap j) ≤ C.length →
      tupleMax cap ≤ M) :
    (solveSCC G win C).2 ≤ 15 * (C.length + (C.map fun u => (G.adj u).length).sum) * (M + 1) := by
  cases C with
  | nil => simp [solveSCC]
  | cons u rest =>
    cases rest with
    | nil =>
      by_cases hloop : u ∉ G.adj u
      · have hsteps : (solveSCC G win [u]).2 = (G.adj u).length + 1 := by
          simp [solveSCC, hloop]
        rw [hsteps]
        simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]
        nlinarith
      · have hsteps : solveSCC G win [u] = solveSCCCore G win [u] := by
          simp [solveSCC, hloop]
        rw [hsteps]
        exact solveSCCCore_steps_le G win [u] (by simp) M b
          (hprios (Or.inr ⟨u, by simp, not_not.mp hloop⟩)) hbound
    | cons u₂ rest' =>
      exact solveSCCCore_steps_le G win (u :: u₂ :: rest') (by simp) M b
        (hprios (Or.inl (by simp))) hbound

/-- **Verified step-count bound for `solveParityGameSCC`**:
If every nontrivial SCC of `G` uses at most `b` distinct priorities and every valid progress-measure
shape `(t ≤ b / 2, ∑ cap ≤ N)` satisfies `tupleMax cap ≤ M` (with `1 ≤ M`), then
`(solveParityGameSCC G).2 ≤ 30 * (N + G.numEdges) * M`. -/
theorem solveParityGameSCC_steps_le {N : ℕ} (G : FinParityGame N) {b M : ℕ} (hM : 1 ≤ M)
    (hprios : ∀ C ∈ Cslib.Algorithms.Lean.DFS.sccs G.adj (List.finRange N),
      (C.length ≥ 2 ∨ ∃ u ∈ C, u ∈ G.adj u) → (C.map G.prio).toFinset.card ≤ b)
    (hbound : ∀ {t : ℕ} (cap : Fin t → ℕ), t ≤ b / 2 → (∑ j : Fin t, cap j) ≤ N →
      tupleMax cap ≤ M) :
    (solveParityGameSCC G).2 ≤ 30 * (N + G.numEdges) * M := by
  set comps := Cslib.Algorithms.Lean.DFS.sccs G.adj (List.finRange N)
  have hcond : Cslib.Algorithms.Lean.DFS.IsSCCCondensation G.adj comps :=
    Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs (adj := G.adj)
      (vs := List.finRange N) (fun x => List.mem_finRange x)
  have hlen_flat : comps.flatten.length = N := by
    simpa [Fintype.card_fin] using hcond.length_flatten_eq_card
  have hedge_flat : (comps.flatten.map fun u => (G.adj u).length).sum = G.numEdges := by
    have hperm : comps.flatten.Perm (List.finRange N) :=
      List.perm_ext_iff_of_nodup hcond.nodup_flatten (List.nodup_finRange N) |>.mpr
        fun x => ⟨fun _ => List.mem_finRange x, fun _ => hcond.mem_flatten x⟩
    rw [(hperm.map fun u => (G.adj u).length).sum_eq, ← Fin.sum_univ_def,
      FinParityGame.numEdges_eq_sum]
  have hsuff : ∀ suff : List (List (Fin N)),
      (∀ C ∈ suff, C ∈ comps) →
      (solveSCCSuffix G suff).2 ≤
        15 * (suff.flatten.length + (suff.flatten.map fun u => (G.adj u).length).sum) * (M +
          1) := by
    intro suff
    induction suff with
    | nil => intro _; simp [solveSCCSuffix]
    | cons C rest ih =>
      intro hmem
      have hC_mem : C ∈ comps := hmem C List.mem_cons_self
      have hnd_C : C.Nodup := (List.nodup_flatten.mp hcond.nodup_flatten).1 C hC_mem
      have hC_len : C.length ≤ N := by
        have hsub : C.toFinset ⊆ comps.flatten.toFinset := fun x hx =>
          List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨C, hC_mem, List.mem_toFinset.mp hx⟩)
        calc
          C.length = C.toFinset.card := (List.toFinset_card_of_nodup hnd_C).symm
          _ ≤ comps.flatten.toFinset.card := Finset.card_le_card hsub
          _ = comps.flatten.length := List.toFinset_card_of_nodup hcond.nodup_flatten
          _ = N := hlen_flat
      have hstepC := solveSCC_steps_le G (solveSCCSuffix G rest).1 C M b
        (hprios C hC_mem) (fun cap ht hsum => hbound cap ht (hsum.trans hC_len))
      have hstepR := ih fun D hD => hmem D (List.mem_cons_of_mem C hD)
      simp only [solveSCCSuffix, List.flatten_cons, List.length_append, List.map_append,
        List.sum_append]
      nlinarith
  have h1 := hsuff comps (fun _ h => h)
  rw [hlen_flat, hedge_flat] at h1
  change (solveSCCSuffix G comps).2 ≤ _
  nlinarith

/-! ### Part 3: Parity-Game Isomorphism, Finite Transition Systems & Acceptance Games -/

private theorem parityGame_equiv_playerWinsOn_dir {V₁ V₂ : Type*}
    (G₁ : ParityGame V₁) (G₂ : ParityGame V₂) (e : V₁ ≃ V₂)
    (hown : ∀ x, G₂.arena.owner (e x) = G₁.arena.owner x)
    (hed : ∀ x y, G₂.arena.edge (e x) (e y) ↔ G₁.arena.edge x y)
    (hpr : ∀ x, G₂.priority (e x) = G₁.priority x) (v : V₁) :
    PlayerWinsOn G₂.toGame .zero {e v} → PlayerWinsOn G₁.toGame .zero {v} := by
  rintro ⟨f, hfS, hfW⟩
  let f' : Strategy V₁ := fun hist x => (f (hist.map e) (e x)).map e.symm
  refine ⟨f', ?_, ?_⟩
  · intro hist x hp ho hnd
    have hp' : IsConformPrefix G₂.toGame.arena .zero f {e v} (hist.map e) (e x) := by
      have hcat : hist.map e ++ [e x] = (hist ++ [x]).map e := by simp
      simp only [isConformPrefix_iff, hcat]
      refine ⟨?_, fun i hi => ?_, fun i hi ho' => ?_⟩
      · have h0 : (hist ++ [x])[0] = v := hp.1
        change ((hist ++ [x]).map e)[0] = e v
        rw [List.getElem_map, h0]
      · simp only [List.length_map] at hi
        rw [List.getElem_map, List.getElem_map]
        exact (hed _ _).mpr (hp.2.1 i hi)
      · simp only [List.length_map] at hi
        rw [List.getElem_map] at ho' ⊢
        rw [List.getElem_map]
        have ho1 : G₁.arena.owner ((hist ++ [x])[i]'(by omega)) = .zero := by
          rw [← hown]; exact ho'
        have hcf := hp.2.2 i hi ho1
        simp only [f', Option.map_eq_some_iff] at hcf
        obtain ⟨y, hy, hy_eq⟩ := hcf
        rw [← List.map_take, hy]
        exact congrArg some (e.symm_apply_eq.mp hy_eq)
    have ho' : G₂.arena.owner (e x) = .zero := (hown x).trans ho
    have hnd' : ¬ G₂.arena.IsDeadEnd (e x) := by
      intro hd; apply hnd; intro y hy; exact hd (e y) ((hed x y).mpr hy)
    obtain ⟨y, hmy, hedy⟩ := hfS (hist.map e) (e x) hp' ho' hnd'
    refine ⟨e.symm y, by simp [f', hmy], (hed x (e.symm y)).mp ?_⟩
    simpa using hedy
  · intro π hst hc
    cases π with
    | finite verts hne hstep hdead =>
      have hmap_ne : verts.map e ≠ [] := by simp [hne]
      have hgl_map : (verts.map e).getLast hmap_ne = e (verts.getLast hne) := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp [List.getElem_map]
      have hhd_map : (verts.map e).head hmap_ne = e (verts.head hne) := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        simp [List.getElem_map]
      let π' : Play G₂.toGame.arena :=
        Play.finite (verts.map e) hmap_ne
          (fun i hi => by
            simp only [List.length_map] at hi
            rw [List.getElem_map, List.getElem_map]
            exact (hed _ _).mpr (hstep i hi))
          (fun y hy => by
            rw [hgl_map] at hy
            exact hdead (e.symm y) ((hed _ _).mp (by simpa using hy)))
      have hwin' := hfW π'
        (by change (verts.map e).head hmap_ne = e v; rw [hhd_map]; exact congrArg e hst)
        (fun i hi ho' => by
          simp only [List.length_map] at hi
          rw [List.getElem_map] at ho' ⊢
          rw [List.getElem_map]
          have ho1 : G₁.arena.owner (verts[i]'(by omega)) = .zero := by rw [← hown]; exact ho'
          have hcf := hc i hi ho1
          simp only [f', Option.map_eq_some_iff] at hcf
          obtain ⟨y, hy, hy_eq⟩ := hcf
          rw [← List.map_take, hy]
          exact congrArg some (e.symm_apply_eq.mp hy_eq))
      change G₂.arena.owner ((verts.map e).getLast hmap_ne) = .one at hwin'
      rw [hgl_map, hown] at hwin'
      exact hwin'
    | infinite seq hstep =>
      let seq' : ωSequence V₂ := ⟨fun i => e (seq i)⟩
      let π' : Play G₂.toGame.arena := Play.infinite seq' fun i => (hed _ _).mpr (hstep i)
      have hwin' := hfW π' (by change e (seq 0) = e v; exact congrArg e hst)
        (fun i ho' => by
          have ho1 : G₁.arena.owner (seq i) = .zero := by rw [← hown]; exact ho'
          have hcf := hc i ho1
          have htake : seq'.take i = (seq.take i).map e := by
            apply List.ext_getElem (by simp [ωSequence.length_take])
            intro j hj1 _
            rw [List.getElem_map, take_getElem_eq, take_getElem_eq]
            rfl
          simp only [f', Option.map_eq_some_iff] at hcf
          obtain ⟨y, hy, hy_eq⟩ := hcf
          change f (seq'.take i) (e (seq i)) = some (e (seq (i + 1)))
          rw [htake, hy]
          exact congrArg some (e.symm_apply_eq.mp hy_eq))
      change seq' ∈ MaxParityWin G₂.priority at hwin'
      have hmap : seq'.map G₂.priority = seq.map G₁.priority := by
        apply DFunLike.ext; intro i; exact hpr (seq i)
      change seq ∈ MaxParityWin G₁.priority
      simpa [mem_maxParityWin_iff, hmap] using hwin'

theorem parityGame_equiv_playerWinsOn {V₁ V₂ : Type*}
    (G₁ : ParityGame V₁) (G₂ : ParityGame V₂) (e : V₁ ≃ V₂)
    (hown : ∀ x, G₂.arena.owner (e x) = G₁.arena.owner x)
    (hed : ∀ x y, G₂.arena.edge (e x) (e y) ↔ G₁.arena.edge x y)
    (hpr : ∀ x, G₂.priority (e x) = G₁.priority x) (v : V₁) :
    PlayerWinsOn G₂.toGame .zero {e v} ↔ PlayerWinsOn G₁.toGame .zero {v} :=
  ⟨parityGame_equiv_playerWinsOn_dir G₁ G₂ e hown hed hpr v,
   fun h => parityGame_equiv_playerWinsOn_dir G₂ G₁ e.symm
     (fun x => by simpa using (hown (e.symm x)).symm)
     (fun x y => by simpa using (hed (e.symm x) (e.symm y)).symm)
     (fun x => by simpa using (hpr (e.symm x)).symm) (e v) (by simpa using h)⟩

/-- A finite adjacency-list transition system on `Fin k` worlds over atomic propositions `P`. -/
@[ext]
structure FinTransitionSystem (P : Type*) (k : ℕ) where
  /-- Outgoing accessibility adjacency list for each world. -/
  adj : Fin k → List (Fin k)
  /-- Boolean proposition labeling `label s p = true` iff `p` holds at world `s`. -/
  label : Fin k → P → Bool

namespace FinTransitionSystem

/-- Underlying `TransitionSystem P (Fin k)` of a `FinTransitionSystem P k`. -/
@[expose] def toTransitionSystem {P : Type*} {k : ℕ} (K : FinTransitionSystem P k) :
    TransitionSystem P (Fin k) where
  rel s s' := s' ∈ K.adj s
  label s := { p | K.label s p = true }

/-- Total size `l = |R|` of the accessibility relation (sum of adjacency list lengths). -/
@[expose] def numEdges {P : Type*} {k : ℕ} (K : FinTransitionSystem P k) : ℕ :=
  ∑ s : Fin k, (K.adj s).length

end FinTransitionSystem

/-- Executable finite acceptance parity game `G(A, K)` on `Fin (n * k)` for an alternating tree
automaton `A` on `Fin n` and a finite transition system `K` on `Fin k`. -/
@[expose, simps] def acceptanceFinParityGame {P : Type*} {n k : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (K : FinTransitionSystem P k) :
    FinParityGame (n * k) where
  owner v :=
    let qs := finProdFinEquiv.symm v
    match A.trans qs.1 with
    | .false => .zero
    | .true => .one
    | .prop p => if K.label qs.2 p then .one else .zero
    | .negProp p => if K.label qs.2 p then .zero else .one
    | .state _ => .zero
    | .or _ _ => .zero
    | .diamond _ => .zero
    | .and _ _ => .one
    | .box _ => .one
  prio v := A.priority (finProdFinEquiv.symm v).1
  adj v :=
    let qs := finProdFinEquiv.symm v
    match A.trans qs.1 with
    | .false | .true | .prop _ | .negProp _ => []
    | .state q₀ => [finProdFinEquiv (q₀, qs.2)]
    | .and q₁ q₂ | .or q₁ q₂ => [finProdFinEquiv (q₁, qs.2), finProdFinEquiv (q₂, qs.2)]
    | .box q₀ | .diamond q₀ => (K.adj qs.2).map fun s' => finProdFinEquiv (q₀, s')

/-- `acceptanceFinParityGame A K` is game-isomorphic to `A.acceptanceGame K.toTransitionSystem`. -/
theorem acceptanceFinParityGame_wins_iff {P : Type*} {n k : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (K : FinTransitionSystem P k)
    (q : Fin n) (s : Fin k) :
    PlayerWinsOn (acceptanceFinParityGame A K).toParityGame.toGame .zero
        {finProdFinEquiv (q, s)} ↔
      PlayerWinsOn (A.acceptanceGame K.toTransitionSystem).toGame .zero {(q, s)} := by
  refine parityGame_equiv_playerWinsOn (A.acceptanceGame K.toTransitionSystem)
    (acceptanceFinParityGame A K).toParityGame finProdFinEquiv ?_ ?_ ?_ (q, s)
  · rintro ⟨q₁, s₁⟩
    simp only [FinParityGame.toParityGame_arena_owner, acceptanceFinParityGame_owner,
      Equiv.symm_apply_apply,
      AlternatingTreeAutomaton.acceptanceGame_arena_owner,
        AlternatingTreeAutomaton.acceptanceOwner_eq,
      FinTransitionSystem.toTransitionSystem]
    cases A.trans q₁ <;> simp
  · rintro ⟨q₁, s₁⟩ ⟨q₂, s₂⟩
    simp only [FinParityGame.toParityGame_arena_edge, acceptanceFinParityGame_adj,
      Equiv.symm_apply_apply,
      AlternatingTreeAutomaton.acceptanceGame_arena_edge,
        AlternatingTreeAutomaton.acceptanceEdge_iff,
      FinTransitionSystem.toTransitionSystem]
    cases A.trans q₁ with
    | false | true | prop _ | negProp _ => simp
    | state q₀ => simp [finProdFinEquiv.apply_eq_iff_eq]
    | and q₃ q₄ | or q₃ q₄ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, finProdFinEquiv.apply_eq_iff_eq,
        Prod.mk.injEq]
      tauto
    | box q₀ | diamond q₀ =>
      simp only [List.mem_map, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨t, ht, hq, rfl⟩; exact ⟨hq.symm, ht⟩
      · rintro ⟨rfl, ht⟩; exact ⟨s₂, ht, rfl, rfl⟩
  · rintro ⟨q₁, s₁⟩
    simp only [FinParityGame.toParityGame_priority, acceptanceFinParityGame_prio,
      Equiv.symm_apply_apply,
      AlternatingTreeAutomaton.acceptanceGame_priority]

private theorem acceptanceFinParityGame_numEdges_le {P : Type*} {n k : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (K : FinTransitionSystem P k) :
    (acceptanceFinParityGame A K).numEdges ≤ n * (K.numEdges + 2 * k) := by
  rw [FinParityGame.numEdges_eq_sum, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hq : ∀ q : Fin n,
      (∑ s : Fin k, ((acceptanceFinParityGame A K).adj (finProdFinEquiv (q, s))).length) ≤
        K.numEdges + 2 * k := by
    intro q
    have hle : ∀ s : Fin k,
        ((acceptanceFinParityGame A K).adj (finProdFinEquiv (q, s))).length ≤
          (K.adj s).length + 2 := fun s => by
      simp only [acceptanceFinParityGame, Equiv.symm_apply_apply]
      cases A.trans q <;> simp
    calc
      (∑ s : Fin k, ((acceptanceFinParityGame A K).adj (finProdFinEquiv (q, s))).length)
          ≤ ∑ s : Fin k, ((K.adj s).length + 2) := Finset.sum_le_sum fun s _ => hle s
      _ = K.numEdges + 2 * k := by
        rw [Finset.sum_add_distrib, FinTransitionSystem.numEdges, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
  calc
    (∑ q : Fin n, ∑ s : Fin k,
        ((acceptanceFinParityGame A K).adj (finProdFinEquiv (q, s))).length)
        ≤ ∑ _q : Fin n, (K.numEdges + 2 * k) := Finset.sum_le_sum fun q _ => hq q
    _ = n * (K.numEdges + 2 * k) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private theorem acceptanceFinParityGame_scc_prio_le {P : Type*} {n k : ℕ}
    (A : AlternatingTreeAutomaton P (Fin n)) (K : FinTransitionSystem P k)
    (C : List (Fin (n * k)))
    (hC_mem : C ∈ Cslib.Algorithms.Lean.DFS.sccs (acceptanceFinParityGame A K).adj
      (List.finRange (n * k)))
    (hnt : C.length ≥ 2 ∨ ∃ u ∈ C, u ∈ (acceptanceFinParityGame A K).adj u) :
    (C.map (acceptanceFinParityGame A K).prio).toFinset.card ≤ A.indexNontrivial := by
  have hcond := Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs
    (adj := (acceptanceFinParityGame A K).adj)
    (vs := List.finRange (n * k)) (fun x => List.mem_finRange x)
  have hstep_proj : ∀ u v : Fin (n * k),
      Cslib.Algorithms.Lean.DFS.Edge (acceptanceFinParityGame A K).adj u v →
      A.transEdge (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1 := by
    intro u v huv
    change v ∈ (acceptanceFinParityGame A K).adj u at huv
    simp only [acceptanceFinParityGame] at huv
    change (A.trans (finProdFinEquiv.symm u).1).mentions (finProdFinEquiv.symm v).1
    cases htr : A.trans (finProdFinEquiv.symm u).1 with
    | false | true | prop _ | negProp _ => rw [htr] at huv; simp at huv
    | state q₀ =>
      rw [htr] at huv
      have h1 : v = finProdFinEquiv (q₀, (finProdFinEquiv.symm u).2) := by simpa using huv
      rw [h1]; simp
    | and q₁ q₂ | or q₁ q₂ =>
      rw [htr] at huv
      rcases (by simpa using huv : v = finProdFinEquiv (q₁, (finProdFinEquiv.symm u).2) ∨
          v = finProdFinEquiv (q₂, (finProdFinEquiv.symm u).2)) with rfl | rfl <;> simp
    | box q₀ | diamond q₀ =>
      rw [htr] at huv
      obtain ⟨s', _, rfl⟩ := List.mem_map.mp huv
      simp
  have hrt_proj : ∀ u v, Relation.ReflTransGen
      (Cslib.Algorithms.Lean.DFS.Edge (acceptanceFinParityGame A K).adj) u v →
      Relation.ReflTransGen A.transEdge (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1 := by
    intro u v hr; induction hr with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (hstep_proj _ _ hstep)
  have ht_proj : ∀ u v, Relation.TransGen
      (Cslib.Algorithms.Lean.DFS.Edge (acceptanceFinParityGame A K).adj) u v →
      Relation.TransGen A.transEdge (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1 := by
    intro u v ht; induction ht with
    | single h => exact .single (hstep_proj _ _ h)
    | tail _ hstep ih => exact ih.tail (hstep_proj _ _ hstep)
  have hC_ne : C ≠ [] := hcond.ne_nil C hC_mem
  obtain ⟨u₀, hu₀_mem⟩ := List.exists_mem_of_ne_nil C hC_ne
  have hcyc_u₀ : Relation.TransGen
      (Cslib.Algorithms.Lean.DFS.Edge (acceptanceFinParityGame A K).adj) u₀ u₀ := by
    rcases hnt with hlen | ⟨u, hu, hloop⟩
    · have hnd_C : C.Nodup := (List.nodup_flatten.mp hcond.nodup_flatten).1 C hC_mem
      have hex_ne : ∃ v ∈ C, v ≠ u₀ := by
        cases C with
        | nil => simp at hlen
        | cons a rest =>
          cases rest with
          | nil => simp at hlen
          | cons b bs =>
            by_cases ha : a = u₀
            · refine ⟨b, by simp, fun hb => ?_⟩
              have := (List.nodup_cons.mp hnd_C).1
              rw [ha, ← hb] at this; exact this (by simp)
            · exact ⟨a, by simp, ha⟩
      obtain ⟨v, hv_mem, hv_ne⟩ := hex_ne
      have hsc := (hcond.same_comp_iff u₀ v).mp ⟨C, hC_mem, hu₀_mem, hv_mem⟩
      have h1 := (Relation.reflTransGen_iff_eq_or_transGen.mp hsc.1).resolve_left hv_ne
      have h2 := (Relation.reflTransGen_iff_eq_or_transGen.mp hsc.2).resolve_left hv_ne.symm
      exact h1.trans h2
    · have hsc := (hcond.same_comp_iff u₀ u).mp ⟨C, hC_mem, hu₀_mem, hu⟩
      have hloop_tg : Relation.TransGen
          (Cslib.Algorithms.Lean.DFS.Edge (acceptanceFinParityGame A K).adj) u u := .single hloop
      exact (Relation.TransGen.trans_right hsc.1 hloop_tg).trans_left hsc.2
  let q₀ := (finProdFinEquiv.symm u₀).1
  have hsub : ((C.map (acceptanceFinParityGame A K).prio).toFinset : Set ℕ) ⊆
      A.priority '' A.sccOf q₀ := by
    intro p hp
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨w, hwC, rfl⟩ := hp
    have hsc := (hcond.same_comp_iff u₀ w).mp ⟨C, hC_mem, hu₀_mem, hwC⟩
    exact ⟨(finProdFinEquiv.symm w).1, ⟨hrt_proj u₀ w hsc.1, hrt_proj w u₀ hsc.2⟩, rfl⟩
  have hle1 : (C.map (acceptanceFinParityGame A K).prio).toFinset.card ≤
    A.prioCount (A.sccOf q₀) := by
    rw [AlternatingTreeAutomaton.prioCount_eq_ncard, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle2 : A.prioCount (A.sccOf q₀) ≤ A.indexNontrivial := by
    have hfin_set : ({ m : ℕ | ∃ q : Fin n, Relation.TransGen A.transEdge q q ∧
        m = A.prioCount (A.sccOf q) } ∪ {0}).Finite := by
      refine Set.Finite.union ?_ (Set.finite_singleton 0)
      exact (Set.finite_range fun q : Fin n => A.prioCount (A.sccOf q)).subset
        (by rintro m ⟨q, _, rfl⟩; exact ⟨q, rfl⟩)
    exact le_csSup hfin_set.bddAbove (Or.inl ⟨q₀, ht_proj u₀ u₀ hcyc_u₀, rfl⟩)
  exact hle1.trans hle2

private theorem index_le_card {P : Type*} {n : ℕ} (A : AlternatingTreeAutomaton P (Fin n)) :
    A.index ≤ n := by
  refine A.index_le_of_forall fun q => ?_
  calc
    A.prioCount (A.sccOf q) = (A.priority '' A.sccOf q).ncard := rfl
    _ ≤ (A.sccOf q).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = n := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]

private theorem alternationDepth_le_subformulas_card {P : Type*} [DecidableEq P] :
    ∀ φ : MuFormula P, φ.alternationDepth ≤ φ.subformulas.card
  | .top | .bot | .var _ | .negVar _ => by simp
  | .or φ₁ φ₂ => by
    simp only [MuFormula.alternationDepth_or, MuFormula.subformulas_or]
    have h1 := alternationDepth_le_subformulas_card φ₁
    have h2 := alternationDepth_le_subformulas_card φ₂
    have hs1 : φ₁.subformulas.card ≤ (insert (MuFormula.or φ₁ φ₂)
        (φ₁.subformulas ∪ φ₂.subformulas)).card :=
      Finset.card_le_card fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    have hs2 : φ₂.subformulas.card ≤ (insert (MuFormula.or φ₁ φ₂)
        (φ₁.subformulas ∪ φ₂.subformulas)).card :=
      Finset.card_le_card fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
    exact max_le (h1.trans hs1) (h2.trans hs2)
  | .and φ₁ φ₂ => by
    simp only [MuFormula.alternationDepth_and, MuFormula.subformulas_and]
    have h1 := alternationDepth_le_subformulas_card φ₁
    have h2 := alternationDepth_le_subformulas_card φ₂
    have hs1 : φ₁.subformulas.card ≤ (insert (MuFormula.and φ₁ φ₂)
        (φ₁.subformulas ∪ φ₂.subformulas)).card :=
      Finset.card_le_card fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    have hs2 : φ₂.subformulas.card ≤ (insert (MuFormula.and φ₁ φ₂)
        (φ₁.subformulas ∪ φ₂.subformulas)).card :=
      Finset.card_le_card fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
    exact max_le (h1.trans hs1) (h2.trans hs2)
  | .box ψ => by
    simp only [MuFormula.alternationDepth_box, MuFormula.subformulas_box]
    exact (alternationDepth_le_subformulas_card ψ).trans
      (Finset.card_le_card (Finset.subset_insert _ _))
  | .diamond ψ => by
    simp only [MuFormula.alternationDepth_diamond, MuFormula.subformulas_diamond]
    exact (alternationDepth_le_subformulas_card ψ).trans
      (Finset.card_le_card (Finset.subset_insert _ _))
  | .mu p ψ => by
    have hnot : MuFormula.mu p ψ ∉ ψ.subformulas := fun h => by
      have hle := MuFormula.size_le_of_mem_subformulas h
      simp at hle
    have hcard : (MuFormula.mu p ψ).subformulas.card = ψ.subformulas.card + 1 := by
      simp [Finset.card_insert_of_notMem hnot]
    rw [MuFormula.alternationDepth_mu, hcard]
    refine max_le (max_le (by omega) ((alternationDepth_le_subformulas_card ψ).trans (by omega)))
      (Finset.sup_le fun θ _ => ?_)
    rcases θ with ⟨θ, hθ⟩
    cases θ with
    | nu p' ψ' =>
      dsimp only
      split_ifs
      · have hle := alternationDepth_le_subformulas_card (.nu p' ψ')
        have hcard_le := Finset.card_le_card (MuFormula.subformulas_subset_of_mem hθ)
        omega
      · exact Nat.zero_le _
    | _ => exact Nat.zero_le _
  | .nu p ψ => by
    have hnot : MuFormula.nu p ψ ∉ ψ.subformulas := fun h => by
      have hle := MuFormula.size_le_of_mem_subformulas h
      simp at hle
    have hcard : (MuFormula.nu p ψ).subformulas.card = ψ.subformulas.card + 1 := by
      simp [Finset.card_insert_of_notMem hnot]
    rw [MuFormula.alternationDepth_nu, hcard]
    refine max_le (max_le (by omega) ((alternationDepth_le_subformulas_card ψ).trans (by omega)))
      (Finset.sup_le fun θ _ => ?_)
    rcases θ with ⟨θ, hθ⟩
    cases θ with
    | mu p' ψ' =>
      dsimp only
      split_ifs
      · have hle := alternationDepth_le_subformulas_card (.mu p' ψ')
        have hcard_le := Finset.card_le_card (MuFormula.subformulas_subset_of_mem hθ)
        omega
      · exact Nat.zero_le _
    | _ => exact Nat.zero_le _
termination_by φ => φ.size
decreasing_by
  all_goals
    first
    | (have := MuFormula.size_le_of_mem_subformulas hθ; simp at *; omega)
    | simp

/-- Transport an `AlternatingTreeAutomaton P Q₁` across a state bijection `e : Q₁ ≃ Q₂`. -/
@[expose] def AlternatingTreeAutomaton.reindex {P Q₁ Q₂ : Type*}
    (A : AlternatingTreeAutomaton P Q₁) (e : Q₁ ≃ Q₂) : AlternatingTreeAutomaton P Q₂ where
  init := e A.init
  trans q :=
    match A.trans (e.symm q) with
    | .false => .false
    | .true => .true
    | .prop p => .prop p
    | .negProp p => .negProp p
    | .state q₀ => .state (e q₀)
    | .box q₀ => .box (e q₀)
    | .diamond q₀ => .diamond (e q₀)
    | .and q₁ q₂ => .and (e q₁) (e q₂)
    | .or q₁ q₂ => .or (e q₁) (e q₂)
  priority q := A.priority (e.symm q)

private theorem reindex_transEdge_iff {P Q₁ Q₂ : Type*} (A : AlternatingTreeAutomaton P Q₁)
    (e : Q₁ ≃ Q₂) (q₁ q₂ : Q₁) :
    (A.reindex e).transEdge (e q₁) (e q₂) ↔ A.transEdge q₁ q₂ := by
  simp only [AlternatingTreeAutomaton.transEdge_iff, AlternatingTreeAutomaton.reindex,
    Equiv.symm_apply_apply]
  cases A.trans q₁ <;> simp

private theorem reindex_indexNontrivial_eq {P Q₁ Q₂ : Type*}
    (A : AlternatingTreeAutomaton P Q₁) (e : Q₁ ≃ Q₂) :
    (A.reindex e).indexNontrivial = A.indexNontrivial := by
  have hrt : ∀ q₁ q₂ : Q₁,
      Relation.ReflTransGen (A.reindex e).transEdge (e q₁) (e q₂) ↔
      Relation.ReflTransGen A.transEdge q₁ q₂ := by
    intro q₁ q₂
    constructor
    · intro h
      have h' : ∀ a b, Relation.ReflTransGen (A.reindex e).transEdge a b →
          Relation.ReflTransGen A.transEdge (e.symm a) (e.symm b) := by
        intro a b hab; induction hab with
        | refl => exact .refl
        | tail _ hst ih => exact ih.tail ((reindex_transEdge_iff A e _ _).mp (by simpa using hst))
      simpa using h' (e q₁) (e q₂) h
    · intro h; induction h with
      | refl => exact .refl
      | tail _ hst ih => exact ih.tail ((reindex_transEdge_iff A e _ _).mpr hst)
  have htg : ∀ q₁ q₂ : Q₁,
      Relation.TransGen (A.reindex e).transEdge (e q₁) (e q₂) ↔
      Relation.TransGen A.transEdge q₁ q₂ := by
    intro q₁ q₂
    constructor
    · intro h
      have h' : ∀ a b, Relation.TransGen (A.reindex e).transEdge a b →
          Relation.TransGen A.transEdge (e.symm a) (e.symm b) := by
        intro a b hab; induction hab with
        | single hst => exact .single ((reindex_transEdge_iff A e _ _).mp (by simpa using hst))
        | tail _ hst ih => exact ih.tail ((reindex_transEdge_iff A e _ _).mp (by simpa using hst))
      simpa using h' (e q₁) (e q₂) h
    · intro h; induction h with
      | single hst => exact .single ((reindex_transEdge_iff A e _ _).mpr hst)
      | tail _ hst ih => exact ih.tail ((reindex_transEdge_iff A e _ _).mpr hst)
  have hpcount : ∀ q : Q₁, (A.reindex e).prioCount ((A.reindex e).sccOf (e q)) =
      A.prioCount (A.sccOf q) := by
    intro q; simp only [AlternatingTreeAutomaton.prioCount_eq_ncard]; congr 1; ext p
    constructor
    · rintro ⟨q', hq', rfl⟩
      refine ⟨e.symm q', ?_, rfl⟩
      have h1 : (A.reindex e).SameSCC (e q) (e (e.symm q')) := by
        simpa [AlternatingTreeAutomaton.mem_sccOf_iff] using hq'
      exact ⟨(hrt _ _).mp h1.1, (hrt _ _).mp h1.2⟩
    · rintro ⟨q', hq', rfl⟩
      exact ⟨e q', ⟨(hrt _ _).mpr hq'.1, (hrt _ _).mpr hq'.2⟩,
        by simp [AlternatingTreeAutomaton.reindex]⟩
  simp only [AlternatingTreeAutomaton.indexNontrivial_eq_sSup]; congr 1; ext m
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (⟨q₂, hcyc, rfl⟩ | rfl)
    · exact Or.inl ⟨e.symm q₂, (htg _ _).mp (by simpa using hcyc),
      by simpa using hpcount (e.symm q₂)⟩
    · exact Or.inr rfl
  · rintro (⟨q₁, hcyc, rfl⟩ | rfl)
    · exact Or.inl ⟨e q₁, (htg _ _).mpr hcyc, (hpcount q₁).symm⟩
    · exact Or.inr rfl

theorem reindex_accepts_iff {P Q₁ Q₂ S : Type*}
    (A : AlternatingTreeAutomaton P Q₁) (e : Q₁ ≃ Q₂) (K : TransitionSystem P S) (s_I : S) :
    (A.reindex e).Accepts K s_I ↔ A.Accepts K s_I := by
  refine parityGame_equiv_playerWinsOn (A.acceptanceGame K) ((A.reindex e).acceptanceGame K)
    (Equiv.prodCongr e (Equiv.refl S)) ?_ ?_ ?_ (A.init, s_I)
  · rintro ⟨q, s⟩
    simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      AlternatingTreeAutomaton.acceptanceGame_arena_owner,
        AlternatingTreeAutomaton.acceptanceOwner_eq,
      AlternatingTreeAutomaton.reindex, Equiv.symm_apply_apply]
    cases A.trans q <;> rfl
  · rintro ⟨q₁, s₁⟩ ⟨q₂, s₂⟩
    simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      AlternatingTreeAutomaton.acceptanceGame_arena_edge,
        AlternatingTreeAutomaton.acceptanceEdge_iff,
      AlternatingTreeAutomaton.reindex, Equiv.symm_apply_apply]
    cases A.trans q₁ <;> simp
  · rintro ⟨q, s⟩
    simp [AlternatingTreeAutomaton.reindex]

/-! ### Part 4: Section 7 Complexity Bounds (`main.tex:700-721`) -/

private theorem wilke_base_pos {b k n : ℕ} (hb : b ≤ n) (hk : 1 ≤ k) :
    1 ≤ (2 * n * k * n / b) ^ (b / 2) := by
  by_cases hd0 : b / 2 = 0
  · simp [hd0]
  · have hb_pos : 0 < b := by omega
    have hdiv_pos : 1 ≤ 2 * n * k * n / b := by
      rw [Nat.le_div_iff_mul_le hb_pos]
      have h2 : n ≤ k * n := Nat.le_mul_of_pos_left n hk
      nlinarith
    exact Nat.one_le_pow _ _ hdiv_pos

/-- **Section 7, Theorem (`main.tex:712-721`, item 1) — Alternating Tree Automaton Word Problem
Time Bound (Wilke 2000)**:
For any alternating tree automaton `A` with `n` states and index `b = A.index`, and any finite
pointed transition system `(K, s_I)` with `k ≥ 1` worlds and `l = K.numEdges` accessibility edges,
`solveParityGameSCC (acceptanceFinParityGame A K)` decides `A.Accepts K.toTransitionSystem s_I`
in at most `90 * (l + k) * n * (2 * n * k * n / b) ^ (b / 2)` elementary steps. -/
theorem ata_wordProblem_time_bound {P : Type*} {n k : ℕ} (hk : 1 ≤ k)
    (A : AlternatingTreeAutomaton P (Fin n)) (K : FinTransitionSystem P k) (s_I : Fin k) :
    let res := solveParityGameSCC (acceptanceFinParityGame A K)
    (res.1 (finProdFinEquiv (A.init, s_I)) = true ↔ A.Accepts K.toTransitionSystem s_I) ∧
      res.2 ≤ 90 * (K.numEdges + k) * n * ((2 * n * k * n / A.index) ^ (A.index / 2)) := by
  have hb_le : A.index ≤ n := index_le_card A
  have hM_pos : 1 ≤ (2 * n * k * n / A.index) ^ (A.index / 2) := wilke_base_pos hb_le hk
  refine ⟨?_, ?_⟩
  · rw [solveParityGameSCC_correct, acceptanceFinParityGame_wins_iff]
    rfl
  · have hsteps := solveParityGameSCC_steps_le (acceptanceFinParityGame A K) (b := A.index)
      (M := (2 * n * k * n / A.index) ^ (A.index / 2)) hM_pos
      (fun C hC hnt => (acceptanceFinParityGame_scc_prio_le A K C hC hnt).trans
        A.indexNontrivial_le_index)
      (fun cap ht hsum => tupleMax_le_wilke_base cap ht hb_le hk (by simpa [mul_comm] using hsum))
    have hed := acceptanceFinParityGame_numEdges_le A K
    have hsum_ve : n * k + (acceptanceFinParityGame A K).numEdges ≤ 3 * (K.numEdges + k) * n := by
      have : n * k + n * (K.numEdges + 2 * k) = 3 * k * n + K.numEdges * n := by ring
      nlinarith
    calc
      (solveParityGameSCC (acceptanceFinParityGame A K)).2
          ≤ 30 * (n * k + (acceptanceFinParityGame A K).numEdges) *
              ((2 * n * k * n / A.index) ^ (A.index / 2)) := hsteps
      _ ≤ 30 * (3 * (K.numEdges + k) * n) * ((2 * n * k * n / A.index) ^ (A.index / 2)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30 hsum_ve)
      _ = 90 * (K.numEdges + k) * n * ((2 * n * k * n / A.index) ^ (A.index / 2)) := by ring

/-- Literal `O(l * n * (2nkn / b) ^ ⌊b/2⌋)` corollary of `ata_wordProblem_time_bound` when
`k ≤ l = K.numEdges` (e.g., on total transition systems where every world has a successor). -/
theorem ata_wordProblem_time_bound_of_le {P : Type*} {n k : ℕ} (hk : 1 ≤ k)
    (A : AlternatingTreeAutomaton P (Fin n)) (K : FinTransitionSystem P k) (s_I : Fin k)
    (hkl : k ≤ K.numEdges) :
    let res := solveParityGameSCC (acceptanceFinParityGame A K)
    (res.1 (finProdFinEquiv (A.init, s_I)) = true ↔ A.Accepts K.toTransitionSystem s_I) ∧
      res.2 ≤ 180 * K.numEdges * n * ((2 * n * k * n / A.index) ^ (A.index / 2)) := by
  obtain ⟨hcorr, hbd⟩ := ata_wordProblem_time_bound hk A K s_I
  refine ⟨hcorr, hbd.trans ?_⟩
  have h1 : 90 * (K.numEdges + k) * n ≤ 180 * K.numEdges * n := by
    have : K.numEdges + k ≤ 2 * K.numEdges := by omega
    nlinarith
  exact Nat.mul_le_mul_right _ h1

/-- **Section 7, Theorem (`main.tex:700-709`, item 1) — Modal μ-Calculus Model-Checking Time Bound
(Wilke 2000)**:
For any closed normal-form μ-calculus formula `φ` with `n = φ.subformulas.card` subformulas and
alternation depth `b = φ.alternationDepth`, and any finite pointed transition system `(K, s_I)`
with `k ≥ 1` worlds and `l = K.numEdges` edges, there is a finite-state realization
`A : AlternatingTreeAutomaton P (Fin n)` of the compact automaton `encodeFormulaCompact φ` such that
`solveParityGameSCC (acceptanceFinParityGame A K)` decides `K.toTransitionSystem.Satisfies s_I φ`
in at most `90 * (l + k) * n * (2 * n * k * n / b) ^ (b / 2)` elementary steps. -/
theorem muCalculus_modelChecking_time_bound {P : Type*} [DecidableEq P]
    {φ : MuFormula P} (hnf : φ.NormalForm)
    {k : ℕ} (hk : 1 ≤ k) (K : FinTransitionSystem P k) (s_I : Fin k) :
    let n := φ.subformulas.card
    let b := φ.alternationDepth
    ∃ A : AlternatingTreeAutomaton P (Fin n),
      let res := solveParityGameSCC (acceptanceFinParityGame A K)
      (res.1 (finProdFinEquiv (A.init, s_I)) = true ↔
        MuFormula.Satisfies K.toTransitionSystem s_I φ) ∧
      res.2 ≤ 90 * (K.numEdges + k) * n * ((2 * n * k * n / b) ^ (b / 2)) := by
  classical
  set n := φ.subformulas.card
  set b := φ.alternationDepth
  have hcard : Fintype.card (SubformulaState φ) = n := by
    exact Fintype.card_coe _
  let e : SubformulaState φ ≃ Fin n := (Fintype.equivFin (SubformulaState φ)).trans (finCongr hcard)
  let A : AlternatingTreeAutomaton P (Fin n) := (encodeFormulaCompact φ).reindex e
  refine ⟨A, ?_, ?_⟩
  · rw [solveParityGameSCC_correct, acceptanceFinParityGame_wins_iff]
    change A.Accepts K.toTransitionSystem s_I ↔ MuFormula.Satisfies K.toTransitionSystem s_I φ
    rw [reindex_accepts_iff]
    have hlang := encodeFormulaCompact_language_eq hnf (Fin k)
    have hmem : PointedTransitionSystem.mk K.toTransitionSystem s_I ∈
        (encodeFormulaCompact φ).language (Fin k) ↔
        PointedTransitionSystem.mk K.toTransitionSystem s_I ∈
        (encodeFormula φ).language (Fin k) := by rw [hlang]
    simpa [AlternatingTreeAutomaton.mem_language_iff] using
      hmem.trans (satisfies_iff_accepts_encodeFormula hnf K.toTransitionSystem s_I).symm
  · have hb_le : b ≤ n := alternationDepth_le_subformulas_card φ
    have hM_pos : 1 ≤ (2 * n * k * n / b) ^ (b / 2) := wilke_base_pos hb_le hk
    have hind : A.indexNontrivial ≤ b := by
      rw [reindex_indexNontrivial_eq]
      exact indexNontrivial_encodeFormulaCompact_le hnf
    have hsteps := solveParityGameSCC_steps_le (acceptanceFinParityGame A K) (b := b)
      (M := (2 * n * k * n / b) ^ (b / 2)) hM_pos
      (fun C hC hnt => (acceptanceFinParityGame_scc_prio_le A K C hC hnt).trans hind)
      (fun cap ht hsum => tupleMax_le_wilke_base cap ht hb_le hk (by simpa [mul_comm] using hsum))
    have hed := acceptanceFinParityGame_numEdges_le A K
    have hsum_ve : n * k + (acceptanceFinParityGame A K).numEdges ≤ 3 * (K.numEdges + k) * n := by
      have : n * k + n * (K.numEdges + 2 * k) = 3 * k * n + K.numEdges * n := by ring
      nlinarith
    calc
      (solveParityGameSCC (acceptanceFinParityGame A K)).2
          ≤ 30 * (n * k +
            (acceptanceFinParityGame A K).numEdges) * ((2 * n * k * n / b) ^ (b / 2)) :=
        hsteps
      _ ≤ 30 * (3 * (K.numEdges + k) * n) * ((2 * n * k * n / b) ^ (b / 2)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30 hsum_ve)
      _ = 90 * (K.numEdges + k) * n * ((2 * n * k * n / b) ^ (b / 2)) := by ring

/-- Literal `O(l * n * (2nkn / b) ^ ⌊b/2⌋)` corollary of `muCalculus_modelChecking_time_bound`
when `k ≤ l = K.numEdges`. -/
theorem muCalculus_modelChecking_time_bound_of_le {P : Type*} [DecidableEq P]
    {φ : MuFormula P} (hnf : φ.NormalForm)
    {k : ℕ} (hk : 1 ≤ k) (K : FinTransitionSystem P k) (s_I : Fin k) (hkl : k ≤ K.numEdges) :
    let n := φ.subformulas.card
    let b := φ.alternationDepth
    ∃ A : AlternatingTreeAutomaton P (Fin n),
      let res := solveParityGameSCC (acceptanceFinParityGame A K)
      (res.1 (finProdFinEquiv (A.init, s_I)) = true ↔
        MuFormula.Satisfies K.toTransitionSystem s_I φ) ∧
      res.2 ≤ 180 * K.numEdges * n * ((2 * n * k * n / b) ^ (b / 2)) := by
  obtain ⟨A, hcorr, hbd⟩ := muCalculus_modelChecking_time_bound hnf hk K s_I
  refine ⟨A, hcorr, hbd.trans ?_⟩
  have h1 : 90 * (K.numEdges + k) * φ.subformulas.card ≤
      180 * K.numEdges * φ.subformulas.card := by
    have : K.numEdges + k ≤ 2 * K.numEdges := by omega
    nlinarith
  exact Nat.mul_le_mul_right _ h1

/-- Degenerate `l = 0` boundary witness (`main.tex:704,716`): on a single-world transition system
with `k = 1` world and `l = 0` accessibility edges, `l * n * (2nkn / b) ^ ⌊b/2⌋ = 0` vanishes
even though the acceptance game has `n ≥ 1` vertices and requires `≥ 1` step. -/
theorem wilke_time_bound_zero_edges_witness :
    let K : FinTransitionSystem ℕ 1 := { adj := fun _ => [], label := fun _ _ => false }
    let A : AlternatingTreeAutomaton ℕ (Fin 1) :=
      { init := 0, trans := fun _ => .true, priority := fun _ => 0 }
    K.numEdges = 0 ∧
      0 < (solveParityGameSCC (acceptanceFinParityGame A K)).2 ∧
      180 * K.numEdges * 1 * ((2 * 1 * 1 * 1 / A.index) ^ (A.index / 2)) = 0 := by
  dsimp only
  have h0 : ({ adj := fun _ => [], label := fun _ _ => false } :
      FinTransitionSystem ℕ 1).numEdges = 0 := by decide
  refine ⟨h0, by decide, by rw [h0]; simp⟩

end Papers.arxiv_1602_00912
