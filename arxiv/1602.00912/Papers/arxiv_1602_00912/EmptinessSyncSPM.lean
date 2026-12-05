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

public import Papers.arxiv_1602_00912.SPMCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Synchronous Rank-Based Small Progress Measures Solver

Specializes Jurdziński's (2000) Small Progress Measures (`SPMCore.lean`) to uniform coordinate
caps `cap j = N` over the `m + 1` odd priorities `2 * m + 1, 2 * m - 1, ..., 1` (covering every
finite max-parity game on `Fin N` with priorities `≤ 2 * m + 2`).

Under uniform base `N + 1`, the mixed-radix rank bijection maps `SPMVal cap` order-isomorphically
onto `{0, ..., (N + 1) ^ (m + 1)}`, and the progress operator `prog` reduces to the elementary
integer formula `progRank N m p r` using division by `(N + 1) ^ (p / 2)`. Synchronous iteration
of `liftRankAt` from all-zeros reaches the exact least prefixpoint within
`N * (N + 1) ^ (m + 1) + 1` steps, yielding a list-level fixed-point solver `spmSyncListStep`
directly suitable for polynomial-time Turing certification on exponentially padded instances.

## Main definitions

- `syncOdds`, `syncCap`: uniform-cap descending odd priority scheme for bound `2 * m + 2`.
- `progRank`: exact base-`(N + 1)` integer progress operator.
- `liftRankAt`, `spmSyncListStep`: vertex-level and list-level synchronous SPM lifting steps.

## Main results

- `prog_rank_eq`: `(prog (syncOdds m) (syncCap N m) p x).rank = progRank N m p x.rank`.
- `spmSync_wins_iff`: exact winning-region equivalence after `K ≥ N * (N + 1) ^ (m + 1) + 1` steps.
- `spmSyncList_wins_iff`: list-level synchronous SPM decision equivalence.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib

/-! ### Part 1: Uniform-Cap Scheme and Base-`(N + 1)` Rank Arithmetic -/

/-- Descending odd priorities `2 * m + 1, 2 * m - 1, ..., 1` on `Fin (m + 1)`. -/
@[expose] def syncOdds (m : ℕ) : Fin (m + 1) → ℕ :=
  fun j => 2 * (m - j.1) + 1

/-- Uniform capacity `N` on every odd coordinate `Fin (m + 1)`. -/
abbrev syncCap (N m : ℕ) : Fin (m + 1) → ℕ :=
  fun _ => N

theorem syncOdds_strictAnti (m : ℕ) : StrictAnti (syncOdds m) := by
  intro i j hij
  simp only [syncOdds]
  have hi := i.2; have hj := j.2; have hlt : i.1 < j.1 := hij
  omega

theorem syncOdds_odd (m : ℕ) (j : Fin (m + 1)) : Odd (syncOdds m j) :=
  ⟨m - j.1, rfl⟩

theorem syncOdds_cov {m p : ℕ} (hp : p ≤ 2 * m + 2) (hodd : Odd p) :
    ∃ j : Fin (m + 1), syncOdds m j = p := by
  obtain ⟨k, rfl⟩ := hodd
  refine ⟨⟨m - k, by omega⟩, ?_⟩
  simp only [syncOdds]
  omega

theorem tupleMax_const (N t : ℕ) : tupleMax (fun _ : Fin t => N) = (N + 1) ^ t := by
  simp [tupleMax_eq_prod]

theorem tupleMax_syncCap (N m : ℕ) : tupleMax (syncCap N m) = (N + 1) ^ (m + 1) :=
  tupleMax_const N (m + 1)

theorem oddIdx_syncOdds (m p : ℕ) (hp : p ≤ 2 * m + 2) :
    oddIdx (syncOdds m) p = m + 1 - p / 2 := by
  have hiff : ∀ j : Fin (m + 1), p ≤ syncOdds m j ↔ j.1 < m + 1 - p / 2 := fun j => by
    have hj := j.2
    simp only [syncOdds]
    omega
  have hset : (Finset.univ.filter fun j : Fin (m + 1) => p ≤ syncOdds m j) =
      Finset.univ.filter fun j : Fin (m + 1) => j.1 < m + 1 - p / 2 := by
    ext j; simp [hiff]
  rw [oddIdx_eq_card]
  rw [hset]
  have hbij : (Finset.univ.filter fun j : Fin (m + 1) => j.1 < m + 1 - p / 2).card =
      (Finset.range (m + 1 - p / 2)).card := by
    refine Finset.card_bij (fun j _ => j.1) (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro b hb
      have hlt : b < m + 1 - p / 2 := Finset.mem_range.mp hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
  rw [hbij, Finset.card_range]

/-- Prefix quotient of a uniform-cap tuple rank by `(N + 1) ^ (t - k)`. -/
private theorem tupleRank_const_div :
    ∀ (t k : ℕ) (hk : k ≤ t) (N : ℕ) (x : SPMTuple (fun _ : Fin t => N)),
      tupleRank (fun _ : Fin t => N) x / (N + 1) ^ (t - k) =
        tupleRank (fun _ : Fin k => N) (fun j => x ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
  | 0, k, hk, N, x => by
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | t + 1, 0, _, N, x => by
    simp only [Nat.sub_zero, tupleRank_zero]
    have hlt : tupleRank (fun _ : Fin (t + 1) => N) x < (N + 1) ^ (t + 1) := by
      simpa [tupleMax_const] using tupleRank_lt (fun _ : Fin (t + 1) => N) x
    exact Nat.div_eq_of_lt hlt
  | t + 1, k + 1, hk, N, x => by
    have hk' : k ≤ t := by omega
    have hsub : t + 1 - (k + 1) = t - k := by omega
    rw [hsub, tupleRank_succ, tupleRank_succ, tupleMax_const, tupleMax_const]
    have hpow : (N + 1) ^ t = (N + 1) ^ k * (N + 1) ^ (t - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hk']
    have hpos : 0 < (N + 1) ^ (t - k) := Nat.pow_pos (Nat.succ_pos N)
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm _ ((N + 1) ^ (t - k)), Nat.mul_add_div hpos]
    have hih := tupleRank_const_div t k hk' N (fun j => x j.succ)
    rw [hih]
    rfl

private theorem tupleRank_le_iff_lexLe_all {t N : ℕ} (x y : SPMTuple (fun _ : Fin t => N)) :
    tupleRank (fun _ : Fin t => N) x ≤ tupleRank (fun _ : Fin t => N) y ↔ lexLe t x y := by
  simpa only [SPMVal.le_iff_rank_le, SPMVal.rank_val] using
    (SPMVal.val_le_val_iff (x := x) (y := y))

private theorem tupleRank_lt_iff_lexLt_all {t N : ℕ} (x y : SPMTuple (fun _ : Fin t => N)) :
    tupleRank (fun _ : Fin t => N) x < tupleRank (fun _ : Fin t => N) y ↔ lexLt t x y := by
  simpa only [SPMVal.lt_iff_rank_lt, SPMVal.rank_val] using
    (SPMVal.val_lt_val_iff (x := x) (y := y))

private theorem lexLe_iff_tupleRank_div_le {t k N : ℕ} (hk : k ≤ t)
    (x y : SPMTuple (fun _ : Fin t => N)) :
    lexLe k x y ↔
      tupleRank (fun _ : Fin t => N) x / (N + 1) ^ (t - k) ≤
        tupleRank (fun _ : Fin t => N) y / (N + 1) ^ (t - k) := by
  rw [tupleRank_const_div t k hk N x, tupleRank_const_div t k hk N y, tupleRank_le_iff_lexLe_all]
  constructor
  · rintro (⟨j, hjk, heq, hlt⟩ | hall)
    · exact Or.inl ⟨⟨j.1, hjk⟩, hjk, fun i hi => heq ⟨i.1, lt_of_lt_of_le i.2 hk⟩ hi, hlt⟩
    · exact Or.inr fun j _ => hall ⟨j.1, lt_of_lt_of_le j.2 hk⟩ j.2
  · rintro (⟨j, _, heq, hlt⟩ | hall)
    · exact Or.inl ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, j.2,
        fun i hi => heq ⟨i.1, lt_trans hi j.2⟩ hi, hlt⟩
    · exact Or.inr fun j hj => hall ⟨j.1, hj⟩ hj

private theorem lexLt_iff_tupleRank_div_lt {t k N : ℕ} (hk : k ≤ t)
    (x y : SPMTuple (fun _ : Fin t => N)) :
    lexLt k x y ↔
      tupleRank (fun _ : Fin t => N) x / (N + 1) ^ (t - k) <
        tupleRank (fun _ : Fin t => N) y / (N + 1) ^ (t - k) := by
  rw [tupleRank_const_div t k hk N x, tupleRank_const_div t k hk N y, tupleRank_lt_iff_lexLt_all]
  constructor
  · rintro ⟨j, hjk, heq, hlt⟩
    exact ⟨⟨j.1, hjk⟩, hjk, fun i hi => heq ⟨i.1, lt_of_lt_of_le i.2 hk⟩ hi, hlt⟩
  · rintro ⟨j, _, heq, hlt⟩
    exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, j.2,
      fun i hi => heq ⟨i.1, lt_trans hi j.2⟩ hi, hlt⟩

/-- Pure-integer progress operator in base `N + 1` over `{0, ..., (N + 1) ^ (m + 1)}`. -/
@[expose] def progRank (N m p r : ℕ) : ℕ :=
  let M := (N + 1) ^ (m + 1)
  if M ≤ r then M
  else
    let step := (N + 1) ^ (p / 2)
    if p % 2 = 0 then (r / step) * step
    else min M ((r / step + 1) * step)

theorem progRank_eq_ite (N m p r : ℕ) :
    progRank N m p r =
      let M := (N + 1) ^ (m + 1)
      if M ≤ r then M
      else
        let step := (N + 1) ^ (p / 2)
        if p % 2 = 0 then (r / step) * step
        else min M ((r / step + 1) * step) := rfl

theorem progRank_le (N m p r : ℕ) : progRank N m p r ≤ (N + 1) ^ (m + 1) := by
  unfold progRank
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact (Nat.div_mul_le_self r _).trans (le_of_lt (Nat.lt_of_not_ge h1))
  · exact Nat.min_le_left _ _

/-- Base-`(N + 1)` decoding of any integer `r < (N + 1) ^ t` back into an `SPMTuple`. -/
private def tupleOfRank : ∀ (t N : ℕ) (r : ℕ), r < (N + 1) ^ t → SPMTuple (fun _ : Fin t => N)
  | 0, _, _, _ => fun j => Fin.elim0 j
  | t + 1, N, r, hr =>
      let B := (N + 1) ^ t
      have hB : 0 < B := Nat.pow_pos (Nat.succ_pos N)
      have hdiv : r / B < N + 1 := (Nat.div_lt_iff_lt_mul hB).mpr (by
        rw [Nat.pow_succ, Nat.mul_comm] at hr; exact hr)
      Fin.cons ⟨r / B, hdiv⟩ (tupleOfRank t N (r % B) (Nat.mod_lt r hB))

private theorem tupleRank_tupleOfRank :
    ∀ (t N r : ℕ) (hr : r < (N + 1) ^ t),
      tupleRank (fun _ : Fin t => N) (tupleOfRank t N r hr) = r
  | 0, _, r, hr => by simp only [pow_zero] at hr; simp [tupleRank]; omega
  | t + 1, N, r, hr => by
    simp only [tupleOfRank, tupleRank, tupleMax_const, Fin.cons_zero, Fin.cons_succ]
    rw [tupleRank_tupleOfRank t N (r % (N + 1) ^ t) (Nat.mod_lt r (Nat.pow_pos (Nat.succ_pos N)))]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod r ((N + 1) ^ t)

/-- Surjectivity of `SPMVal.rank` onto `{0, ..., (N + 1) ^ (m + 1)}`. -/
private theorem exists_spmVal_of_rank_le (N m r : ℕ) (hr : r ≤ (N + 1) ^ (m + 1)) :
    ∃ y : SPMVal (syncCap N m), y.rank = r := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact ⟨.top, tupleMax_syncCap N m⟩
  · exact ⟨.val (tupleOfRank (m + 1) N r hlt), tupleRank_tupleOfRank (m + 1) N r hlt⟩

/-- Exact rank identity for `prog`: `(prog (syncOdds m) (syncCap N m) p x).rank = progRank N m p
x.rank` for every `p ≤ 2 * m + 2`. -/
theorem prog_rank_eq (N m : ℕ) {p : ℕ} (hp : p ≤ 2 * m + 2) (x : SPMVal (syncCap N m)) :
    (prog (syncOdds m) (syncCap N m) p x).rank = progRank N m p x.rank := by
  have hM : tupleMax (syncCap N m) = (N + 1) ^ (m + 1) := tupleMax_syncCap N m
  cases x with
  | top =>
    simp only [prog_top, SPMVal.rank_top, hM, progRank, le_refl, ↓reduceIte]
  | val y =>
    have hy_lt : tupleRank (syncCap N m) y < (N + 1) ^ (m + 1) := hM ▸ tupleRank_lt (syncCap N m) y
    have hnot : ¬ (N + 1) ^ (m + 1) ≤ tupleRank (syncCap N m) y := by omega
    have hstep_pos : 0 < (N + 1) ^ (p / 2) := Nat.pow_pos (Nat.succ_pos N)
    have hk : oddIdx (syncOdds m) p = m + 1 - p / 2 := oddIdx_syncOdds m p hp
    have hsub : m + 1 - (m + 1 - p / 2) = p / 2 := by omega
    have hchar : ∀ a : SPMVal (syncCap N m),
        ProgRel (syncOdds m) (syncCap N m) p a (.val y) ↔
          progRank N m p (SPMVal.val y).rank ≤ a.rank := by
      intro a
      have hr : progRank N m p (SPMVal.val y).rank =
          if p % 2 = 0 then (tupleRank (syncCap N m) y / (N + 1) ^ (p / 2)) * (N + 1) ^ (p / 2)
          else min ((N + 1) ^ (m + 1))
            ((tupleRank (syncCap N m) y / (N + 1) ^ (p / 2) + 1) * (N + 1) ^ (p / 2)) := by
        simp only [progRank, SPMVal.rank_val, hnot, ↓reduceIte]
      cases a with
      | top =>
        simp only [progRel_top, SPMVal.rank_top, hM, true_iff]
        exact progRank_le N m p _
      | val z =>
        have hz_lt : tupleRank (syncCap N m) z < (N + 1) ^ (m + 1) :=
          hM ▸ tupleRank_lt (syncCap N m) z
        rw [hr]
        simp only [progRel_val_val, SPMVal.rank_val]
        by_cases hev : Even p
        · have hp0 : p % 2 = 0 := Nat.even_iff.mp hev
          simp only [hev, hp0, ↓reduceIte]
          rw [hk]
          change lexLe (m + 1 - p / 2) (cap := fun _ : Fin (m + 1) => N) y z ↔ _
          rw [lexLe_iff_tupleRank_div_le (by omega), hsub]
          change tupleRank (syncCap N m) y / (N + 1) ^ (p / 2) ≤
              tupleRank (syncCap N m) z / (N + 1) ^ (p / 2) ↔ _
          constructor
          · intro hdiv
            exact (Nat.mul_le_mul_right _ hdiv).trans (Nat.div_mul_le_self _ _)
          · intro hmul
            exact (Nat.le_div_iff_mul_le hstep_pos).mpr hmul
        · have hp1 : p % 2 ≠ 0 := fun h => hev (Nat.even_iff.mpr h)
          simp only [hev, hp1, ↓reduceIte]
          rw [hk]
          change lexLt (m + 1 - p / 2) (cap := fun _ : Fin (m + 1) => N) y z ↔ _
          rw [lexLt_iff_tupleRank_div_lt (by omega), hsub]
          change tupleRank (syncCap N m) y / (N + 1) ^ (p / 2) <
              tupleRank (syncCap N m) z / (N + 1) ^ (p / 2) ↔ _
          constructor
          · intro hdiv
            have h1 : (tupleRank (syncCap N m) y / (N + 1) ^ (p / 2) + 1) * (N + 1) ^ (p / 2) ≤
                tupleRank (syncCap N m) z :=
              (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hdiv)).trans (Nat.div_mul_le_self _ _)
            exact (Nat.min_le_right _ _).trans h1
          · intro hmin
            have hle : (tupleRank (syncCap N m) y / (N + 1) ^ (p / 2) + 1) * (N + 1) ^ (p / 2) ≤
                tupleRank (syncCap N m) z := by
              rcases le_total ((N + 1) ^ (m + 1))
                ((tupleRank (syncCap N m) y / (N + 1) ^ (p / 2) + 1) * (N + 1) ^ (p / 2)) with
                hge | hlt
              · rw [min_eq_left hge] at hmin; omega
              · rwa [min_eq_right hlt] at hmin
            have hdiv := (Nat.le_div_iff_mul_le hstep_pos).mpr hle
            omega
    obtain ⟨w, hw⟩ := exists_spmVal_of_rank_le N m (progRank N m p (SPMVal.val y).rank)
      (progRank_le N m p _)
    have h1 : progRank N m p (SPMVal.val y).rank ≤
        (prog (syncOdds m) (syncCap N m) p (.val y)).rank :=
      (hchar _).mp ((prog_le_iff (syncOdds m) (syncCap N m) p _ _).mp le_rfl)
    have h2 : (prog (syncOdds m) (syncCap N m) p (.val y)).rank ≤
        progRank N m p (SPMVal.val y).rank := by
      rw [← hw, ← SPMVal.le_iff_rank_le, prog_le_iff, hchar, hw]
    exact le_antisymm h2 h1

/-! ### Part 2: Synchronous Lifting on `Fin N → ℕ` and Exact Fixed-Point Convergence -/

/-- Pure-integer synchronous lifting operator at vertex `v` of `G : FinParityGame N`. -/
@[expose] def liftRankAt {N : ℕ} (G : FinParityGame N) (m : ℕ) (ρ : Fin N → ℕ) (v : Fin N) : ℕ :=
  let M := (N + 1) ^ (m + 1)
  let p := G.prio v
  match G.owner v with
  | .zero => (G.adj v).foldl (fun acc w => min acc (progRank N m p (ρ w))) M
  | .one => (G.adj v).foldl (fun acc w => max acc (progRank N m p (ρ w))) 0

private theorem foldl_min_rank {α : Type*} {t : ℕ} {cap : Fin t → ℕ}
    (f : α → SPMVal cap) :
    ∀ (l : List α) (init : SPMVal cap),
      (l.foldl (fun acc w => min acc (f w)) init).rank =
        l.foldl (fun acc w => min acc (f w).rank) init.rank
  | [], _ => rfl
  | x :: xs, init => by
    rw [List.foldl_cons, List.foldl_cons, foldl_min_rank f xs]
    congr 1
    rcases le_total init (f x) with h | h
    · have hr : init.rank ≤ (f x).rank := SPMVal.le_iff_rank_le.mp h
      rw [min_eq_left h, min_eq_left hr]
    · have hr : (f x).rank ≤ init.rank := SPMVal.le_iff_rank_le.mp h
      rw [min_eq_right h, min_eq_right hr]

private theorem foldl_max_rank {α : Type*} {t : ℕ} {cap : Fin t → ℕ}
    (f : α → SPMVal cap) :
    ∀ (l : List α) (init : SPMVal cap),
      (l.foldl (fun acc w => max acc (f w)) init).rank =
        l.foldl (fun acc w => max acc (f w).rank) init.rank
  | [], _ => rfl
  | x :: xs, init => by
    rw [List.foldl_cons, List.foldl_cons, foldl_max_rank f xs]
    congr 1
    rcases le_total init (f x) with h | h
    · have hr : init.rank ≤ (f x).rank := SPMVal.le_iff_rank_le.mp h
      rw [max_eq_right h, max_eq_right hr]
    · have hr : (f x).rank ≤ init.rank := SPMVal.le_iff_rank_le.mp h
      rw [max_eq_left h, max_eq_left hr]

theorem liftAt_rank_eq {N m : ℕ} (G : FinParityGame N)
    (hprio : ∀ v, G.prio v ≤ 2 * m + 2) (ρ : Fin N → SPMVal (syncCap N m)) (v : Fin N) :
    (liftAt G (syncOdds m) (syncCap N m) ρ v).rank =
      liftRankAt G m (fun u => (ρ u).rank) v := by
  unfold liftRankAt
  cases ho : G.owner v with
  | zero =>
    rw [liftAt_eq_of_zero G (syncOdds m) (syncCap N m) ρ ho, foldl_min_rank]
    have htop : (SPMVal.top (cap := syncCap N m)).rank = (N + 1) ^ (m + 1) := tupleMax_syncCap N m
    rw [htop]
    have hfun : (fun (acc : ℕ) (w : Fin N) =>
        min acc (prog (syncOdds m) (syncCap N m) (G.prio v) (ρ w)).rank) =
        (fun (acc : ℕ) (w : Fin N) => min acc (progRank N m (G.prio v) (ρ w).rank)) := by
      funext acc w; rw [prog_rank_eq N m (hprio v) (ρ w)]
    rw [hfun]
  | one =>
    rw [liftAt_eq_of_one G (syncOdds m) (syncCap N m) ρ ho, foldl_max_rank]
    have hzero : (SPMVal.zero (cap := syncCap N m)).rank = 0 := SPMVal.rank_zero
    rw [hzero]
    have hfun : (fun (acc : ℕ) (w : Fin N) =>
        max acc (prog (syncOdds m) (syncCap N m) (G.prio v) (ρ w)).rank) =
        (fun (acc : ℕ) (w : Fin N) => max acc (progRank N m (G.prio v) (ρ w).rank)) := by
      funext acc w; rw [prog_rank_eq N m (hprio v) (ρ w)]
    rw [hfun]

/-- Synchronous lattice lifting step `ρ ↦ liftAt G (syncOdds m) (syncCap N m) ρ`. -/
@[expose] def syncLiftStep {N : ℕ} (G : FinParityGame N) (m : ℕ)
    (ρ : Fin N → SPMVal (syncCap N m)) : Fin N → SPMVal (syncCap N m) :=
  liftAt G (syncOdds m) (syncCap N m) ρ

private theorem syncLiftStep_iter_rank {N m : ℕ} (G : FinParityGame N)
    (hprio : ∀ v, G.prio v ≤ 2 * m + 2) (k : ℕ) :
    (fun v => ((syncLiftStep G m)^[k] (fun _ => SPMVal.zero) v).rank) =
      (liftRankAt G m)^[k] (fun _ => 0) := by
  induction k with
  | zero => funext _; exact SPMVal.rank_zero
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext v
    rw [syncLiftStep, liftAt_rank_eq G hprio, ih]

private theorem syncLiftStep_iter_mono {N m : ℕ} (G : FinParityGame N) (k : ℕ) (v : Fin N) :
    (syncLiftStep G m)^[k] (fun _ => SPMVal.zero) v ≤
      (syncLiftStep G m)^[k + 1] (fun _ => SPMVal.zero) v := by
  induction k generalizing v with
  | zero => exact SPMVal.zero_le _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact liftAt_mono G (syncOdds m) (syncCap N m) ih v

private theorem syncLiftStep_iter_le_pre {N m : ℕ} (G : FinParityGame N)
    {μ : Fin N → SPMVal (syncCap N m)} (hpre : ∀ v, liftAt G (syncOdds m) (syncCap N m) μ v ≤ μ v)
    (k : ℕ) (v : Fin N) :
    (syncLiftStep G m)^[k] (fun _ => SPMVal.zero) v ≤ μ v := by
  induction k generalizing v with
  | zero => exact SPMVal.zero_le _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (liftAt_mono G (syncOdds m) (syncCap N m) ih v).trans (hpre v)

private theorem syncLiftStep_iter_fixed_of_ge {N m : ℕ} (G : FinParityGame N)
    {K : ℕ} (hK : N * (N + 1) ^ (m + 1) + 1 ≤ K) :
    ∀ v : Fin N, liftAt G (syncOdds m) (syncCap N m)
      ((syncLiftStep G m)^[K] (fun _ => SPMVal.zero)) v ≤
      (syncLiftStep G m)^[K] (fun _ => SPMVal.zero) v := by
  let S (k : ℕ) : ℕ := ∑ v : Fin N, ((syncLiftStep G m)^[k] (fun _ => SPMVal.zero) v).rank
  have hS_le : ∀ k, S k ≤ N * (N + 1) ^ (m + 1) := fun k => by
    calc S k ≤ ∑ _v : Fin N, (N + 1) ^ (m + 1) :=
          Finset.sum_le_sum fun v _ => by
            have := ((syncLiftStep G m)^[k] (fun _ => SPMVal.zero) v).rank_le
            rwa [tupleMax_syncCap] at this
      _ = N * (N + 1) ^ (m + 1) := by simp
  have hfix_stay : ∀ k,
      (∀ v, (syncLiftStep G m)^[k + 1] (fun _ => SPMVal.zero) v =
            (syncLiftStep G m)^[k] (fun _ => SPMVal.zero) v) →
      ∀ d v, (syncLiftStep G m)^[k + d] (fun _ => SPMVal.zero) v =
            (syncLiftStep G m)^[k] (fun _ => SPMVal.zero) v := by
    intro k hfix d
    induction d with
    | zero => intro v; rfl
    | succ d ih =>
      intro v
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      have heq : (syncLiftStep G m)^[k + d] (fun _ => SPMVal.zero) =
          (syncLiftStep G m)^[k] (fun _ => SPMVal.zero) := funext ih
      rw [heq]
      have hf := hfix v
      rwa [Function.iterate_succ_apply'] at hf
  by_contra hnot
  have hstrict : ∀ j < K, S j < S (j + 1) := by
    intro j hj
    have hneq : ∃ v, (syncLiftStep G m)^[j] (fun _ => SPMVal.zero) v <
        (syncLiftStep G m)^[j + 1] (fun _ => SPMVal.zero) v := by
      by_contra hall
      push Not at hall
      have hfix : ∀ v, (syncLiftStep G m)^[j + 1] (fun _ => SPMVal.zero) v =
          (syncLiftStep G m)^[j] (fun _ => SPMVal.zero) v := fun v =>
        le_antisymm (hall v) (syncLiftStep_iter_mono G j v)
      apply hnot
      intro v
      have h1 := hfix_stay j hfix (K - j) v
      have h2 := hfix_stay j hfix (K - j + 1) v
      rw [show j + (K - j) = K by omega] at h1
      rw [show j + (K - j + 1) = K + 1 by omega] at h2
      rw [Function.iterate_succ_apply'] at h2
      change syncLiftStep G m ((syncLiftStep G m)^[K] (fun _ => SPMVal.zero)) v ≤
        (syncLiftStep G m)^[K] (fun _ => SPMVal.zero) v
      rw [h2, h1]
    obtain ⟨v₀, hv₀⟩ := hneq
    exact Finset.sum_lt_sum
      (fun v _ => SPMVal.le_iff_rank_le.mp (syncLiftStep_iter_mono G j v))
      ⟨v₀, Finset.mem_univ v₀, SPMVal.lt_iff_rank_lt.mp hv₀⟩
  have hS_ge : ∀ j ≤ K, j ≤ S j := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have := hstrict j (by omega)
      have := ih (by omega)
      omega
  have h1 := hS_ge K le_rfl
  have h2 := hS_le K
  omega

/-- **Exact Soundness and Completeness of Synchronous Rank-Based Small Progress Measures**:
For any finite max-parity game `G : FinParityGame N` with priorities `≤ 2 * m + 2`, after any
`K ≥ N * (N + 1) ^ (m + 1) + 1` synchronous iterations of `liftRankAt` from all zeros, vertex `v₀`
has finite measure (`< (N + 1) ^ (m + 1)`) iff Player 0 wins `G` from `v₀`. -/
theorem spmSync_wins_iff {N m : ℕ} (G : FinParityGame N)
    (hprio : ∀ v, G.prio v ≤ 2 * m + 2) (v₀ : Fin N)
    {K : ℕ} (hK : N * (N + 1) ^ (m + 1) + 1 ≤ K) :
    ((liftRankAt G m)^[K] (fun _ => 0)) v₀ < (N + 1) ^ (m + 1) ↔
      PlayerWinsOn G.toParityGame.toGame .zero {v₀} := by
  rw [← syncLiftStep_iter_rank G hprio K]
  set ρ := (syncLiftStep G m)^[K] (fun _ => SPMVal.zero)
  have hlt_iff : (ρ v₀).rank < (N + 1) ^ (m + 1) ↔ ρ v₀ ≠ .top := by
    constructor
    · intro hlt htop
      rw [htop] at hlt
      change tupleMax (syncCap N m) < (N + 1) ^ (m + 1) at hlt
      rw [tupleMax_syncCap] at hlt; omega
    · intro hnt
      have := SPMVal.rank_lt_of_ne_top hnt
      rwa [tupleMax_syncCap] at this
  rw [hlt_iff]
  constructor
  · intro hnt
    exact spm_sound G ρ (syncLiftStep_iter_fixed_of_ge G hK) hnt
  · intro hwin
    obtain ⟨μ, hμ_pre, hμ_win⟩ := spm_complete G (syncOdds_strictAnti m) (syncOdds_odd m)
      (fun v hodd => syncOdds_cov (hprio v) hodd)
      (fun j => by
        calc (Finset.univ.filter fun v : Fin N => G.prio v = syncOdds m j).card
            ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
          _ = N := by simp)
    intro htop
    have hle : ρ v₀ ≤ μ v₀ := syncLiftStep_iter_le_pre G hμ_pre K v₀
    rw [htop] at hle
    exact hμ_win v₀ hwin (le_antisymm (SPMVal.le_top _) hle)

/-! ### Part 3: List-Level Synchronous SPM Solver -/

/-- One list-level synchronous lifting pass over vertices `0, ..., V - 1` given oracle callbacks
`(ownerIsOne, prio, adj)`. -/
@[expose] def spmSyncListStep (ownerIsOne : ℕ → Bool) (prio : ℕ → ℕ) (adj : ℕ → List ℕ)
    (V m : ℕ) (μ : List ℕ) : List ℕ :=
  let M := (V + 1) ^ (m + 1)
  (List.range V).map fun v =>
    let p := prio v
    let nexts := adj v
    if ownerIsOne v then
      nexts.foldl (fun acc u => max acc (progRank V m p (μ.getD u M))) 0
    else
      nexts.foldl (fun acc u => min acc (progRank V m p (μ.getD u M))) M

theorem spmSyncListStep_eq_map (ownerIsOne : ℕ → Bool) (prio : ℕ → ℕ) (adj : ℕ → List ℕ)
    (V m : ℕ) (μ : List ℕ) :
    spmSyncListStep ownerIsOne prio adj V m μ =
      let M := (V + 1) ^ (m + 1)
      (List.range V).map fun v =>
        let p := prio v
        let nexts := adj v
        if ownerIsOne v then
          nexts.foldl (fun acc u => max acc (progRank V m p (μ.getD u M))) 0
        else
          nexts.foldl (fun acc u => min acc (progRank V m p (μ.getD u M))) M := rfl

theorem spmSyncListStep_length (ownerIsOne : ℕ → Bool) (prio : ℕ → ℕ) (adj : ℕ → List ℕ)
    (V m : ℕ) (μ : List ℕ) :
    (spmSyncListStep ownerIsOne prio adj V m μ).length = V := by
  simp [spmSyncListStep]

theorem spmSyncListStep_mem_le (ownerIsOne : ℕ → Bool) (prio : ℕ → ℕ) (adj : ℕ → List ℕ)
    (V m : ℕ) (μ : List ℕ) {r : ℕ} (hr : r ∈ spmSyncListStep ownerIsOne prio adj V m μ) :
    r ≤ (V + 1) ^ (m + 1) := by
  simp only [spmSyncListStep, List.mem_map, List.mem_range] at hr
  obtain ⟨v, _, rfl⟩ := hr
  have hfold_max : ∀ (l : List ℕ) (init : ℕ), init ≤ (V + 1) ^ (m + 1) →
      l.foldl (fun acc u => max acc (progRank V m (prio v) (μ.getD u ((V + 1) ^ (m + 1))))) init ≤
        (V + 1) ^ (m + 1) := by
    intro l
    induction l with
    | nil => intro init h; exact h
    | cons x xs ih =>
      intro init h
      rw [List.foldl_cons]
      exact ih _ (max_le h (progRank_le V m _ _))
  have hfold_min : ∀ (l : List ℕ) (init : ℕ), init ≤ (V + 1) ^ (m + 1) →
      l.foldl (fun acc u => min acc (progRank V m (prio v) (μ.getD u ((V + 1) ^ (m + 1))))) init ≤
        (V + 1) ^ (m + 1) := by
    intro l
    induction l with
    | nil => intro init h; exact h
    | cons x xs ih =>
      intro init h
      rw [List.foldl_cons]
      exact ih _ ((min_le_left _ _).trans h)
  split_ifs
  · exact hfold_max _ 0 (Nat.zero_le _)
  · exact hfold_min _ _ le_rfl

/-- Exact agreement between list-level `spmSyncListStep` and `liftRankAt` on `G : FinParityGame V`
whenever the oracle callbacks match `G`. -/
theorem spmSyncList_iter_getD {V m : ℕ} (G : FinParityGame V)
    (ownerIsOne : ℕ → Bool) (prio : ℕ → ℕ) (adj : ℕ → List ℕ)
    (hown : ∀ v : Fin V, ownerIsOne v.1 = decide (G.owner v = .one))
    (hprio_eq : ∀ v : Fin V, prio v.1 = G.prio v)
    (hadj : ∀ v : Fin V, adj v.1 = (G.adj v).map Fin.val)
    (k : ℕ) (v : Fin V) :
    ((spmSyncListStep ownerIsOne prio adj V m)^[k] (List.replicate V 0)).getD v.1
        ((V + 1) ^ (m + 1)) =
      ((liftRankAt G m)^[k] (fun _ => 0)) v := by
  have hlen : ∀ j, ((spmSyncListStep ownerIsOne prio adj V m)^[j] (List.replicate V 0)).length =
      V := fun j => by
    cases j with
    | zero => simp
    | succ j => rw [Function.iterate_succ_apply']; exact spmSyncListStep_length _ _ _ _ _ _
  induction k generalizing v with
  | zero =>
    simp [List.getD, v.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set μ := (spmSyncListStep ownerIsOne prio adj V m)^[k] (List.replicate V 0)
    have hv_lt : v.1 < (spmSyncListStep ownerIsOne prio adj V m μ).length := by
      rw [spmSyncListStep_length]; exact v.2
    rw [List.getD, List.getElem?_eq_getElem hv_lt, Option.getD_some]
    simp only [spmSyncListStep, List.getElem_map, List.getElem_range, hown v, hprio_eq v, hadj v,
      liftRankAt, List.foldl_map]
    cases ho : G.owner v with
    | zero =>
      simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hfn : (fun (acc : ℕ) (w : Fin V) =>
          min acc (progRank V m (G.prio v) (μ.getD w.1 ((V + 1) ^ (m + 1))))) =
          (fun (acc : ℕ) (w : Fin V) =>
            min acc (progRank V m (G.prio v) (((liftRankAt G m)^[k] (fun _ => 0)) w))) := by
        funext acc w; rw [ih w]
      rw [hfn]
    | one =>
      simp only [decide_true, ↓reduceIte]
      have hfn : (fun (acc : ℕ) (w : Fin V) =>
          max acc (progRank V m (G.prio v) (μ.getD w.1 ((V + 1) ^ (m + 1))))) =
          (fun (acc : ℕ) (w : Fin V) =>
            max acc (progRank V m (G.prio v) (((liftRankAt G m)^[k] (fun _ => 0)) w))) := by
        funext acc w; rw [ih w]
      rw [hfn]

/-- List-level synchronous SPM decision equivalence for any `K ≥ V * (V + 1) ^ (m + 1) + 1`. -/
theorem spmSyncList_wins_iff {V m : ℕ} (G : FinParityGame V)
    (hprio : ∀ v, G.prio v ≤ 2 * m + 2)
    (ownerIsOne : ℕ → Bool) (prio : ℕ → ℕ) (adj : ℕ → List ℕ)
    (hown : ∀ v : Fin V, ownerIsOne v.1 = decide (G.owner v = .one))
    (hprio_eq : ∀ v : Fin V, prio v.1 = G.prio v)
    (hadj : ∀ v : Fin V, adj v.1 = (G.adj v).map Fin.val)
    (v₀ : Fin V) {K : ℕ} (hK : V * (V + 1) ^ (m + 1) + 1 ≤ K) :
    ((spmSyncListStep ownerIsOne prio adj V m)^[K] (List.replicate V 0)).getD v₀.1
        ((V + 1) ^ (m + 1)) < (V + 1) ^ (m + 1) ↔
      PlayerWinsOn G.toParityGame.toGame .zero {v₀} := by
  rw [spmSyncList_iter_getD G ownerIsOne prio adj hown hprio_eq hadj K v₀]
  exact spmSync_wins_iff G hprio v₀ hK

end Papers.arxiv_1602_00912
