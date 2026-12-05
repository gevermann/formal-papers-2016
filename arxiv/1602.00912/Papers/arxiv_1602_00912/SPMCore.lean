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

public import Papers.arxiv_1602_00912.Determinacy
public import Papers.arxiv_1602_00912.Encoding

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Theory of Small Progress Measures for Finite Parity Games

Formalizes the finite max-parity game carrier `FinParityGame N`, player/priority duality, the
bounded lexicographic progress-measure lattice `SPMVal cap` with mixed-radix rank `SPMVal.rank`,
the progress operator `prog`, the lifting operator `liftAt`, and soundness & completeness of
Jurdziński's (2000) Small Progress Measures.

## Main definitions

- `FinParityGame`: finite adjacency-list max-parity game on `Fin N` and its `dual`.
- `SPMTuple`, `SPMVal`, `SPMVal.rank`: bounded progress-measure tuples with linear order.
- `oddIdx`, `ProgRel`, `prog`, `liftAt`: truncation, progress relation, and vertex lifting.

## Main results

- `FinParityGame.dual_player0Wins_iff_player1Wins`: Player-0 wins in `G.dual` iff Player-1 wins in
  `G`.
- `prog_le_iff`: universal property of `prog`.
- `spm_sound`: any prefixpoint of `liftAt` certifies Player-0 winning vertices.
- `spm_complete`: existence of a finite prefixpoint on Player-0's winning region.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

/-! ### Finite Parity Games and Game Duality -/

/-- A finite max-parity game on `Fin N` with explicit adjacency lists. -/
@[ext]
structure FinParityGame (N : ℕ) where
  /-- Player owning each vertex. -/
  owner : Fin N → Player
  /-- Outgoing neighbors of each vertex. -/
  adj : Fin N → List (Fin N)
  /-- Priority assigned to each vertex. -/
  prio : Fin N → ℕ

namespace FinParityGame

/-- Underlying `ParityGame (Fin N)` of a finite parity game. -/
@[expose, simps] def toParityGame {N : ℕ} (G : FinParityGame N) : ParityGame (Fin N) where
  arena := { owner := G.owner, edge := fun u v => v ∈ G.adj u }
  priority := G.prio

/-- Total number of directed edges (sum of adjacency list lengths). -/
@[expose] def numEdges {N : ℕ} (G : FinParityGame N) : ℕ :=
  ∑ v : Fin N, (G.adj v).length

theorem numEdges_eq_sum {N : ℕ} (G : FinParityGame N) :
    G.numEdges = ∑ v : Fin N, (G.adj v).length :=
  rfl

/-- Upper bound on all priorities in a finite parity game. -/
@[expose] def maxPrio {N : ℕ} (G : FinParityGame N) : ℕ :=
  Finset.univ.sup G.prio

theorem prio_le_maxPrio {N : ℕ} (G : FinParityGame N) (v : Fin N) :
    G.prio v ≤ G.maxPrio :=
  Finset.le_sup (Finset.mem_univ v)

/-- Dual finite parity game: swaps Player 0 / Player 1 ownership and shifts priorities by `+ 1`. -/
@[expose] def dual {N : ℕ} (G : FinParityGame N) : FinParityGame N where
  owner := fun v => (G.owner v).opp
  adj := G.adj
  prio := fun v => G.prio v + 1

theorem numEdges_dual {N : ℕ} (G : FinParityGame N) : G.dual.numEdges = G.numEdges := rfl

private theorem mem_maxParityWin_succ_iff {V : Type*} {f : V → ℕ} {d : ℕ}
    (hbdd : ∀ v, f v ≤ d) (seq : ωSequence V) :
    seq ∈ MaxParityWin (fun v => f v + 1) ↔ seq ∉ MaxParityWin f := by
  have hbdd' : ∀ v, f v + 1 ≤ d + 1 := fun v => Nat.add_le_add_right (hbdd v) 1
  rw [mem_maxParityWin_iff_of_bdd hbdd', not_mem_maxParityWin_iff_of_bdd hbdd]
  constructor
  · rintro ⟨m, hm_ev, hfreq, hev⟩
    cases m with
    | zero =>
      obtain ⟨i, hi⟩ := hfreq.exists
      omega
    | succ k =>
      refine ⟨k, Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hm_ev),
        hfreq.mono fun i hi => by omega, hev.mono fun i hi => by omega⟩
  · rintro ⟨k, hk_odd, hfreq, hev⟩
    exact ⟨k + 1, Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hk_odd),
      hfreq.mono fun i hi => by omega, hev.mono fun i hi => by omega⟩

private def playToDual {N : ℕ} {G : FinParityGame N} :
    Play G.toParityGame.toGame.arena → Play G.dual.toParityGame.toGame.arena
  | .finite verts hne hstep hdead => .finite verts hne hstep hdead
  | .infinite seq hstep => .infinite seq hstep

private def playFromDual {N : ℕ} {G : FinParityGame N} :
    Play G.dual.toParityGame.toGame.arena → Play G.toParityGame.toGame.arena
  | .finite verts hne hstep hdead => .finite verts hne hstep hdead
  | .infinite seq hstep => .infinite seq hstep

/-- Player 0 wins `G.dual` from `v` iff Player 1 wins `G` from `v`. -/
theorem dual_player0Wins_iff_player1Wins {N : ℕ} (G : FinParityGame N) (v : Fin N) :
    PlayerWinsOn G.dual.toParityGame.toGame .zero {v} ↔
      PlayerWinsOn G.toParityGame.toGame .one {v} := by
  have hown_zero : ∀ u, G.dual.toParityGame.toGame.arena.owner u = .zero ↔
      G.toParityGame.toGame.arena.owner u = .one := fun u => by
    change (G.owner u).opp = .zero ↔ G.owner u = .one
    cases G.owner u <;> simp
  have hown_one : ∀ u, G.dual.toParityGame.toGame.arena.owner u = .one ↔
      G.toParityGame.toGame.arena.owner u = .zero := fun u => by
    change (G.owner u).opp = .one ↔ G.owner u = .zero
    cases G.owner u <;> simp
  have hpre_iff : ∀ (f : Strategy (Fin N)) (hist : List (Fin N)) (u : Fin N),
      IsConformPrefix G.dual.toParityGame.toGame.arena .zero f {v} hist u ↔
      IsConformPrefix G.toParityGame.toGame.arena .one f {v} hist u := fun f hist u => by
    simp only [isConformPrefix_iff, hown_zero]; rfl
  constructor
  · rintro ⟨f, hfS, hfW⟩
    refine ⟨f, fun hist u hp ho hnd => hfS hist u ((hpre_iff f hist u).mpr hp)
      ((hown_zero u).mpr ho) hnd, fun π hst hc => ?_⟩
    cases π with
    | finite verts hne hstep hdead =>
      have hwin := hfW (playToDual (.finite verts hne hstep hdead)) hst
        (fun i hi ho => hc i hi ((hown_zero _).mp ho))
      exact (hown_one (verts.getLast hne)).mp hwin
    | infinite seq hstep =>
      have hwin := hfW (playToDual (.infinite seq hstep)) hst
        (fun i ho => hc i ((hown_zero _).mp ho))
      exact (mem_maxParityWin_succ_iff G.prio_le_maxPrio seq).mp hwin
  · rintro ⟨f, hfS, hfW⟩
    refine ⟨f, fun hist u hp ho hnd => hfS hist u ((hpre_iff f hist u).mp hp)
      ((hown_zero u).mp ho) hnd, fun π hst hc => ?_⟩
    cases π with
    | finite verts hne hstep hdead =>
      have hwin := hfW (playFromDual (.finite verts hne hstep hdead)) hst
        (fun i hi ho => hc i hi ((hown_zero _).mpr ho))
      exact (hown_one (verts.getLast hne)).mpr hwin
    | infinite seq hstep =>
      have hwin := hfW (playFromDual (.infinite seq hstep)) hst
        (fun i ho => hc i ((hown_zero _).mpr ho))
      exact (mem_maxParityWin_succ_iff G.prio_le_maxPrio seq).mpr hwin

/-- Player 0 wins `G.dual` from `v` iff Player 0 does NOT win `G` from `v`. -/
theorem dual_player0Wins_iff_not_player0Wins {N : ℕ} (G : FinParityGame N) (v : Fin N) :
    PlayerWinsOn G.dual.toParityGame.toGame .zero {v} ↔
      ¬ PlayerWinsOn G.toParityGame.toGame .zero {v} := by
  rw [dual_player0Wins_iff_player1Wins]
  constructor
  · intro h1 h0; exact not_both_playerWinsOn h0 h1
  · intro hn0
    rcases parityGame_determined_vertex G.toParityGame G.prio_le_maxPrio v with h0 | h1
    · exact absurd h0 hn0
    · exact h1

end FinParityGame

/-! ### Bounded Lexicographic Progress-Measure Lattice `SPMVal` -/

/-- Bounded tuple type `(j : Fin t) → Fin (cap j + 1)` representing a finite progress measure. -/
abbrev SPMTuple {t : ℕ} (cap : Fin t → ℕ) := (j : Fin t) → Fin (cap j + 1)

/-- Number of finite tuples in `SPMTuple cap`: `∏ j : Fin t, (cap j + 1)`. -/
@[expose] def tupleMax {t : ℕ} (cap : Fin t → ℕ) : ℕ :=
  ∏ j : Fin t, (cap j + 1)

theorem tupleMax_eq_prod {t : ℕ} (cap : Fin t → ℕ) :
    tupleMax cap = ∏ j : Fin t, (cap j + 1) :=
  rfl

theorem tupleMax_pos {t : ℕ} (cap : Fin t → ℕ) : 0 < tupleMax cap :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

/-- Mixed-radix rank of a finite progress-measure tuple (most significant coordinate is `0`). -/
@[expose] def tupleRank : ∀ {t : ℕ} (cap : Fin t → ℕ), SPMTuple cap → ℕ
  | 0, _, _ => 0
  | _ + 1, cap, x =>
      (x 0).1 * tupleMax (fun j => cap j.succ) + tupleRank (fun j => cap j.succ) (fun j => x j.succ)

@[simp] theorem tupleRank_zero (cap : Fin 0 → ℕ) (x : SPMTuple cap) :
    tupleRank cap x = 0 := rfl

@[simp] theorem tupleRank_succ {t : ℕ} (cap : Fin (t + 1) → ℕ) (x : SPMTuple cap) :
    tupleRank cap x =
      (x 0).1 * tupleMax (fun j => cap j.succ) +
        tupleRank (fun j => cap j.succ) (fun j => x j.succ) := rfl

theorem tupleRank_lt : ∀ {t : ℕ} (cap : Fin t → ℕ) (x : SPMTuple cap),
    tupleRank cap x < tupleMax cap
  | 0, _, _ => by simp [tupleRank, tupleMax]
  | _ + 1, cap, x => by
    have hih := tupleRank_lt (fun j => cap j.succ) (fun j => x j.succ)
    have hx0 : (x 0).1 + 1 ≤ cap 0 + 1 := (x 0).2
    have hprod : tupleMax cap = (cap 0 + 1) * tupleMax (fun j => cap j.succ) := by
      simp [tupleMax, Fin.prod_univ_succ]
    rw [hprod, tupleRank]
    calc
      (x 0).1 * tupleMax (fun j => cap j.succ) +
          tupleRank (fun j => cap j.succ) (fun j => x j.succ)
          < (x 0).1 * tupleMax (fun j => cap j.succ) + tupleMax (fun j => cap j.succ) :=
        Nat.add_lt_add_left hih _
      _ = ((x 0).1 + 1) * tupleMax (fun j => cap j.succ) := by ring
      _ ≤ (cap 0 + 1) * tupleMax (fun j => cap j.succ) := Nat.mul_le_mul_right _ hx0

/-- Strict lexicographic comparison on the first `k` coordinates (`0, ..., k - 1`). -/
@[expose] def lexLt {t : ℕ} {cap : Fin t → ℕ} (k : ℕ) (x y : SPMTuple cap) : Prop :=
  ∃ j : Fin t, j.1 < k ∧ (∀ i : Fin t, i.1 < j.1 → (x i).1 = (y i).1) ∧ (x j).1 < (y j).1

/-- Non-strict lexicographic comparison on the first `k` coordinates (`0, ..., k - 1`). -/
@[expose] def lexLe {t : ℕ} {cap : Fin t → ℕ} (k : ℕ) (x y : SPMTuple cap) : Prop :=
  lexLt k x y ∨ ∀ j : Fin t, j.1 < k → (x j).1 = (y j).1

private theorem lexLt_anti_le {t : ℕ} {cap : Fin t → ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {x y : SPMTuple cap} (h : lexLe k₂ x y) : lexLe k₁ x y := by
  rcases h with ⟨j, _, heq, hlt⟩ | hall
  · by_cases hjk : j.1 < k₁
    · exact Or.inl ⟨j, hjk, heq, hlt⟩
    · exact Or.inr fun i hi => heq i (by omega)
  · exact Or.inr fun i hi => hall i (lt_of_lt_of_le hi hk)

private theorem lexLt_trans {t : ℕ} {cap : Fin t → ℕ} {k : ℕ} {x y z : SPMTuple cap}
    (h1 : lexLt k x y) (h2 : lexLt k y z) : lexLt k x z := by
  obtain ⟨j₁, hj₁, heq₁, hlt₁⟩ := h1
  obtain ⟨j₂, hj₂, heq₂, hlt₂⟩ := h2
  rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
  · refine ⟨j₁, hj₁, fun i hi => (heq₁ i hi).trans (heq₂ i (by omega)), ?_⟩
    rw [← heq₂ j₁ hlt]; exact hlt₁
  · have hj : j₁ = j₂ := Fin.ext heq
    subst hj
    exact ⟨j₁, hj₁, fun i hi => (heq₁ i hi).trans (heq₂ i hi), lt_trans hlt₁ hlt₂⟩
  · refine ⟨j₂, hj₂, fun i hi => (heq₁ i (by omega)).trans (heq₂ i hi), ?_⟩
    rw [heq₁ j₂ hgt]; exact hlt₂

private theorem lexLe_trans {t : ℕ} {cap : Fin t → ℕ} {k : ℕ} {x y z : SPMTuple cap}
    (h1 : lexLe k x y) (h2 : lexLe k y z) : lexLe k x z := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (lexLt_trans h1 h2)
  · obtain ⟨j, hj, heq, hlt⟩ := h1
    exact Or.inl ⟨j, hj, fun i hi => (heq i hi).trans (h2 i (by omega)), h2 j hj ▸ hlt⟩
  · obtain ⟨j, hj, heq, hlt⟩ := h2
    exact Or.inl ⟨j, hj, fun i hi => (h1 i (by omega)).trans (heq i hi), (h1 j hj).symm ▸ hlt⟩
  · exact Or.inr fun i hi => (h1 i hi).trans (h2 i hi)

private theorem lexLt_of_lexLe_of_lexLt {t : ℕ} {cap : Fin t → ℕ} {k : ℕ} {x y z : SPMTuple cap}
    (h1 : lexLe k x y) (h2 : lexLt k y z) : lexLt k x z := by
  rcases h1 with h1 | h1
  · exact lexLt_trans h1 h2
  · obtain ⟨j, hj, heq, hlt⟩ := h2
    exact ⟨j, hj, fun i hi => (h1 i (by omega)).trans (heq i hi), (h1 j hj).symm ▸ hlt⟩

theorem tupleRank_lt_iff_lexLt : ∀ {t : ℕ} (cap : Fin t → ℕ) (x y : SPMTuple cap),
    tupleRank cap x < tupleRank cap y ↔ lexLt t x y
  | 0, _, _, _ => by
    simp only [tupleRank, lt_self_iff_false, false_iff, lexLt]
    rintro ⟨j, _⟩; exact Fin.elim0 j
  | t + 1, cap, x, y => by
    have hrx := tupleRank_lt (fun j => cap j.succ) (fun j => x j.succ)
    have hry := tupleRank_lt (fun j => cap j.succ) (fun j => y j.succ)
    have hih := tupleRank_lt_iff_lexLt (fun j => cap j.succ) (fun j => x j.succ) (fun j => y j.succ)
    set M := tupleMax (fun j => cap j.succ)
    constructor
    · intro hlt
      simp only [tupleRank] at hlt
      rcases lt_trichotomy (x 0).1 (y 0).1 with h0 | h0 | h0
      · exact ⟨0, Nat.zero_lt_succ t, fun i hi => by simp at hi, h0⟩
      · rw [h0] at hlt
        have htail : tupleRank (fun j => cap j.succ) (fun j => x j.succ) <
            tupleRank (fun j => cap j.succ) (fun j => y j.succ) := by omega
        obtain ⟨j, _, heq, hltj⟩ := hih.mp htail
        refine ⟨j.succ, j.succ.2, fun i hi => ?_, hltj⟩
        cases i using Fin.cases with
        | zero => exact h0
        | succ i' => exact heq i' (by simpa using hi)
      · have hge : ((y 0).1 + 1) * M ≤ (x 0).1 * M := Nat.mul_le_mul_right M h0
        nlinarith
    · rintro ⟨j, _, heq, hltj⟩
      simp only [tupleRank]
      cases j using Fin.cases with
      | zero =>
        have hle : ((x 0).1 + 1) * M ≤ (y 0).1 * M := Nat.mul_le_mul_right M hltj
        nlinarith
      | succ j' =>
        have h0 : (x 0).1 = (y 0).1 := heq 0 (Nat.zero_lt_succ j'.1)
        rw [h0]
        have htail : lexLt t (fun j => x j.succ) (fun j => y j.succ) :=
          ⟨j', j'.2, fun i hi => heq i.succ (Nat.succ_lt_succ hi), hltj⟩
        exact Nat.add_lt_add_left (hih.mpr htail) _

theorem tupleRank_inj {t : ℕ} {cap : Fin t → ℕ} {x y : SPMTuple cap}
    (h : tupleRank cap x = tupleRank cap y) : x = y := by
  funext j
  apply Fin.ext
  by_contra hne
  have hlex : lexLt t x y ∨ lexLt t y x := by
    let S := Finset.univ.filter fun i : Fin t => (x i).1 ≠ (y i).1
    have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
    let i₀ := S.min' hSne
    have hi₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hmin : ∀ i : Fin t, i.1 < i₀.1 → (x i).1 = (y i).1 := fun i hi => by
      by_contra hnei
      have := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnei⟩)
      exact Nat.not_le_of_lt hi this
    rcases lt_or_gt_of_ne hi₀_mem.2 with hlt | hgt
    · exact Or.inl ⟨i₀, i₀.2, hmin, hlt⟩
    · exact Or.inr ⟨i₀, i₀.2, fun i hi => (hmin i hi).symm, hgt⟩
  rcases hlex with h1 | h2
  · exact Nat.lt_irrefl _ (h ▸ (tupleRank_lt_iff_lexLt cap x y).mpr h1)
  · exact Nat.lt_irrefl _ (h ▸ (tupleRank_lt_iff_lexLt cap y x).mpr h2)

/-- Progress-measure value: either a finite bounded tuple `.val x` or `.top` (`⊤`). -/
inductive SPMVal {t : ℕ} (cap : Fin t → ℕ) where
  | val : SPMTuple cap → SPMVal cap
  | top : SPMVal cap

namespace SPMVal

/-- Zero tuple `⊥`. -/
@[expose] def zero {t : ℕ} {cap : Fin t → ℕ} : SPMVal cap :=
  .val fun _ => ⟨0, Nat.succ_pos _⟩

/-- Mixed-radix rank of an `SPMVal`, with `.top` mapped to `tupleMax cap`. -/
@[expose] def rank {t : ℕ} {cap : Fin t → ℕ} : SPMVal cap → ℕ
  | .val x => tupleRank cap x
  | .top => tupleMax cap

@[simp] theorem rank_val {t : ℕ} {cap : Fin t → ℕ} (x : SPMTuple cap) :
    (SPMVal.val x).rank = tupleRank cap x := rfl

@[simp] theorem rank_top {t : ℕ} {cap : Fin t → ℕ} :
    (SPMVal.top (cap := cap)).rank = tupleMax cap := rfl

theorem rank_le {t : ℕ} {cap : Fin t → ℕ} (a : SPMVal cap) : a.rank ≤ tupleMax cap := by
  cases a with
  | val x => exact Nat.le_of_lt (tupleRank_lt cap x)
  | top => exact le_rfl

theorem rank_lt_of_ne_top {t : ℕ} {cap : Fin t → ℕ} {a : SPMVal cap} (h : a ≠ .top) :
    a.rank < tupleMax cap := by
  cases a with
  | val x => exact tupleRank_lt cap x
  | top => exact absurd rfl h

theorem rank_eq_max_iff {t : ℕ} {cap : Fin t → ℕ} {a : SPMVal cap} :
    a.rank = tupleMax cap ↔ a = .top := by
  cases a with
  | val x =>
    have hlt := tupleRank_lt cap x
    simp [rank, Nat.ne_of_lt hlt]
  | top => simp [rank]

theorem rank_inj {t : ℕ} {cap : Fin t → ℕ} {a b : SPMVal cap} (h : a.rank = b.rank) : a = b := by
  cases a with
  | top => exact (rank_eq_max_iff.mp h.symm).symm
  | val x =>
    cases b with
    | top => exact absurd (rank_eq_max_iff.mp h) (by simp)
    | val y => exact congrArg SPMVal.val (tupleRank_inj h)

theorem rank_zero {t : ℕ} {cap : Fin t → ℕ} : (SPMVal.zero (cap := cap)).rank = 0 := by
  have h : ∀ {n : ℕ} (c : Fin n → ℕ), tupleRank c (fun _ => ⟨0, Nat.succ_pos _⟩) = 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ihm =>
      intro c
      rw [tupleRank]
      simp only [zero_mul, zero_add]
      exact ihm (fun j => c j.succ)
  exact h cap

instance {t : ℕ} {cap : Fin t → ℕ} : DecidableEq (SPMVal cap) := fun a b =>
  if h : a.rank = b.rank then isTrue (rank_inj h) else isFalse fun heq => h (congrArg rank heq)

instance {t : ℕ} {cap : Fin t → ℕ} : LinearOrder (SPMVal cap) where
  le a b := a.rank ≤ b.rank
  lt a b := a.rank < b.rank
  le_refl _ := le_refl _
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := rank_inj (le_antisymm h1 h2)
  le_total _ _ := le_total _ _
  toDecidableLE a b := inferInstanceAs (Decidable (a.rank ≤ b.rank))
  toDecidableLT a b := inferInstanceAs (Decidable (a.rank < b.rank))
  toDecidableEq := inferInstance

theorem le_iff_rank_le {t : ℕ} {cap : Fin t → ℕ} {a b : SPMVal cap} :
    a ≤ b ↔ a.rank ≤ b.rank := Iff.rfl

theorem lt_iff_rank_lt {t : ℕ} {cap : Fin t → ℕ} {a b : SPMVal cap} :
    a < b ↔ a.rank < b.rank := Iff.rfl

theorem le_top {t : ℕ} {cap : Fin t → ℕ} (a : SPMVal cap) : a ≤ .top :=
  rank_le a

theorem zero_le {t : ℕ} {cap : Fin t → ℕ} (a : SPMVal cap) : SPMVal.zero ≤ a := by
  rw [le_iff_rank_le, rank_zero]; exact Nat.zero_le _

theorem lt_top_iff {t : ℕ} {cap : Fin t → ℕ} {a : SPMVal cap} : a < .top ↔ a ≠ .top := by
  constructor
  · intro h heq; subst heq; exact lt_irrefl _ h
  · intro h; exact rank_lt_of_ne_top h

theorem val_lt_val_iff {t : ℕ} {cap : Fin t → ℕ} {x y : SPMTuple cap} :
    SPMVal.val x < SPMVal.val y ↔ lexLt t x y :=
  tupleRank_lt_iff_lexLt cap x y

theorem val_le_val_iff {t : ℕ} {cap : Fin t → ℕ} {x y : SPMTuple cap} :
    SPMVal.val x ≤ SPMVal.val y ↔ lexLe t x y := by
  rw [le_iff_lt_or_eq, val_lt_val_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · cases h; exact Or.inr fun _ _ => rfl
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (congrArg SPMVal.val (funext fun j => Fin.ext (h j j.2)))

end SPMVal

/-! ### Odd-Priority Prefix Index, `ProgRel`, and Least-Progress Operator `prog` -/

/-- Number of odd priorities in `odds` that are `≥ p`. When `odds` is strictly decreasing, this
equals the prefix length `{ j | j.1 < oddIdx odds p }` of coordinates with priority `≥ p`. -/
@[expose] def oddIdx {t : ℕ} (odds : Fin t → ℕ) (p : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin t => p ≤ odds j).card

theorem oddIdx_eq_card {t : ℕ} (odds : Fin t → ℕ) (p : ℕ) :
    oddIdx odds p = (Finset.univ.filter fun j : Fin t => p ≤ odds j).card := rfl

theorem oddIdx_le {t : ℕ} (odds : Fin t → ℕ) (p : ℕ) : oddIdx odds p ≤ t := by
  simpa [oddIdx] using Finset.card_le_univ (Finset.univ.filter fun j : Fin t => p ≤ odds j)

theorem oddIdx_anti {t : ℕ} (odds : Fin t → ℕ) {p q : ℕ} (h : q ≤ p) :
    oddIdx odds p ≤ oddIdx odds q :=
  Finset.card_le_card fun _ hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact h.trans hj

theorem lt_oddIdx_iff {t : ℕ} {odds : Fin t → ℕ} (hanti : StrictAnti odds) (p : ℕ) (j : Fin t) :
    j.1 < oddIdx odds p ↔ p ≤ odds j := by
  set S := Finset.univ.filter fun i : Fin t => p ≤ odds i
  have hdown : ∀ a b : Fin t, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hb
    · exact hb.trans (Nat.le_of_lt (hanti hlt))
  have hS_eq : S = Finset.univ.filter fun i : Fin t => i.1 < S.card := by
    by_cases hempty : S = ∅
    · simp [hempty]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      let m := S.max' hne
      have hm_lt : m.1 < t := m.2
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      have hsub : S = Finset.univ.filter fun i : Fin t => i.1 ≤ m.1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hi => Finset.le_max' S i hi, fun hi => hdown i m hi hm_mem⟩
      have hcard : S.card = m.1 + 1 := by
        rw [hsub]
        have hbij : (Finset.univ.filter fun i : Fin t => i.1 ≤ m.1).card =
            (Finset.range (m.1 + 1)).card := by
          refine Finset.card_bij (fun i _ => i.1) (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext h) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
          · intro b hb
            have hlt : b < m.1 + 1 := Finset.mem_range.mp hb
            refine ⟨⟨b, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hbij, Finset.card_range]
      rw [hcard, hsub]
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hmem : j ∈ S ↔ j.1 < S.card := by
    conv_lhs => rw [hS_eq]
    simp
  simpa only [S, oddIdx, Finset.mem_filter, Finset.mem_univ, true_and] using hmem.symm

/-- Progress relation at priority `p`: `ProgRel odds cap p a b` means `a` makes valid progress over
successor measure `b` at a vertex of priority `p`. -/
@[expose] def ProgRel {t : ℕ} (odds cap : Fin t → ℕ) (p : ℕ) : SPMVal cap → SPMVal cap → Prop
  | .top, _ => True
  | .val _, .top => False
  | .val x, .val y =>
      if Even p then lexLe (oddIdx odds p) y x else lexLt (oddIdx odds p) y x

@[simp] theorem progRel_top {t : ℕ} (odds cap : Fin t → ℕ) (p : ℕ) (b : SPMVal cap) :
    ProgRel odds cap p .top b := trivial
@[simp] theorem progRel_val_top {t : ℕ} (odds cap : Fin t → ℕ) (p : ℕ) (x : SPMTuple cap) :
    ¬ ProgRel odds cap p (.val x) .top := id
theorem progRel_val_val {t : ℕ} (odds cap : Fin t → ℕ) (p : ℕ) (x y : SPMTuple cap) :
    ProgRel odds cap p (.val x) (.val y) ↔
      if Even p then lexLe (oddIdx odds p) y x else lexLt (oddIdx odds p) y x := Iff.rfl

/-- Truncate tuple `y` to its first `k` coordinates (setting coordinates `≥ k` to `0`). -/
@[expose] def truncEven {t : ℕ} {cap : Fin t → ℕ} (k : ℕ) (y : SPMTuple cap) : SPMVal cap :=
  .val fun j => if j.1 < k then y j else ⟨0, Nat.succ_pos _⟩

/-- Least tuple strictly greater than `y` on the first `k` coordinates (or `.top` if none). -/
@[expose] def truncOdd {t : ℕ} {cap : Fin t → ℕ} (k : ℕ) (y : SPMTuple cap) : SPMVal cap :=
  let S := Finset.univ.filter fun j : Fin t => j.1 < k ∧ (y j).1 < cap j
  if hne : S.Nonempty then
    let jstar := S.max' hne
    .val fun i =>
      if i.1 < jstar.1 then y i
      else if hi : i = jstar then
        ⟨(y jstar).1 + 1,
          by rw [hi]; exact Nat.succ_lt_succ ((Finset.mem_filter.mp (Finset.max'_mem S hne)).2.2)⟩
      else ⟨0, Nat.succ_pos _⟩
  else .top

/-- Least progress-measure value `a` satisfying `ProgRel odds cap p a b`. -/
@[expose] def prog {t : ℕ} (odds cap : Fin t → ℕ) (p : ℕ) : SPMVal cap → SPMVal cap
  | .top => .top
  | .val y => if Even p then truncEven (oddIdx odds p) y else truncOdd (oddIdx odds p) y

@[simp] theorem prog_top {t : ℕ} (odds cap : Fin t → ℕ) (p : ℕ) :
    prog odds cap p .top = .top := rfl
theorem prog_val {t : ℕ} (odds cap : Fin t → ℕ) (p : ℕ) (y : SPMTuple cap) :
    prog odds cap p (.val y) =
      if Even p then truncEven (oddIdx odds p) y else truncOdd (oddIdx odds p) y := rfl

theorem truncEven_le_iff {t : ℕ} {cap : Fin t → ℕ} (k : ℕ) (y x : SPMTuple cap) :
    truncEven k y ≤ .val x ↔ lexLe k y x := by
  rw [truncEven, SPMVal.val_le_val_iff]
  constructor
  · rintro (⟨j, _, heq, hlt⟩ | hall)
    · by_cases hjk : j.1 < k
      · refine Or.inl ⟨j, hjk, fun i hi => ?_, by simpa [hjk] using hlt⟩
        have hi' : i.1 < k := by omega
        simpa [hi'] using heq i hi
      · exact Or.inr fun i hi => by
          have : i.1 < j.1 := by omega
          simpa [hi] using heq i this
    · exact Or.inr fun i hi => by simpa [hi] using hall i i.2
  · rintro (⟨j, hjk, heq, hlt⟩ | hall)
    · refine Or.inl ⟨j, j.2, fun i hi => ?_, by simpa [hjk] using hlt⟩
      have hi' : i.1 < k := by omega
      simpa [hi'] using heq i hi
    · by_cases hall_t : ∀ i : Fin t, (if i.1 < k then (y i).1 else 0) = (x i).1
      · exact Or.inr fun i _ => by simpa [apply_ite Fin.val] using hall_t i
      · push Not at hall_t
        let S := Finset.univ.filter fun i : Fin t => (if i.1 < k then (y i).1 else 0) ≠ (x i).1
        have hSne : S.Nonempty :=
          let ⟨i, hi⟩ := hall_t; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        set i₀ := S.min' hSne
        have hi₀_ne : (if i₀.1 < k then (y i₀).1 else 0) ≠ (x i₀).1 :=
          (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
        have hi₀_ge : k ≤ i₀.1 := by
          by_contra hlt
          have hlt' : i₀.1 < k := by omega
          exact hi₀_ne (by simp [hlt', hall i₀ hlt'])
        have hmin : ∀ i : Fin t, i.1 < i₀.1 →
            (if i.1 < k then y i else ⟨0, Nat.succ_pos _⟩).1 = (x i).1 := fun i hi => by
          by_contra hnei
          have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [apply_ite Fin.val] using hnei⟩
          exact Nat.not_le_of_lt hi (Finset.min'_le S i hmem)
        refine Or.inl ⟨i₀, i₀.2, hmin, ?_⟩
        have hnotlt : ¬ i₀.1 < k := by omega
        have h0ne : (0 : ℕ) ≠ (x i₀).1 := by simpa [hnotlt] using hi₀_ne
        simp only [hnotlt, ↓reduceIte]
        omega

theorem truncOdd_le_iff {t : ℕ} {cap : Fin t → ℕ} (k : ℕ) (y x : SPMTuple cap) :
    truncOdd k y ≤ .val x ↔ lexLt k y x := by
  set S := Finset.univ.filter fun j : Fin t => j.1 < k ∧ (y j).1 < cap j
  by_cases hne : S.Nonempty
  · have htr : truncOdd k y =
        .val fun i =>
          if i.1 < (S.max' hne).1 then y i
          else if hi : i = S.max' hne then
            ⟨(y (S.max' hne)).1 + 1,
              by
                rw [hi]
                exact Nat.succ_lt_succ ((Finset.mem_filter.mp (Finset.max'_mem S hne)).2.2)⟩
          else ⟨0, Nat.succ_pos _⟩ := by
      dsimp only [truncOdd]
      split_ifs with h
      · rfl
      · exact absurd hne h
    rw [htr]
    set jstar := S.max' hne
    have hjs_spec := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hjs_max : ∀ i : Fin t, jstar.1 < i.1 → i.1 < k → (y i).1 = cap i := by
      intro i hi1 hi2
      have hle : (y i).1 ≤ cap i := Nat.lt_succ_iff.mp (y i).2
      by_contra hne_cap
      have hlt : (y i).1 < cap i := lt_of_le_of_ne hle hne_cap
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2, hlt⟩
      exact Nat.not_le_of_lt hi1 (Finset.le_max' S i hmem)
    let z : SPMTuple cap := fun i =>
      if i.1 < jstar.1 then y i
      else if hi : i = jstar then
        ⟨(y jstar).1 + 1, by rw [hi]; exact Nat.succ_lt_succ hjs_spec.2⟩
      else ⟨0, Nat.succ_pos _⟩
    have hz_lt : ∀ i : Fin t, i.1 < jstar.1 → (z i).1 = (y i).1 := fun i hi => by
      simp only [z, hi, ↓reduceIte]
    have hz_eq : (z jstar).1 = (y jstar).1 + 1 := by
      simp only [z, lt_irrefl, ↓reduceIte, ↓reduceDIte]
    change SPMVal.val z ≤ SPMVal.val x ↔ lexLt k y x
    rw [SPMVal.val_le_val_iff]
    constructor
    · rintro (⟨j, _, heq, hlt⟩ | hall)
      · rcases lt_trichotomy j.1 jstar.1 with hlt_js | heq_js | hgt_js
        · refine ⟨j, by omega, fun i hi => ?_, by rwa [← hz_lt j hlt_js]⟩
          have hi' : i.1 < jstar.1 := by omega
          rw [← hz_lt i hi']; exact heq i hi
        · have hj : j = jstar := Fin.ext heq_js
          subst hj
          refine ⟨jstar, hjs_spec.1, fun i hi => by rw [← hz_lt i hi]; exact heq i hi, ?_⟩
          rw [hz_eq] at hlt; omega
        · refine ⟨jstar, hjs_spec.1, fun i hi => by rw [← hz_lt i hi]; exact heq i (by omega), ?_⟩
          have heq_js' := heq jstar hgt_js
          rw [hz_eq] at heq_js'; omega
      · refine ⟨jstar, hjs_spec.1, fun i hi => by rw [← hz_lt i hi]; exact hall i i.2, ?_⟩
        have heq_js' := hall jstar jstar.2
        rw [hz_eq] at heq_js'; omega
    · rintro ⟨j, hjk, heq, hlt⟩
      have hj_le : j.1 ≤ jstar.1 := by
        by_contra hgt
        have hcap := hjs_max j (by omega) hjk
        have hxle : (x j).1 ≤ cap j := Nat.lt_succ_iff.mp (x j).2
        omega
      rcases lt_or_eq_of_le hj_le with hlt_js | heq_js
      · refine Or.inl ⟨j, j.2, fun i hi => ?_, by rw [hz_lt j hlt_js]; exact hlt⟩
        have hi' : i.1 < jstar.1 := by omega
        rw [hz_lt i hi']; exact heq i hi
      · have hj : j = jstar := Fin.ext heq_js
        subst hj
        by_cases hstrict : (y jstar).1 + 1 < (x jstar).1
        · exact Or.inl ⟨jstar, jstar.2, fun i hi => by rw [hz_lt i hi]; exact heq i hi,
            by rw [hz_eq]; exact hstrict⟩
        · have hsucc : (y jstar).1 + 1 = (x jstar).1 := by omega
          by_cases hall_t : ∀ i : Fin t, (z i).1 = (x i).1
          · exact Or.inr fun i _ => hall_t i
          · push Not at hall_t
            let T := Finset.univ.filter fun i : Fin t => (z i).1 ≠ (x i).1
            have hTne : T.Nonempty :=
              let ⟨i, hi⟩ := hall_t; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
            set i₀ := T.min' hTne
            have hi₀_ne : (z i₀).1 ≠ (x i₀).1 :=
              (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
            have hi₀_gt : jstar.1 < i₀.1 := by
              by_contra hle
              rcases lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt' | heq'
              · exact hi₀_ne (by rw [hz_lt i₀ hlt']; exact heq i₀ hlt')
              · have hi : i₀ = jstar := Fin.ext heq'
                rw [hi, hz_eq] at hi₀_ne
                exact hi₀_ne hsucc
            have hmin : ∀ i : Fin t, i.1 < i₀.1 → (z i).1 = (x i).1 := fun i hi => by
              by_contra hnei
              exact Nat.not_le_of_lt hi
                (Finset.min'_le T i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnei⟩))
            refine Or.inl ⟨i₀, i₀.2, hmin, ?_⟩
            have hz0 : (z i₀).1 = 0 := by
              have h1 : ¬ i₀.1 < jstar.1 := by omega
              have h2 : i₀ ≠ jstar := fun h => by rw [h] at hi₀_gt; exact lt_irrefl _ hi₀_gt
              simp only [z, h1, h2, ↓reduceIte, ↓reduceDIte]
            rw [hz0] at hi₀_ne ⊢; omega
  · have htr : truncOdd k y = .top := by
      dsimp only [truncOdd]
      split_ifs with h
      · exact absurd h hne
      · rfl
    rw [htr]
    constructor
    · intro hle
      have hlt := SPMVal.rank_lt_of_ne_top (a := SPMVal.val x) (by simp)
      rw [SPMVal.le_iff_rank_le] at hle
      change tupleMax cap ≤ (SPMVal.val x).rank at hle
      omega
    · rintro ⟨j, hjk, _, hlt⟩
      have hcap : (y j).1 < cap j := lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp (x j).2)
      exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hcap⟩⟩ hne

theorem prog_le_iff {t : ℕ} (odds cap : Fin t → ℕ) (p : ℕ) (a b : SPMVal cap) :
    prog odds cap p b ≤ a ↔ ProgRel odds cap p a b := by
  cases a with
  | top =>
    simp [ProgRel, SPMVal.le_top]
  | val x =>
    cases b with
    | top =>
      simp only [prog, ProgRel, iff_false]
      intro hle
      have hlt := SPMVal.rank_lt_of_ne_top (a := SPMVal.val x) (by simp)
      rw [SPMVal.le_iff_rank_le] at hle
      change tupleMax cap ≤ (SPMVal.val x).rank at hle
      omega
    | val y =>
      simp only [prog, ProgRel]
      split_ifs
      · exact truncEven_le_iff (oddIdx odds p) y x
      · exact truncOdd_le_iff (oddIdx odds p) y x

theorem prog_mono {t : ℕ} (odds cap : Fin t → ℕ) (p : ℕ) {b₁ b₂ : SPMVal cap} (h : b₁ ≤ b₂) :
    prog odds cap p b₁ ≤ prog odds cap p b₂ := by
  rw [prog_le_iff]
  have h2 : ProgRel odds cap p (prog odds cap p b₂) b₂ := (prog_le_iff odds cap p _ b₂).mp le_rfl
  cases hres : prog odds cap p b₂ with
  | top => trivial
  | val x =>
    cases b₁ with
    | top =>
      have : b₂ = .top := le_antisymm (SPMVal.le_top b₂) h
      subst this; rw [hres] at h2; exact h2
    | val y₁ =>
      cases b₂ with
      | top => rw [hres] at h2; exact False.elim h2
      | val y₂ =>
        rw [hres] at h2
        have hlex : lexLe t y₁ y₂ := SPMVal.val_le_val_iff.mp h
        have hlex_k : lexLe (oddIdx odds p) y₁ y₂ := lexLt_anti_le (oddIdx_le odds p) hlex
        simp only [ProgRel] at h2 ⊢
        split_ifs at h2 ⊢
        · exact lexLe_trans hlex_k h2
        · exact lexLt_of_lexLe_of_lexLt hlex_k h2

/-! ### Lifting Operator, Soundness, and Completeness -/

/-- One-vertex lifting operator `liftAt G odds cap ρ v` (`min` for Player 0, `max` for Player 1). -/
@[expose] def liftAt {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (ρ : Fin N → SPMVal cap) (v : Fin N) : SPMVal cap :=
  match G.owner v with
  | .zero =>
      (G.adj v).foldl (fun acc w => min acc (prog odds cap (G.prio v) (ρ w))) .top
  | .one =>
      (G.adj v).foldl (fun acc w => max acc (prog odds cap (G.prio v) (ρ w))) SPMVal.zero

theorem liftAt_eq_of_zero {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (ρ : Fin N → SPMVal cap) {v : Fin N} (ho : G.owner v = .zero) :
    liftAt G odds cap ρ v =
      (G.adj v).foldl (fun acc w => min acc (prog odds cap (G.prio v) (ρ w))) .top := by
  simp [liftAt, ho]

theorem liftAt_eq_of_one {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (ρ : Fin N → SPMVal cap) {v : Fin N} (ho : G.owner v = .one) :
    liftAt G odds cap ρ v =
      (G.adj v).foldl (fun acc w => max acc (prog odds cap (G.prio v) (ρ w))) SPMVal.zero := by
  simp [liftAt, ho]

private theorem foldl_min_le_iff {α β : Type*} [LinearOrder β] (f : α → β) :
    ∀ (l : List α) (init a : β),
      l.foldl (fun acc w => min acc (f w)) init ≤ a ↔ init ≤ a ∨ ∃ w ∈ l, f w ≤ a
  | [], init, a => by simp
  | x :: xs, init, a => by
    rw [List.foldl_cons, foldl_min_le_iff f xs (min init (f x)) a, min_le_iff]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

private theorem foldl_max_le_iff {α β : Type*} [LinearOrder β] (f : α → β) :
    ∀ (l : List α) (init a : β),
      l.foldl (fun acc w => max acc (f w)) init ≤ a ↔ init ≤ a ∧ ∀ w ∈ l, f w ≤ a
  | [], init, a => by simp
  | x :: xs, init, a => by
    rw [List.foldl_cons, foldl_max_le_iff f xs (max init (f x)) a, max_le_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

theorem liftAt_le_iff_of_zero {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (ρ : Fin N → SPMVal cap) {v : Fin N} (ho : G.owner v = .zero) {a : SPMVal cap}
    (ha : a ≠ .top) :
    liftAt G odds cap ρ v ≤ a ↔ ∃ w ∈ G.adj v, ProgRel odds cap (G.prio v) a (ρ w) := by
  simp only [liftAt, ho, foldl_min_le_iff]
  have hnt : ¬ (SPMVal.top (cap := cap) ≤ a) := fun h =>
    ha (le_antisymm (SPMVal.le_top a) h)
  simp only [hnt, false_or, prog_le_iff]

theorem liftAt_le_iff_of_one {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    (ρ : Fin N → SPMVal cap) {v : Fin N} (ho : G.owner v = .one) (a : SPMVal cap) :
    liftAt G odds cap ρ v ≤ a ↔ ∀ w ∈ G.adj v, ProgRel odds cap (G.prio v) a (ρ w) := by
  simp only [liftAt, ho, foldl_max_le_iff, SPMVal.zero_le, true_and, prog_le_iff]

theorem liftAt_mono {N t : ℕ} (G : FinParityGame N) (odds cap : Fin t → ℕ)
    {ρ₁ ρ₂ : Fin N → SPMVal cap} (h : ∀ v, ρ₁ v ≤ ρ₂ v) (v : Fin N) :
    liftAt G odds cap ρ₁ v ≤ liftAt G odds cap ρ₂ v := by
  cases ho : G.owner v with
  | zero =>
    by_cases htop : liftAt G odds cap ρ₂ v = .top
    · rw [htop]; exact SPMVal.le_top _
    · rw [liftAt_le_iff_of_zero G odds cap ρ₁ ho htop]
      obtain ⟨w, hw, hprog⟩ := (liftAt_le_iff_of_zero G odds cap ρ₂ ho htop).mp le_rfl
      refine ⟨w, hw, (prog_le_iff odds cap (G.prio v) _ _).mp ?_⟩
      exact (prog_mono odds cap (G.prio v) (h w)).trans
        ((prog_le_iff odds cap (G.prio v) _ _).mpr hprog)
  | one =>
    rw [liftAt_le_iff_of_one G odds cap ρ₁ ho]
    have h2 := (liftAt_le_iff_of_one G odds cap ρ₂ ho _).mp le_rfl
    intro w hw
    exact (prog_le_iff odds cap (G.prio v) _ _).mp
      ((prog_mono odds cap (G.prio v) (h w)).trans
        ((prog_le_iff odds cap (G.prio v) _ _).mpr (h2 w hw)))

/-- **Soundness of Small Progress Measures** (Jurdziński 2000):
Any prefixpoint `ρ` (`∀ v, liftAt G odds cap ρ v ≤ ρ v`) certifies that Player 0 wins from every
vertex `v` with `ρ v ≠ .top`. -/
theorem spm_sound {N t : ℕ} (G : FinParityGame N) {odds cap : Fin t → ℕ}
    (ρ : Fin N → SPMVal cap)
    (hpre : ∀ v, liftAt G odds cap ρ v ≤ ρ v) {v₀ : Fin N} (hv₀ : ρ v₀ ≠ .top) :
    PlayerWinsOn G.toParityGame.toGame .zero {v₀} := by
  classical
  have hex : ∀ v, G.owner v = .zero → ρ v ≠ .top →
      ∃ w ∈ G.adj v, ProgRel odds cap (G.prio v) (ρ v) (ρ w) := fun v ho hnt =>
    (liftAt_le_iff_of_zero G odds cap ρ ho hnt).mp (hpre v)
  let m : MemorylessStrategy (Fin N) := fun v =>
    if h : G.owner v = .zero ∧ ρ v ≠ .top then some (hex v h.1 h.2).choose else none
  have hm_step : ∀ u w, G.toParityGame.arena.edge u w →
      (G.owner u = .zero → m u = some w) → ρ u ≠ .top →
      ρ w ≠ .top ∧ ProgRel odds cap (G.prio u) (ρ u) (ρ w) := by
    intro u w he hconf hu
    have hprog : ProgRel odds cap (G.prio u) (ρ u) (ρ w) := by
      cases ho : G.owner u with
      | zero =>
        have hmu := hconf ho
        dsimp only [m] at hmu
        split_ifs at hmu with hc
        injection hmu with hmu
        rw [← hmu]; exact (hex u ho hu).choose_spec.2
      | one =>
        exact (liftAt_le_iff_of_one G odds cap ρ ho (ρ u)).mp (hpre u) w he
    have hw : ρ w ≠ .top := by
      intro hwtop
      cases hru : ρ u with
      | top => exact hu hru
      | val x => rw [hru, hwtop] at hprog; exact hprog
    exact ⟨hw, hprog⟩
  refine playerWinsOn_of_memoryless ⟨m, ?_, ?_⟩
  · intro hist v hp ho _
    have hne_all : ∀ i (hi : i < (hist ++ [v]).length), ρ ((hist ++ [v])[i]'hi) ≠ .top := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h0 : (hist ++ [v])[0]'hi = v₀ := hp.1
        rw [h0]; exact hv₀
      | succ k ihk =>
        intro hi
        have hk := ihk (by omega)
        exact (hm_step _ _ (hp.2.1 k hi) (fun hok => hp.2.2 k hi hok) hk).1
    have hv_nt : ρ v ≠ .top := by
      have := hne_all hist.length (by simp); simpa using this
    refine ⟨(hex v ho hv_nt).choose, ?_, (hex v ho hv_nt).choose_spec.1⟩
    simp only [MemorylessStrategy.toStrategy_apply, m]
    split_ifs with hc
    · rfl
    · exact absurd ⟨ho, hv_nt⟩ hc
  · intro π hst hc
    cases π with
    | finite verts hne hstep hdead =>
      have hne_all : ∀ i (hi : i < verts.length), ρ (verts[i]'hi) ≠ .top := by
        intro i
        induction i with
        | zero =>
          intro hi
          have h0 : verts.head hne = v₀ := hst
          rw [← List.head_eq_getElem_zero hne, h0]; exact hv₀
        | succ k ihk =>
          intro hi
          have hk := ihk (by omega)
          exact (hm_step _ _ (hstep k hi) (fun hok => hc k hi hok) hk).1
      have hlast_nt : ρ (verts.getLast hne) ≠ .top := by
        rw [List.getLast_eq_getElem]; exact hne_all _ _
      change G.owner (verts.getLast hne) = .one
      cases ho : G.owner (verts.getLast hne) with
      | one => rfl
      | zero =>
        obtain ⟨w, hw, _⟩ := hex (verts.getLast hne) ho hlast_nt
        exact absurd hw (hdead w)
    | infinite seq hstep =>
      have hne_all : ∀ i, ρ (seq i) ≠ .top := by
        intro i
        induction i with
        | zero =>
          have h0 : seq 0 = v₀ := hst
          rw [h0]; exact hv₀
        | succ k ihk => exact (hm_step _ _ (hstep k) (fun hok => hc k hok) ihk).1
      have hprog_all : ∀ i, ProgRel odds cap (G.prio (seq i)) (ρ (seq i)) (ρ (seq (i + 1))) :=
        fun i => (hm_step _ _ (hstep i) (fun hok => hc i hok) (hne_all i)).2
      by_contra hnotwin
      obtain ⟨p, hp_odd, hfreq, hev⟩ :=
        (not_mem_maxParityWin_iff_of_bdd G.prio_le_maxPrio seq).mp hnotwin
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
      let k := oddIdx odds p
      let tup : ℕ → SPMTuple cap := fun i =>
        match ρ (seq i) with
        | .val x => x
        | .top => fun _ => ⟨0, Nat.succ_pos _⟩
      have hval_eq : ∀ i, ρ (seq i) = .val (tup i) := fun i => by
        dsimp only [tup]
        cases h : ρ (seq i) with
        | val x => rfl
        | top => exact absurd h (hne_all i)
      let f : ℕ → ℕ := fun i => (truncEven k (tup (N₀ + i))).rank
      have hanti_f : ∀ i, f (i + 1) ≤ f i := by
        intro i
        have hpr := hprog_all (N₀ + i)
        rw [hval_eq (N₀ + i), hval_eq (N₀ + i + 1), Nat.add_assoc] at hpr
        have hk_le : k ≤ oddIdx odds (G.prio (seq (N₀ + i))) :=
          oddIdx_anti odds (hN₀ (N₀ + i) (by omega))
        have hlex : lexLe k (tup (N₀ + (i + 1))) (tup (N₀ + i)) := by
          have h1 : lexLe (oddIdx odds (G.prio (seq (N₀ + i))))
              (tup (N₀ + (i + 1))) (tup (N₀ + i)) := by
            simp only [ProgRel] at hpr
            split_ifs at hpr
            · exact hpr
            · exact Or.inl hpr
          exact lexLt_anti_le hk_le h1
        have hte : truncEven k (tup (N₀ + (i + 1))) ≤ truncEven k (tup (N₀ + i)) := by
          change truncEven k (tup (N₀ + (i + 1))) ≤
            .val (fun j => if j.1 < k then tup (N₀ + i) j else ⟨0, Nat.succ_pos _⟩)
          rw [truncEven_le_iff]
          rcases hlex with ⟨j, hjk, heq, hlt⟩ | hall
          · exact Or.inl ⟨j, hjk, fun r hr => by
              have hrk : r.1 < k := by omega
              simpa [hrk] using heq r hr, by simpa [hjk] using hlt⟩
          · exact Or.inr fun r hr => by simpa [hr] using hall r hr
        exact hte
      have hstrict_f : ∀ i, G.prio (seq (N₀ + i)) = p → f (i + 1) < f i := by
        intro i hp_eq
        have hpr := hprog_all (N₀ + i)
        rw [hp_eq, hval_eq (N₀ + i), hval_eq (N₀ + i + 1), Nat.add_assoc] at hpr
        simp only [ProgRel, Nat.not_even_iff_odd.mpr hp_odd, ↓reduceIte] at hpr
        obtain ⟨j, hjk, heq, hlt⟩ := hpr
        have hte : truncEven k (tup (N₀ + (i + 1))) < truncEven k (tup (N₀ + i)) := by
          rw [truncEven, truncEven, SPMVal.val_lt_val_iff]
          refine ⟨j, j.2, fun r hr => ?_, ?_⟩
          · have hrk : r.1 < k := by omega
            simp only [hrk, ↓reduceIte]
            exact heq r hr
          · change j.1 < k at hjk
            simp only [hjk, ↓reduceIte]
            exact hlt
        exact hte
      have hdesc : ∀ d : ℕ, ∃ i, f i + d ≤ f 0 := by
        intro d
        induction d with
        | zero => exact ⟨0, le_rfl⟩
        | succ m ihm =>
          obtain ⟨i, hi⟩ := ihm
          obtain ⟨j, hge, hjp⟩ := Filter.frequently_atTop.mp hfreq (N₀ + i)
          have hj_eq : N₀ + (j - N₀) = j := by omega
          have hle_ij : f (j - N₀) ≤ f i := by
            obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show i ≤ j - N₀ by omega)
            rw [hr]
            clear hr hge hjp hj_eq
            induction r with
            | zero => exact le_rfl
            | succ s ihs => exact (hanti_f (i + s)).trans ihs
          have hjp' : G.prio (seq (N₀ + (j - N₀))) = p := by rwa [hj_eq]
          have hlt_j : f (j - N₀ + 1) < f (j - N₀) := hstrict_f (j - N₀) hjp'
          exact ⟨j - N₀ + 1, by omega⟩
      obtain ⟨i, hi⟩ := hdesc (f 0 + 1)
      omega

private theorem exists_progress_measure_on_graph {N : ℕ} (prio : Fin N → ℕ) :
    ∀ {t : ℕ} (odds cap : Fin t → ℕ),
      StrictAnti odds →
      (∀ j, Odd (odds j)) →
      (∀ j, (Finset.univ.filter fun v : Fin N => prio v = odds j).card ≤ cap j) →
      ∀ (E : Fin N → Fin N → Prop),
        (∀ u w, E u w → Odd (prio u) → ∃ j, odds j = prio u) →
        (∀ v, ∀ p, Odd p → prio v = p →
          ¬ Relation.TransGen (fun a b => E a b ∧ prio a ≤ p) v v) →
        ∃ μ : Fin N → SPMTuple cap,
          ∀ u w, E u w →
            if Even (prio u) then lexLe (oddIdx odds (prio u)) (μ w) (μ u)
            else lexLt (oddIdx odds (prio u)) (μ w) (μ u)
  | 0, odds, cap, _, _, _, E, hcov, _ => by
    refine ⟨fun _ j => Fin.elim0 j, fun u w he => ?_⟩
    have hev : Even (prio u) := by
      by_contra hnot
      obtain ⟨j, _⟩ := hcov u w he (Nat.not_even_iff_odd.mp hnot)
      exact Fin.elim0 j
    simp only [hev, ↓reduceIte]
    exact Or.inr fun j _ => Fin.elim0 j
  | t + 1, odds, cap, hanti, hodd, hcap, E, hcov, hnocyc => by
    classical
    let p₀ := odds 0
    have hp₀_odd : Odd p₀ := hodd 0
    let E' : Fin N → Fin N → Prop := fun a b => E a b ∧ prio a ≤ p₀
    let reachP₀ : Fin N → Finset (Fin N) := fun v =>
      Finset.univ.filter fun z => prio z = p₀ ∧ Relation.ReflTransGen E' v z
    let c₀ : Fin N → ℕ := fun v => (reachP₀ v).card
    have hc₀_le : ∀ v, c₀ v ≤ cap 0 := fun v =>
      (Finset.card_le_card fun z hz => by
        simp only [reachP₀, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz.1).trans (hcap 0)
    have hc₀_mono : ∀ u w, E' u w → c₀ w ≤ c₀ u := fun u w huw =>
      Finset.card_le_card fun z hz => by
        simp only [reachP₀, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ⟨hz.1, Relation.ReflTransGen.head huw hz.2⟩
    have hc₀_lt : ∀ u w, E' u w → prio u = p₀ → c₀ w < c₀ u := by
      intro u w huw hpu
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩)
      · simp only [reachP₀, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ⟨hz.1, Relation.ReflTransGen.head huw hz.2⟩
      · have hu_in : u ∈ reachP₀ u := by
          simp only [reachP₀, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hpu, .refl⟩
        rw [← heq] at hu_in
        have hwu : Relation.ReflTransGen E' w u :=
          (Finset.mem_filter.mp hu_in).2.2
        exact hnocyc u p₀ hp₀_odd hpu (Relation.TransGen.head' huw hwu)
    let E_same : Fin N → Fin N → Prop := fun a b => E a b ∧ prio a < p₀ ∧ c₀ a = c₀ b
    have hcov_rest : ∀ u w, E_same u w → Odd (prio u) → ∃ j : Fin t, odds j.succ = prio u := by
      intro u w he huo
      obtain ⟨j, hj⟩ := hcov u w he.1 huo
      cases j using Fin.cases with
      | zero => have := he.2.1; rw [← hj] at this; exact absurd this (lt_irrefl _)
      | succ j' => exact ⟨j', hj⟩
    have hnocyc_rest : ∀ v p, Odd p → prio v = p →
        ¬ Relation.TransGen (fun a b => E_same a b ∧ prio a ≤ p) v v := by
      intro v p hpo hpv hcyc
      refine hnocyc v p hpo hpv ?_
      exact hcyc.lift id fun _ _ h => ⟨h.1.1, h.2⟩
    obtain ⟨μ_rest, hμ_rest⟩ := exists_progress_measure_on_graph prio (fun j => odds j.succ)
      (fun j => cap j.succ) (fun i j hij => hanti (Fin.succ_lt_succ_iff.mpr hij))
      (fun j => hodd j.succ) (fun j => hcap j.succ) E_same hcov_rest hnocyc_rest
    let μ : Fin N → SPMTuple cap := fun v =>
      Fin.cons ⟨c₀ v, Nat.lt_succ_of_le (hc₀_le v)⟩ (μ_rest v)
    have hidx_eq : ∀ q, q < p₀ → oddIdx odds q = oddIdx (fun j => odds j.succ) q + 1 := by
      intro q hq
      have hcard_sum : ∀ {m : ℕ} (P : Fin m → Prop) [DecidablePred P],
          (Finset.univ.filter P).card = ∑ i : Fin m, if P i then 1 else 0 := by
        intro m P _
        simp
      rw [oddIdx, oddIdx, hcard_sum, hcard_sum, Fin.sum_univ_succ]
      simp only [show q ≤ odds 0 from Nat.le_of_lt hq, ↓reduceIte]
      omega
    refine ⟨μ, fun u w he => ?_⟩
    rcases lt_trichotomy (prio u) p₀ with hlt | heq | hgt
    · have huw' : E' u w := ⟨he, Nat.le_of_lt hlt⟩
      have hle0 : c₀ w ≤ c₀ u := hc₀_mono u w huw'
      have hidx_u : oddIdx odds (prio u) = oddIdx (fun j => odds j.succ) (prio u) + 1 :=
        hidx_eq (prio u) hlt
      rcases lt_or_eq_of_le hle0 with hlt0 | heq0
      · have hlex0 : lexLt (oddIdx odds (prio u)) (μ w) (μ u) :=
          ⟨0, by rw [hidx_u]; simp, fun i hi => by simp at hi, hlt0⟩
        split_ifs
        · exact Or.inl hlex0
        · exact hlex0
      · have hrest := hμ_rest u w ⟨he, hlt, heq0.symm⟩
        split_ifs at hrest ⊢
        · rcases hrest with ⟨j, hjk, heqj, hltj⟩ | hall
          · refine Or.inl ⟨j.succ, by rw [hidx_u]; simp only [Fin.val_succ]; omega,
              fun i hi => ?_, hltj⟩
            cases i using Fin.cases with
            | zero => exact heq0
            | succ i' => exact heqj i' (by simpa using hi)
          · refine Or.inr fun i hi => ?_
            cases i using Fin.cases with
            | zero => exact heq0
            | succ i' => exact hall i' (by simp only [Fin.val_succ] at hi; omega)
        · obtain ⟨j, hjk, heqj, hltj⟩ := hrest
          refine ⟨j.succ, by rw [hidx_u]; simp only [Fin.val_succ]; omega,
            fun i hi => ?_, hltj⟩
          cases i using Fin.cases with
          | zero => exact heq0
          | succ i' => exact heqj i' (by simpa using hi)
    · have hpu_odd : Odd (prio u) := heq ▸ hp₀_odd
      have hlt0 : c₀ w < c₀ u := hc₀_lt u w ⟨he, le_of_eq heq⟩ heq
      have hidx_pos : (0 : Fin (t + 1)).1 < oddIdx odds (prio u) := by
        rw [lt_oddIdx_iff hanti (prio u) (0 : Fin (t + 1))]
        exact le_of_eq heq
      simp only [Nat.not_even_iff_odd.mpr hpu_odd, ↓reduceIte]
      exact ⟨0, hidx_pos, fun i hi => by simp at hi, hlt0⟩
    · have hpu_ev : Even (prio u) := by
        by_contra hnot
        obtain ⟨j, hj⟩ := hcov u w he (Nat.not_even_iff_odd.mp hnot)
        have hle : odds j ≤ p₀ := by
          cases j using Fin.cases with
          | zero => exact le_rfl
          | succ j' => exact Nat.le_of_lt (hanti (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j'.1)))
        omega
      have hidx0 : oddIdx odds (prio u) = 0 := by
        by_contra hne0
        have hlt0 : (0 : Fin (t + 1)).1 < oddIdx odds (prio u) := Nat.pos_of_ne_zero hne0
        have := (lt_oddIdx_iff hanti (prio u) 0).mp hlt0
        omega
      simp only [hpu_ev, ↓reduceIte, hidx0]
      exact Or.inr fun i hi => by omega

/-- **Completeness of Small Progress Measures** (Jurdziński 2000):
There exists a prefixpoint `μ` of `liftAt` that assigns a finite measure (`μ v ≠ .top`) to every
vertex `v` won by Player 0. -/
theorem spm_complete {N t : ℕ} (G : FinParityGame N) {odds cap : Fin t → ℕ}
    (hanti : StrictAnti odds) (hodd : ∀ j, Odd (odds j))
    (hcov : ∀ v, Odd (G.prio v) → ∃ j, odds j = G.prio v)
    (hcap : ∀ j, (Finset.univ.filter fun v : Fin N => G.prio v = odds j).card ≤ cap j) :
    ∃ μ : Fin N → SPMVal cap,
      (∀ v, liftAt G odds cap μ v ≤ μ v) ∧
      (∀ v, PlayerWinsOn G.toParityGame.toGame .zero {v} → μ v ≠ .top) := by
  classical
  obtain ⟨W₀, W₁, hunion, _, hm₀_win, hm₁_win⟩ :=
    parityGame_positional_determinacy G.toParityGame G.prio_le_maxPrio
  have hW₀_iff : ∀ v, v ∈ W₀ ↔ PlayerWinsOn G.toParityGame.toGame .zero {v} :=
    mem_W₀_iff_playerWinsOn G.toParityGame hunion hm₀_win hm₁_win
  obtain ⟨m₀, hm₀W⟩ := hm₀_win
  let E : Fin N → Fin N → Prop := fun u w =>
    u ∈ W₀ ∧ w ∈ G.adj u ∧ (G.owner u = .zero → m₀ u = some w)
  have hE_stay : ∀ u w, E u w → w ∈ W₀ := by
    rintro u w ⟨huW₀, he, hconf⟩
    rw [hW₀_iff]
    refine ⟨_, residual_winning_strategy hm₀W (hist := [u]) (v' := w) ?_⟩
    refine ⟨huW₀, fun i hi => ?_, fun i hi ho => ?_⟩
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact he
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact hconf ho
  have hnocyc : ∀ v p, Odd p → G.prio v = p →
      ¬ Relation.TransGen (fun a b => E a b ∧ G.prio a ≤ p) v v := by
    intro v p hpo hpv hcyc
    have hex_list : ∀ a b, Relation.TransGen (fun x y => E x y ∧ G.prio x ≤ p) a b →
        ∃ l : List (Fin N), ∃ hne : l ≠ [], l.head hne = a ∧
          (∀ i (hi : i + 1 < l.length), E (l[i]'(by omega)) (l[i + 1]'hi) ∧
            G.prio (l[i]'(by omega)) ≤ p) ∧
          E (l.getLast hne) b ∧ G.prio (l.getLast hne) ≤ p := by
      intro a b htr
      induction htr using Relation.TransGen.head_induction_on with
      | @single x h =>
        refine ⟨[x], by simp, rfl, fun i hi => by simp at hi, h.1, h.2⟩
      | @head x y hxy _ ih =>
        obtain ⟨l, hlne, hlhd, hlstep, hllast, hllp⟩ := ih
        refine ⟨x :: l, by simp, rfl, fun i hi => ?_, ?_, ?_⟩
        · cases i with
          | zero =>
            have h0 : l[0]'(List.length_pos_of_ne_nil hlne) = y := by
              rw [← List.head_eq_getElem_zero hlne]; exact hlhd
            simpa [h0] using hxy
          | succ k => exact hlstep k (by simpa using hi)
        · simpa [List.getLast_cons hlne] using hllast
        · simpa [List.getLast_cons hlne] using hllp
    obtain ⟨l, hlne, hlhd, hlstep, hllast, hllp⟩ := hex_list v v hcyc
    have hlpos : 0 < l.length := List.length_pos_of_ne_nil hlne
    have hl0 : l[0]'hlpos = v := by rw [← List.head_eq_getElem_zero hlne]; exact hlhd
    let seq : ωSequence (Fin N) := ⟨fun i => l[i % l.length]'(Nat.mod_lt i hlpos)⟩
    have hseq_E : ∀ i, E (seq i) (seq (i + 1)) ∧ G.prio (seq i) ≤ p := by
      intro i
      by_cases hlt : i % l.length + 1 < l.length
      · have hmod : (i + 1) % l.length = i % l.length + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < l.length by omega)]
          exact Nat.mod_eq_of_lt hlt
        change E (l[i % l.length]'_) (l[(i + 1) % l.length]'_) ∧ _
        simp only [hmod]
        exact hlstep (i % l.length) hlt
      · have heq : i % l.length = l.length - 1 := by
          have := Nat.mod_lt i hlpos; omega
        have hmod : (i + 1) % l.length = 0 := by
          have hdiv : (i % l.length + 1) % l.length = 0 := by
            have : i % l.length + 1 = l.length := by omega
            rw [this, Nat.mod_self]
          simpa [Nat.add_mod] using hdiv
        have hgl : l[i % l.length]'(Nat.mod_lt i hlpos) = l.getLast hlne := by
          rw [List.getLast_eq_getElem]; congr 1
        change E (l[i % l.length]'_) (l[(i + 1) % l.length]'_) ∧
          G.prio (l[i % l.length]'_) ≤ p
        simp only [hmod, hl0]
        rw [hgl]; exact ⟨hllast, hllp⟩
    let π : Play G.toParityGame.toGame.arena := Play.infinite seq fun i => (hseq_E i).1.2.1
    have hst : π.start ∈ W₀ := by
      change seq 0 ∈ W₀
      have h0 : seq 0 = v := by change l[0 % l.length]'_ = v; simp [hl0]
      rw [h0]
      have := (hseq_E 0).1.1
      rwa [h0] at this
    have hc : IsConformPlay G.toParityGame.toGame.arena .zero m₀.toStrategy π := fun i ho =>
      (hseq_E i).1.2.2 ho
    have hwin : seq ∈ MaxParityWin G.prio := hm₀W.2 π hst hc
    have hfreq : ∃ᶠ i in atTop, G.prio (seq i) = p := by
      rw [Filter.frequently_atTop]
      intro M
      refine ⟨M * l.length, Nat.le_mul_of_pos_right M hlpos, ?_⟩
      change G.prio (l[(M * l.length) % l.length]'_) = p
      simp [Nat.mul_mod_left, hl0, hpv]
    have hloss : seq ∉ MaxParityWin G.prio :=
      (not_mem_maxParityWin_iff_of_bdd G.prio_le_maxPrio seq).mpr
        ⟨p, hpo, hfreq, Filter.Eventually.of_forall fun i => (hseq_E i).2⟩
    exact hloss hwin
  obtain ⟨μ_raw, hμ_raw⟩ := exists_progress_measure_on_graph G.prio odds cap hanti hodd hcap E
    (fun u _ _ huo => hcov u huo) hnocyc
  let μ : Fin N → SPMVal cap := fun v => if v ∈ W₀ then .val (μ_raw v) else .top
  refine ⟨μ, fun v => ?_, fun v hv => by simp [μ, (hW₀_iff v).mpr hv]⟩
  by_cases hv : v ∈ W₀
  · have hμv : μ v = .val (μ_raw v) := by simp [μ, hv]
    cases ho : G.owner v with
    | zero =>
      rw [hμv, liftAt_le_iff_of_zero G odds cap μ ho (by simp)]
      have hnd : ¬ G.toParityGame.arena.IsDeadEnd v := by
        intro hd
        let π : Play G.toParityGame.toGame.arena := Play.finite [v] (by simp)
          (fun i hi => by simp at hi) (by simpa using hd)
        have hw := hm₀W.2 π hv (fun i hi => by simp at hi)
        change G.owner v = .one at hw
        rw [ho] at hw; cases hw
      obtain ⟨w, hmw, hew⟩ := hm₀W.1 [] v ⟨hv, fun i hi => by simp at hi,
        fun i hi => by simp at hi⟩ ho hnd
      have hEw : E v w := ⟨hv, hew, fun _ => hmw⟩
      have hwW₀ : w ∈ W₀ := hE_stay v w hEw
      refine ⟨w, hew, ?_⟩
      simp only [μ, hwW₀, ↓reduceIte, ProgRel]
      exact hμ_raw v w hEw
    | one =>
      rw [hμv, liftAt_le_iff_of_one G odds cap μ ho]
      intro w hw
      have hEw : E v w := ⟨hv, hw, fun h0 => by rw [ho] at h0; cases h0⟩
      have hwW₀ : w ∈ W₀ := hE_stay v w hEw
      simp only [μ, hwW₀, ↓reduceIte, ProgRel]
      exact hμ_raw v w hEw
  · simp [μ, hv, SPMVal.le_top]

end Papers.arxiv_1602_00912
