module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Angluin, Udi Boker, Dana Fisman,
   "Families of DFAs as Acceptors of $\omega$-Regular Languages", arXiv:1612.08154,
   https://arxiv.org/abs/1612.08154, DOI: https://doi.org/10.23638/LMCS-14(1:15)2018. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1612_08154.LangL
public import Papers.arxiv_1612_08154.Translations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Lower Bounds from Saturated FDFAs to Deterministic $\omega$-Automata

This file formalizes Lemma 4, Theorem 10, and Remark 1 of Angluin, Boker, and Fisman
(`arXiv:1612.08154`):

- **Lemma 4** (`lem:DpaForLn`, `main.tex:675-820`): every deterministic parity automaton
  recognizing `langL n` (`n ≥ 1`) has at least `2 ^ (n - 1)` states.
- **Theorem 10** (`main.tex:822-824`): exponential succinctness separation between saturated
  FDFAs (size `(n + 1, n ^ 2)`) and DPAs (size `≥ 2 ^ (n - 1)`).
- **Remark 1** (`rem:FdfaToRabinAndStreett`, `main.tex:829-833`):
  - Every deterministic Rabin automaton recognizing `langL n` (`n ≥ 2`) has at least
    `2 ^ ((n + 1) / 2)` states (`2 ^ n ≤ |Q|^2`).
  - Every deterministic Streett automaton recognizing `langL n` (`n ≥ 2`) has at least
    `3 * 2 ^ ((n - 2) / 2)` states (`2 ^ n ≤ |Q|^2`).
  - For every `n ≥ 1`, `mullerWitnessDBA n` is a `2 * n`-state DBA (characterized by a saturated
    FDFA of size `(2 * n, 4 * n)`) such that every finite deterministic Muller automaton
    recognizing its language has at least `2 ^ n - 1` accepting sets.

## Main definitions

- `Papers.arxiv_1612_08154.mullerWitnessDBA`: the `2 * n`-state DBA witnessing exponential
  accepting-set blowup for deterministic Muller automata.

## Main results

- `Papers.arxiv_1612_08154.card_dpa_langL_ge`: Lemma 4.
- `Papers.arxiv_1612_08154.fdfa_vs_dpa_exponential_gap`: Theorem 10.
- `Papers.arxiv_1612_08154.card_dra_langL_ge`: Remark 1 (DRA).
- `Papers.arxiv_1612_08154.card_dsa_langL_ge`: Remark 1 (DSA).
- `Papers.arxiv_1612_08154.card_dma_accept_ge`: Remark 1 (DMA).
-/

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata

public section

/-! ### Cycle-doubling induction steps -/

/-- Base case `n = 1`: `HasCycleBound Acc 1 1` holds for every finite automaton. -/
private theorem hasCycleBound_one {State : Type*} [Finite State] [DecidableEq State]
    (Acc : Set State → Prop) : HasCycleBound Acc 1 1 := by
  intro D t ht _
  let f : ℕ → State := fun k => (fun s => D.tr s 0)^[k] D.start
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
  set u : List (Fin 1) := List.replicate i 0
  set v : List (Fin 1) := List.replicate (j - i) 0
  have hv : v ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [v] at this; omega
  have hmtr : ∀ s k, D.mtr s (List.replicate k 0) = (fun x => D.tr x 0)^[k] s := by
    intro s k
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, da_mtr_cons, ih, Function.iterate_succ_apply]
  refine ⟨u, v, hv, ⟨fun _ => by simp, fun _ _ => by simp⟩, ?_, ?_, ?_⟩
  · intro a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    exact List.mem_replicate.mpr ⟨by omega, rfl⟩
  · rw [hmtr, hmtr, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij)]
    exact heq.symm
  · have hmem : D.mtr D.start u ∈ visitedStates D (D.mtr D.start u) v := by
      rw [mem_visitedStates_iff]
      exact ⟨0, List.length_pos_iff.mpr hv, rfl⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩

/-- Base case `n = 2`: `HasCycleBound Acc 2 2` holds for every `Acc` without union closure. -/
private theorem hasCycleBound_two {State : Type*} [Finite State] [DecidableEq State]
    (Acc : Set State → Prop) : HasCycleBound Acc 2 2 := by
  intro D t ht hrec
  let blk : List (Fin 2) := [0, 1]
  let f : ℕ → State := fun k => D.mtr D.start (repeatWord blk k)
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
  set u := repeatWord blk i
  set v := repeatWord blk (j - i)
  have hblk_ne : blk ≠ [] := by simp [blk]
  have hv : v ≠ [] := repeatWord_ne_nil hblk_ne (by omega)
  have hgood : GoodWord t (u ++ v) := by
    refine ⟨?_, ?_⟩
    · intro h0
      have heq_uv : u ++ v = repeatWord blk j := by
        rw [← repeatWord_add, Nat.add_sub_of_le (le_of_lt hij)]
      have hlen : 0 < (repeatWord blk j).length := heq_uv ▸ h0
      have hget : (u ++ v)[0]'h0 = (repeatWord blk j)[0]'hlen := by simp [heq_uv]
      rw [hget, getElem_repeatWord hblk_ne]
      simp [blk]
    · intro idx hidx
      have h1 := ((u ++ v)[idx + 1]'hidx).isLt
      have h2 := ((u ++ v)[idx]'(by omega)).isLt
      omega
  have hall : ∀ a : Fin 2, a ∈ v := by
    intro a
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - i ≠ 0)
    have : v = blk ++ repeatWord blk m := by
      rw [show v = repeatWord blk (j - i) from rfl, hm, repeatWord_succ]
    rw [this, List.mem_append]
    left
    fin_cases a <;> simp [blk]
  have hloop : D.mtr (D.mtr D.start u) v = D.mtr D.start u := by
    rw [← FLTS.mtr_append_eq, ← repeatWord_add, Nat.add_sub_of_le (le_of_lt hij)]
    exact heq.symm
  refine ⟨u, v, hv, hgood, hall, hloop, ?_⟩
  set p := D.mtr D.start u
  by_contra hlt2
  have hpos : 0 < (visitedStates D p v).card := Finset.card_pos.mpr ⟨p, by
    rw [mem_visitedStates_iff]; exact ⟨0, List.length_pos_iff.mpr hv, rfl⟩⟩
  have hcard1 : (visitedStates D p v).card = 1 := by omega
  have hall_eq : ∀ s ∈ visitedStates D p v, s = p := by
    intro s hs
    have hp_mem : p ∈ visitedStates D p v := by
      rw [mem_visitedStates_iff]; exact ⟨0, List.length_pos_iff.mpr hv, rfl⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    rw [hx, Finset.mem_singleton] at hs hp_mem
    exact hs.trans hp_mem.symm
  have hv_len : 2 ≤ v.length := by
    simp only [v, length_repeatWord, blk, List.length_cons, List.length_nil]
    omega
  have hv0 : v[0]'(by omega) = 0 := by rw [getElem_repeatWord hblk_ne]; simp [blk]
  have hv1 : v[1]'(by omega) = 1 := by rw [getElem_repeatWord hblk_ne]; simp [blk]
  have htr0 : D.tr p 0 = p := by
    have hmem : D.mtr p (v.take 1) ∈ visitedStates D p v := by
      rw [mem_visitedStates_iff]; exact ⟨1, by omega, rfl⟩
    have htake : v.take 1 = [0] := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        have hk0 : k = 0 := by simp only [List.length_singleton] at hk2; omega
        subst hk0; simp [hv0]
    have := hall_eq _ hmem
    rwa [htake, da_mtr_cons, da_mtr_nil] at this
  have htr1 : D.tr p 1 = p := by
    have hmem : D.mtr p (v.take 2) ∈ visitedStates D p v := by
      by_cases h2 : 2 < v.length
      · rw [mem_visitedStates_iff]; exact ⟨2, h2, rfl⟩
      · rw [List.take_of_length_le (by omega), hloop]
        rw [mem_visitedStates_iff]; exact ⟨0, by omega, rfl⟩
    have htake : v.take 2 = [0, 1] := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        cases k with
        | zero => simp [hv0]
        | succ k =>
          cases k with
          | zero => simp [hv1]
          | succ k => simp at hk2
    have := hall_eq _ hmem
    rwa [htake, da_mtr_cons, da_mtr_cons, da_mtr_nil, htr0] at this
  have hrun_const : ∀ w : ωSequence (Fin 2), (({ D with start := p }).run w).infOcc = {p} := by
    intro w
    have hstay : ∀ k, ({ D with start := p }).run w k = p := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change D.tr (({ D with start := p }).run w k) (w k) = p
        rw [ih]
        match w k with
        | ⟨0, _⟩ => exact htr0
        | ⟨1, _⟩ => exact htr1
    ext s
    simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop, hstay,
      Set.mem_singleton_iff]
    exact ⟨fun h => by obtain ⟨_, _, hs⟩ := h 0; exact hs.symm, fun h N => ⟨N, le_rfl, h.symm⟩⟩
  have hacc_p : Acc {p} := by
    rw [← hrun_const (constSeq 0), ← da_infOcc_consList, hrec, mem_langLBound_iff, mem_langL_iff,
      consList_infOcc, constSeq_infOcc, Set.ncard_singleton]
    refine ⟨⟨fun k => by have := (consList u (constSeq (0 : Fin 2)) (k + 1)).isLt; omega,
      ⟨0, rfl⟩⟩, ?_⟩
    by_cases hu0 : 0 < u.length
    · rw [consList_lt u _ hu0]
      have := hgood.1 (by simp; omega)
      rwa [List.getElem_append_left hu0] at this
    · rw [consList_ge u _ (by omega)]; simp [constSeq_apply]
  have hrej_p : ¬ Acc {p} := by
    set w01 := (UpPair.mk [] blk hblk_ne).toOmegaSequence
    rw [← hrun_const w01, ← da_infOcc_consList, hrec, mem_langLBound_iff, mem_langL_iff]
    rintro ⟨⟨_, hodd⟩, _⟩
    rw [consList_infOcc, UpPair.infOcc_toOmegaSequence] at hodd
    have hset : ({a : Fin 2 | a ∈ blk} : Set (Fin 2)) = Set.univ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, blk]
      fin_cases a <;> simp
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hodd
    rcases hodd with ⟨m, hm⟩; omega
  exact hrej_p hacc_p

/-- Live prefix state carried along the alternating walk of `cycle_step_core`. -/
private structure CycleNode {State : Type*} {n : ℕ} (Acc : Set State → Prop)
    (D : DA State (Fin (n + 1))) (t : ℕ) where
  word : List (Fin (n + 1))
  bound : ℕ
  good : GoodWord t word
  bound_le : bound ≤ n
  res : ∀ w, Acc (({ D with start := D.mtr D.start word }).run w).infOcc ↔
    w ∈ langLBound (n + 1) bound

/-- One alternating step from `d : CycleNode` containing lower cycle `v'` and upper cycle `v''`. -/
private structure CycleStep {State : Type*} [DecidableEq State] {n K : ℕ}
    (Acc : Set State → Prop) (D : DA State (Fin (n + 1))) (t : ℕ)
    (d : CycleNode Acc D t) where
  u' : List (Fin (n + 1))
  v' : List (Fin (n + 1))
  u'' : List (Fin (n + 1))
  v'' : List (Fin (n + 1))
  next : CycleNode Acc D t
  next_word : next.word = d.word ++ u' ++ v' ++ u'' ++ v''
  v'_ne : v' ≠ []
  v''_ne : v'' ≠ []
  all' : ∀ a : Fin n, a.castSucc ∈ v'
  not_last' : ∀ a : Fin (n + 1), a ∈ v' → a ≠ Fin.last n
  all'' : ∀ a : Fin n, a.succ ∈ v''
  not_zero'' : ∀ a : Fin (n + 1), a ∈ v'' → a ≠ 0
  loop' : D.mtr (D.mtr D.start (d.word ++ u')) v' = D.mtr D.start (d.word ++ u')
  loop'' : D.mtr (D.mtr D.start (d.word ++ u' ++ v' ++ u'')) v'' =
    D.mtr D.start (d.word ++ u' ++ v' ++ u'')
  card' : K ≤ (visitedStates D (D.mtr D.start (d.word ++ u')) v').card
  card'' : K ≤ (visitedStates D (D.mtr D.start (d.word ++ u' ++ v' ++ u'')) v'').card

/-- The core induction step (`n → n + 1`): constructs a good cycle `v` containing both a
lower-alphabet `v'` (missing `n`) and an upper-alphabet `v''` (missing `0`), each visiting `≥ K`
states; if `Acc` (when `Odd n`) or `¬ Acc` (when `Even n`) is closed under nonempty unions, the
two sub-cycles are disjoint and strictly contained in `v`, giving `2 * K + 1` states. -/
private theorem cycle_step_core {State : Type*} [Finite State] [DecidableEq State]
    (Acc : Set State → Prop) {n K : ℕ} (hn : 1 ≤ n)
    (ih : HasCycleBound Acc n K)
    (D : DA State (Fin (n + 1))) (t : ℕ) (ht : t ≤ n)
    (hrec : ∀ w, Acc (D.run w).infOcc ↔ w ∈ langLBound (n + 1) t) :
    ∃ u v : List (Fin (n + 1)), v ≠ [] ∧ GoodWord t (u ++ v) ∧
      (∀ a : Fin (n + 1), a ∈ v) ∧
      D.mtr (D.mtr D.start u) v = D.mtr D.start u ∧
      K ≤ (visitedStates D (D.mtr D.start u) v).card ∧
      ((Odd n → ∀ S₁ S₂ : Set State, S₁.Nonempty → S₂.Nonempty → Acc S₁ → Acc S₂ →
          Acc (S₁ ∪ S₂)) →
       (Even n → ∀ S₁ S₂ : Set State, S₁.Nonempty → S₂.Nonempty → ¬ Acc S₁ → ¬ Acc S₂ →
          ¬ Acc (S₁ ∪ S₂)) →
       2 * K + 1 ≤ (visitedStates D (D.mtr D.start u) v).card) := by
  have hmap_infOcc : ∀ (g : Fin n → Fin (n + 1)) (hg : Function.Injective g)
      (w : ωSequence (Fin n)),
      (⟨fun k => g (w k)⟩ : ωSequence (Fin (n + 1))).infOcc = g '' w.infOcc := by
    intro g hg w
    ext b
    simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop, Set.mem_image]
    constructor
    · intro hb
      obtain ⟨k, _, hkb⟩ := hb 0
      refine ⟨w k, fun N => ?_, hkb⟩
      obtain ⟨j, hj, hjb⟩ := hb N
      exact ⟨j, hj, hg (hjb.trans hkb.symm)⟩
    · rintro ⟨a, ha, rfl⟩ N
      obtain ⟨k, hk, hka⟩ := ha N
      exact ⟨k, hk, congrArg g hka⟩
  have hcast_mem : ∀ (t₀ : ℕ) (w : ωSequence (Fin n)), t₀ ≤ n →
      ((⟨fun k => (w k).castSucc⟩ : ωSequence (Fin (n + 1))) ∈ langLBound (n + 1) t₀ ↔
        w ∈ langLBound n (min (n - 1) t₀)) := by
    intro t₀ w _
    rw [mem_langLBound_iff, mem_langLBound_iff, mem_langL_iff, mem_langL_iff,
      hmap_infOcc Fin.castSucc (Fin.castSucc_injective n) w,
      Set.ncard_image_of_injective _ (Fin.castSucc_injective n)]
    have hw0 : (w 0).val ≤ n - 1 := by have := (w 0).isLt; omega
    have hsafe : IsSafeSeq (⟨fun k => (w k).castSucc⟩ : ωSequence (Fin (n + 1))) ↔ IsSafeSeq w :=
      Iff.rfl
    have h0 : ((⟨fun k => (w k).castSucc⟩ : ωSequence (Fin (n + 1))) 0).val ≤ t₀ ↔
        (w 0).val ≤ min (n - 1) t₀ := by
      change (w 0).val ≤ t₀ ↔ (w 0).val ≤ min (n - 1) t₀
      exact ⟨fun h => le_min hw0 h, fun h => (le_min_iff.mp h).2⟩
    exact and_congr (and_congr hsafe Iff.rfl) h0
  have hsucc_mem : ∀ (t₀ : ℕ) (w : ωSequence (Fin n)), 1 ≤ t₀ → t₀ ≤ n →
      ((⟨fun k => (w k).succ⟩ : ωSequence (Fin (n + 1))) ∈ langLBound (n + 1) t₀ ↔
        w ∈ langLBound n (t₀ - 1)) := by
    intro t₀ w ht₀_ge _
    rw [mem_langLBound_iff, mem_langLBound_iff, mem_langL_iff, mem_langL_iff,
      hmap_infOcc Fin.succ (Fin.succ_injective n) w,
      Set.ncard_image_of_injective _ (Fin.succ_injective n)]
    have hsafe : IsSafeSeq (⟨fun k => (w k).succ⟩ : ωSequence (Fin (n + 1))) ↔ IsSafeSeq w := by
      constructor
      · intro hs k; have h := hs k; change (w (k + 1)).val + 1 ≤ (w k).val + 1 + 1 at h; omega
      · intro hs k; have h := hs k; change (w (k + 1)).val + 1 ≤ (w k).val + 1 + 1; omega
    have h0 : ((⟨fun k => (w k).succ⟩ : ωSequence (Fin (n + 1))) 0).val ≤ t₀ ↔
        (w 0).val ≤ t₀ - 1 := by
      change (w 0).val + 1 ≤ t₀ ↔ (w 0).val ≤ t₀ - 1
      omega
    exact and_congr (and_congr hsafe Iff.rfl) h0
  have hmap_mtr : ∀ (q : State) (g : Fin n → Fin (n + 1)) (w : List (Fin n)),
      ({ start := q, tr := fun s a => D.tr s (g a) } : DA State (Fin n)).mtr q w =
        D.mtr q (w.map g) := by
    intro q g w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      simp only [List.map_cons, da_mtr_cons]
      exact ih (D.tr q (g a))
  have hmap_run : ∀ (q : State) (g : Fin n → Fin (n + 1)) (w : ωSequence (Fin n)) (k : ℕ),
      ({ start := q, tr := fun s a => D.tr s (g a) } : DA State (Fin n)).run w k =
        ({ D with start := q }).run ⟨fun i => g (w i)⟩ k := by
    intro q g w k
    induction k with
    | zero => rfl
    | succ k ih =>
      change D.tr (({ start := q, tr := fun s a => D.tr s (g a) } : DA State (Fin n)).run w k)
        (g (w k)) = _
      rw [ih]; rfl
  have hmap_vis : ∀ (q : State) (g : Fin n → Fin (n + 1)) (v : List (Fin n)),
      visitedStates ({ start := q, tr := fun s a => D.tr s (g a) } : DA State (Fin n)) q v =
        visitedStates D q (v.map g) := by
    intro q g v
    ext s
    simp only [mem_visitedStates_iff, List.length_map]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by rw [← List.map_take, hmap_mtr]⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by rw [← List.map_take, hmap_mtr]⟩
  have hone_step : ∀ d : CycleNode Acc D t, Nonempty (CycleStep (K := K) Acc D t d) := by
    intro d
    set u₀ := d.word
    set t₀ := d.bound
    have hu₀_good := d.good
    have ht₀ := d.bound_le
    have hrec₀ := d.res
    set q₀ := D.mtr D.start u₀
    let Dlo : DA State (Fin n) := { start := q₀, tr := fun s a => D.tr s a.castSucc }
    have hrec_lo : ∀ w, Acc (Dlo.run w).infOcc ↔ w ∈ langLBound n (min (n - 1) t₀) := by
      intro w
      have hrun_eq : Dlo.run w = ({ D with start := q₀ }).run ⟨fun i => (w i).castSucc⟩ := by
        ext k; exact hmap_run q₀ Fin.castSucc w k
      rw [hrun_eq, hrec₀, hcast_mem t₀ w ht₀]
    obtain ⟨u'₀, v'₀, hv'₀, hgood'₀, hall'₀, hloop'₀, hcard'₀⟩ :=
      ih Dlo (min (n - 1) t₀) (by omega) hrec_lo
    set u' := u'₀.map Fin.castSucc
    set v' := v'₀.map Fin.castSucc
    have hv' : v' ≠ [] := by simp [v', hv'₀]
    have hgood_uv' : GoodWord t₀ (u' ++ v') := by
      rw [← List.map_append]
      refine ⟨fun h0 => ?_, fun i hi => ?_⟩
      · simp only [List.length_map] at h0
        rw [List.getElem_map, Fin.val_castSucc]
        exact le_trans (hgood'₀.1 h0) (min_le_right _ _)
      · simp only [List.length_map] at hi
        rw [List.getElem_map, List.getElem_map, Fin.val_castSucc, Fin.val_castSucc]
        exact hgood'₀.2 i hi
    have hgood_u₀uv' : GoodWord t (u₀ ++ (u' ++ v')) := by
      by_cases hu₀_nil : u₀ = []
      · have ht0_eq : t₀ = t := langLBound_inj (n := n + 1) (by omega) (by omega) (by
          apply ωLanguage.mem_ext; intro w; rw [← hrec₀, ← hrec]; simp [q₀, hu₀_nil])
        simpa [hu₀_nil, ht0_eq] using hgood_uv'
      · rw [goodWord_append_iff hu₀_nil]
        refine ⟨hu₀_good, ?_⟩
        have ht0_eq : t₀ = min n ((u₀.getLast hu₀_nil).val + 1) := by
          apply langLBound_inj (n := n + 1) (by omega) (by omega)
          apply ωLanguage.mem_ext; intro w
          rw [← hrec₀, ← da_infOcc_consList, hrec,
            consList_mem_langLBound_iff hu₀_nil hu₀_good]
          rfl
        exact goodWord_mono (by rw [ht0_eq]; exact min_le_right _ _) hgood_uv'
    have hloop' : D.mtr (D.mtr D.start (u₀ ++ u')) v' = D.mtr D.start (u₀ ++ u') := by
      rw [FLTS.mtr_append_eq]
      have h1 : Dlo.mtr q₀ u'₀ = D.mtr q₀ u' := hmap_mtr q₀ Fin.castSucc u'₀
      have h2 : Dlo.mtr (D.mtr q₀ u') v'₀ = D.mtr (D.mtr q₀ u') v' := by
        simpa [Dlo] using hmap_mtr (D.mtr q₀ u') Fin.castSucc v'₀
      rw [← h2, ← h1]; exact hloop'₀
    have hcard' : K ≤ (visitedStates D (D.mtr D.start (u₀ ++ u')) v').card := by
      rw [FLTS.mtr_append_eq]
      have h1 : Dlo.mtr q₀ u'₀ = D.mtr q₀ u' := hmap_mtr q₀ Fin.castSucc u'₀
      rw [← h1, ← hmap_vis (Dlo.mtr q₀ u'₀) Fin.castSucc v'₀]
      exact hcard'₀
    set w1 := u₀ ++ (u' ++ v')
    have hw1_ne : w1 ≠ [] := by
      intro h
      exact hv' (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).2
    set t' := min n ((w1.getLast hw1_ne).val + 1)
    have ht'_ge1 : 1 ≤ t' := by omega
    have ht'_le : t' ≤ n := min_le_left _ _
    set q' := D.mtr D.start w1
    have hrec' : ∀ w, Acc (({ D with start := q' }).run w).infOcc ↔ w ∈ langLBound (n + 1) t' := by
      intro w
      rw [← da_infOcc_consList, hrec, consList_mem_langLBound_iff hw1_ne hgood_u₀uv']
      rfl
    let Dhi : DA State (Fin n) := { start := q', tr := fun s a => D.tr s a.succ }
    have hrec_hi : ∀ w, Acc (Dhi.run w).infOcc ↔ w ∈ langLBound n (t' - 1) := by
      intro w
      have hrun_eq : Dhi.run w = ({ D with start := q' }).run ⟨fun i => (w i).succ⟩ := by
        ext k; exact hmap_run q' Fin.succ w k
      rw [hrun_eq, hrec', hsucc_mem t' w ht'_ge1 ht'_le]
    obtain ⟨u''₀, v''₀, hv''₀, hgood''₀, hall''₀, hloop''₀, hcard''₀⟩ :=
      ih Dhi (t' - 1) (by omega) hrec_hi
    set u'' := u''₀.map Fin.succ
    set v'' := v''₀.map Fin.succ
    have hv'' : v'' ≠ [] := by simp [v'', hv''₀]
    have hgood_uv'' : GoodWord t' (u'' ++ v'') := by
      rw [← List.map_append]
      refine ⟨fun h0 => ?_, fun i hi => ?_⟩
      · simp only [List.length_map] at h0
        rw [List.getElem_map, Fin.val_succ]
        have := hgood''₀.1 h0; omega
      · simp only [List.length_map] at hi
        rw [List.getElem_map, List.getElem_map, Fin.val_succ, Fin.val_succ]
        have := hgood''₀.2 i hi; omega
    have hgood_full : GoodWord t (w1 ++ (u'' ++ v'')) := by
      rw [goodWord_append_iff hw1_ne]
      exact ⟨hgood_u₀uv', goodWord_mono (min_le_right _ _) hgood_uv''⟩
    have hfull_ne : w1 ++ (u'' ++ v'') ≠ [] := by
      intro h; exact hv'' (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).2
    have hloop'' : D.mtr (D.mtr D.start (w1 ++ u'')) v'' = D.mtr D.start (w1 ++ u'') := by
      rw [FLTS.mtr_append_eq]
      have h1 : Dhi.mtr q' u''₀ = D.mtr q' u'' := hmap_mtr q' Fin.succ u''₀
      have h2 : Dhi.mtr (D.mtr q' u'') v''₀ = D.mtr (D.mtr q' u'') v'' := by
        simpa [Dhi] using hmap_mtr (D.mtr q' u'') Fin.succ v''₀
      rw [← h2, ← h1]; exact hloop''₀
    have hcard'' : K ≤ (visitedStates D (D.mtr D.start (w1 ++ u'')) v'').card := by
      rw [FLTS.mtr_append_eq]
      have h1 : Dhi.mtr q' u''₀ = D.mtr q' u'' := hmap_mtr q' Fin.succ u''₀
      rw [← h1, ← hmap_vis (Dhi.mtr q' u''₀) Fin.succ v''₀]
      exact hcard''₀
    set t₁ := min n (((w1 ++ (u'' ++ v'')).getLast hfull_ne).val + 1)
    have hrec₁ : ∀ w, Acc (({ D with start := D.mtr D.start (w1 ++ (u'' ++ v'')) }).run w).infOcc ↔
        w ∈ langLBound (n + 1) t₁ := by
      intro w
      rw [← da_infOcc_consList, hrec, consList_mem_langLBound_iff hfull_ne hgood_full]
      rfl
    have hassoc : w1 ++ (u'' ++ v'') = d.word ++ u' ++ v' ++ u'' ++ v'' := by
      simp [w1, u₀, List.append_assoc]
    exact ⟨{
      u' := u'
      v' := v'
      u'' := u''
      v'' := v''
      next := {
        word := d.word ++ u' ++ v' ++ u'' ++ v''
        bound := t₁
        good := hassoc ▸ hgood_full
        bound_le := min_le_left _ _
        res := hassoc ▸ hrec₁
      }
      next_word := rfl
      v'_ne := hv'
      v''_ne := hv''
      all' := fun a => List.mem_map.mpr ⟨a, hall'₀ a, rfl⟩
      not_last' := fun a ha => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact Fin.castSucc_ne_last b
      all'' := fun a => List.mem_map.mpr ⟨a, hall''₀ a, rfl⟩
      not_zero'' := fun a ha => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact Fin.succ_ne_zero b
      loop' := hloop'
      loop'' := by simpa [w1, u₀, List.append_assoc] using hloop''
      card' := hcard'
      card'' := by simpa [w1, u₀, List.append_assoc] using hcard''
    }⟩
  let stepFn : (d : CycleNode Acc D t) → CycleStep (K := K) Acc D t d :=
    fun d => Classical.choice (hone_step d)
  let initNode : CycleNode Acc D t := ⟨[], t, goodWord_nil t, ht, hrec⟩
  let seq : ℕ → CycleNode Acc D t := fun k => Nat.rec initNode (fun _ d => (stepFn d).next) k
  obtain ⟨j, k, hne, hst_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun i => D.mtr D.start (seq i).word)
  wlog hjk : j < k generalizing j k
  · exact this k j hne.symm hst_eq.symm (lt_of_le_of_ne (not_lt.mp hjk) hne.symm)
  have hpref : ∀ a b, a ≤ b → ∃ w, (seq b).word = (seq a).word ++ w := by
    intro a b hab
    induction hab with
    | refl => exact ⟨[], by simp⟩
    | @step m _ ih =>
      obtain ⟨w, hw⟩ := ih
      let st := stepFn (seq m)
      have hsucc : (seq (m + 1)).word = (seq m).word ++ st.u' ++ st.v' ++ st.u'' ++ st.v'' :=
        st.next_word
      refine ⟨w ++ (st.u' ++ st.v' ++ st.u'' ++ st.v''), ?_⟩
      rw [hsucc, hw]
      simp [List.append_assoc]
  obtain ⟨tail, htail⟩ := hpref (j + 1) k hjk
  let stj := stepFn (seq j)
  set u := (seq j).word
  set u' := stj.u'
  set v' := stj.v'
  set u'' := stj.u''
  set v'' := stj.v''
  have hseq_j1 : (seq (j + 1)).word = u ++ u' ++ v' ++ u'' ++ v'' := stj.next_word
  set v := u' ++ v' ++ u'' ++ v'' ++ tail
  have huv_eq : u ++ v = (seq k).word := by
    rw [htail, hseq_j1]; simp [v, List.append_assoc]
  have hv_ne : v ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    have hv'pos : 0 < v'.length := List.length_pos_iff.mpr stj.v'_ne
    simp only [v, List.length_append, List.length_nil] at hlen
    omega
  have hgood_uv : GoodWord t (u ++ v) := huv_eq ▸ (seq k).good
  have hall_v : ∀ a : Fin (n + 1), a ∈ v := by
    intro a
    by_cases h0 : a = 0
    · subst h0
      have := stj.all' ⟨0, by omega⟩
      rw [show (⟨0, by omega⟩ : Fin n).castSucc = (0 : Fin (n + 1)) from Fin.ext rfl] at this
      simp [v, v', this]
    · obtain ⟨b, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h0
      have := stj.all'' b
      simp [v, v'', this]
  have hloop_v : D.mtr (D.mtr D.start u) v = D.mtr D.start u := by
    rw [← FLTS.mtr_append_eq, huv_eq]
    exact hst_eq.symm
  set p := D.mtr D.start u
  set p' := D.mtr D.start (u ++ u')
  set p'' := D.mtr D.start (u ++ u' ++ v' ++ u'')
  set S := visitedStates D p v
  set S' := visitedStates D p' v'
  set S'' := visitedStates D p'' v''
  have hS'_sub : S' ⊆ S := by
    have hv_split : v = u' ++ (v' ++ (u'' ++ v'' ++ tail)) := by simp [v, List.append_assoc]
    change visitedStates D p' v' ⊆ visitedStates D p v
    have hp'_eq : D.mtr p u' = p' := by simp [p, p', FLTS.mtr_append_eq]
    rw [hv_split, visitedStates_append D p u', hp'_eq, visitedStates_append D p' v']
    exact Finset.subset_union_left.trans Finset.subset_union_right
  have hS''_sub : S'' ⊆ S := by
    have hv_split : v = (u' ++ v' ++ u'') ++ (v'' ++ tail) := by simp [v, List.append_assoc]
    change visitedStates D p'' v'' ⊆ visitedStates D p v
    have hp''_eq : D.mtr p (u' ++ v' ++ u'') = p'' := by
      simp [p, p'', FLTS.mtr_append_eq]
    rw [hv_split, visitedStates_append D p (u' ++ v' ++ u''), hp''_eq,
      visitedStates_append D p'' v'']
    exact Finset.subset_union_left.trans Finset.subset_union_right
  have hK_le : K ≤ S.card := stj.card'.trans (Finset.card_le_card hS'_sub)
  refine ⟨u, v, hv_ne, hgood_uv, hall_v, hloop_v, hK_le, ?_⟩
  intro hclos_odd hclos_even
  have hgood_u'v' : GoodWord t ((u ++ u') ++ v') := by
    have hsplit : u ++ v = ((u ++ u') ++ v') ++ (u'' ++ v'' ++ tail) := by
      simp [v, List.append_assoc]
    rw [hsplit] at hgood_uv
    exact goodWord_prefix hgood_uv
  have hgood_u''v'' : GoodWord t ((u ++ u' ++ v' ++ u'') ++ v'') := by
    have hsplit : u ++ v = ((u ++ u' ++ v' ++ u'') ++ v'') ++ tail := by
      simp [v, List.append_assoc]
    rw [hsplit] at hgood_uv
    exact goodWord_prefix hgood_uv
  have hcard_v' : ({a : Fin (n + 1) | a ∈ v'} : Set (Fin (n + 1))).ncard = n := by
    have hset : ({a : Fin (n + 1) | a ∈ v'} : Set (Fin (n + 1))) =
        ↑(Finset.univ.erase (Fin.last n)) := by
      ext a
      rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun ha => ⟨stj.not_last' a ha, Finset.mem_univ a⟩, fun ⟨hne, _⟩ => ?_⟩
      obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact stj.all' b
    rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hcard_v'' : ({a : Fin (n + 1) | a ∈ v''} : Set (Fin (n + 1))).ncard = n := by
    have hset : ({a : Fin (n + 1) | a ∈ v''} : Set (Fin (n + 1))) =
        ↑(Finset.univ.erase (0 : Fin (n + 1))) := by
      ext a
      rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun ha => ⟨stj.not_zero'' a ha, Finset.mem_univ a⟩, fun ⟨hne, _⟩ => ?_⟩
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne
      exact stj.all'' b
    rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hcard_v : ({a : Fin (n + 1) | a ∈ v} : Set (Fin (n + 1))).ncard = n + 1 := by
    have hset : ({a : Fin (n + 1) | a ∈ v} : Set (Fin (n + 1))) = Set.univ := by
      ext a; simp [hall_v a]
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hAcc_S' : Acc ↑S' ↔ Odd n := by
    rw [← da_infOcc_eq_visitedStates D (u ++ u') v' stj.v'_ne stj.loop', hrec, mem_langLBound_iff,
      mem_langL_iff, UpPair.infOcc_toOmegaSequence]
    obtain ⟨hs, h0⟩ := upPair_safe_of_loop (by omega) D Acc hrec (u ++ u') v' stj.v'_ne
      hgood_u'v' stj.loop'
    simp only [hs, h0, true_and, and_true, hcard_v']
  have hAcc_S'' : Acc ↑S'' ↔ Odd n := by
    rw [← da_infOcc_eq_visitedStates D (u ++ u' ++ v' ++ u'') v'' stj.v''_ne stj.loop'', hrec,
      mem_langLBound_iff, mem_langL_iff, UpPair.infOcc_toOmegaSequence]
    obtain ⟨hs, h0⟩ := upPair_safe_of_loop (by omega) D Acc hrec (u ++ u' ++ v' ++ u'') v''
      stj.v''_ne hgood_u''v'' stj.loop''
    simp only [hs, h0, true_and, and_true, hcard_v'']
  have hAcc_S : Acc ↑S ↔ Odd (n + 1) := by
    rw [← da_infOcc_eq_visitedStates D u v hv_ne hloop_v, hrec, mem_langLBound_iff,
      mem_langL_iff, UpPair.infOcc_toOmegaSequence]
    obtain ⟨hs, h0⟩ := upPair_safe_of_loop (by omega) D Acc hrec u v hv_ne hgood_uv hloop_v
    simp only [hs, h0, true_and, and_true, hcard_v]
  have hS'_ne : (↑S' : Set State).Nonempty := ⟨p', Finset.mem_coe.mpr (by
    rw [mem_visitedStates_iff]; exact ⟨0, List.length_pos_iff.mpr stj.v'_ne, rfl⟩)⟩
  have hS''_ne : (↑S'' : Set State).Nonempty := ⟨p'', Finset.mem_coe.mpr (by
    rw [mem_visitedStates_iff]; exact ⟨0, List.length_pos_iff.mpr stj.v''_ne, rfl⟩)⟩
  have hdisj : Disjoint S' S'' := by
    rw [Finset.disjoint_left]
    intro s hs' hs''
    obtain ⟨i', hi', hmi'⟩ := (mem_visitedStates_iff D p' v' s).mp hs'
    obtain ⟨i'', hi'', hmi''⟩ := (mem_visitedStates_iff D p'' v'' s).mp hs''
    set l' := v'.take i'
    set r' := v'.drop i'
    set l'' := v''.take i''
    set r'' := v''.drop i''
    have hv'_eq : l' ++ r' = v' := List.take_append_drop i' v'
    have hv''_eq : l'' ++ r'' = v'' := List.take_append_drop i'' v''
    have hrl'_ne : r' ++ l' ≠ [] := by
      intro h
      have h1 := congrArg List.length h
      have h2 := congrArg List.length hv'_eq
      have hv'pos : 0 < v'.length := List.length_pos_iff.mpr stj.v'_ne
      simp only [List.length_append, List.length_nil] at h1 h2
      omega
    have hrl''_ne : r'' ++ l'' ≠ [] := by
      intro h
      have h1 := congrArg List.length h
      have h2 := congrArg List.length hv''_eq
      have hv''pos : 0 < v''.length := List.length_pos_iff.mpr stj.v''_ne
      simp only [List.length_append, List.length_nil] at h1 h2
      omega
    have hloop_rl' : D.mtr s (r' ++ l') = s := by
      calc D.mtr s (r' ++ l')
          = D.mtr (D.mtr (D.mtr p' l') r') l' := by rw [← hmi', FLTS.mtr_append_eq]
        _ = D.mtr (D.mtr p' (l' ++ r')) l' := by rw [FLTS.mtr_append_eq]
        _ = D.mtr p' l' := by rw [hv'_eq, stj.loop']
        _ = s := hmi'
    have hloop_rl'' : D.mtr s (r'' ++ l'') = s := by
      calc D.mtr s (r'' ++ l'')
          = D.mtr (D.mtr (D.mtr p'' l'') r'') l'' := by rw [← hmi'', FLTS.mtr_append_eq]
        _ = D.mtr (D.mtr p'' (l'' ++ r'')) l'' := by rw [FLTS.mtr_append_eq]
        _ = D.mtr p'' l'' := by rw [hv''_eq, stj.loop'']
        _ = s := hmi''
    set pre' := u ++ u' ++ l'
    set pre'' := u ++ u' ++ v' ++ u'' ++ l''
    have hpre'_s : D.mtr D.start pre' = s := by rw [FLTS.mtr_append_eq]; exact hmi'
    have hpre''_s : D.mtr D.start pre'' = s := by rw [FLTS.mtr_append_eq]; exact hmi''
    have hsafe' := upPair_safe_of_loop (by omega) D Acc hrec (u ++ u') v' stj.v'_ne
      hgood_u'v' stj.loop'
    have hsafe'' := upPair_safe_of_loop (by omega) D Acc hrec (u ++ u' ++ v' ++ u'') v''
      stj.v''_ne hgood_u''v'' stj.loop''
    have hgood_extract : ∀ (w : ωSequence (Fin (n + 1))) (L : ℕ),
        IsSafeSeq w → (w 0).val ≤ t → GoodWord t (w.extract 0 L) := by
      intro w L hsw hw0
      refine ⟨fun h0 => ?_, fun idx hidx => ?_⟩
      · rw [ωSequence.get_extract (by simp at h0; omega)]; simpa using hw0
      · rw [ωSequence.get_extract (by simp at hidx; omega),
          ωSequence.get_extract (by simp at hidx; omega)]
        simpa using hsw idx
    have hgood_pre'_rl' : GoodWord t (pre' ++ (r' ++ l')) := by
      have hex := hgood_extract (UpPair.mk (u ++ u') v' stj.v'_ne).toOmegaSequence
        ((u ++ u').length + 2 * v'.length) hsafe'.1 hsafe'.2
      rw [UpPair.extract_toOmegaSequence_prefix_repeat] at hex
      have heq : (u ++ u') ++ repeatWord v' 2 = (pre' ++ (r' ++ l')) ++ r' := by
        simp only [repeatWord_succ, repeatWord_zero, List.append_nil, pre']
        conv_lhs => rw [← hv'_eq]
        simp [List.append_assoc]
      rw [heq] at hex
      exact goodWord_prefix hex
    have hgood_pre''_rl'' : GoodWord t (pre'' ++ (r'' ++ l'')) := by
      have hex := hgood_extract (UpPair.mk (u ++ u' ++ v' ++ u'') v'' stj.v''_ne).toOmegaSequence
        ((u ++ u' ++ v' ++ u'').length + 2 * v''.length) hsafe''.1 hsafe''.2
      rw [UpPair.extract_toOmegaSequence_prefix_repeat] at hex
      have heq : (u ++ u' ++ v' ++ u'') ++ repeatWord v'' 2 =
          (pre'' ++ (r'' ++ l'')) ++ r'' := by
        simp only [repeatWord_succ, repeatWord_zero, List.append_nil, pre'']
        conv_lhs => rw [← hv''_eq]
        simp [List.append_assoc]
      rw [heq] at hex
      exact goodWord_prefix hex
    have hgood_mix : GoodWord t (pre'' ++ ((r'' ++ l'') ++ (r' ++ l'))) := by
      have h1_ne : pre'' ++ (r'' ++ l'') ≠ [] := by
        intro h; exact hrl''_ne (List.append_eq_nil_iff.mp h).2
      rw [← List.append_assoc, goodWord_append_iff h1_ne]
      refine ⟨hgood_pre''_rl'', ?_⟩
      set ts := min n (((pre'' ++ (r'' ++ l'')).getLast h1_ne).val + 1)
      have hres_s : ∀ w, Acc (({ D with start := s }).run w).infOcc ↔
          w ∈ langLBound (n + 1) ts := by
        intro w
        have hs_eq : s = D.mtr D.start (pre'' ++ (r'' ++ l'')) := by
          rw [FLTS.mtr_append_eq, hpre''_s, hloop_rl'']
        rw [hs_eq, ← da_infOcc_consList, hrec,
          consList_mem_langLBound_iff h1_ne hgood_pre''_rl'']
        rfl
      set w0 := consList (r' ++ l') (constSeq (0 : Fin (n + 1)))
      have h2_ne : pre' ++ (r' ++ l') ≠ [] := by
        intro h; exact hrl'_ne (List.append_eq_nil_iff.mp h).2
      have hw0_in : consList pre' w0 ∈ langLBound (n + 1) t := by
        rw [show consList pre' w0 = consList (pre' ++ (r' ++ l')) (constSeq 0) from
          consList_append pre' _ _, consList_mem_langLBound_iff h2_ne hgood_pre'_rl']
        have h0m := (single_zero_mem_langLBound_iff (Nat.succ_pos n) (0 : Fin (n + 1))
          (t := min n (((pre' ++ (r' ++ l')).getLast h2_ne).val + 1))).mpr (Nat.zero_le _)
        rw [show (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 from rfl, consList_constSeq] at h0m
        exact h0m
      have hw0_s : w0 ∈ langLBound (n + 1) ts := by
        rw [← hres_s, ← hpre'_s, ← da_infOcc_consList, hrec]
        exact hw0_in
      have hrl'_pos : 0 < (r' ++ l').length := List.length_pos_iff.mpr hrl'_ne
      have hfirst_le : ((r' ++ l')[0]'hrl'_pos).val ≤
          ((pre'' ++ (r'' ++ l'')).getLast h1_ne).val + 1 := by
        have h0 : (w0 0).val = ((r' ++ l')[0]'hrl'_pos).val := by
          rw [consList_lt (r' ++ l') _ hrl'_pos]
        rw [mem_langLBound_iff] at hw0_s
        exact le_trans (h0 ▸ hw0_s.2) (min_le_right _ _)
      refine ⟨fun _ => hfirst_le, fun idx hidx => ?_⟩
      have hlen_p : (pre' ++ (r' ++ l')).length = pre'.length + (r' ++ l').length :=
        List.length_append
      have hst := hgood_pre'_rl'.2 (pre'.length + idx) (by omega)
      rw [List.getElem_append_right (as := pre') (by omega),
        List.getElem_append_right (as := pre') (by omega)] at hst
      have h1 : pre'.length + idx + 1 - pre'.length = idx + 1 := by omega
      have h2 : pre'.length + idx - pre'.length = idx := by omega
      simpa [h1, h2] using hst
    set mixPer := (r'' ++ l'') ++ (r' ++ l')
    have hmix_ne : mixPer ≠ [] := by
      intro h; exact hrl''_ne (List.append_eq_nil_iff.mp h).1
    have hmix_loop : D.mtr (D.mtr D.start pre'') mixPer = D.mtr D.start pre'' := by
      rw [hpre''_s, FLTS.mtr_append_eq, hloop_rl'', hloop_rl']
    have hmix_vis : visitedStates D s mixPer = S'' ∪ S' := by
      rw [visitedStates_append, hloop_rl'']
      have hrot' : visitedStates D s (r' ++ l') = S' := by
        rw [← hmi', visitedStates_rotate D p' l' r' (by rw [hv'_eq]; exact stj.loop'), hv'_eq]
      have hrot'' : visitedStates D s (r'' ++ l'') = S'' := by
        rw [← hmi'', visitedStates_rotate D p'' l'' r'' (by rw [hv''_eq]; exact stj.loop''),
          hv''_eq]
      rw [hrot', hrot'']
    have hmix_all : ∀ a : Fin (n + 1), a ∈ mixPer := by
      intro a
      by_cases h0 : a = 0
      · subst h0
        have : (0 : Fin (n + 1)) ∈ v' := by
          have := stj.all' ⟨0, by omega⟩
          rwa [show (⟨0, by omega⟩ : Fin n).castSucc = (0 : Fin (n + 1)) from Fin.ext rfl] at this
        rw [← hv'_eq, List.mem_append] at this
        rcases this with h | h <;> simp [mixPer, h]
      · obtain ⟨b, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h0
        have : b.succ ∈ v'' := stj.all'' b
        rw [← hv''_eq, List.mem_append] at this
        rcases this with h | h <;> simp [mixPer, h]
    have hmix_acc : Acc (↑S' ∪ ↑S'') ↔ Odd (n + 1) := by
      have hinf : (D.run (UpPair.mk pre'' mixPer hmix_ne).toOmegaSequence).infOcc = ↑S' ∪ ↑S'' := by
        rw [da_infOcc_eq_visitedStates D pre'' mixPer hmix_ne hmix_loop, hpre''_s, hmix_vis,
          Finset.coe_union, Set.union_comm]
      rw [← hinf, hrec, mem_langLBound_iff, mem_langL_iff, UpPair.infOcc_toOmegaSequence]
      obtain ⟨hs, h0⟩ := upPair_safe_of_loop (by omega) D Acc hrec pre'' mixPer hmix_ne
        hgood_mix hmix_loop
      have hset : ({a : Fin (n + 1) | a ∈ mixPer} : Set (Fin (n + 1))) = Set.univ := by
        ext a; simp [hmix_all a]
      simp only [hs, h0, true_and, and_true, hset, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    rcases Nat.even_or_odd n with hev | hodd
    · have h1 : ¬ Acc ↑S' := fun h => (Nat.not_odd_iff_even.mpr hev) (hAcc_S'.mp h)
      have h2 : ¬ Acc ↑S'' := fun h => (Nat.not_odd_iff_even.mpr hev) (hAcc_S''.mp h)
      exact (hclos_even hev ↑S' ↑S'' hS'_ne hS''_ne h1 h2) (hmix_acc.mpr hev.add_one)
    · have h1 : Acc ↑S' := hAcc_S'.mpr hodd
      have h2 : Acc ↑S'' := hAcc_S''.mpr hodd
      exact (Nat.not_odd_iff_even.mpr hodd.add_one)
        (hmix_acc.mp (hclos_odd hodd ↑S' ↑S'' hS'_ne hS''_ne h1 h2))
  have hunion_sub : S' ∪ S'' ⊆ S := Finset.union_subset hS'_sub hS''_sub
  have hunion_ne : S' ∪ S'' ≠ S := by
    intro heq
    have hcoe : (↑S : Set State) = ↑S' ∪ ↑S'' := by rw [← heq, Finset.coe_union]
    rcases Nat.even_or_odd n with hev | hodd
    · have h1 : ¬ Acc ↑S' := fun h => (Nat.not_odd_iff_even.mpr hev) (hAcc_S'.mp h)
      have h2 : ¬ Acc ↑S'' := fun h => (Nat.not_odd_iff_even.mpr hev) (hAcc_S''.mp h)
      exact (hcoe ▸ hclos_even hev ↑S' ↑S'' hS'_ne hS''_ne h1 h2) (hAcc_S.mpr hev.add_one)
    · have h1 : Acc ↑S' := hAcc_S'.mpr hodd
      have h2 : Acc ↑S'' := hAcc_S''.mpr hodd
      exact (Nat.not_odd_iff_even.mpr hodd.add_one)
        (hAcc_S.mp (hcoe ▸ hclos_odd hodd ↑S' ↑S'' hS'_ne hS''_ne h1 h2))
  have hlt : (S' ∪ S'').card < S.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hunion_sub, hunion_ne⟩)
  rw [Finset.card_union_of_disjoint hdisj] at hlt
  have h1 : K ≤ S'.card := stj.card'
  have h2 : K ≤ S''.card := stj.card''
  change 2 * K + 1 ≤ S.card
  omega

private theorem hasCycleBound_preserve {State : Type*} [Finite State] [DecidableEq State]
    (Acc : Set State → Prop) {n K : ℕ} (hn : 1 ≤ n)
    (ih : HasCycleBound Acc n K) : HasCycleBound Acc (n + 1) K := by
  intro D t ht hrec
  obtain ⟨u, v, hv, hg, ha, hl, hK, _⟩ := cycle_step_core Acc hn ih D t (by omega) hrec
  exact ⟨u, v, hv, hg, ha, hl, hK⟩

private theorem hasCycleBound_double {State : Type*} [Finite State] [DecidableEq State]
    (Acc : Set State → Prop) {n K : ℕ} (hn : 1 ≤ n)
    (ih : HasCycleBound Acc n K)
    (hodd : Odd n → ∀ S₁ S₂ : Set State, S₁.Nonempty → S₂.Nonempty →
      Acc S₁ → Acc S₂ → Acc (S₁ ∪ S₂))
    (heven : Even n → ∀ S₁ S₂ : Set State, S₁.Nonempty → S₂.Nonempty →
      ¬ Acc S₁ → ¬ Acc S₂ → ¬ Acc (S₁ ∪ S₂)) :
    HasCycleBound Acc (n + 1) (2 * K + 1) := by
  intro D t ht hrec
  obtain ⟨u, v, hv, hg, ha, hl, _, h2K⟩ := cycle_step_core Acc hn ih D t (by omega) hrec
  exact ⟨u, v, hv, hg, ha, hl, h2K hodd heven⟩

private theorem card_ge_of_hasCycleBound {State : Type*} [Fintype State] [DecidableEq State]
    {Acc : Set State → Prop} {n K : ℕ} (hn : 1 ≤ n)
    (hcb : HasCycleBound Acc n K)
    (D : DA State (Fin n)) (hrec : ∀ w, Acc (D.run w).infOcc ↔ w ∈ langL n) :
    K ≤ Fintype.card State := by
  have hrec' : ∀ w, Acc (D.run w).infOcc ↔ w ∈ langLBound n (n - 1) := by
    intro w; rw [langLBound_top (by omega)]; exact hrec w
  obtain ⟨u, v, _, _, _, _, hK⟩ := hcb D (n - 1) (by omega) hrec'
  exact hK.trans (Finset.card_le_univ _)

/-! ### Lemma 4 (`lem:DpaForLn`, `main.tex:675-820`) & Theorem 10 (`main.tex:822-824`) -/

private theorem parity_union_closure {State : Type*} (color : State → ℕ) :
    let Acc : Set State → Prop := fun S =>
      ∃ c, Odd c ∧ (∃ q ∈ S, color q = c) ∧ ∀ c' < c, ∀ q ∈ S, color q ≠ c'
    (∀ S₁ S₂ : Set State, S₁.Nonempty → S₂.Nonempty → Acc S₁ → Acc S₂ → Acc (S₁ ∪ S₂)) ∧
    (∀ S₁ S₂ : Set State, S₁.Nonempty → S₂.Nonempty → ¬ Acc S₁ → ¬ Acc S₂ → ¬ Acc (S₁ ∪ S₂)) := by
  classical
  intro Acc
  have hex_min : ∀ S : Set State, S.Nonempty →
      ∃ c, (∃ q ∈ S, color q = c) ∧ ∀ c' < c, ∀ q ∈ S, color q ≠ c' := by
    intro S ⟨q₀, hq₀⟩
    have hex : ∃ c, ∃ q ∈ S, color q = c := ⟨color q₀, q₀, hq₀, rfl⟩
    exact ⟨Nat.find hex, Nat.find_spec hex,
      fun c' hc' q hq hqc => Nat.find_min hex hc' ⟨q, hq, hqc⟩⟩
  have hmin_iff : ∀ S : Set State, ∀ c,
      (∃ q ∈ S, color q = c) → (∀ c' < c, ∀ q ∈ S, color q ≠ c') →
      (Acc S ↔ Odd c) := by
    intro S c hmem hmin
    constructor
    · rintro ⟨c₁, hodd₁, ⟨q₁, hq₁, hqc₁⟩, hmin₁⟩
      have heq : c₁ = c := by
        rcases lt_trichotomy c₁ c with hlt | rfl | hgt
        · exact absurd hqc₁ (hmin c₁ hlt q₁ hq₁)
        · rfl
        · obtain ⟨q, hq, hqc⟩ := hmem
          exact absurd hqc (hmin₁ c hgt q hq)
      rwa [← heq]
    · intro hodd; exact ⟨c, hodd, hmem, hmin⟩
  have hunion_min : ∀ S₁ S₂ : Set State, ∀ c₁ c₂,
      (∃ q ∈ S₁, color q = c₁) → (∀ c' < c₁, ∀ q ∈ S₁, color q ≠ c') →
      (∃ q ∈ S₂, color q = c₂) → (∀ c' < c₂, ∀ q ∈ S₂, color q ≠ c') →
      (∃ q ∈ S₁ ∪ S₂, color q = min c₁ c₂) ∧
      ∀ c' < min c₁ c₂, ∀ q ∈ S₁ ∪ S₂, color q ≠ c' := by
    intro S₁ S₂ c₁ c₂ hm₁ hmin₁ hm₂ hmin₂
    refine ⟨?_, ?_⟩
    · rcases le_total c₁ c₂ with hle | hle
      · rw [min_eq_left hle]; obtain ⟨q, hq, hqc⟩ := hm₁; exact ⟨q, Or.inl hq, hqc⟩
      · rw [min_eq_right hle]; obtain ⟨q, hq, hqc⟩ := hm₂; exact ⟨q, Or.inr hq, hqc⟩
    · intro c' hc' q hq
      rcases hq with hq₁ | hq₂
      · exact hmin₁ c' (lt_of_lt_of_le hc' (min_le_left _ _)) q hq₁
      · exact hmin₂ c' (lt_of_lt_of_le hc' (min_le_right _ _)) q hq₂
  refine ⟨fun S₁ S₂ h1 h2 ha1 ha2 => ?_, fun S₁ S₂ h1 h2 hn1 hn2 => ?_⟩
  · obtain ⟨c₁, hm₁, hmin₁⟩ := hex_min S₁ h1
    obtain ⟨c₂, hm₂, hmin₂⟩ := hex_min S₂ h2
    have ho1 : Odd c₁ := (hmin_iff S₁ c₁ hm₁ hmin₁).mp ha1
    have ho2 : Odd c₂ := (hmin_iff S₂ c₂ hm₂ hmin₂).mp ha2
    obtain ⟨hm, hmin⟩ := hunion_min S₁ S₂ c₁ c₂ hm₁ hmin₁ hm₂ hmin₂
    have ho : Odd (min c₁ c₂) := by
      rcases le_total c₁ c₂ with hle | hle
      · rwa [min_eq_left hle]
      · rwa [min_eq_right hle]
    exact (hmin_iff (S₁ ∪ S₂) (min c₁ c₂) hm hmin).mpr ho
  · obtain ⟨c₁, hm₁, hmin₁⟩ := hex_min S₁ h1
    obtain ⟨c₂, hm₂, hmin₂⟩ := hex_min S₂ h2
    have he1 : ¬ Odd c₁ := fun h => hn1 ((hmin_iff S₁ c₁ hm₁ hmin₁).mpr h)
    have he2 : ¬ Odd c₂ := fun h => hn2 ((hmin_iff S₂ c₂ hm₂ hmin₂).mpr h)
    obtain ⟨hm, hmin⟩ := hunion_min S₁ S₂ c₁ c₂ hm₁ hmin₁ hm₂ hmin₂
    have he : ¬ Odd (min c₁ c₂) := by
      rcases le_total c₁ c₂ with hle | hle
      · rwa [min_eq_left hle]
      · rwa [min_eq_right hle]
    exact fun h => he ((hmin_iff (S₁ ∪ S₂) (min c₁ c₂) hm hmin).mp h)

/-- **Lemma 4 (`lem:DpaForLn`, `main.tex:675-820`)**: Every finite deterministic parity automaton
recognizing `langL n` (`n ≥ 1`) has at least `2 ^ (n - 1)` states. -/
public theorem card_dpa_langL_ge {State : Type*} [Fintype State] (n : ℕ) (hn : 1 ≤ n)
    (D : ParityDA State (Fin n)) (hlang : ωAcceptor.language D = langL n) :
    2 ^ (n - 1) ≤ Fintype.card State := by
  classical
  let Acc : Set State → Prop := fun S =>
    ∃ c, Odd c ∧ (∃ q ∈ S, D.color q = c) ∧ ∀ c' < c, ∀ q ∈ S, D.color q ≠ c'
  obtain ⟨hclos_odd, hclos_even⟩ := parity_union_closure D.color
  have hcb : ∀ m, 1 ≤ m → HasCycleBound Acc m (2 ^ (m - 1)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hm1
      · simpa using hasCycleBound_one Acc
      · have hih := ih hm1
        have hstep := hasCycleBound_double Acc hm1 hih (fun _ => hclos_odd) (fun _ => hclos_even)
        intro D' t ht hrec
        obtain ⟨u, v, hv, hg, ha, hl, hcard⟩ := hstep D' t ht hrec
        refine ⟨u, v, hv, hg, ha, hl, ?_⟩
        have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
          cases m with
          | zero => omega
          | succ m' => simp [Nat.pow_succ, Nat.mul_comm]
        rw [Nat.add_sub_cancel, hpow]
        omega
  have hrec : ∀ w, Acc (D.toDA.run w).infOcc ↔ w ∈ langL n := by
    intro w
    rw [← hlang]
    exact (ParityDA.accepts_iff_infOcc D w).symm
  exact card_ge_of_hasCycleBound hn (hcb n hn) D.toDA hrec

/-- **Theorem 10 (`main.tex:822-824`)**: For every `n ≥ 1`, `langL n` over `Fin n` is
characterized by a saturated FDFA of size `(n + 1, n ^ 2)`, while every finite DPA recognizing
`langL n` has at least `2 ^ (n - 1)` states. -/
public theorem fdfa_vs_dpa_exponential_gap (n : ℕ) (hn : 1 ≤ n) :
    (fdfaForL n hn).IsSaturated ∧
    (fdfaForL n hn).size = (n + 1, n ^ 2) ∧
    Characterizes (fdfaForL n hn).language (langL n) ∧
    ∀ {State : Type*} [Fintype State] (D : ParityDA State (Fin n)),
      ωAcceptor.language D = langL n → 2 ^ (n - 1) ≤ Fintype.card State :=
  ⟨isSaturated_fdfaForL n hn, size_fdfaForL n hn, characterizes_fdfaForL n hn,
    fun D hlang => card_dpa_langL_ge n hn D hlang⟩

/-! ### Remark 1 (`rem:FdfaToRabinAndStreett`, `main.tex:829-833`): DRA, DSA & DMA Lower Bounds -/

private theorem rabin_rej_union_closure {State : Type*} {k : ℕ}
    (bad good : Fin k → Set State) :
    let Acc : Set State → Prop := fun S =>
      ∃ i, (S ∩ bad i = ∅) ∧ (S ∩ good i).Nonempty
    ∀ S₁ S₂ : Set State, ¬ Acc S₁ → ¬ Acc S₂ → ¬ Acc (S₁ ∪ S₂) := by
  intro Acc S₁ S₂ h1 h2 ⟨i, hbad, ⟨q, hq, hqg⟩⟩
  have hbad1 : S₁ ∩ bad i = ∅ := Set.eq_empty_of_subset_empty (by
    rw [← hbad]; exact Set.inter_subset_inter_left _ Set.subset_union_left)
  have hbad2 : S₂ ∩ bad i = ∅ := Set.eq_empty_of_subset_empty (by
    rw [← hbad]; exact Set.inter_subset_inter_left _ Set.subset_union_right)
  rcases hq with hq1 | hq2
  · exact h1 ⟨i, hbad1, ⟨q, hq1, hqg⟩⟩
  · exact h2 ⟨i, hbad2, ⟨q, hq2, hqg⟩⟩

private theorem streett_acc_union_closure {State : Type*} {k : ℕ}
    (bad good : Fin k → Set State) :
    let Acc : Set State → Prop := fun S =>
      ∀ i, (S ∩ bad i).Nonempty → (S ∩ good i).Nonempty
    ∀ S₁ S₂ : Set State, Acc S₁ → Acc S₂ → Acc (S₁ ∪ S₂) := by
  intro Acc S₁ S₂ h1 h2 i ⟨q, hq, hqb⟩
  rcases hq with hq1 | hq2
  · obtain ⟨r, hr1, hrg⟩ := h1 i ⟨q, hq1, hqb⟩
    exact ⟨r, Or.inl hr1, hrg⟩
  · obtain ⟨r, hr2, hrg⟩ := h2 i ⟨q, hq2, hqb⟩
    exact ⟨r, Or.inr hr2, hrg⟩

/-- **Remark 1 (DRA, `main.tex:829-830`)**: Every finite deterministic Rabin automaton recognizing
`langL n` (`n ≥ 2`) has at least `2 ^ ((n + 1) / 2)` states (hence `2 ^ n ≤ |Q|^2`). -/
public theorem card_dra_langL_ge {State : Type*} [Fintype State] (n : ℕ) (hn : 2 ≤ n)
    (D : RabinDA State (Fin n)) (hlang : ωAcceptor.language D = langL n) :
    2 ^ ((n + 1) / 2) ≤ Fintype.card State ∧ 2 ^ n ≤ (Fintype.card State) ^ 2 := by
  classical
  let Acc : Set State → Prop := fun S =>
    ∃ i, (S ∩ D.bad i = ∅) ∧ (S ∩ D.good i).Nonempty
  have hclos_rej := rabin_rej_union_closure D.bad D.good
  have hcb : ∀ m, 2 ≤ m → HasCycleBound Acc m (2 ^ ((m + 1) / 2)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with h1 | hm2
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        simpa using hasCycleBound_two Acc
      · have hih := ih hm2
        rcases Nat.even_or_odd m with hev | hodd
        · have hstep := hasCycleBound_double Acc (by omega) hih
            (fun ho => absurd ho (Nat.not_odd_iff_even.mpr hev))
            (fun _ S₁ S₂ _ _ => hclos_rej S₁ S₂)
          intro D' t ht hrec
          obtain ⟨u, v, hv, hg, ha, hl, hcard⟩ := hstep D' t ht hrec
          refine ⟨u, v, hv, hg, ha, hl, ?_⟩
          rcases hev with ⟨r, rfl⟩
          have h1 : (r + r + 1 + 1) / 2 = r + 1 := by omega
          have h2 : (r + r + 1) / 2 = r := by omega
          rw [h1]
          rw [h2] at hcard
          rw [Nat.pow_succ]; omega
        · have hstep := hasCycleBound_preserve Acc (by omega) hih
          rcases hodd with ⟨r, rfl⟩
          have h1 : (2 * r + 1 + 1 + 1) / 2 = (2 * r + 1 + 1) / 2 := by omega
          rwa [h1]
  have hrec : ∀ w, Acc (D.toDA.run w).infOcc ↔ w ∈ langL n := by
    intro w
    rw [← hlang]
    exact (RabinDA.accepts_iff_infOcc D w).symm
  have hge := card_ge_of_hasCycleBound (by omega) (hcb n hn) D.toDA hrec
  refine ⟨hge, ?_⟩
  calc 2 ^ n ≤ 2 ^ (2 * ((n + 1) / 2)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (2 ^ ((n + 1) / 2)) ^ 2 := by rw [Nat.mul_comm, Nat.pow_mul]
    _ ≤ (Fintype.card State) ^ 2 := Nat.pow_le_pow_left hge 2

/-- **Remark 1 (DSA, `main.tex:829-830`)**: Every finite deterministic Streett automaton
recognizing `langL n` (`n ≥ 2`) has at least `3 * 2 ^ ((n - 2) / 2)` states (hence
`2 ^ n ≤ |Q|^2`). -/
public theorem card_dsa_langL_ge {State : Type*} [Fintype State] (n : ℕ) (hn : 2 ≤ n)
    (D : StreettDA State (Fin n)) (hlang : ωAcceptor.language D = langL n) :
    3 * 2 ^ ((n - 2) / 2) ≤ Fintype.card State ∧ 2 ^ n ≤ (Fintype.card State) ^ 2 := by
  classical
  let Acc : Set State → Prop := fun S =>
    ∀ i, (S ∩ D.bad i).Nonempty → (S ∩ D.good i).Nonempty
  have hclos_acc := streett_acc_union_closure D.bad D.good
  have hcb2 : HasCycleBound Acc 2 3 := by
    have h1 := hasCycleBound_one Acc
    have hstep := hasCycleBound_double Acc (n := 1) le_rfl h1
      (fun _ S₁ S₂ _ _ => hclos_acc S₁ S₂)
      (fun he => absurd ⟨0, rfl⟩ (Nat.not_odd_iff_even.mpr he))
    simpa using hstep
  have hcb : ∀ m, 2 ≤ m → HasCycleBound Acc m (3 * 2 ^ ((m - 2) / 2)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with h1 | hm2
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        simpa using hcb2
      · have hih := ih hm2
        rcases Nat.even_or_odd m with hev | hodd
        · have hstep := hasCycleBound_preserve Acc (by omega) hih
          rcases hev with ⟨r, rfl⟩
          have h1 : (r + r + 1 - 2) / 2 = (r + r - 2) / 2 := by omega
          rwa [h1]
        · have hstep := hasCycleBound_double Acc (by omega) hih
            (fun _ S₁ S₂ _ _ => hclos_acc S₁ S₂)
            (fun he => absurd hodd (Nat.not_odd_iff_even.mpr he))
          intro D' t ht hrec
          obtain ⟨u, v, hv, hg, ha, hl, hcard⟩ := hstep D' t ht hrec
          refine ⟨u, v, hv, hg, ha, hl, ?_⟩
          rcases hodd with ⟨r, rfl⟩
          have h1 : (2 * r + 1 + 1 - 2) / 2 = r := by omega
          have h2 : (2 * r + 1 - 2) / 2 = r - 1 := by omega
          have hr1 : 1 ≤ r := by omega
          rw [h1]
          rw [h2] at hcard
          have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
            cases r with
            | zero => omega
            | succ r' => simp [Nat.pow_succ, Nat.mul_comm]
          rw [hpow]; omega
  have hrec : ∀ w, Acc (D.toDA.run w).infOcc ↔ w ∈ langL n := by
    intro w
    rw [← hlang]
    change Acc (D.toDA.run w).infOcc ↔ ωAcceptor.Accepts D w
    rw [StreettDA.accepts_iff_infOcc D w]
    constructor
    · intro h i
      by_cases hne : ((D.toDA.run w).infOcc ∩ D.bad i).Nonempty
      · exact Or.inr (h i hne)
      · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
    · intro h i hne
      rcases h i with hemp | hgood
      · exact absurd hemp (Set.nonempty_iff_ne_empty.mp hne)
      · exact hgood
  have hge := card_ge_of_hasCycleBound (by omega) (hcb n hn) D.toDA hrec
  refine ⟨hge, ?_⟩
  have hsq : 2 ^ n ≤ (3 * 2 ^ ((n - 2) / 2)) ^ 2 := by
    have hpow : 2 ^ n ≤ 8 * 2 ^ (2 * ((n - 2) / 2)) := by
      have hexp : n ≤ 3 + 2 * ((n - 2) / 2) := by omega
      calc 2 ^ n ≤ 2 ^ (3 + 2 * ((n - 2) / 2)) := Nat.pow_le_pow_right (by omega) hexp
        _ = 8 * 2 ^ (2 * ((n - 2) / 2)) := by rw [Nat.pow_add]
    calc 2 ^ n ≤ 8 * 2 ^ (2 * ((n - 2) / 2)) := hpow
      _ ≤ 9 * 2 ^ (2 * ((n - 2) / 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = (3 * 2 ^ ((n - 2) / 2)) ^ 2 := by
        rw [mul_pow, ← Nat.pow_mul, Nat.mul_comm ((n - 2) / 2) 2]; norm_num
  exact hsq.trans (Nat.pow_le_pow_left hge 2)

/-! ### Remark 1 (DMA, `main.tex:832`): Exponential Accepting-Set Lower Bound -/

/-- A `2 * n`-state deterministic Büchi automaton (hence a 2-color DPA and a `(2 * n, 4 * n)`
saturated FDFA) over `Fin n ⊕ Fin n`: `Sum.inl i` selects channel `i`, and `Sum.inr i` visits
an accepting state iff the active channel is `i`. -/
public def mullerWitnessDBA (n : ℕ) (hn : 0 < n) :
    DA.Buchi (Fin n × Bool) (Fin n ⊕ Fin n) where
  start := (⟨0, hn⟩, false)
  tr s a := match a with
    | Sum.inl i => (i, false)
    | Sum.inr i => (s.1, decide (s.1 = i))
  accept := { s | s.2 = true }

/-- **Remark 1 (DMA, `main.tex:832`)**: For every `n ≥ 1`, `mullerWitnessDBA n hn` is
characterized by a saturated FDFA of polynomial size `(2 * n, 4 * n)`, while every finite
deterministic Muller automaton recognizing its language has at least `2 ^ n - 1` accepting
state-sets (`2 ^ n - 1 ≤ M.accept.ncard`). -/
public theorem card_dma_accept_ge (n : ℕ) (hn : 0 < n) :
    let B := mullerWitnessDBA n hn
    (dbaToFDFA B).IsSaturated ∧
    (dbaToFDFA B).size = (2 * n, 4 * n) ∧
    Characterizes (dbaToFDFA B).language (ωAcceptor.language B) ∧
    ∀ {State : Type*} [Fintype State] (M : DA.Muller State (Fin n ⊕ Fin n)),
      ωAcceptor.language M = ωAcceptor.language B →
      2 ^ n - 1 ≤ M.accept.ncard := by
  classical
  intro B
  have hcardB : Fintype.card (Fin n × Bool) = 2 * n := by simp [Nat.mul_comm]
  refine ⟨isSaturated_dbaToFDFA B, ?_, characterizes_dbaToFDFA B, ?_⟩
  · rw [size_dbaToFDFA B, hcardB]
    exact Prod.ext rfl (by ring)
  · intro State _ M hlang
    have hB_inr : ∀ (j : Fin n) (b : Bool) (i : Fin n),
        ωAcceptor.Accepts ({ B with start := (j, b) } : DA.Buchi _ _)
          (constSeq (Sum.inr i)) ↔ j = i := by
      intro j b i
      have hrun : ∀ k, ({ B with start := (j, b) } : DA.Buchi _ _).run
          (constSeq (Sum.inr i)) (k + 1) = (j, decide (j = i)) := by
        intro k
        induction k with
        | zero =>
          change B.tr (j, b) (constSeq (Sum.inr i) 0) = (j, decide (j = i))
          rw [constSeq_apply]; rfl
        | succ k ih =>
          change B.tr (({ B with start := (j, b) } : DA.Buchi _ _).run
            (constSeq (Sum.inr i)) (k + 1)) (constSeq (Sum.inr i) (k + 1)) = (j, decide (j = i))
          rw [ih, constSeq_apply]; rfl
      change (∃ᶠ k in Filter.atTop,
        ({ B with start := (j, b) } : DA.Buchi _ _).run (constSeq (Sum.inr i)) k ∈ B.accept) ↔
        j = i
      rw [Filter.frequently_atTop]
      constructor
      · intro h
        obtain ⟨k, hk, hka⟩ := h 1
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [hrun k'] at hka
        exact of_decide_eq_true hka
      · rintro rfl N
        refine ⟨N + 1, by omega, ?_⟩
        rw [hrun N]
        change decide (j = j) = true
        simp
    have hB_mtr_inl : ∀ s u (i : Fin n), (B.mtr s (u ++ [Sum.inl i])).1 = i := by
      intro s u i
      rw [FLTS.mtr_append_eq, da_mtr_cons, da_mtr_nil]
      rfl
    have hB_mtr_in : ∀ (S : Finset (Fin n)) (s : Fin n × Bool) (u : List (Fin n ⊕ Fin n)),
        s.1 ∈ S → (∀ a ∈ u, ∀ j, a = Sum.inl j → j ∈ S) → (B.mtr s u).1 ∈ S := by
      intro S s u
      induction u generalizing s with
      | nil => intro hs _; exact hs
      | cons a u ih =>
        intro hs hall
        rw [da_mtr_cons]
        apply ih
        · cases a with
          | inl j => exact hall (Sum.inl j) List.mem_cons_self j rfl
          | inr j => exact hs
        · intro x hx j hxj
          exact hall x (List.mem_cons_of_mem a hx) j hxj
    let GoodFor (i : Fin n) (q : State) : Prop :=
      ωAcceptor.Accepts ({ M with start := q } : DA.Muller State (Fin n ⊕ Fin n))
        (constSeq (Sum.inr i))
    have hgood_iff : ∀ (u : List (Fin n ⊕ Fin n)) (i : Fin n),
        GoodFor i (M.mtr M.start u) ↔ (B.mtr B.start u).1 = i := by
      intro u i
      have hM : GoodFor i (M.mtr M.start u) ↔
          consList u (constSeq (Sum.inr i)) ∈ ωAcceptor.language M := by
        change (({ M with start := M.mtr M.start u }).run _).infOcc ∈ M.accept ↔
          (M.run (consList u (constSeq (Sum.inr i)))).infOcc ∈ M.accept
        rw [da_infOcc_consList]
      have hB : consList u (constSeq (Sum.inr i)) ∈ ωAcceptor.language B ↔
          ωAcceptor.Accepts ({ B with start := B.mtr B.start u } : DA.Buchi _ _)
            (constSeq (Sum.inr i)) := by
        change (∃ᶠ k in Filter.atTop, B.run (consList u (constSeq (Sum.inr i))) k ∈ B.accept) ↔
          (∃ᶠ k in Filter.atTop,
            ({ B with start := B.mtr B.start u } : DA.Buchi _ _).run
              (constSeq (Sum.inr i)) k ∈ B.accept)
        simp only [Filter.frequently_atTop]
        constructor
        · intro h N
          obtain ⟨k, hk, hka⟩ := h (u.length + N)
          refine ⟨k - u.length, by omega, ?_⟩
          rw [← da_run_consList B.toDA u (constSeq (Sum.inr i)) (k - u.length),
            show u.length + (k - u.length) = k by omega]
          exact hka
        · intro h N
          obtain ⟨k, hk, hka⟩ := h N
          refine ⟨u.length + k, by omega, ?_⟩
          rw [da_run_consList B.toDA u (constSeq (Sum.inr i)) k]
          exact hka
      rw [hM, hlang, hB]
      exact hB_inr (B.mtr B.start u).1 (B.mtr B.start u).2 i
    let wordOf (S : { S : Finset (Fin n) // S.Nonempty }) : UpPair (Fin n ⊕ Fin n) :=
      UpPair.mk [] (S.1.toList.flatMap (fun i => [Sum.inl i, Sum.inr i])) (by
        intro h
        obtain ⟨a, ha⟩ := S.2
        have hmem : Sum.inl a ∈ S.1.toList.flatMap (fun i => [Sum.inl i, Sum.inr i]) :=
          List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr ha, List.mem_cons_self⟩
        rw [h] at hmem
        simp at hmem)
    let f : { S : Finset (Fin n) // S.Nonempty } → Set State :=
      fun S => (M.run (wordOf S).toOmegaSequence).infOcc
    have hf_mem : ∀ S, f S ∈ M.accept := by
      intro S
      change (wordOf S).toOmegaSequence ∈ ωAcceptor.language M
      rw [hlang]
      obtain ⟨a, ha⟩ := S.2
      have hpair_mem : ∀ (l : List (Fin n)) (x : Fin n), x ∈ l →
          ∃ idx, ∃ hlt : idx + 1 < (l.flatMap (fun i => [Sum.inl i, Sum.inr i])).length,
            (l.flatMap (fun i => [Sum.inl i, Sum.inr i]))[idx]'(by omega) = Sum.inl x ∧
            (l.flatMap (fun i => [Sum.inl i, Sum.inr i]))[idx + 1]'hlt = Sum.inr x := by
        intro l x
        induction l with
        | nil => intro h; simp at h
        | cons y l ih =>
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact ⟨0, by simp, rfl, rfl⟩
          · obtain ⟨idx, hlt, h1, h2⟩ := ih hmem'
            exact ⟨idx + 2, by simp only [List.flatMap_cons, List.length_append, List.length_cons,
              List.length_nil]; omega, h1, h2⟩
      obtain ⟨idx, hlt, h1, h2⟩ := hpair_mem S.1.toList a (Finset.mem_toList.mpr ha)
      change ∃ᶠ k in Filter.atTop, B.run (wordOf S).toOmegaSequence k ∈ B.accept
      rw [Filter.frequently_atTop]
      intro N
      set L := (wordOf S).per.length
      have hL : 0 < L := (wordOf S).per_length_pos
      have hpre0 : (wordOf S).pre.length = 0 := rfl
      refine ⟨N * L + idx + 2, by have := Nat.le_mul_of_pos_right N hL; omega, ?_⟩
      have hw1 : (wordOf S).toOmegaSequence (N * L + idx) = Sum.inl a := by
        rw [UpPair.toOmegaSequence_ge _ (Nat.zero_le _), hpre0, Nat.sub_zero]
        have hmod : (N * L + idx) % L = idx := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hget : (wordOf S).per[(N * L + idx) % L]'(Nat.mod_lt _ hL) =
            (wordOf S).per[idx]'(by omega) := by congr 1
        exact hget.trans h1
      have hw2 : (wordOf S).toOmegaSequence (N * L + idx + 1) = Sum.inr a := by
        rw [UpPair.toOmegaSequence_ge _ (Nat.zero_le _), hpre0, Nat.sub_zero]
        have hmod : (N * L + idx + 1) % L = idx + 1 := by
          rw [show N * L + idx + 1 = N * L + (idx + 1) by omega,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
        have hget : (wordOf S).per[(N * L + idx + 1) % L]'(Nat.mod_lt _ hL) =
            (wordOf S).per[idx + 1]'hlt := by congr 1
        exact hget.trans h2
      have hstep1 : B.run (wordOf S).toOmegaSequence (N * L + idx + 1) = (a, false) := by
        change B.tr (B.run _ (N * L + idx)) ((wordOf S).toOmegaSequence (N * L + idx)) = _
        rw [hw1]; rfl
      have hstep2 : B.run (wordOf S).toOmegaSequence (N * L + idx + 2) = (a, true) := by
        change B.tr (B.run _ (N * L + idx + 1)) ((wordOf S).toOmegaSequence (N * L + idx + 1)) = _
        rw [hstep1, hw2]; simp [B, mullerWitnessDBA]
      rw [hstep2]; rfl
    have hrecover : ∀ (S : { S : Finset (Fin n) // S.Nonempty }) (i : Fin n),
        i ∈ S.1 ↔ ∃ q ∈ f S, GoodFor i q := by
      intro S i
      set L := (wordOf S).per.length
      have hL : 0 < L := (wordOf S).per_length_pos
      have hpre0 : (wordOf S).pre.length = 0 := rfl
      constructor
      · intro hi
        have hmem_inl : Sum.inl i ∈ (wordOf S).per :=
          List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr hi, List.mem_cons_self⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem_inl
        let seq : ωSequence State := ⟨fun m => M.run (wordOf S).toOmegaSequence (m * L + idx + 1)⟩
        obtain ⟨q, -, hq_freq⟩ :=
          (ωSequence.frequently_in_finite_type (s := Set.univ) (xs := seq)).mp
            (Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ => Set.mem_univ _))
        rw [Filter.frequently_atTop] at hq_freq
        refine ⟨q, ?_, ?_⟩
        · simp only [f, ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop]
          intro N
          obtain ⟨m, hm, hmq⟩ := hq_freq N
          exact ⟨m * L + idx + 1, by have := Nat.le_mul_of_pos_right m hL; omega, hmq⟩
        · obtain ⟨m, _, hmq⟩ := hq_freq 0
          set t := m * L + idx + 1
          have hq_eq : q = M.mtr M.start ((wordOf S).toOmegaSequence.extract 0 t) := by
            rw [DA.mtr_extract_eq_run]; exact hmq.symm
          rw [hq_eq, hgood_iff]
          have hex_split : (wordOf S).toOmegaSequence.extract 0 t =
              (wordOf S).toOmegaSequence.extract 0 (m * L + idx) ++ [Sum.inl i] := by
            rw [show t = (m * L + idx) + 1 by rfl,
              ← ωSequence.append_extract_extract (Nat.zero_le _) (Nat.le_succ _)]
            congr 1
            apply List.ext_getElem
            · simp
            · intro k hk1 hk2
              have hk0 : k = 0 := by simp only [List.length_singleton] at hk2; omega
              subst hk0
              rw [ωSequence.get_extract (by omega), Nat.add_zero,
                UpPair.toOmegaSequence_ge _ (Nat.zero_le _), hpre0, Nat.sub_zero]
              have hmod : (m * L + idx) % L = idx := by
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hidx]
              have hget' : (wordOf S).per[(m * L + idx) % L]'(Nat.mod_lt _ hL) =
                  (wordOf S).per[idx]'hidx := by congr 1
              exact hget'.trans hget
          rw [hex_split, hB_mtr_inl]
      · rintro ⟨q, hq_inf, hgood_q⟩
        simp only [f, ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop] at hq_inf
        obtain ⟨t, ht_ge, ht_eq⟩ := hq_inf L
        have hq_mtr : q = M.mtr M.start ((wordOf S).toOmegaSequence.extract 0 t) := by
          rw [DA.mtr_extract_eq_run]; exact ht_eq.symm
        rw [hq_mtr, hgood_iff] at hgood_q
        have hper0 : ∃ a₀ ∈ S.1, (wordOf S).per[0]'hL = Sum.inl a₀ := by
          cases hlist : S.1.toList with
          | nil =>
            obtain ⟨a, ha⟩ := S.2
            have := Finset.mem_toList.mpr ha
            rw [hlist] at this; simp at this
          | cons a₀ tl =>
            refine ⟨a₀, Finset.mem_toList.mp (by rw [hlist]; exact List.mem_cons_self), ?_⟩
            simp [wordOf, hlist]
        obtain ⟨a₀, ha₀, hper0_eq⟩ := hper0
        have ht_pos : 0 < t := lt_of_lt_of_le hL ht_ge
        have hex_cons : (wordOf S).toOmegaSequence.extract 0 t =
            Sum.inl a₀ :: (wordOf S).toOmegaSequence.extract 1 t := by
          apply List.ext_getElem
          · simp; omega
          · intro k hk1 hk2
            rw [ωSequence.get_extract (by simp at hk1; omega)]
            cases k with
            | zero =>
              simp only [Nat.zero_add, List.getElem_cons_zero]
              rw [UpPair.toOmegaSequence_ge _ (Nat.zero_le _)]
              simpa [wordOf] using hper0_eq
            | succ k =>
              simp only [List.getElem_cons_succ]
              rw [ωSequence.get_extract (by simp at hk1; omega)]
              congr 1; omega
        have hall_in : ∀ a ∈ (wordOf S).toOmegaSequence.extract 1 t, ∀ j,
            a = Sum.inl j → j ∈ S.1 := by
          intro a ha j hjeq
          subst hjeq
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ha
          rw [ωSequence.get_extract (by simp at hk; omega),
            UpPair.toOmegaSequence_ge _ (Nat.zero_le _)] at hget
          have hmem : Sum.inl j ∈ (wordOf S).per := by rw [← hget]; exact List.getElem_mem _
          obtain ⟨x, hx, hxin⟩ := List.mem_flatMap.mp hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq] at hxin
          subst hxin
          exact Finset.mem_toList.mp hx
        have hin : (B.mtr B.start ((wordOf S).toOmegaSequence.extract 0 t)).1 ∈ S.1 := by
          rw [hex_cons, da_mtr_cons]
          exact hB_mtr_in S.1 (B.tr B.start (Sum.inl a₀)) _ ha₀ hall_in
        rwa [hgood_q] at hin
    have hinj : Function.Injective f := by
      intro S₁ S₂ hfeq
      apply Subtype.ext
      ext i
      rw [hrecover S₁ i, hrecover S₂ i, hfeq]
    have hcard_dom : Fintype.card { S : Finset (Fin n) // S.Nonempty } = 2 ^ n - 1 := by
      have heq : Fintype.card { S : Finset (Fin n) // S.Nonempty } + 1 =
          Fintype.card (Finset (Fin n)) := by
        have h1 : Fintype.card { S : Finset (Fin n) // S ≠ ∅ } + 1 =
            Fintype.card (Finset (Fin n)) := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          have : 1 ≤ Fintype.card (Finset (Fin n)) := Fintype.card_pos_iff.mpr ⟨∅⟩
          omega
        have h2 : Fintype.card { S : Finset (Fin n) // S.Nonempty } =
            Fintype.card { S : Finset (Fin n) // S ≠ ∅ } :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun S => Finset.nonempty_iff_ne_empty)
        rw [h2]; exact h1
      rw [Fintype.card_finset, Fintype.card_fin] at heq
      omega
    have hle := Set.ncard_le_ncard (Set.range_subset_iff.mpr hf_mem) (Set.toFinite M.accept)
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, hcard_dom] at hle
    exact hle

/-- Boundary witness for **Remark 1 (`main.tex:829-830`)**: for `n = 1`, `langL 1` is recognized by
a 1-state deterministic Rabin automaton, whose state count satisfies `1 ^ 2 < 2 ^ 1`, confirming
that `n ≥ 2` in `card_dra_langL_ge` is sharp for the `2 ^ (n / 2)` lower bound. -/
public theorem exists_one_state_dra_langL_one :
    ∃ D : RabinDA Unit (Fin 1),
      ωAcceptor.language D = langL 1 ∧ (Fintype.card Unit) ^ 2 < 2 ^ 1 := by
  let D : RabinDA Unit (Fin 1) :=
    { start := (), tr := fun _ _ => (), numPairs := 1, bad := fun _ => ∅,
      good := fun _ => Set.univ }
  refine ⟨D, ?_, by decide⟩
  ext w
  have hw : w = constSeq (0 : Fin 1) := by
    ext k; exact congrArg Fin.val (Subsingleton.elim _ _)
  rw [hw]
  change constSeq 0 ∈ ωAcceptor.language D ↔ constSeq 0 ∈ langL 1
  rw [ωAcceptor.mem_language, RabinDA.accepts_iff, mem_langL_iff, constSeq_infOcc]
  refine iff_of_true ⟨0, Filter.Eventually.of_forall fun _ => Set.notMem_empty _,
    Filter.Frequently.of_forall fun _ => Set.mem_univ _⟩ ⟨fun _ => ?_, ?_⟩
  · simp [constSeq_apply]
  · simp

/-- Boundary witness for **Remark 1 (`main.tex:829-830`)**: for `n = 1`, `langL 1` is recognized by
a 1-state deterministic Streett automaton, whose state count satisfies `1 ^ 2 < 2 ^ 1`, confirming
that `n ≥ 2` in `card_dsa_langL_ge` is sharp for the `2 ^ (n / 2)` lower bound. -/
public theorem exists_one_state_dsa_langL_one :
    ∃ D : StreettDA Unit (Fin 1),
      ωAcceptor.language D = langL 1 ∧ (Fintype.card Unit) ^ 2 < 2 ^ 1 := by
  let D : StreettDA Unit (Fin 1) :=
    { start := (), tr := fun _ _ => (), numPairs := 0, bad := Fin.elim0,
      good := Fin.elim0 }
  refine ⟨D, ?_, by decide⟩
  ext w
  have hw : w = constSeq (0 : Fin 1) := by
    ext k; exact congrArg Fin.val (Subsingleton.elim _ _)
  rw [hw]
  change constSeq 0 ∈ ωAcceptor.language D ↔ constSeq 0 ∈ langL 1
  rw [ωAcceptor.mem_language, StreettDA.accepts_iff, mem_langL_iff, constSeq_infOcc]
  refine iff_of_true (fun i => Fin.elim0 i) ⟨fun _ => ?_, ?_⟩
  · simp [constSeq_apply]
  · simp

end

end Papers.arxiv_1612_08154
