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

public import Papers.arxiv_1607_02184.VaidyaOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vaidya Box-Splitting State Invariant and Initialization

Defines the global state invariant `VaidyaInv`, the two amortized potentials (`boxPot` and
`attrSum`), structural packing corollaries (`near_length_le`, `surv_length_le`,
`est_eq_nearestNeighborDist`), and the `O(d · n log n + n · Bd)` initialization routine
`vaidyaInitM` for Vaidya's all-nearest-neighbors algorithm (`main.tex:526-527`).

## Main definitions

* `boxPts`, `activeCount`, `boxPot`, `attrSum`.
* `VaidyaInv`: complete geometric, DLL, heap, `Near`, and `Attractors` invariant.
* `vaidyaInitM`: initializes the root box, `d`-axis sorted DLLs, initial distance estimates, and
  indexed max-diameter heap.

## Main results

* `VaidyaInv.nextId_add_one_lt_of_two_le`, `VaidyaInv.near_length_le`,
  `VaidyaInv.surv_length_le`, `VaidyaInv.est_eq_nearestNeighborDist`.
* `vaidyaInitM_spec_and_cost`.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow Finset

/-! ### State Potentials and Global Invariant -/

section Invariant

/-- The set of input point indices owned by box `b`. -/
def boxPts {n : ℕ} (boxOf : Fin n → Fin (2 * n)) (b : Fin (2 * n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ boxOf i = b

@[simp]
theorem mem_boxPts {n : ℕ} {boxOf : Fin n → Fin (2 * n)} {b : Fin (2 * n)} {i : Fin n} :
    i ∈ boxPts boxOf b ↔ boxOf i = b := by
  simp [boxPts]

theorem sum_replace_three {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f g : α → M) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hother : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = g x) :
    (∑ x : α, f x) + g a + g b + g c = (∑ x : α, g x) + f a + f b + f c := by
  classical
  have ha : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
  have hb : b ∈ (Finset.univ.erase a) := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hc : c ∈ ((Finset.univ.erase a).erase b) :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  have hf1 := Finset.add_sum_erase Finset.univ f ha
  have hf2 := Finset.add_sum_erase (Finset.univ.erase a) f hb
  have hf3 := Finset.add_sum_erase ((Finset.univ.erase a).erase b) f hc
  have hg1 := Finset.add_sum_erase Finset.univ g ha
  have hg2 := Finset.add_sum_erase (Finset.univ.erase a) g hb
  have hg3 := Finset.add_sum_erase ((Finset.univ.erase a).erase b) g hc
  have hrest : ∑ x ∈ (((Finset.univ.erase a).erase b).erase c), f x =
      ∑ x ∈ (((Finset.univ.erase a).erase b).erase c), g x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [Finset.mem_erase] at hx
    exact hother x hx.2.2.1 hx.2.1 hx.1
  rw [← hf1, ← hf2, ← hf3, ← hg1, ← hg2, ← hg3, hrest]
  abel

theorem filter_card_replace_three {α : Type*} [Fintype α]
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp_a : p a) (hp_b : ¬ p b) (hp_c : ¬ p c)
    (hq_a : ¬ q a) (hq_b : q b) (hq_c : q c)
    (hother : ∀ x, x ≠ a → x ≠ b → x ≠ c → (p x ↔ q x)) :
    (Finset.univ.filter q).card = (Finset.univ.filter p).card + 1 := by
  classical
  let S := Finset.univ.filter p
  let T := Finset.univ.filter q
  have hT_eq : T = insert b (insert c (S.erase a)) := by
    ext x
    simp only [T, S, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hxa : x = a
    · subst hxa; simp [hq_a, hab, hac]
    · by_cases hxb : x = b
      · subst hxb; simp [hq_b]
      · by_cases hxc : x = c
        · subst hxc; simp [hq_c]
        · simp [hxb, hxc, hxa, hother x hxa hxb hxc]
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_a⟩
  have hc_not : c ∉ S.erase a := fun h ↦ hp_c (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
  have hb_not : b ∉ insert c (S.erase a) := by
    simp only [S, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_and]
    exact ⟨hbc, fun _ ↦ hp_b⟩
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨a, haS⟩
  have hcard1 : (insert b (insert c (S.erase a))).card = (insert c (S.erase a)).card + 1 :=
    Finset.card_insert_of_notMem hb_not
  have hcard2 : (insert c (S.erase a)).card = (S.erase a).card + 1 :=
    Finset.card_insert_of_notMem hc_not
  have hcard3 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem haS
  change T.card = S.card + 1
  rw [hT_eq, hcard1, hcard2, hcard3]
  omega

/-- Number of currently active boxes in `st`. -/
@[expose]
def activeCount {R : Type} {n d : ℕ} (st : VaidyaState R n d) : ℕ :=
  (Finset.univ.filter fun b : Fin (2 * n) ↦ (vget st.boxes b).active = true).card

theorem activeCount_eq {R : Type} {n d : ℕ} (st : VaidyaState R n d) :
    activeCount st =
      (Finset.univ.filter fun b : Fin (2 * n) ↦ (vget st.boxes b).active = true).card := by rfl

/-- Total split entropy potential `∑_b splitPot (cnt b)` across all box slots (inactive boxes have
`cnt = 0`, contributing `0`). -/
@[expose]
noncomputable def boxPot {n d : ℕ} (st : VaidyaState ℝ n d) : ℝ :=
  ∑ b : Fin (2 * n), splitPot (vget st.boxes b).cnt

theorem boxPot_eq {n d : ℕ} (st : VaidyaState ℝ n d) :
    boxPot st = ∑ b : Fin (2 * n), splitPot (vget st.boxes b).cnt := by rfl

/-- Total attractor-list length across all box slots (inactive and singleton boxes have `[]`). -/
@[expose]
def attrSum {R : Type} {n d : ℕ} (st : VaidyaState R n d) : ℕ :=
  ∑ b : Fin (2 * n), (vget st.boxes b).attractors.length

theorem attrSum_eq {R : Type} {n d : ℕ} (st : VaidyaState R n d) :
    attrSum st = ∑ b : Fin (2 * n), (vget st.boxes b).attractors.length := by rfl

theorem boxPot_nonneg {n d : ℕ} (st : VaidyaState ℝ n d) : 0 ≤ boxPot st :=
  Finset.sum_nonneg fun _ _ ↦ splitPot_nonneg _

/-- Complete geometric, combinatorial, DLL, heap, `Near`, and `Attractors` invariant for Vaidya's
all-nearest-neighbors algorithm on an injective point set `p : Fin n → E` in `CoordSpace d E`. -/
structure VaidyaInv {n d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (CS : CoordSpace d E) (p : Fin n → E) (st : VaidyaState ℝ n d)
    (boxOf : Fin n → Fin (2 * n)) : Prop where
  /-- Allocation invariant: `nextId = 2 * activeCount - 1` and `1 ≤ activeCount`. -/
  active_pos : 1 ≤ activeCount st
  nextId_eq : st.nextId = 2 * activeCount st - 1
  /-- Every active box has an index strictly below `nextId`. -/
  active_lt_nextId : ∀ b : Fin (2 * n), (vget st.boxes b).active = true → b.val < st.nextId
  /-- Inactive boxes have `cnt = 0` and empty `attractors`. -/
  inactive_clean : ∀ b : Fin (2 * n), (vget st.boxes b).active = false →
    (vget st.boxes b).cnt = 0 ∧ (vget st.boxes b).attractors = []
  /-- Every input point belongs to an active box. -/
  boxOf_active : ∀ i : Fin n, (vget st.boxes (boxOf i)).active = true
  /-- Every active box has `cnt = |boxPts b| ≥ 1` and `rep ∈ boxPts b`. -/
  active_cnt : ∀ b : Fin (2 * n), (vget st.boxes b).active = true →
    (vget st.boxes b).cnt = (boxPts boxOf b).card ∧ 1 ≤ (vget st.boxes b).cnt ∧
    boxOf (vget st.boxes b).rep = b
  /-- Singleton active boxes have empty `near` and `attractors`. -/
  singleton_near_nil : ∀ b : Fin (2 * n), (vget st.boxes b).active = true →
    (vget st.boxes b).cnt = 1 → (vget st.boxes b).near = []
  singleton_attr_nil : ∀ b : Fin (2 * n), (vget st.boxes b).active = true →
    (vget st.boxes b).cnt = 1 → (vget st.boxes b).attractors = []
  /-- For every active box and axis `a`, `st.dlls[a]` represents a sorted list of `boxPts b`. -/
  dll_spec : ∀ (b : Fin (2 * n)), (vget st.boxes b).active = true → ∀ a : Fin d,
    ∃ L : List (Fin n), (∀ x, x ∈ L ↔ boxOf x = b) ∧
      (L.Pairwise fun u v ↦ CS.equiv (p u) a ≤ CS.equiv (p v) a) ∧
      (vget st.dlls a).Represents (vget (vget st.boxes b).heads a)
        (vget (vget st.boxes b).tails a) L
  /-- Exact tight bounding box (`lo`, `hi`, `dmax`, `longAxis`) for every active box. -/
  bbox_mem : ∀ b : Fin (2 * n), (vget st.boxes b).active = true → ∀ a : Fin d,
    (∀ i, boxOf i = b → vget (vget st.boxes b).lo a ≤ CS.equiv (p i) a ∧
      CS.equiv (p i) a ≤ vget (vget st.boxes b).hi a) ∧
    (∃ i, boxOf i = b ∧ CS.equiv (p i) a = vget (vget st.boxes b).lo a) ∧
    (∃ i, boxOf i = b ∧ CS.equiv (p i) a = vget (vget st.boxes b).hi a) ∧
    vget (vget st.boxes b).hi a - vget (vget st.boxes b).lo a ≤ (vget st.boxes b).dmax
  bbox_longAxis : ∀ b : Fin (2 * n), (vget st.boxes b).active = true →
    vget (vget st.boxes b).hi (vget st.boxes b).longAxis -
      vget (vget st.boxes b).lo (vget st.boxes b).longAxis = (vget st.boxes b).dmax
  /-- Unshrunk boxes contain `bbox`, are pairwise interior-disjoint, and have side `≥ dmax(b')/2`.
  -/
  ubox_sub : ∀ b : Fin (2 * n), (vget st.boxes b).active = true → ∀ a : Fin d,
    vget (vget st.boxes b).ulo a ≤ vget (vget st.boxes b).lo a ∧
    vget (vget st.boxes b).hi a ≤ vget (vget st.boxes b).uhi a
  ubox_disj : ∀ b₁ b₂ : Fin (2 * n),
    (vget st.boxes b₁).active = true → (vget st.boxes b₂).active = true → b₁ ≠ b₂ →
    ∃ a : Fin d, vget (vget st.boxes b₁).uhi a ≤ vget (vget st.boxes b₂).ulo a ∨
      vget (vget st.boxes b₂).uhi a ≤ vget (vget st.boxes b₁).ulo a
  ubox_side : ∀ b b' : Fin (2 * n),
    (vget st.boxes b).active = true → (vget st.boxes b').active = true → ∀ a : Fin d,
    (vget st.boxes b').dmax / 2 ≤
      vget (vget st.boxes b).uhi a - vget (vget st.boxes b).ulo a
  /-- Valid min-heap storing exactly active non-singleton boxes with key `-dmax`. -/
  heap_valid : st.heap.Valid
  heap_mem : ∀ b : Fin (2 * n),
    st.heap.mem b ↔ (vget st.boxes b).active = true ∧ 2 ≤ (vget st.boxes b).cnt
  heap_key : ∀ b : Fin (2 * n),
    st.heap.mem b → vget st.heap.key b = -(vget st.boxes b).dmax
  /-- Exact `Near` list for every active non-singleton box. -/
  near_nd : ∀ b : Fin (2 * n), (vget st.boxes b).active = true → 2 ≤ (vget st.boxes b).cnt →
    (vget st.boxes b).near.Nodup
  near_iff : ∀ b : Fin (2 * n), (vget st.boxes b).active = true → 2 ≤ (vget st.boxes b).cnt →
    ∀ c : Fin (2 * n), c ∈ (vget st.boxes b).near ↔
      (vget st.boxes c).active = true ∧ c ≠ b ∧
      boxesDistInf (vget (vget st.boxes b).lo) (vget (vget st.boxes b).hi)
        (vget (vget st.boxes c).lo) (vget (vget st.boxes c).hi) ≤
        (2 * (CS.ML : ℝ) * (CS.MU : ℝ)) * (vget st.boxes b).dmax
  /-- Every estimate `est[i]` is realized by some distinct point `k ≠ i`. -/
  est_ex : ∀ i : Fin n, ∃ k : Fin n, k ≠ i ∧ dist (p i) (p k) = vget st.est i
  /-- For every active singleton `i` and every `j ≠ i`, either `est[i] ≤ dist(p_i, p_j)` or
  `i ∈ Attractors(boxOf j)` (with `boxOf j` non-singleton). -/
  est_sing : ∀ i j : Fin n, (vget st.boxes (boxOf i)).cnt = 1 → j ≠ i →
    vget st.est i ≤ dist (p i) (p j) ∨
      (2 ≤ (vget st.boxes (boxOf j)).cnt ∧ i ∈ (vget st.boxes (boxOf j)).attractors)
  /-- Every active non-singleton box has duplicate-free `attractors` consisting of active
  singletons `i` satisfying `est[i] ≤ dist(p_i, p_{rep(b)})`. -/
  attr_nd : ∀ b : Fin (2 * n), (vget st.boxes b).active = true → 2 ≤ (vget st.boxes b).cnt →
    (vget st.boxes b).attractors.Nodup
  attr_mem : ∀ b : Fin (2 * n), (vget st.boxes b).active = true → 2 ≤ (vget st.boxes b).cnt →
    ∀ i ∈ (vget st.boxes b).attractors,
      (vget st.boxes (boxOf i)).cnt = 1 ∧
      vget st.est i ≤ dist (p i) (p (vget st.boxes b).rep)

namespace VaidyaInv

variable {n d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {CS : CoordSpace d E} {p : Fin n → E} {st : VaidyaState ℝ n d}
  {boxOf : Fin n → Fin (2 * n)}

theorem lo_le_hi (inv : VaidyaInv CS p st boxOf) {b : Fin (2 * n)}
    (hb : (vget st.boxes b).active = true) (a : Fin d) :
    vget (vget st.boxes b).lo a ≤ vget (vget st.boxes b).hi a := by
  have hrep := (inv.active_cnt b hb).2.2
  have hmem := (inv.bbox_mem b hb a).1 _ hrep
  linarith

theorem dmax_nonneg (inv : VaidyaInv CS p st boxOf) {b : Fin (2 * n)}
    (hb : (vget st.boxes b).active = true) :
    0 ≤ (vget st.boxes b).dmax := by
  have hax := inv.bbox_longAxis b hb
  have hle := inv.lo_le_hi hb (vget st.boxes b).longAxis
  linarith

theorem dmax_pos_of_two_le (inv : VaidyaInv CS p st boxOf) (hinj : Function.Injective p)
    {b : Fin (2 * n)} (hb : (vget st.boxes b).active = true) (h2 : 2 ≤ (vget st.boxes b).cnt) :
    0 < (vget st.boxes b).dmax := by
  have hcard : 1 < (boxPts boxOf b).card := by
    have := (inv.active_cnt b hb).1; omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  have hbi : boxOf i = b := (Finset.mem_filter.mp hi).2
  have hbj : boxOf j = b := (Finset.mem_filter.mp hj).2
  have hne_p : p i ≠ p j := fun h ↦ hij (hinj h)
  have hne_c : CS.equiv (p i) ≠ CS.equiv (p j) := fun h ↦ hne_p (CS.equiv.injective h)
  have hex : ∃ a : Fin d, CS.equiv (p i) a ≠ CS.equiv (p j) a := by
    by_contra hall
    push Not at hall
    exact hne_c (funext hall)
  obtain ⟨a, ha⟩ := hex
  have hmi := (inv.bbox_mem b hb a).1 i hbi
  have hmj := (inv.bbox_mem b hb a).1 j hbj
  have hdm := (inv.bbox_mem b hb a).2.2.2
  rcases lt_or_gt_of_ne ha with hlt | hlt <;> linarith

theorem eq_rep_of_cnt_one (inv : VaidyaInv CS p st boxOf) {b : Fin (2 * n)}
    (hb : (vget st.boxes b).active = true) (h1 : (vget st.boxes b).cnt = 1)
    {i : Fin n} (hi : boxOf i = b) :
    i = (vget st.boxes b).rep := by
  have hcard : (boxPts boxOf b).card = 1 := by
    have := (inv.active_cnt b hb).1; omega
  have hrep : (vget st.boxes b).rep ∈ boxPts boxOf b :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inv.active_cnt b hb).2.2⟩
  have him : i ∈ boxPts boxOf b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  rw [hx, Finset.mem_singleton] at him hrep
  exact him.trans hrep.symm

theorem dmax_eq_zero_of_cnt_one (inv : VaidyaInv CS p st boxOf) {b : Fin (2 * n)}
    (hb : (vget st.boxes b).active = true) (h1 : (vget st.boxes b).cnt = 1) :
    (vget st.boxes b).dmax = 0 := by
  let a := (vget st.boxes b).longAxis
  obtain ⟨i, hbi, hlo⟩ := (inv.bbox_mem b hb a).2.1
  obtain ⟨j, hbj, hhi⟩ := (inv.bbox_mem b hb a).2.2.1
  have hi_eq := inv.eq_rep_of_cnt_one hb h1 hbi
  have hj_eq := inv.eq_rep_of_cnt_one hb h1 hbj
  have hax := inv.bbox_longAxis b hb
  change vget (vget st.boxes b).hi a - vget (vget st.boxes b).lo a = (vget st.boxes b).dmax at hax
  rw [← hax, ← hlo, ← hhi, hi_eq, hj_eq, sub_self]

theorem sum_cnt_eq (inv : VaidyaInv CS p st boxOf) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * n) ↦ (vget st.boxes b).active = true),
      (vget st.boxes b).cnt = n := by
  have h1 : ∀ b ∈ Finset.univ.filter (fun b : Fin (2 * n) ↦ (vget st.boxes b).active = true),
      (vget st.boxes b).cnt = (boxPts boxOf b).card := fun b hb ↦
    (inv.active_cnt b (Finset.mem_filter.mp hb).2).1
  rw [Finset.sum_congr rfl h1]
  have hpart : (Finset.univ.filter fun b : Fin (2 * n) ↦ (vget st.boxes b).active = true).biUnion
      (boxPts boxOf) = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, boxPts, iff_true]
    exact ⟨boxOf i, inv.boxOf_active i, rfl⟩
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter fun b : Fin (2 * n) ↦ (vget st.boxes b).active = true) :
        Set (Fin (2 * n))) (boxPts boxOf) := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, Fintype.card_fin]

theorem activeCount_le (inv : VaidyaInv CS p st boxOf) :
    activeCount st ≤ n := by
  let S := Finset.univ.filter fun b : Fin (2 * n) ↦ (vget st.boxes b).active = true
  have hle : S.card ≤ ∑ b ∈ S, (vget st.boxes b).cnt := by
    calc
      S.card = ∑ _b ∈ S, 1 := by simp
      _ ≤ ∑ b ∈ S, (vget st.boxes b).cnt :=
        Finset.sum_le_sum fun b hb ↦ (inv.active_cnt b (Finset.mem_filter.mp hb).2).2.1
  have hsum := inv.sum_cnt_eq
  change ∑ b ∈ S, (vget st.boxes b).cnt = n at hsum
  change S.card ≤ n
  omega

theorem nextId_add_one_lt_of_two_le (inv : VaidyaInv CS p st boxOf) {b : Fin (2 * n)}
    (hb : (vget st.boxes b).active = true) (h2 : 2 ≤ (vget st.boxes b).cnt) :
    activeCount st + 1 ≤ n ∧ st.nextId + 1 < 2 * n := by
  let S := Finset.univ.filter fun c : Fin (2 * n) ↦ (vget st.boxes c).active = true
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  have hsum : ∑ c ∈ S, (vget st.boxes c).cnt = n := inv.sum_cnt_eq
  have hsplit := Finset.add_sum_erase S (fun c ↦ (vget st.boxes c).cnt) hbS
  have hrest : (S.erase b).card ≤ ∑ c ∈ S.erase b, (vget st.boxes c).cnt := by
    calc
      (S.erase b).card = ∑ _c ∈ S.erase b, 1 := by simp
      _ ≤ ∑ c ∈ S.erase b, (vget st.boxes c).cnt :=
        Finset.sum_le_sum fun c hc ↦
          (inv.active_cnt c (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).2).2.1
  have hcard_er : (S.erase b).card + 1 = S.card := by
    rw [Finset.card_erase_of_mem hbS]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨b, hbS⟩
    omega
  have hac : activeCount st = S.card := rfl
  have hni := inv.nextId_eq
  have hpos := inv.active_pos
  omega

/-- Every active non-singleton box has `|Near(b)| ≤ vaidyaNearCap d CS.ML CS.MU`. -/
theorem near_length_le (inv : VaidyaInv CS p st boxOf) (hinj : Function.Injective p)
    {b : Fin (2 * n)} (hb : (vget st.boxes b).active = true) (h2 : 2 ≤ (vget st.boxes b).cnt) :
    (vget st.boxes b).near.length ≤ vaidyaNearCap d CS.ML CS.MU := by
  classical
  set S : Finset (Fin (2 * n)) := (vget st.boxes b).near.toFinset
  have hlen : (vget st.boxes b).near.length = S.card :=
    (List.toFinset_card_of_nodup (inv.near_nd b hb h2)).symm
  have hW : 0 < (vget st.boxes b).dmax := inv.dmax_pos_of_two_le hinj hb h2
  have hpack := vaidya_box_packing_card_le (β := Fin (2 * n)) (d := d)
    (W := (vget st.boxes b).dmax) (R := 2 * (CS.ML : ℝ) * (CS.MU : ℝ))
    hW (by positivity)
    (lo₀ := vget (vget st.boxes b).lo) (hi₀ := vget (vget st.boxes b).hi)
    (fun a ↦ ⟨inv.lo_le_hi hb a, (inv.bbox_mem b hb a).2.2.2⟩)
    (S := S)
    (lo := fun c ↦ vget (vget st.boxes c).lo)
    (hi := fun c ↦ vget (vget st.boxes c).hi)
    (ulo := fun c ↦ vget (vget st.boxes c).ulo)
    (uhi := fun c ↦ vget (vget st.boxes c).uhi)
    (fun c hc a ↦ inv.ubox_side c b ((inv.near_iff b hb h2 c).mp (List.mem_toFinset.mp hc)).1 hb a)
    (fun c hc a ↦
      have hc_act := ((inv.near_iff b hb h2 c).mp (List.mem_toFinset.mp hc)).1
      ⟨(inv.ubox_sub c hc_act a).1, inv.lo_le_hi hc_act a, (inv.ubox_sub c hc_act a).2⟩)
    (fun c hc ↦ ((inv.near_iff b hb h2 c).mp (List.mem_toFinset.mp hc)).2.2)
    (fun c₁ h₁ c₂ h₂ hne ↦ inv.ubox_disj c₁ c₂
      ((inv.near_iff b hb h2 c₁).mp (List.mem_toFinset.mp h₁)).1
      ((inv.near_iff b hb h2 c₂).mp (List.mem_toFinset.mp h₂)).1 hne)
  have hcast : ((vaidyaNearCap d CS.ML CS.MU : ℕ) : ℝ) =
      (4 * (2 * (CS.ML : ℝ) * (CS.MU : ℝ)) + 4) ^ d := by
    rw [vaidyaNearCap_eq]; push_cast; congr 1; ring
  rw [← hcast] at hpack
  rw [hlen]
  exact_mod_cast hpack

/-- For a box `b*` maximizing `dmax` over all active boxes, at most `vaidyaSurvCap d CS.ML CS.MU`
elements of `b*.attractors` survive the pruning test. -/
theorem surv_length_le (inv : VaidyaInv CS p st boxOf) (hn : 2 ≤ n) (hinj : Function.Injective p)
    {bStar : Fin (2 * n)} (hb : (vget st.boxes bStar).active = true)
    (h2 : 2 ≤ (vget st.boxes bStar).cnt)
    (hmax : ∀ c : Fin (2 * n), (vget st.boxes c).active = true →
      (vget st.boxes c).dmax ≤ (vget st.boxes bStar).dmax) :
    ((vget st.boxes bStar).attractors.filter fun i ↦
      decide (dist (p i) (p (vget st.boxes bStar).rep) -
        (CS.MU : ℝ) * (vget st.boxes bStar).dmax ≤ vget st.est i)).length ≤
      vaidyaSurvCap d CS.ML CS.MU := by
  classical
  let bxS := vget st.boxes bStar
  let surv := bxS.attractors.filter fun i ↦
    decide (dist (p i) (p bxS.rep) - (CS.MU : ℝ) * bxS.dmax ≤ vget st.est i)
  have hsurv_nd : surv.Nodup := (inv.attr_nd bStar hb h2).filter _
  set S : Finset (Fin n) := surv.toFinset
  have hlen : surv.length = S.card := (List.toFinset_card_of_nodup hsurv_nd).symm
  have hW : 0 < bxS.dmax := inv.dmax_pos_of_two_le hinj hb h2
  have hrep_mem : ∀ a, vget bxS.lo a ≤ CS.equiv (p bxS.rep) a ∧
      CS.equiv (p bxS.rep) a ≤ vget bxS.hi a := fun a ↦
    (inv.bbox_mem bStar hb a).1 bxS.rep (inv.active_cnt bStar hb).2.2
  have hcard : S.card ≤ vaidyaSurvCap d CS.ML CS.MU := by
    refine vaidya_surviving_attractors_card_le CS hW
      (lo₀ := vget bxS.lo) (hi₀ := vget bxS.hi)
      (fun a ↦ ⟨inv.lo_le_hi hb a, (inv.bbox_mem bStar hb a).2.2.2⟩)
      (x₀ := p bxS.rep) hrep_mem (S := S)
      (ulo := fun i ↦ vget (vget st.boxes (boxOf i)).ulo)
      (uhi := fun i ↦ vget (vget st.boxes (boxOf i)).uhi)
      (fun i _ a ↦ inv.ubox_side (boxOf i) bStar (inv.boxOf_active i) hb a)
      (fun i _ a ↦
        have hact := inv.boxOf_active i
        have hsub := inv.ubox_sub (boxOf i) hact a
        have hbm := (inv.bbox_mem (boxOf i) hact a).1 i rfl
        ⟨hsub.1.trans hbm.1, hbm.2.trans hsub.2⟩)
      (fun i₁ h₁ i₂ h₂ hne ↦ by
        have hm1 := List.mem_filter.mp (List.mem_toFinset.mp h₁)
        have hm2 := List.mem_filter.mp (List.mem_toFinset.mp h₂)
        have hc1 := (inv.attr_mem bStar hb h2 i₁ hm1.1).1
        have hbox_ne : boxOf i₁ ≠ boxOf i₂ := fun heq ↦ by
          have e1 := inv.eq_rep_of_cnt_one (inv.boxOf_active i₁) hc1 rfl
          have e2 := inv.eq_rep_of_cnt_one (inv.boxOf_active i₁) hc1 heq.symm
          exact hne (e1.trans e2.symm)
        exact inv.ubox_disj (boxOf i₁) (boxOf i₂) (inv.boxOf_active i₁) (inv.boxOf_active i₂)
          hbox_ne)
      (fun i hi ↦ by
        have hm := List.mem_filter.mp (List.mem_toFinset.mp hi)
        have hpr : dist (p i) (p bxS.rep) - (CS.MU : ℝ) * bxS.dmax ≤ vget st.est i :=
          decide_eq_true_eq.mp hm.2
        have hc1 : (vget st.boxes (boxOf i)).cnt = 1 := (inv.attr_mem bStar hb h2 i hm.1).1
        have hcard_n : 2 ≤ Fintype.card (Fin n) := by simpa using hn
        obtain ⟨j, hji, hj_eq⟩ := exists_nearestNeighbor p hcard_n i
        have hest_le : vget st.est i ≤ nearestNeighborDist p i + (CS.MU : ℝ) * bxS.dmax := by
          rcases inv.est_sing i j hc1 hji with hle | ⟨h2j, hij_att⟩
          · have hmu_nn : 0 ≤ (CS.MU : ℝ) * bxS.dmax := mul_nonneg (Nat.cast_nonneg _) hW.le
            linarith
          · have hact_j := inv.boxOf_active j
            have hle_rep := (inv.attr_mem (boxOf j) hact_j h2j i hij_att).2
            have hdm_j_nn := inv.dmax_nonneg hact_j
            have hdist_j : dist (p j) (p (vget st.boxes (boxOf j)).rep) ≤
                (CS.MU : ℝ) * (vget st.boxes (boxOf j)).dmax :=
              dist_le_MU_mul_dmax CS hdm_j_nn
                (fun a ↦ (inv.bbox_mem (boxOf j) hact_j a).2.2.2)
                (fun a ↦ (inv.bbox_mem (boxOf j) hact_j a).1 j rfl)
                (fun a ↦ (inv.bbox_mem (boxOf j) hact_j a).1 _
                  (inv.active_cnt (boxOf j) hact_j).2.2)
            have htri : dist (p i) (p (vget st.boxes (boxOf j)).rep) ≤
                dist (p i) (p j) + dist (p j) (p (vget st.boxes (boxOf j)).rep) :=
              dist_triangle _ _ _
            have hmax_j := hmax (boxOf j) hact_j
            have hmu_le : (CS.MU : ℝ) * (vget st.boxes (boxOf j)).dmax ≤ (CS.MU : ℝ) * bxS.dmax :=
              mul_le_mul_of_nonneg_left hmax_j (Nat.cast_nonneg _)
            linarith
        linarith)
  exact hlen ▸ hcard

/-- When the non-singleton heap is empty, every estimate equals the exact nearest-neighbor
distance. -/
theorem est_eq_nearestNeighborDist (inv : VaidyaInv CS p st boxOf)
    (hdone : st.heap.peekMin = none) (i : Fin n) :
    vget st.est i = nearestNeighborDist p i := by
  have hno_mem := (inv.heap_valid.peekMin_spec.1.mp hdone).2
  have hall_one : ∀ b : Fin (2 * n), (vget st.boxes b).active = true →
      (vget st.boxes b).cnt = 1 := fun b hb ↦ by
    have hnot2 : ¬ (2 ≤ (vget st.boxes b).cnt) := fun h2 ↦
      hno_mem b ((inv.heap_mem b).mpr ⟨hb, h2⟩)
    have h1 := (inv.active_cnt b hb).2.1
    omega
  obtain ⟨k, hki, hkeq⟩ := inv.est_ex i
  have hge : nearestNeighborDist p i ≤ vget st.est i := by
    rw [← hkeq]
    exact nearestNeighborDist_le p hki.symm
  have hle : vget st.est i ≤ nearestNeighborDist p i := by
    have hcard_n : 2 ≤ Fintype.card (Fin n) := by
      have hne : Fintype.card (Fin n) ≠ 0 := by
        rw [Fintype.card_fin]; exact fun h ↦ by have := i.isLt; omega
      have hne1 : Fintype.card (Fin n) ≠ 1 := by
        intro h1
        have hsub : Subsingleton (Fin n) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
        exact hki (Subsingleton.elim k i)
      omega
    obtain ⟨j, hji, hj_eq⟩ := exists_nearestNeighbor p hcard_n i
    rw [← hj_eq]
    have hci : (vget st.boxes (boxOf i)).cnt = 1 := hall_one (boxOf i) (inv.boxOf_active i)
    have hcj : (vget st.boxes (boxOf j)).cnt = 1 := hall_one (boxOf j) (inv.boxOf_active j)
    rcases inv.est_sing i j hci hji with hle' | ⟨h2j, _⟩
    · exact hle'
    · omega
  exact le_antisymm hle hge

end VaidyaInv

end Invariant

/-! ### Vaidya Algorithm Initialization -/

section InitAlgo

/-- Initialize Vaidya's state with a single root box `0` containing all `n` points (`2 ≤ n`,
`1 ≤ d`) in `O(d · n log n + n · Bd)` queries. -/
def vaidyaInitM {R Q : Type} {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (coordM : Fin n → Fin d → RealM R Q R)
    (distM : Fin n → Fin n → RealM R Q R) : RealM R Q (VaidyaState R n d) := do
  let z0 ← rOfNat 0
  let est0 ← initEstM hn z0 distM
  let (dlls0, heads0, tails0) ← initAxesM coordM
  let p0 : Fin n := ⟨0, by omega⟩
  let a0 : Fin d := ⟨0, hd⟩
  let (lo0, hi0, dmax0, ax0) ← boxBBoxM hd coordM heads0 tails0 p0
  let uhi0 ← forFinM d (Vector.replicate d z0) fun a acc ↦ do
    let u ← rAdd (vget lo0 a) dmax0
    pure (vset acc a u)
  let rep0 := (vget heads0 a0).getD p0
  let rootBox : VaidyaBox R n d :=
    { active := true
      cnt := n
      rep := rep0
      heads := heads0
      tails := tails0
      lo := lo0
      hi := hi0
      ulo := lo0
      uhi := uhi0
      dmax := dmax0
      longAxis := ax0
      near := []
      attractors := [] }
  let boxes0 := vset (Vector.replicate (2 * n) (VaidyaBox.empty z0 p0 a0)) ⟨0, by omega⟩ rootBox
  let negDmax0 ← rSub z0 dmax0
  let heap0 ← IdxMinHeap.upsertM (IdxMinHeap.empty' (2 * n) z0) ⟨0, by omega⟩ negDmax0
  pure ⟨dlls0, boxes0, est0, heap0, 1⟩

private theorem sorted_head_tail_bounds {n : ℕ} {f : Fin n → ℝ} {L : List (Fin n)}
    (hsort : L.Pairwise fun u v ↦ f u ≤ f v) (hne : L ≠ []) :
    ∃ u₀ u₁ : Fin n, L.head? = some u₀ ∧ L.getLast? = some u₁ ∧ u₀ ∈ L ∧ u₁ ∈ L ∧
      (∀ x ∈ L, f u₀ ≤ f x ∧ f x ≤ f u₁) := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    obtain ⟨hx_le, hrest_sort⟩ := List.pairwise_cons.mp hsort
    cases rest with
    | nil =>
      refine ⟨x, x, rfl, rfl, List.mem_cons_self, List.mem_cons_self, fun y hy ↦ ?_⟩
      rw [List.mem_singleton.mp hy]
      exact ⟨le_rfl, le_rfl⟩
    | cons y ys =>
      obtain ⟨u₀, u₁, hh, ht, _, hu₁_mem, hbd⟩ := ih hrest_sort (List.cons_ne_nil y ys)
      have hlast : (x :: y :: ys).getLast? = some u₁ := by
        simpa [List.getLast?_cons_cons] using ht
      refine ⟨x, u₁, rfl, hlast, List.mem_cons_self, List.mem_cons_of_mem _ hu₁_mem, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨le_rfl, hx_le u₁ hu₁_mem⟩
      · exact ⟨hx_le z hz', (hbd z hz').2⟩

/-- Full specification and query-cost bound of `vaidyaInitM`. -/
theorem vaidyaInitM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d Bc Bd : ℕ}
    (hn : 2 ≤ n) (hd : 1 ≤ d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {p : Fin n → E}
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hc_ev : ∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (p v) a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (p u) (p v))
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd) :
    let st := (vaidyaInitM hn hd coordM distM).eval (RealOp.honest inp)
    VaidyaInv CS p st (fun _ ↦ ⟨0, by omega⟩) ∧
    activeCount st = 1 ∧
    boxPot st = splitPot n ∧
    attrSum st = 0 ∧
    (vaidyaInitM hn hd coordM distM).countQueries (RealOp.honest inp) ≤
      n * (Bd + 1) + d * (n * (Bc + 3 + 2 * Nat.clog 2 n) + 2 * Bc + 6) +
        (2 * Bc + 3 * Nat.clog 2 (2 * n + 1) + 9) := by
  classical
  let b0 : Fin (2 * n) := ⟨0, by omega⟩
  let p0 : Fin n := ⟨0, by omega⟩
  let a0 : Fin d := ⟨0, hd⟩
  obtain ⟨hest_ex, hest_c⟩ := initEstM_spec_and_cost (Q := Q) inp hn hd_ev hdB
  obtain ⟨haxes_spec, haxes_c⟩ := initAxesM_spec_and_cost (Q := Q) inp hc_ev hcB
  set est0 := (initEstM hn (0 : ℝ) distM).eval (RealOp.honest inp)
  set axesOut := (initAxesM coordM).eval (RealOp.honest inp)
  set dlls0 := axesOut.1
  set heads0 := axesOut.2.1
  set tails0 := axesOut.2.2
  obtain ⟨hlo_ev, hhi_ev, hdmax_le, hdmax_eq, hbbox_c⟩ :=
    boxBBoxM_spec_and_cost (Q := Q) inp hd hc_ev hcB heads0 tails0 p0
  set bboxOut := (boxBBoxM hd coordM heads0 tails0 p0).eval (RealOp.honest inp)
  set lo0 := bboxOut.1
  set hi0 := bboxOut.2.1
  set dmax0 := bboxOut.2.2.1
  set ax0 := bboxOut.2.2.2
  let uhiStep : Fin d → Vector ℝ d → RealM ℝ Q (Vector ℝ d) := fun a acc ↦ do
    let u ← rAdd (vget lo0 a) dmax0
    pure (vset acc a u)
  have huhi_loop : ∀ (k : ℕ) (hk : k ≤ d) (a : Fin d), a.val < k →
      vget ((forFinAux d uhiStep k hk (Vector.replicate d 0)).eval (RealOp.honest inp)) a =
        vget lo0 a + dmax0 := by
    intro k hk
    induction k with
    | zero => intro a ha; omega
    | succ k ih =>
      intro a ha
      rw [eval_forFinAux_succ]
      simp only [uhiStep, FreeM.eval_bind, eval_rAdd, FreeM.eval_pure]
      by_cases hak : a = ⟨k, hk⟩
      · subst hak; simp [vget_vset_self]
      · have ha_lt : a.val < k := by
          have : a.val ≠ k := fun h ↦ hak (Fin.ext h)
          omega
        rw [vget_vset_ne _ _ (Ne.symm hak)]
        exact ih (Nat.le_of_succ_le hk) a ha_lt
  set uhi0 := (forFinM d (Vector.replicate d (0 : ℝ)) uhiStep).eval (RealOp.honest inp)
  have huhi_ev : ∀ a : Fin d, vget uhi0 a = vget lo0 a + dmax0 := fun a ↦ by
    dsimp only [uhi0]; rw [eval_forFinM]; exact huhi_loop d le_rfl a a.isLt
  have huhi_c : (forFinM d (Vector.replicate d (0 : ℝ)) uhiStep).countQueries
      (RealOp.honest inp) ≤ d * 2 :=
    cost_forFinM_le (Q := Q) inp (B := 1) fun a _ ↦ by
      simp [uhiStep, cost_rAdd]
  let rep0 := (vget heads0 a0).getD p0
  let rootBox : VaidyaBox ℝ n d :=
    ⟨true, n, rep0, heads0, tails0, lo0, hi0, lo0, uhi0, dmax0, ax0, [], []⟩
  let boxes0 := vset (Vector.replicate (2 * n) (VaidyaBox.empty (0 : ℝ) p0 a0)) b0 rootBox
  obtain ⟨hheap_val, hheap_mem0, hheap_mem_ne, hheap_key0, _⟩ :=
    IdxMinHeap.upsertM_spec (Q := Q) inp (IdxMinHeap.Valid.empty' (2 * n) 0) b0 (0 - dmax0)
  have hheap_c := IdxMinHeap.upsertM_cost (Q := Q) inp (IdxMinHeap.empty' (2 * n) 0) b0 (0 - dmax0)
  set heap0 := (IdxMinHeap.upsertM (Q := Q) (IdxMinHeap.empty' (2 * n) 0) b0 (0 - dmax0)).eval
    (RealOp.honest inp)
  let st0 : VaidyaState ℝ n d := ⟨dlls0, boxes0, est0, heap0, 1⟩
  have hev : (vaidyaInitM hn hd coordM distM).eval (RealOp.honest inp) = st0 := by
    simp [vaidyaInitM, est0, axesOut, dlls0, heads0, tails0, bboxOut, lo0, hi0, dmax0, ax0,
      uhi0, uhiStep, rep0, rootBox, boxes0, b0, p0, a0, heap0, st0]
  have hbox_act : ∀ b : Fin (2 * n), (vget boxes0 b).active = true ↔ b = b0 := fun b ↦ by
    by_cases hb : b = b0
    · subst hb; simp [boxes0, rootBox, vget_vset_self]
    · simp [boxes0, vget_vset_ne _ _ (Ne.symm hb), hb]
  have hac_eq : activeCount st0 = 1 := by
    unfold activeCount
    have hfilt : (Finset.univ.filter fun b : Fin (2 * n) ↦ (vget st0.boxes b).active = true) =
        {b0} := by
      ext b; simp [st0, hbox_act]
    rw [hfilt, Finset.card_singleton]
  have hpot_eq : boxPot st0 = splitPot n := by
    unfold boxPot
    rw [Finset.sum_eq_single b0]
    · simp [st0, boxes0, rootBox, vget_vset_self]
    · intro b _ hne
      simp [st0, boxes0, vget_vset_ne _ _ (Ne.symm hne), splitPot_zero]
    · intro h; exact absurd (Finset.mem_univ b0) h
  have hattr_eq : attrSum st0 = 0 := by
    unfold attrSum
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = b0
    · subst hb; simp [st0, boxes0, rootBox, vget_vset_self]
    · simp [st0, boxes0, vget_vset_ne _ _ (Ne.symm hb)]
  have hbbox_b0 : ∀ a : Fin d,
      (∀ i : Fin n, vget lo0 a ≤ CS.equiv (p i) a ∧ CS.equiv (p i) a ≤ vget hi0 a) ∧
      (∃ i : Fin n, CS.equiv (p i) a = vget lo0 a) ∧
      (∃ i : Fin n, CS.equiv (p i) a = vget hi0 a) := by
    intro a
    obtain ⟨L, hL_perm, hL_sort, hL_rep⟩ := haxes_spec a
    have hL_ne : L ≠ [] := fun h ↦ by
      have := hL_perm.length_eq
      rw [h, List.length_nil, List.length_finRange] at this
      omega
    obtain ⟨u₀, u₁, hh, ht, hu₀_mem, hu₁_mem, hbd⟩ := sorted_head_tail_bounds hL_sort hL_ne
    have hhd_eq : (vget heads0 a).getD p0 = u₀ := by
      have := hL_rep.head_eq; rw [hh] at this; rw [this]; rfl
    have htl_eq : (vget tails0 a).getD p0 = u₁ := by
      have := hL_rep.tail_eq; rw [ht] at this; rw [this]; rfl
    have hlo_a : vget lo0 a = CS.equiv (p u₀) a := by rw [hlo_ev a, hhd_eq]
    have hhi_a : vget hi0 a = CS.equiv (p u₁) a := by rw [hhi_ev a, htl_eq]
    refine ⟨fun i ↦ ?_, ⟨u₀, hlo_a.symm⟩, ⟨u₁, hhi_a.symm⟩⟩
    have hi_mem : i ∈ L := hL_perm.mem_iff.mpr (List.mem_finRange i)
    rw [hlo_a, hhi_a]
    exact hbd i hi_mem
  have hdmax0_nn : 0 ≤ dmax0 := by
    obtain ⟨hmem, _, _⟩ := hbbox_b0 ax0
    have hm := hmem p0
    linarith [hdmax_eq]
  have hinv : VaidyaInv CS p st0 (fun _ ↦ b0) :=
    { active_pos := by rw [hac_eq]
      nextId_eq := by rw [hac_eq]
      active_lt_nextId := fun b hb ↦ by
        have hEq := (hbox_act b).mp hb; rw [hEq]; dsimp [b0, st0]; omega
      inactive_clean := fun b hb ↦ by
        have hne : b ≠ b0 := fun h ↦ by
          have := (hbox_act b).mpr h; simp [st0, hb] at this
        simp [st0, boxes0, vget_vset_ne _ _ (Ne.symm hne)]
      boxOf_active := fun _ ↦ (hbox_act b0).mpr rfl
      active_cnt := fun b hb ↦ by
        have hEq := (hbox_act b).mp hb; subst hEq
        simp [st0, boxes0, vget_vset_self, rootBox, boxPts]
        omega
      singleton_near_nil := fun b hb h1 ↦ by
        have hEq := (hbox_act b).mp hb; subst hEq
        simp [st0, boxes0, vget_vset_self, rootBox]
      singleton_attr_nil := fun b hb h1 ↦ by
        have hEq := (hbox_act b).mp hb; subst hEq
        simp [st0, boxes0, vget_vset_self, rootBox]
      dll_spec := fun b hb a ↦ by
        have hEq := (hbox_act b).mp hb; subst hEq
        obtain ⟨L, hL_perm, hL_sort, hL_rep⟩ := haxes_spec a
        refine ⟨L, fun x ↦ ?_, hL_sort, ?_⟩
        · simp [hL_perm.mem_iff]
        · simpa [st0, boxes0, vget_vset_self, rootBox, dlls0, heads0, tails0] using hL_rep
      bbox_mem := fun b hb a ↦ by
        have hEq := (hbox_act b).mp hb; subst hEq
        obtain ⟨h1, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hbbox_b0 a
        refine ⟨fun x _ ↦ ?_, ⟨i, rfl, ?_⟩, ⟨j, rfl, ?_⟩, ?_⟩
        · simpa [st0, boxes0, vget_vset_self, rootBox] using h1 x
        · simpa [st0, boxes0, vget_vset_self, rootBox] using hi
        · simpa [st0, boxes0, vget_vset_self, rootBox] using hj
        · simpa [st0, boxes0, vget_vset_self, rootBox] using hdmax_le a
      bbox_longAxis := fun b hb ↦ by
        have hEq := (hbox_act b).mp hb; subst hEq
        simpa [st0, boxes0, vget_vset_self, rootBox] using hdmax_eq
      ubox_sub := fun b hb a ↦ by
        have hEq := (hbox_act b).mp hb; subst hEq
        simp only [st0, boxes0, vget_vset_self, rootBox, huhi_ev a]
        exact ⟨le_rfl, by linarith [hdmax_le a]⟩
      ubox_disj := fun b₁ b₂ h1 h2 hne ↦
        absurd (((hbox_act b₁).mp h1).trans ((hbox_act b₂).mp h2).symm) hne
      ubox_side := fun b b' hb hb' a ↦ by
        have hEq1 := (hbox_act b).mp hb
        have hEq2 := (hbox_act b').mp hb'
        subst hEq1; subst hEq2
        simp only [st0, boxes0, vget_vset_self, rootBox, huhi_ev a]
        linarith
      heap_valid := hheap_val
      heap_mem := fun b ↦ by
        by_cases hb : b = b0
        · subst hb
          simp only [st0, boxes0, vget_vset_self, rootBox]
          exact ⟨fun _ ↦ ⟨trivial, hn⟩, fun _ ↦ hheap_mem0⟩
        · simp only [st0, boxes0, vget_vset_ne _ _ (Ne.symm hb), vget_replicate,
            VaidyaBox.empty_active]
          constructor
          · intro hm
            have := (hheap_mem_ne b hb).mp hm
            exact absurd this (IdxMinHeap.mem_empty' (2 * n) 0 b)
          · rintro ⟨hbad, _⟩; exact False.elim (Bool.false_ne_true hbad)
      heap_key := fun b hm ↦ by
        by_cases hb : b = b0
        · subst hb
          simp only [st0, boxes0, vget_vset_self, rootBox, zero_sub] at hheap_key0 ⊢
          exact hheap_key0
        · exact absurd ((hheap_mem_ne b hb).mp hm) (IdxMinHeap.mem_empty' (2 * n) 0 b)
      near_nd := fun b hb _ ↦ by
        have hEq := (hbox_act b).mp hb; subst hEq
        simp [st0, boxes0, vget_vset_self, rootBox]
      near_iff := fun b hb _ c ↦ by
        have hEq := (hbox_act b).mp hb; subst hEq
        simp only [st0, boxes0, vget_vset_self, rootBox, List.not_mem_nil, false_iff, not_and]
        intro hc_act hne
        exact absurd ((hbox_act c).mp hc_act) hne
      est_ex := hest_ex
      est_sing := fun i _ h1 _ ↦ by
        simp only [st0, boxes0, vget_vset_self, rootBox] at h1
        omega
      attr_nd := fun b hb _ ↦ by
        have hEq := (hbox_act b).mp hb; subst hEq
        simp [st0, boxes0, vget_vset_self, rootBox]
      attr_mem := fun b hb _ i hi ↦ by
        have hEq := (hbox_act b).mp hb; subst hEq
        simp [st0, boxes0, vget_vset_self, rootBox] at hi }
  have hcost : (vaidyaInitM hn hd coordM distM).countQueries (RealOp.honest inp) ≤
      n * (Bd + 1) + d * (n * (Bc + 3 + 2 * Nat.clog 2 n) + 2 * Bc + 6) +
        (2 * Bc + 3 * Nat.clog 2 (2 * n + 1) + 9) := by
    unfold vaidyaInitM
    simp only [FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_zero, cost_rSub,
      eval_rSub, FreeM.countQueries_pure, add_zero]
    change 1 + ((initEstM hn (0 : ℝ) distM).countQueries (RealOp.honest inp) +
      ((initAxesM coordM).countQueries (RealOp.honest inp) +
      ((boxBBoxM hd coordM heads0 tails0 p0).countQueries (RealOp.honest inp) +
      ((forFinM d (Vector.replicate d (0 : ℝ)) uhiStep).countQueries (RealOp.honest inp) +
      (1 + (IdxMinHeap.upsertM (Q := Q) (IdxMinHeap.empty' (2 * n) 0) b0 (0 - dmax0)).countQueries
        (RealOp.honest inp)))))) ≤ _
    have hmul : d * (n * (Bc + 3 + 2 * Nat.clog 2 n) + 2 * Bc + 6) =
        d * (n * (Bc + 3 + 2 * Nat.clog 2 n) + 1) + d * (2 * Bc + 3) + d * 2 := by ring
    omega
  rw [hev]
  exact ⟨hinv, hac_eq, hpot_eq, hattr_eq, hcost⟩

end InitAlgo

end Papers.arxiv_1607_02184
