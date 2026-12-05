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

public import Papers.arxiv_1602_00912.Defs

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# Piterman (2006) Determinization of Nondeterministic Büchi Automata to Parity Automata

Implements Piterman's compact Safra-tree determinization (`PTree m`, `pitermanStep`) converting an
`m`-state nondeterministic Büchi automaton (`NBA m α`) into a deterministic parity automaton with
at most `(m + 1) ^ (2 * m)` tree states and `2 * m + 1` min-parity priorities (`1 .. 2 * m + 1`),
together with its complete two-way acceptance equivalence (`piterman_accepts_iff`).

This provides the deterministic parity automaton core used in `EmptinessExpTime.lean` to construct
the finite non-emptiness parity game (Section 6 Proposition, `main.tex:695-698`) and prove
`EXPTIME` membership for alternating tree automaton non-emptiness and modal $\mu$-calculus
satisfiability (Section 7 Proposition, `main.tex:725-727`).

## Main definitions

- `NBA`: finite-state nondeterministic Büchi automaton on `Fin m`.
- `PTree`: compact Piterman–Safra tree on `Fin m` satisfying the five structural invariants.
- `pitermanInit`, `pitermanStep`, `pitermanRun`, `pitermanPrio`: deterministic parity automaton
  transition function, run, and min-parity priority stream.

## Main results

- `ptree_card_le`: `Fintype.card (PTree m) ≤ (m + 1) ^ (2 * m)`.
- `piterman_accepts_iff`: `B.Accepts w ↔ pitermanMinAccepts B w` (and max-parity complement form
  `piterman_not_accepts_iff_maxParity`).
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

/-! ### Part 1: Nondeterministic Büchi Automata -/

/-- A nondeterministic Büchi automaton on `m` states `Fin m` over alphabet `Σ`. -/
@[ext]
structure NBA (m : ℕ) (α : Type*) where
  /-- Set of initial states. -/
  init : Finset (Fin m)
  /-- Nondeterministic transition relation. -/
  trans : Fin m → α → Finset (Fin m)
  /-- Büchi accepting state set. -/
  acc : Finset (Fin m)

namespace NBA

/-- An infinite word `w : ℕ → α` is accepted by `B` iff `B` has an infinite run starting in
`B.init` that visits `B.acc` infinitely often. -/
@[expose] def Accepts {m : ℕ} {α : Type*} (B : NBA m α) (w : ℕ → α) : Prop :=
  ∃ ρ : ℕ → Fin m,
    ρ 0 ∈ B.init ∧
    (∀ t, ρ (t + 1) ∈ B.trans (ρ t) (w t)) ∧
    (∃ᶠ t in atTop, ρ t ∈ B.acc)

end NBA

/-! ### Part 2: Compact Piterman–Safra Trees -/

/-- A compact Piterman–Safra tree on at most `m` nodes (`0, ..., size - 1`), ordered by creation
age (`parent v = some u → u < v`), with subset-monotone, sibling-disjoint, strictly proper labels.
-/
@[ext]
structure PTree (m : ℕ) where
  /-- Number of active tree nodes (`size ≤ m`). -/
  size : ℕ
  /-- Upper bound on the number of active nodes. -/
  hsize : size ≤ m
  /-- Parent pointer for each node (`none` for root `0` and inactive nodes). -/
  parent : Fin m → Option (Fin m)
  /-- Label subset of `Fin m` at each node (nonempty iff active). -/
  label : Fin m → Finset (Fin m)
  /-- Active nodes are exactly `{v | v.1 < size}`. -/
  hactive : ∀ v : Fin m, (label v).Nonempty ↔ v.1 < size
  /-- Root `0` (when active) has parent `none`. -/
  hroot : ∀ h : 0 < m, parent ⟨0, h⟩ = none
  /-- Every nonzero active node has a strictly older parent. -/
  hparent_active : ∀ v : Fin m, 0 < v.1 → v.1 < size → ∃ u : Fin m, parent v = some u ∧ u.1 < v.1
  /-- Inactive nodes have parent `none`. -/
  hparent_inactive : ∀ v : Fin m, size ≤ v.1 → parent v = none
  /-- Child labels are subsets of parent labels. -/
  hsub : ∀ v u : Fin m, parent v = some u → label v ⊆ label u
  /-- Distinct siblings have disjoint labels. -/
  hdisj : ∀ v₁ v₂ u : Fin m, v₁ ≠ v₂ → parent v₁ = some u → parent v₂ = some u →
    Disjoint (label v₁) (label v₂)
  /-- Every active node holds at least one state not in any of its children. -/
  hproper : ∀ u : Fin m, u.1 < size → ∃ q ∈ label u, ∀ v : Fin m, parent v = some u → q ∉ label v

namespace PTree

/-- Empty Piterman tree (`size = 0`). -/
@[expose, simps] def empty (m : ℕ) : PTree m where
  size := 0
  hsize := Nat.zero_le m
  parent _ := none
  label _ := ∅
  hactive _ := by simp
  hroot _ := rfl
  hparent_active _ _ h := by omega
  hparent_inactive _ _ := rfl
  hsub _ _ h := by cases h
  hdisj _ _ _ _ h _ := by cases h
  hproper _ h := by omega

/-- Initial Piterman tree for a set of initial states `I : Finset (Fin m)`. -/
@[expose] def ofInit {m : ℕ} (I : Finset (Fin m)) : PTree m :=
  if hI : I.Nonempty then
    have hm : 0 < m := by obtain ⟨q, _⟩ := hI; exact Nat.lt_of_le_of_lt (Nat.zero_le _) q.2
    { size := 1
      hsize := hm
      parent := fun _ => none
      label := fun v => if v.1 = 0 then I else ∅
      hactive := fun v => by
        split_ifs with h0
        · simp [hI, h0]
        · simp; omega
      hroot := fun _ => rfl
      hparent_active := fun _ h1 h2 => by omega
      hparent_inactive := fun _ _ => rfl
      hsub := fun _ _ h => by cases h
      hdisj := fun _ _ _ _ h _ => by cases h
      hproper := fun u hu => by
        have hu0 : u.1 = 0 := by omega
        obtain ⟨q, hq⟩ := hI
        exact ⟨q, by simp [hu0, hq], fun _ hp => by cases hp⟩ }
  else
    empty m

theorem ofInit_size {m : ℕ} (I : Finset (Fin m)) :
    (ofInit I).size = if I.Nonempty then 1 else 0 := by
  unfold ofInit; split_ifs <;> rfl

theorem ofInit_parent {m : ℕ} (I : Finset (Fin m)) (v : Fin m) :
    (ofInit I).parent v = none := by
  unfold ofInit; split_ifs <;> rfl

theorem ofInit_label {m : ℕ} (I : Finset (Fin m)) (v : Fin m) :
    (ofInit I).label v = if I.Nonempty ∧ v.1 = 0 then I else ∅ := by
  unfold ofInit
  by_cases hI : I.Nonempty
  · simp [hI]
  · simp [hI, empty]

/-- `u` is an ancestor-or-equal of `v` under `T.parent`, decided in at most `m` steps. -/
@[expose] def isAncAux {m : ℕ} (par : Fin m → Option (Fin m)) : ℕ → Fin m → Fin m → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
      if u = v then true
      else match par v with
        | none => false
        | some p => isAncAux par k u p

@[simp] theorem isAncAux_zero {m : ℕ} (par : Fin m → Option (Fin m)) (u v : Fin m) :
    isAncAux par 0 u v = decide (u = v) := rfl

@[simp] theorem isAncAux_succ {m : ℕ} (par : Fin m → Option (Fin m)) (k : ℕ) (u v : Fin m) :
    isAncAux par (k + 1) u v =
      if u = v then true
      else match par v with | none => false | some p => isAncAux par k u p := rfl

private theorem isAncAux_mono {m : ℕ} (T : PTree m) {k : ℕ} {u v : Fin m}
    (h : isAncAux T.parent k u v = true) : u.1 ≤ v.1 := by
  induction k generalizing v with
  | zero => simp only [isAncAux, decide_eq_true_eq] at h; subst h; exact le_rfl
  | succ k ih =>
    simp only [isAncAux] at h
    split_ifs at h with huv
    · subst huv; exact le_rfl
    · cases hp : T.parent v with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h
        have hpu : p.1 < v.1 := by
          by_cases hv0 : v.1 = 0
          · have h0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) v.2
            have hv : v = ⟨0, h0⟩ := Fin.ext hv0
            rw [hv, T.hroot h0] at hp; cases hp
          · by_cases hvact : v.1 < T.size
            · obtain ⟨p', hp', hlt⟩ := T.hparent_active v (by omega) hvact
              rw [hp, Option.some.injEq] at hp'; subst hp'; exact hlt
            · rw [T.hparent_inactive v (by omega)] at hp; cases hp
        have := ih h; omega

private theorem label_subset_of_isAncAux {m : ℕ} (T : PTree m) {k : ℕ} {u v : Fin m}
    (h : isAncAux T.parent k u v = true) : T.label v ⊆ T.label u := by
  induction k generalizing v with
  | zero => simp only [isAncAux, decide_eq_true_eq] at h; subst h; exact Finset.Subset.rfl
  | succ k ih =>
    simp only [isAncAux] at h
    split_ifs at h with huv
    · subst huv; exact Finset.Subset.rfl
    · cases hp : T.parent v with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h
        exact (T.hsub v p hp).trans (ih h)

private theorem isAncAux_of_mem_both' {m : ℕ} (T : PTree m) :
    ∀ (s : ℕ) (u v : Fin m) (q : Fin m),
      u.1 + v.1 ≤ s → u.1 ≤ v.1 → q ∈ T.label u → q ∈ T.label v →
      isAncAux T.parent v.1 u v = true := by
  intro s
  induction s with
  | zero =>
    intro u v _ hs _ _ _
    have huv : u = v := Fin.ext (by omega)
    have hv0 : v.1 = 0 := by omega
    rw [hv0]; simp [isAncAux, huv]
  | succ s ih =>
    intro u v q hs hle hqu hqv
    by_cases huv : u = v
    · cases hv : v.1 with
      | zero => simp [isAncAux, huv]
      | succ k => simp [isAncAux, huv]
    · have hlt : u.1 < v.1 := lt_of_le_of_ne hle fun heq => huv (Fin.ext heq)
      have hvact : v.1 < T.size := (T.hactive v).mp ⟨q, hqv⟩
      obtain ⟨p, hp, hpv⟩ := T.hparent_active v (by omega) hvact
      have hqp : q ∈ T.label p := T.hsub v p hp hqv
      have hup : u.1 ≤ p.1 := by
        by_contra hgt
        push Not at hgt
        -- Then `p.1 < u.1 < v.1` and `q ∈ label p ∩ label u`, so `p` is an ancestor of `u`!
        -- Let `w` be the child of `p` on the path from `u` to `p`: then `w ≠ v` (since `w ≤ u <
        -- v`),
        -- yet `parent w = some p = parent v` and `q ∈ label w ∩ label v`, contradicting `hdisj`!
        have hstep : ∀ (t : ℕ) (x : Fin m), x.1 ≤ t → p.1 < x.1 → q ∈ T.label x →
            ∃ w : Fin m, w.1 ≤ x.1 ∧ T.parent w = some p ∧ q ∈ T.label w := by
          intro t
          induction t with
          | zero => intro x hx hpx _; omega
          | succ t iht =>
            intro x hx hpx hqx
            have hxact : x.1 < T.size := (T.hactive x).mp ⟨q, hqx⟩
            obtain ⟨px, hpx_eq, hpx_lt⟩ := T.hparent_active x (by omega) hxact
            have hqpx : q ∈ T.label px := T.hsub x px hpx_eq hqx
            by_cases hpxp : px = p
            · exact ⟨x, le_rfl, hpxp ▸ hpx_eq, hqx⟩
            · have hpx_gt : p.1 < px.1 := by
                by_contra hle'
                push Not at hle'
                have hpx_lt_p : px.1 < p.1 := lt_of_le_of_ne hle' fun heq => hpxp (Fin.ext heq)
                have hanc := ih px p q (by omega) (le_of_lt hpx_lt_p) hqpx hqp
                -- Impossible? No, `px` CAN be a strict ancestor of `p`!
                -- Wait: if `px` is an ancestor of `p`, then on the path from `p` to `px` there is a
                -- child `w'` of `px`
                -- with `w' ≠ x` (since `w' ≤ p < x`) and `q ∈ label w' ∩ label x`, contradicting
                -- `hdisj`!
                have hclimb : ∀ (r : ℕ) (y : Fin m), y.1 ≤ r → y.1 ≤ p.1 → px.1 < y.1 →
                    isAncAux T.parent y.1 px y = true → q ∈ T.label y →
                    ∃ w' : Fin m, w'.1 ≤ y.1 ∧ T.parent w' = some px ∧ q ∈ T.label w' := by
                  intro r
                  induction r with
                  | zero => intro y hy _ h1 _ _; omega
                  | succ r ihr =>
                    intro y hy hyp h1 hanc' hqy
                    have hyact : y.1 < T.size := (T.hactive y).mp ⟨q, hqy⟩
                    obtain ⟨py, hpy_eq, hpy_lt⟩ := T.hparent_active y (by omega) hyact
                    by_cases hpypx : py = px
                    · exact ⟨y, le_rfl, hpypx ▸ hpy_eq, hqy⟩
                    · have hpy_anc : isAncAux T.parent py.1 px py = true :=
                        ih px py q (by omega) (by
                          cases hy1 : y.1 with
                          | zero => omega
                          | succ k =>
                            simp only [hy1, isAncAux, show px ≠ y from fun h => by subst h; omega,
                              ↓reduceIte, hpy_eq] at hanc'
                            exact isAncAux_mono T hanc') hqpx (T.hsub y py hpy_eq hqy)
                      have hpy_gt : px.1 < py.1 :=
                        lt_of_le_of_ne (isAncAux_mono T hpy_anc) fun heq => hpypx (Fin.ext heq.symm)
                      obtain ⟨w', hw'le, hw'p, hqw'⟩ := ihr py (by omega) (by omega) hpy_gt hpy_anc
                        (T.hsub y py hpy_eq hqy)
                      exact ⟨w', hw'le.trans (le_of_lt hpy_lt), hw'p, hqw'⟩
                obtain ⟨w', hw'le, hw'p, hqw'⟩ := hclimb p.1 p le_rfl le_rfl hpx_lt_p hanc hqp
                have hne : w' ≠ x := fun h => by subst h; omega
                exact Finset.disjoint_left.mp (T.hdisj w' x px hne hw'p hpx_eq) hqw' hqx
              obtain ⟨w, hwle, hwp, hqw⟩ := iht px (by omega) hpx_gt hqpx
              exact ⟨w, hwle.trans (le_of_lt hpx_lt), hwp, hqw⟩
        obtain ⟨w, hwle, hwp, hqw⟩ := hstep u.1 u le_rfl hgt hqu
        have hne : w ≠ v := fun h => by subst h; omega
        exact Finset.disjoint_left.mp (T.hdisj w v p hne hwp hp) hqw hqv
      have hsub_anc := ih u p q (by omega) hup hqu hqp
      -- Lift `isAncAux T.parent p.1 u p` to `isAncAux T.parent (v.1 - 1) u p`
      have hlift : ∀ {k₁ k₂ : ℕ} {a b : Fin m}, k₁ ≤ k₂ →
          isAncAux T.parent k₁ a b = true → isAncAux T.parent k₂ a b = true := by
        intro k₁
        induction k₁ with
        | zero =>
          intro k₂ a b _ h0
          simp only [isAncAux, decide_eq_true_eq] at h0; subst h0
          cases k₂ <;> simp [isAncAux]
        | succ k₁ ihk =>
          intro k₂ a b hle h1
          cases k₂ with
          | zero => omega
          | succ k₂ =>
            simp only [isAncAux] at h1 ⊢
            split_ifs at h1 ⊢ with hab
            · rfl
            · cases hp' : T.parent b with
              | none => rw [hp'] at h1; cases h1
              | some p' => rw [hp'] at h1; exact ihk (by omega) h1
      cases hv : v.1 with
      | zero => omega
      | succ k =>
        simp only [isAncAux, huv, ↓reduceIte, hp]
        exact hlift (by omega) hsub_anc

/-- Deepest node in `T` containing state `q`, if any. -/
@[expose] def deepest {m : ℕ} (T : PTree m) (q : Fin m) : Option (Fin m) :=
  ((List.finRange m).reverse.find? fun v => decide (q ∈ T.label v))

theorem deepest_eq_find {m : ℕ} (T : PTree m) (q : Fin m) :
    T.deepest q = ((List.finRange m).reverse.find? fun v => decide (q ∈ T.label v)) :=
  rfl

theorem label_iff_isAnc_deepest {m : ℕ} (T : PTree m) (v q : Fin m) :
    q ∈ T.label v ↔ ∃ d, T.deepest q = some d ∧ isAncAux T.parent m v d = true := by
  have hlift : ∀ {k₁ k₂ : ℕ} {a b : Fin m}, k₁ ≤ k₂ →
      isAncAux T.parent k₁ a b = true → isAncAux T.parent k₂ a b = true := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ a b _ h0
      simp only [isAncAux, decide_eq_true_eq] at h0; subst h0
      cases k₂ <;> simp [isAncAux]
    | succ k₁ ihk =>
      intro k₂ a b hle h1
      cases k₂ with
      | zero => omega
      | succ k₂ =>
        simp only [isAncAux] at h1 ⊢
        split_ifs at h1 ⊢ with hab
        · rfl
        · cases hp' : T.parent b with
          | none => rw [hp'] at h1; cases h1
          | some p' => rw [hp'] at h1; exact ihk (by omega) h1
  constructor
  · intro hqv
    cases hf : T.deepest q with
    | none =>
      have hnone := List.find?_eq_none.mp hf v (by simp)
      simp [hqv] at hnone
    | some d =>
      have hqd : q ∈ T.label d := by simpa using List.find?_some hf
      have hvle : v.1 ≤ d.1 := by
        obtain ⟨_, a, b, heq, hna⟩ := List.find?_eq_some_iff_append.mp hf
        have hvmem : v ∈ a ++ d :: b := by rw [← heq]; simp
        simp only [List.mem_append, List.mem_cons] at hvmem
        rcases hvmem with hva | rfl | hvb
        · exact absurd (decide_eq_true hqv) (by simpa using hna v hva)
        · exact le_rfl
        · have hpw : List.Pairwise (fun x y : Fin m => y.1 < x.1) (List.finRange m).reverse := by
            rw [List.pairwise_reverse]
            exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simp [hij]
          rw [heq, List.pairwise_append] at hpw
          have := (List.pairwise_cons.mp hpw.2.1).1 v hvb
          omega
      exact ⟨d, rfl, hlift (le_of_lt d.2) (isAncAux_of_mem_both' T (v.1 +
        d.1) v d q le_rfl hvle hqv hqd)⟩
  · rintro ⟨d, hd, hanc⟩
    have hqd : q ∈ T.label d := by simpa using List.find?_some hd
    exact label_subset_of_isAncAux T hanc hqd

/-- A `PTree m` is uniquely determined by `(T.parent, T.deepest)`, giving `≤ (m + 1) ^ (2 * m)`
states. -/
theorem ptree_injective_parent_deepest (m : ℕ) :
    Function.Injective (fun T : PTree m => (T.parent, T.deepest)) := by
  intro T₁ T₂ heq
  have hp : T₁.parent = T₂.parent := congrArg Prod.fst heq
  have hd : T₁.deepest = T₂.deepest := congrArg Prod.snd heq
  have hlab : T₁.label = T₂.label := by
    funext v; ext q
    rw [label_iff_isAnc_deepest T₁, label_iff_isAnc_deepest T₂, hp, hd]
  have hsz : T₁.size = T₂.size := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (T₁.hactive ⟨T₁.size, lt_of_lt_of_le hlt T₂.hsize⟩).not.mpr (by simp)
      have h2 := (T₂.hactive ⟨T₁.size, lt_of_lt_of_le hlt T₂.hsize⟩).mpr hlt
      rw [hlab] at h1; exact h1 h2
    · have h1 := (T₁.hactive ⟨T₂.size, lt_of_lt_of_le hgt T₁.hsize⟩).mpr hgt
      have h2 := (T₂.hactive ⟨T₂.size, lt_of_lt_of_le hgt T₁.hsize⟩).not.mpr (by simp)
      rw [hlab] at h1; exact h2 h1
  exact PTree.ext hsz hp hlab

noncomputable instance instFintypePTree (m : ℕ) : Fintype (PTree m) :=
  Fintype.ofInjective (fun T : PTree m => (T.parent, T.deepest))
    (ptree_injective_parent_deepest m)

theorem ptree_card_le (m : ℕ) : Fintype.card (PTree m) ≤ (m + 1) ^ (2 * m) := by
  calc Fintype.card (PTree m)
      ≤ Fintype.card ((Fin m → Option (Fin m)) × (Fin m → Option (Fin m))) :=
        Fintype.card_le_of_injective _ (ptree_injective_parent_deepest m)
    _ = (m + 1) ^ m * (m + 1) ^ m := by
        simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_option]
    _ = (m + 1) ^ (2 * m) := by rw [← pow_add, two_mul]

end PTree

/-! ### Part 3: Piterman's Five-Step Deterministic Transition -/

section PitermanTransition

variable {m : ℕ} {α : Type*} (B : NBA m α) (T : PTree m) (a : α)

/-- Step 1–2 parent map on `Fin (2 * m)`: old nodes `< T.size` keep their parent; newly spawned
nodes `T.size + v` (`v < T.size`) have parent `v`. -/
@[expose] def rawParent (w : Fin (2 * m)) : Option (Fin (2 * m)) :=
  if h1 : w.1 < T.size then
    (T.parent ⟨w.1, lt_of_lt_of_le h1 T.hsize⟩).map fun p => ⟨p.1, by omega⟩
  else if h2 : w.1 < 2 * T.size then
    some ⟨w.1 - T.size, by have := T.hsize; omega⟩
  else
    none

theorem rawParent_of_lt {w : Fin (2 * m)} (h1 : w.1 < T.size) :
    rawParent T w =
      (T.parent ⟨w.1, lt_of_lt_of_le h1 T.hsize⟩).map fun p => ⟨p.1, by omega⟩ := by
  simp [rawParent, h1]

theorem rawParent_of_ge_lt {w : Fin (2 * m)} (h1 : T.size ≤ w.1) (h2 : w.1 < 2 * T.size) :
    rawParent T w = some ⟨w.1 - T.size, by have := T.hsize; omega⟩ := by
  simp [rawParent, Nat.not_lt_of_ge h1, h2]

theorem rawParent_of_ge {w : Fin (2 * m)} (h2 : 2 * T.size ≤ w.1) :
    rawParent T w = none := by
  simp [rawParent, show ¬ w.1 < T.size by omega, show ¬ w.1 < 2 * T.size by omega]

theorem rawParent_eq (w : Fin (2 * m)) :
    rawParent T w =
      if h1 : w.1 < T.size then
        (T.parent ⟨w.1, lt_of_lt_of_le h1 T.hsize⟩).map fun p => ⟨p.1, by omega⟩
      else if w.1 < 2 * T.size then
        some ⟨w.1 - T.size, by have := T.hsize; omega⟩
      else none :=
  rfl

theorem rawParent_lt {w p : Fin (2 * m)} (hp : rawParent T w = some p) : p.1 < w.1 := by
  unfold rawParent at hp
  split_ifs at hp with h1 h2
  · simp only [Option.map_eq_some_iff] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    by_cases hw0 : w.1 = 0
    · have hm : 0 < m := by have := T.hsize; omega
      have : (⟨w.1, lt_of_lt_of_le h1 T.hsize⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hw0
      rw [this, T.hroot hm] at hp₀; cases hp₀
    · obtain ⟨u, hu, hlt⟩ := T.hparent_active ⟨w.1, lt_of_lt_of_le h1 T.hsize⟩ (by simp; omega) h1
      rw [hp₀, Option.some.injEq] at hu; subst hu; exact hlt
  · simp only [Option.some.injEq] at hp; subst hp; dsimp only; omega

theorem rawParent_lt_size {w p : Fin (2 * m)} (hp : rawParent T w = some p) :
    p.1 < T.size := by
  have hlt := rawParent_lt T hp
  unfold rawParent at hp
  split_ifs at hp with h1 h2
  · omega
  · simp only [Option.some.injEq] at hp; subst hp; dsimp only; omega

/-- Step 1–2 pre-merge label on `Fin (2 * m)`. -/
@[expose] def rawLabel (w : Fin (2 * m)) : Finset (Fin m) :=
  if h1 : w.1 < T.size then
    (T.label ⟨w.1, lt_of_lt_of_le h1 T.hsize⟩).biUnion fun q => B.trans q a
  else if h2 : w.1 < 2 * T.size then
    ((T.label ⟨w.1 - T.size, by have := T.hsize; omega⟩).biUnion fun q => B.trans q a) ∩ B.acc
  else
    ∅

theorem rawLabel_eq (w : Fin (2 * m)) :
    rawLabel B T a w =
      if h1 : w.1 < T.size then
        (T.label ⟨w.1, lt_of_lt_of_le h1 T.hsize⟩).biUnion fun q => B.trans q a
      else if h2 : w.1 < 2 * T.size then
        ((T.label ⟨w.1 - T.size, by have := T.hsize; omega⟩).biUnion fun q => B.trans q a) ∩ B.acc
      else ∅ :=
  rfl

/-- Step 3 horizontally merged and parent-intersected label, defined by strong recursion on `w`. -/
@[expose] def mergeLabel (w : Fin (2 * m)) : Finset (Fin m) :=
  match hp : rawParent T w with
  | none => if w.1 < T.size then rawLabel B T a w else ∅
  | some p =>
      have hpw : p.1 < w.1 := rawParent_lt T hp
      let older : Finset (Fin m) :=
        Finset.univ.biUnion fun w' : Fin (2 * m) =>
          if _ : w'.1 < w.1 then
            if rawParent T w' = some p then mergeLabel w' else ∅
          else ∅
      (rawLabel B T a w ∩ mergeLabel p) \ older
termination_by w.1

theorem mergeLabel_none {w : Fin (2 * m)} (hp : rawParent T w = none) :
    mergeLabel B T a w = if w.1 < T.size then rawLabel B T a w else ∅ := by
  rw [mergeLabel]; split <;> simp_all

theorem mergeLabel_some {w p : Fin (2 * m)} (hp : rawParent T w = some p) :
    mergeLabel B T a w = (rawLabel B T a w ∩ mergeLabel B T a p) \
      Finset.univ.biUnion fun w' : Fin (2 * m) =>
        if w'.1 < w.1 then if rawParent T w' = some p then mergeLabel B T a w' else ∅ else ∅ := by
  rw [mergeLabel]; split <;> simp_all

theorem mergeLabel_subset_raw (w : Fin (2 * m)) :
    mergeLabel B T a w ⊆ rawLabel B T a w := by
  cases hp : rawParent T w with
  | none =>
    rw [mergeLabel_none B T a hp]
    split_ifs
    · exact Finset.Subset.rfl
    · exact Finset.empty_subset _
  | some p =>
    rw [mergeLabel_some B T a hp]
    exact Finset.sdiff_subset.trans Finset.inter_subset_left

theorem mergeLabel_subset_parent {w p : Fin (2 * m)} (hp : rawParent T w = some p) :
    mergeLabel B T a w ⊆ mergeLabel B T a p := by
  rw [mergeLabel_some B T a hp]
  exact Finset.sdiff_subset.trans Finset.inter_subset_right

theorem mergeLabel_disj_siblings {w₁ w₂ p : Fin (2 * m)} (hne : w₁ ≠ w₂)
    (hp₁ : rawParent T w₁ = some p) (hp₂ : rawParent T w₂ = some p) :
    Disjoint (mergeLabel B T a w₁) (mergeLabel B T a w₂) := by
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · rw [Finset.disjoint_left]
    intro q h1 h2
    rw [mergeLabel_some B T a hp₂] at h2
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and] at h2
    exact h2.2 ⟨w₁, by simp [hlt, hp₁, h1]⟩
  · rw [Finset.disjoint_right]
    intro q h2 h1
    rw [mergeLabel_some B T a hp₁] at h1
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1
    exact h1.2 ⟨w₂, by simp [hgt, hp₂, h2]⟩

theorem mem_mergeLabel_exists_child {w p : Fin (2 * m)} {q : Fin m}
    (hp : rawParent T w = some p) (hqw : q ∈ rawLabel B T a w) (hqp : q ∈ mergeLabel B T a p) :
    ∃ w' : Fin (2 * m), w'.1 ≤ w.1 ∧ rawParent T w' = some p ∧ q ∈ mergeLabel B T a w' := by
  have hex : ∃ n : ℕ, ∃ (hn : n < 2 * m),
      rawParent T ⟨n, hn⟩ = some p ∧ q ∈ rawLabel B T a ⟨n, hn⟩ :=
    ⟨w.1, w.2, hp, hqw⟩
  let n₀ := Nat.find hex
  obtain ⟨hn₀, hp₀, hq₀⟩ := Nat.find_spec hex
  have hn₀_le : n₀ ≤ w.1 := Nat.find_min' hex ⟨w.2, hp, hqw⟩
  refine ⟨⟨n₀, hn₀⟩, hn₀_le, hp₀, ?_⟩
  rw [mergeLabel_some B T a hp₀]
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨⟨hq₀, hqp⟩, ?_⟩
  rintro ⟨w', hw'⟩
  split_ifs at hw' with hlt hp'
  · have hraw := mergeLabel_subset_raw B T a w' hw'
    exact Nat.find_min hex hlt ⟨w'.2, hp', hraw⟩
  · simp at hw'
  · simp at hw'

/-- Step 4: node `u` is green iff `mergeLabel u` is nonempty and covered by its children's labels.
-/
@[expose] def isGreen (u : Fin (2 * m)) : Bool :=
  decide ((mergeLabel B T a u).Nonempty ∧
    ∀ q ∈ mergeLabel B T a u, ∃ w : Fin (2 * m), rawParent T w = some u ∧ q ∈ mergeLabel B T a w)

theorem isGreen_eq_true_iff (u : Fin (2 * m)) :
    isGreen B T a u = true ↔
      (mergeLabel B T a u).Nonempty ∧
      ∀ q ∈ mergeLabel B T a u,
        ∃ w : Fin (2 * m), rawParent T w = some u ∧ q ∈ mergeLabel B T a w := by
  simp [isGreen]

/-- Step 4: node `u` survives iff its label is nonempty and all strict ancestors survive and are
not green. -/
@[expose] def isAlive (u : Fin (2 * m)) : Bool :=
  if u.1 < 2 * T.size then
    match _hp : rawParent T u with
    | none => decide (u.1 < T.size ∧ (mergeLabel B T a u).Nonempty)
    | some p =>
        isAlive p && !(isGreen B T a p) && decide ((mergeLabel B T a u).Nonempty)
  else
    false
termination_by u.1
decreasing_by exact rawParent_lt T _hp

theorem isAlive_none {u : Fin (2 * m)} (hp : rawParent T u = none) :
    isAlive B T a u =
      if u.1 < 2 * T.size then decide (u.1 < T.size ∧ (mergeLabel B T a u).Nonempty)
      else false := by
  rw [isAlive]; split_ifs with hlt
  · split <;> simp_all
  · rfl

theorem isAlive_some {u p : Fin (2 * m)} (hp : rawParent T u = some p) :
    isAlive B T a u =
      if u.1 < 2 * T.size then
        isAlive B T a p && !(isGreen B T a p) && decide ((mergeLabel B T a u).Nonempty)
      else false := by
  rw [isAlive]; split_ifs with hlt
  · split <;> simp_all
  · rfl

theorem isAlive_nonempty {u : Fin (2 * m)} (ha : isAlive B T a u = true) :
    (mergeLabel B T a u).Nonempty := by
  cases hp : rawParent T u with
  | none =>
    rw [isAlive_none B T a hp] at ha
    split_ifs at ha
    exact (decide_eq_true_eq.mp ha).2
  | some p =>
    rw [isAlive_some B T a hp] at ha
    split_ifs at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.2

theorem isAlive_parent {u p : Fin (2 * m)} (ha : isAlive B T a u = true)
    (hp : rawParent T u = some p) :
    isAlive B T a p = true ∧ isGreen B T a p = false := by
  rw [isAlive_some B T a hp] at ha
  split_ifs at ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
  exact ⟨ha.1.1, ha.1.2⟩

theorem isAlive_proper {u : Fin (2 * m)} (ha : isAlive B T a u = true) :
    ∃ q ∈ mergeLabel B T a u, ∀ w : Fin (2 * m),
      isAlive B T a w = true → rawParent T w = some u → q ∉ mergeLabel B T a w := by
  by_cases hg : isGreen B T a u = true
  · obtain ⟨q, hq⟩ := isAlive_nonempty B T a ha
    refine ⟨q, hq, fun w haw hpw _ => ?_⟩
    have := (isAlive_parent B T a haw hpw).2
    rw [hg] at this; cases this
  · simp only [isGreen, decide_eq_true_eq, not_and, not_forall, not_exists] at hg
    obtain ⟨q, hq, hnc⟩ := hg (isAlive_nonempty B T a ha)
    exact ⟨q, hq, fun w _ hpw hqw => hnc w hpw hqw⟩

/-- Surviving nodes in strictly increasing age order. -/
@[expose] def survivingNodes : List (Fin (2 * m)) :=
  (List.finRange (2 * m)).filter (isAlive B T a)

theorem survivingNodes_eq_filter :
    survivingNodes B T a = (List.finRange (2 * m)).filter (isAlive B T a) := rfl

theorem survivingNodes_pairwise :
    List.Pairwise (fun x y : Fin (2 * m) => x.1 < y.1) (survivingNodes B T a) := by
  unfold survivingNodes
  exact List.Pairwise.filter _
    (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simp [hij])

theorem survivingNodes_length_le : (survivingNodes B T a).length ≤ m := by
  have hnodup : (survivingNodes B T a).Nodup :=
    (survivingNodes_pairwise B T a).imp fun h => fun heq => by subst heq; omega
  have hwit : ∀ u ∈ survivingNodes B T a,
      ∃ q ∈ mergeLabel B T a u, ∀ w : Fin (2 * m),
        isAlive B T a w = true → rawParent T w = some u → q ∉ mergeLabel B T a w := fun u hu =>
    isAlive_proper B T a (List.mem_filter.mp hu).2
  -- Define an injective map from `{u // u ∈ survivingNodes}` into `Fin m`
  classical
  let f : { u : Fin (2 * m) // u ∈ survivingNodes B T a } → Fin m := fun u =>
    (hwit u.1 u.2).choose
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    by_contra hne
    have hu1_mem : f u₁ ∈ mergeLabel B T a u₁.1 := (hwit u₁.1 u₁.2).choose_spec.1
    have hu2_mem : f u₁ ∈ mergeLabel B T a u₂.1 := heq ▸ (hwit u₂.1 u₂.2).choose_spec.1
    have hanc : ∀ (s : ℕ) (x y : Fin (2 * m)) (q : Fin m),
        x.1 + y.1 ≤ s → x.1 < y.1 →
        isAlive B T a x = true → isAlive B T a y = true →
        q ∈ mergeLabel B T a x → q ∈ mergeLabel B T a y →
        ∃ c : Fin (2 * m), c.1 ≤ y.1 ∧ isAlive B T a c = true ∧ rawParent T c = some x ∧
          q ∈ mergeLabel B T a c := by
      intro s
      induction s with
      | zero => intro x y _ hs hlt _ _ _ _; omega
      | succ s ih =>
        intro x y q hs hlt hax hay hqx hqy
        cases hpy : rawParent T y with
        | none =>
          rw [isAlive_none B T a hpy] at hay
          split_ifs at hay with hylt
          have hy_sz := (decide_eq_true_eq.mp hay).1
          obtain ⟨p₀, hp₀, _⟩ :=
            T.hparent_active ⟨y.1, lt_of_lt_of_le hy_sz T.hsize⟩ (by simp; omega) hy_sz
          unfold rawParent at hpy; simp [hy_sz, hp₀] at hpy
        | some p =>
          have hplt := rawParent_lt T hpy
          have hap := (isAlive_parent B T a hay hpy).1
          have hqp := mergeLabel_subset_parent B T a hpy hqy
          by_cases hpx : p = x
          · exact ⟨y, le_rfl, hay, hpx ▸ hpy, hqy⟩
          · rcases lt_or_gt_of_ne (fun h => hpx (Fin.ext h)) with hplt_x | hxlt_p
            · obtain ⟨c, hcle, hac, hcp, hqc⟩ := ih p x q (by omega) hplt_x hap hax hqp hqx
              have hcne : c ≠ y := fun h => by subst h; omega
              exact absurd hqy
                (Finset.disjoint_left.mp (mergeLabel_disj_siblings B T a hcne hcp hpy) hqc)
            · obtain ⟨c, hcle, hac, hcx, hqc⟩ := ih x p q (by omega) hxlt_p hax hap hqx hqp
              exact ⟨c, hcle.trans (le_of_lt hplt), hac, hcx, hqc⟩
    rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext (Fin.ext h))) with hlt | hgt
    · obtain ⟨c, _, hac, hcx, hqc⟩ := hanc (u₁.1.1 + u₂.1.1) u₁.1 u₂.1 (f u₁) le_rfl hlt
        (List.mem_filter.mp u₁.2).2 (List.mem_filter.mp u₂.2).2 hu1_mem hu2_mem
      exact (hwit u₁.1 u₁.2).choose_spec.2 c hac hcx hqc
    · obtain ⟨c, _, hac, hcx, hqc⟩ := hanc (u₂.1.1 + u₁.1.1) u₂.1 u₁.1 (f u₂) le_rfl hgt
        (List.mem_filter.mp u₂.2).2 (List.mem_filter.mp u₁.2).2 (heq ▸ hu2_mem) (heq ▸ hu1_mem)
      exact (hwit u₂.1 u₂.2).choose_spec.2 c hac hcx hqc
  have hcard : Fintype.card { u : Fin (2 * m) // u ∈ survivingNodes B T a } ≤
    Fintype.card (Fin m) :=
    Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_fin] at hcard
  have hlen : (survivingNodes B T a).length =
      Fintype.card { u : Fin (2 * m) // u ∈ survivingNodes B T a } := by
    rw [← List.toFinset_card_of_nodup hnodup, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset)
  omega

/-- Index of a surviving node `p` inside `survivingNodes B T a`. -/
@[expose] def survIdx (p : Fin (2 * m)) : Option (Fin m) :=
  match (survivingNodes B T a).idxOf? p with
  | none => none
  | some idx =>
      if hlt : idx < m then some ⟨idx, hlt⟩ else none

theorem survIdx_eq_idxOf (p : Fin (2 * m)) :
    survIdx B T a p =
      match (survivingNodes B T a).idxOf? p with
      | none => none
      | some idx => if hlt : idx < m then some ⟨idx, hlt⟩ else none := rfl

theorem survIdx_spec {p : Fin (2 * m)} (ha : isAlive B T a p = true) :
    ∃ idx : Fin m,
      survIdx B T a p = some idx ∧
      ∃ hlt : idx.1 < (survivingNodes B T a).length,
        (survivingNodes B T a)[idx.1]'hlt = p := by
  have hmem : p ∈ survivingNodes B T a := List.mem_filter.mpr ⟨List.mem_finRange p, ha⟩
  have hlen := survivingNodes_length_le B T a
  cases h : (survivingNodes B T a).idxOf? p with
  | none => exact absurd hmem (List.idxOf?_eq_none_iff.mp h)
  | some idx =>
    obtain ⟨hlt, hget, _⟩ := List.idxOf?_eq_some_iff.mp h
    have him : idx < m := lt_of_lt_of_le hlt hlen
    refine ⟨⟨idx, him⟩, ?_, hlt, hget⟩
    simp [survIdx, h, him]

theorem survIdx_lt_of_lt {p w : Fin (2 * m)} {i j : Fin m}
    (hp : survIdx B T a p = some i) (hw : survIdx B T a w = some j)
    (hlt : p.1 < w.1) : i.1 < j.1 := by
  unfold survIdx at hp hw
  cases h1 : (survivingNodes B T a).idxOf? p with
  | none => rw [h1] at hp; cases hp
  | some i₀ =>
    rw [h1] at hp; dsimp only at hp
    split_ifs at hp with hi₀; simp only [Option.some.injEq] at hp; subst hp
    cases h2 : (survivingNodes B T a).idxOf? w with
    | none => rw [h2] at hw; cases hw
    | some j₀ =>
      rw [h2] at hw; dsimp only at hw
      split_ifs at hw with hj₀; simp only [Option.some.injEq] at hw; subst hw
      obtain ⟨hi_len, hi_get, _⟩ := List.idxOf?_eq_some_iff.mp h1
      obtain ⟨hj_len, hj_get, _⟩ := List.idxOf?_eq_some_iff.mp h2
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · rw [hi_get] at hj_get; omega
      · have := List.pairwise_iff_getElem.mp (survivingNodes_pairwise B T a) j₀ i₀ hj_len hi_len hgt
        rw [hi_get, hj_get] at this; omega

/-- Step 5: Next Piterman tree after reading letter `a`. -/
@[expose] def pitermanNext : PTree m :=
  let surv := survivingNodes B T a
  have hlen := survivingNodes_length_le B T a
  { size := surv.length
    hsize := hlen
    parent := fun v =>
      if hv : v.1 < surv.length then
        match rawParent T (surv[v.1]'hv) with
        | none => none
        | some p => survIdx B T a p
      else none
    label := fun v =>
      if hv : v.1 < surv.length then mergeLabel B T a (surv[v.1]'hv) else ∅
    hactive := fun v => by
      split_ifs with hv
      · simp only [hv, iff_true]
        exact isAlive_nonempty B T a (List.mem_filter.mp (List.getElem_mem hv)).2
      · simp [hv]
    hroot := fun hm => by
      by_cases h0 : 0 < surv.length
      · simp only [h0, ↓reduceDIte]
        have ha0 := (List.mem_filter.mp (List.getElem_mem h0)).2
        cases hp : rawParent T (surv[0]'h0) with
        | none => rfl
        | some p =>
          have hap := (isAlive_parent B T a ha0 hp).1
          have hplt := rawParent_lt T hp
          obtain ⟨idx, hidx, hlt_idx, hget_idx⟩ := survIdx_spec B T a hap
          have hpw := List.pairwise_iff_getElem.mp (survivingNodes_pairwise B T a)
          dsimp only [surv] at h0 hplt
          by_cases hidx0 : idx.1 = 0
          · have h0eq : (survivingNodes B T a)[0]'h0 = p := by simpa [hidx0] using hget_idx
            rw [h0eq] at hplt; omega
          · have := hpw 0 idx.1 h0 hlt_idx (by omega)
            rw [hget_idx] at this; omega
      · simp [h0]
    hparent_active := fun v hv0 hv => by
      simp only [hv, ↓reduceDIte]
      have hav := (List.mem_filter.mp (List.getElem_mem hv)).2
      cases hp : rawParent T (surv[v.1]'hv) with
      | none =>
        rw [isAlive_none B T a hp] at hav
        split_ifs at hav with hlt
        have hsz := (decide_eq_true_eq.mp hav).1
        have hpos : 0 < (surv[v.1]'hv).1 := by
          have h0 : 0 < surv.length := by omega
          have := List.pairwise_iff_getElem.mp (survivingNodes_pairwise B T a) 0 v.1 h0 hv hv0
          dsimp only [surv] at this ⊢; omega
        obtain ⟨p₀, hp₀, _⟩ := T.hparent_active ⟨(surv[v.1]'hv).1, lt_of_lt_of_le hsz T.hsize⟩
          (by simpa using hpos) hsz
        unfold rawParent at hp; simp [hsz, hp₀] at hp
      | some p =>
        have hap := (isAlive_parent B T a hav hp).1
        obtain ⟨idx, hidx, hlt_idx, hget_idx⟩ := survIdx_spec B T a hap
        refine ⟨idx, hidx, ?_⟩
        have hplt := rawParent_lt T hp
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have h1 : (survivingNodes B T a)[v.1]'hv = p := by simpa [heq] using hget_idx
          dsimp only [surv] at hplt; rw [h1] at hplt; omega
        · have := List.pairwise_iff_getElem.mp (survivingNodes_pairwise B T a)
            v.1 idx.1 hv hlt_idx hgt
          dsimp only [surv] at hplt; rw [hget_idx] at this; omega
    hparent_inactive := fun v hv => by simp [show ¬ v.1 < surv.length by omega]
    hsub := fun v u hvu => by
      by_cases hv : v.1 < surv.length
      · simp only [hv, ↓reduceDIte] at hvu ⊢
        cases hp : rawParent T (surv[v.1]'hv) with
        | none => rw [hp] at hvu; cases hvu
        | some p =>
          rw [hp] at hvu; dsimp only at hvu
          have hap := (isAlive_parent B T a (List.mem_filter.mp (List.getElem_mem hv)).2 hp).1
          obtain ⟨idx, hidx, hlt_idx, hget_idx⟩ := survIdx_spec B T a hap
          rw [hidx, Option.some.injEq] at hvu; subst hvu
          dsimp only [surv]
          simp only [hlt_idx, ↓reduceDIte, hget_idx]
          exact mergeLabel_subset_parent B T a hp
      · simp [hv] at hvu
    hdisj := fun v₁ v₂ u hne h1 h2 => by
      by_cases hv1 : v₁.1 < surv.length
      · by_cases hv2 : v₂.1 < surv.length
        · simp only [hv1, hv2, ↓reduceDIte] at h1 h2 ⊢
          cases hp1 : rawParent T (surv[v₁.1]'hv1) with
          | none => rw [hp1] at h1; cases h1
          | some p1 =>
            rw [hp1] at h1; dsimp only at h1
            cases hp2 : rawParent T (surv[v₂.1]'hv2) with
            | none => rw [hp2] at h2; cases h2
            | some p2 =>
              rw [hp2] at h2; dsimp only at h2
              have hap1 := (isAlive_parent B T a
                (List.mem_filter.mp (List.getElem_mem hv1)).2 hp1).1
              have hap2 := (isAlive_parent B T a
                (List.mem_filter.mp (List.getElem_mem hv2)).2 hp2).1
              obtain ⟨idx1, hidx1, hlt1, hget1⟩ := survIdx_spec B T a hap1
              obtain ⟨idx2, hidx2, hlt2, hget2⟩ := survIdx_spec B T a hap2
              rw [hidx1, Option.some.injEq] at h1
              rw [hidx2, Option.some.injEq] at h2
              have hp_eq : p1 = p2 := by
                rw [← hget1, ← hget2]; congr 1; exact congrArg Fin.val (h1.trans h2.symm)
              subst hp_eq
              have hne' : surv[v₁.1]'hv1 ≠ surv[v₂.1]'hv2 := by
                intro heq
                have hpw := List.pairwise_iff_getElem.mp (survivingNodes_pairwise B T a)
                rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
                · have := hpw v₁.1 v₂.1 hv1 hv2 hlt
                  dsimp only [surv] at heq; rw [heq] at this; omega
                · have := hpw v₂.1 v₁.1 hv2 hv1 hgt
                  dsimp only [surv] at heq; rw [heq] at this; omega
              exact mergeLabel_disj_siblings B T a hne' hp1 hp2
        · simp [hv2] at h2
      · simp [hv1] at h1
    hproper := fun u hu => by
      simp only [hu, ↓reduceDIte]
      have hau := (List.mem_filter.mp (List.getElem_mem hu)).2
      obtain ⟨q, hq, hnot⟩ := isAlive_proper B T a hau
      refine ⟨q, hq, fun v hvu => ?_⟩
      by_cases hv : v.1 < surv.length
      · simp only [hv, ↓reduceDIte] at hvu ⊢
        cases hp : rawParent T (surv[v.1]'hv) with
        | none => rw [hp] at hvu; cases hvu
        | some p =>
          rw [hp] at hvu; dsimp only at hvu
          have hav := (List.mem_filter.mp (List.getElem_mem hv)).2
          have hap := (isAlive_parent B T a hav hp).1
          obtain ⟨idx, hidx, hlt_idx, hget_idx⟩ := survIdx_spec B T a hap
          rw [hidx, Option.some.injEq] at hvu; subst hvu
          have hpu : p = surv[idx.1]'hlt_idx := hget_idx.symm
          exact hnot (surv[v.1]'hv) hav (hpu ▸ hp)
      · simp [hv] at hvu }

/-- Minimum old node `< T.size` that is alive and green (`m` if none). -/
@[expose] def pitermanE : ℕ :=
  ((List.range T.size).find? fun u =>
    if hu : u < 2 * m then isAlive B T a ⟨u, hu⟩ && isGreen B T a ⟨u, hu⟩ else false).getD m

theorem pitermanE_eq_find :
    pitermanE B T a =
      ((List.range T.size).find? fun u =>
        if hu : u < 2 * m then isAlive B T a ⟨u, hu⟩ && isGreen B T a ⟨u, hu⟩ else false).getD m :=
  rfl

/-- Minimum old node `< T.size` that died (`m` if all old nodes survived). -/
@[expose] def pitermanF : ℕ :=
  ((List.range T.size).find? fun u =>
    if hu : u < 2 * m then !(isAlive B T a ⟨u, hu⟩) else false).getD m

theorem pitermanF_eq_find :
    pitermanF B T a =
      ((List.range T.size).find? fun u =>
        if hu : u < 2 * m then !(isAlive B T a ⟨u, hu⟩) else false).getD m :=
  rfl

/-- Min-parity transition priority in `{1, ..., 2 * m + 1}` (`2e + 2` for green `e`, `2f + 1` for
dead `f`, `2m + 1` if idle; `1` when `T` is empty). -/
@[expose] def pitermanMinPrio : ℕ :=
  if T.size = 0 then 1
  else min (2 * pitermanF B T a + 1) (min (2 * pitermanE B T a + 2) (2 * m + 1))

theorem pitermanMinPrio_eq :
    pitermanMinPrio B T a =
      if T.size = 0 then 1
      else min (2 * pitermanF B T a + 1) (min (2 * pitermanE B T a + 2) (2 * m + 1)) :=
  rfl

theorem pitermanNext_size :
    (pitermanNext B T a).size = (survivingNodes B T a).length := rfl

theorem pitermanNext_parent (v : Fin m) :
    (pitermanNext B T a).parent v =
      if hv : v.1 < (survivingNodes B T a).length then
        match rawParent T ((survivingNodes B T a)[v.1]'hv) with
        | none => none
        | some p => survIdx B T a p
      else none := rfl

theorem pitermanNext_label (v : Fin m) :
    (pitermanNext B T a).label v =
      if hv : v.1 < (survivingNodes B T a).length then
        mergeLabel B T a ((survivingNodes B T a)[v.1]'hv)
      else ∅ := rfl

theorem pitermanMinPrio_bounds :
    1 ≤ pitermanMinPrio B T a ∧ pitermanMinPrio B T a ≤ 2 * m + 1 := by
  unfold pitermanMinPrio
  split_ifs
  · omega
  · omega

end PitermanTransition

/-! ### Part 4: Deterministic Run and Two-Way Acceptance Equivalence -/

/-- Deterministic Piterman run on an infinite word `w : ℕ → α`. -/
@[expose] def pitermanRun {m : ℕ} {α : Type*} (B : NBA m α) (w : ℕ → α) : ℕ → PTree m
  | 0 => PTree.ofInit B.init
  | t + 1 => pitermanNext B (pitermanRun B w t) (w t)

@[simp] theorem pitermanRun_zero {m : ℕ} {α : Type*} (B : NBA m α) (w : ℕ → α) :
    pitermanRun B w 0 = PTree.ofInit B.init := rfl

@[simp] theorem pitermanRun_succ {m : ℕ} {α : Type*} (B : NBA m α) (w : ℕ → α) (t : ℕ) :
    pitermanRun B w (t + 1) = pitermanNext B (pitermanRun B w t) (w t) := rfl

/-- Stream of min-parity priorities emitted by Piterman's DPA on `w`. -/
@[expose] def pitermanPrio {m : ℕ} {α : Type*} (B : NBA m α) (w : ℕ → α) (t : ℕ) : ℕ :=
  pitermanMinPrio B (pitermanRun B w t) (w t)

theorem pitermanPrio_eq {m : ℕ} {α : Type*} (B : NBA m α) (w : ℕ → α) (t : ℕ) :
    pitermanPrio B w t = pitermanMinPrio B (pitermanRun B w t) (w t) := rfl

/-- Complemented max-parity priority stream `2 * m + 3 - pitermanPrio B w t ∈ {2, ..., 2 * m + 2}`
(even iff Piterman's min-parity priority is odd). -/
@[expose] def pitermanCompMaxPrio {m : ℕ} {α : Type*} (B : NBA m α) (w : ℕ → α) (t : ℕ) : ℕ :=
  2 * m + 3 - pitermanPrio B w t

theorem pitermanCompMaxPrio_eq {m : ℕ} {α : Type*} (B : NBA m α) (w : ℕ → α) (t : ℕ) :
    pitermanCompMaxPrio B w t = 2 * m + 3 - pitermanPrio B w t := rfl

/-- Min-parity acceptance of Piterman's DPA on `w`. -/
@[expose] def pitermanMinAccepts {m : ℕ} {α : Type*} (B : NBA m α) (w : ℕ → α) : Prop :=
  ∃ c, Even c ∧ (∃ᶠ t in atTop, pitermanPrio B w t = c) ∧ (∀ᶠ t in atTop, c ≤ pitermanPrio B w t)


end Papers.arxiv_1602_00912
