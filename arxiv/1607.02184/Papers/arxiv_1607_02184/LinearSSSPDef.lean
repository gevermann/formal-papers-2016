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

public import Papers.arxiv_1607_02184.BinaryHeap
public import Papers.arxiv_1607_02184.NestedDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Source HKRS Linear-Time SSSP: Algorithm & Invariants

Defines the Henzinger–Klein–Rao–Subramanian (1997) multi-source linear-time shortest-path
algorithm (`hkrsSSSPM`) in `RealM R Q` on a constant-degree digraph `g` equipped with a nested
`RegionHierarchy H`, together with bottom-up `O(n)` multi-source initialization (`initHKRSM`),
LCA-stopped upward heap propagation (`propagateUpM`), edge relaxation (`relaxEdgeM`,
`processVertexM`), recursive bounded-step region extraction (`extractRegionM`), and core state
invariants (`DistValid`, `HeapsValid`).

The Stack-Boundary trace analysis proving exact termination, distance optimality, and `O(n)`
total Real-RAM query complexity lives in `LinearSSSP.lean`.

## Main definitions

* `repeatWhileM`: early-exiting fuel-bounded loop in `RealM`.
* `HKRSState`, `HKRSState.setHeap`: multi-level distance, predecessor, active-flag, and heap state.
* `initHKRSM`, `propagateUpM`, `relaxEdgeM`, `processVertexM`, `extractRegionM`, `hkrsSSSPM`.
* `DistValid`, `HeapsValid`: exact distance/predecessor acyclicity and global heap invariants.

## Main results

* `HeapsValid.peekMin_region`: exact minimum active distance characterization at any unpopped
  region heap.
* `DistValid.exact_of_all_inactive`, `DistValid.exists_pred_walk`: global exactness and `< N`-step
  acyclic predecessor-path recovery.
* `initHKRSM_spec`: bottom-up multi-source initialization establishes `DistValid` and `HeapsValid`.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Early-Stopping Fuel-Bounded Loop & Region Ancestors -/

/-- Early-exiting fuel-bounded loop in `RealM`: stops immediately when `step` returns `none`,
charging only `1` `.step` plus `step` cost per executed iteration. -/
def repeatWhileM {R Q α : Type} : ℕ → α → (α → RealM R Q (Option α)) → RealM R Q α
  | 0, st, _ => pure st
  | fuel + 1, st, step => do
    let _ ← rStep
    match ← step st with
    | none => pure st
    | some st' => repeatWhileM fuel st' step

@[simp] theorem repeatWhileM_zero {R Q α : Type} (st : α) (step : α → RealM R Q (Option α)) :
    repeatWhileM 0 st step = pure st := by rfl

@[simp] theorem repeatWhileM_succ {R Q α : Type} (fuel : ℕ) (st : α)
    (step : α → RealM R Q (Option α)) :
    repeatWhileM (fuel + 1) st step =
      (do
        let _ ← rStep
        match ← step st with
        | none => pure st
        | some st' => repeatWhileM fuel st' step) := by rfl

/-- Ancestor of a level-`m` region `reg` at a higher level `ℓ` (`m ≤ ℓ ≤ H.K`). -/
def RegionHierarchy.regAnc {N : ℕ} (H : RegionHierarchy N) :
    (m ℓ : ℕ) → (hmℓ : m ≤ ℓ) → (hℓK : ℓ ≤ H.K) →
    Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (hmℓ.trans hℓK)⟩) →
    Fin (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK⟩)
  | m, 0, hm0, _, reg =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hm0
    Fin.cast (by subst hm; rfl) reg
  | m, ℓ + 1, hmℓ, hℓK, reg =>
    if hlt : m ≤ ℓ then
      vget (H.parent ⟨ℓ, hℓK⟩) (H.regAnc m ℓ hlt (Nat.le_of_succ_le hℓK) reg)
    else
      have heq : m = ℓ + 1 := by omega
      Fin.cast (by subst heq; rfl) reg

theorem RegionHierarchy.regAnc_self {N : ℕ} (H : RegionHierarchy N) (m : ℕ) (hm : m ≤ H.K)
    (reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)) :
    H.regAnc m m le_rfl hm reg = reg := by
  cases m with
  | zero => rfl
  | succ m' =>
    unfold regAnc
    have hnot : ¬ (m' + 1 ≤ m') := by omega
    rw [dite_eq_right hnot]
    rfl

theorem RegionHierarchy.regAnc_succ {N : ℕ} (H : RegionHierarchy N) {m ℓ : ℕ} (hmℓ : m ≤ ℓ)
    (hℓK : ℓ + 1 ≤ H.K) (reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (by omega)⟩)) :
    H.regAnc m (ℓ + 1) (Nat.le_succ_of_le hmℓ) hℓK reg =
      vget (H.parent ⟨ℓ, hℓK⟩) (H.regAnc m ℓ hmℓ (Nat.le_of_succ_le hℓK) reg) := by
  conv_lhs => unfold regAnc
  rw [dite_eq_left hmℓ]

theorem RegionHierarchy.regAnc_anc {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    {m ℓ : ℕ} (hmℓ : m ≤ ℓ) (hℓK : ℓ ≤ H.K) (x : Fin N) :
    H.regAnc m ℓ hmℓ hℓK (H.anc hN0 m (hmℓ.trans hℓK) x) = H.anc hN0 ℓ hℓK x := by
  induction ℓ with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmℓ
    subst hm0; rfl
  | succ ℓ ih =>
    by_cases hlt : m ≤ ℓ
    · rw [H.regAnc_succ hlt hℓK, ih hlt (Nat.le_of_succ_le hℓK), H.anc_succ]
    · have heq : m = ℓ + 1 := by omega
      subst heq
      exact H.regAnc_self (ℓ + 1) hℓK _

theorem RegionHierarchy.regAnc_parent {N : ℕ} (H : RegionHierarchy N) {m ℓ : ℕ}
    (hmℓ : m + 1 ≤ ℓ) (hℓK : ℓ ≤ H.K)
    (reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (by omega)⟩)) :
    H.regAnc (m + 1) ℓ hmℓ hℓK (vget (H.parent ⟨m, by omega⟩) reg) =
      H.regAnc m ℓ (Nat.le_of_succ_le hmℓ) hℓK reg := by
  induction ℓ with
  | zero => omega
  | succ ℓ ih =>
    by_cases hlt : m + 1 ≤ ℓ
    · rw [H.regAnc_succ hlt hℓK, H.regAnc_succ (Nat.le_of_succ_le hlt) hℓK,
        ih hlt (Nat.le_of_succ_le hℓK)]
    · have heq : m + 1 = ℓ + 1 := by omega
      have hml : m = ℓ := by omega
      subst hml
      rw [H.regAnc_self (m + 1) hℓK, H.regAnc_succ le_rfl hℓK, H.regAnc_self m]

/-- Least common ancestor level of two vertices `u, v : Fin N` in `H` (`0` iff `u = v`,
`1 ≤ lca ≤ H.K` iff `u ≠ v`, so `H.anc lca u =
  H.anc lca v` and `H.anc (lca - 1) u ≠ H.anc (lca - 1) v`). -/
def RegionHierarchy.lcaLevelAux {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (u v : Fin N) : ℕ → (m : ℕ) → m ≤ H.K → ℕ
  | 0, m, _ => m
  | fuel + 1, m, hm =>
    if H.anc hN0 m hm u = H.anc hN0 m hm v then m
    else if hlt : m < H.K then H.lcaLevelAux hN0 u v fuel (m + 1) hlt
    else H.K

/-- Lowest level `m ≤ H.K` at which vertices `u` and `v` belong to the same region in `H`. -/
def RegionHierarchy.lcaLevel {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (u v : Fin N) : ℕ :=
  H.lcaLevelAux hN0 u v H.K 0 (Nat.zero_le _)

theorem RegionHierarchy.lcaLevel_spec {N : ℕ} {H : RegionHierarchy N}
    (hN0 : H.numRegions 0 = N) (hTop : H.numRegions ⟨H.K, Nat.lt_succ_self _⟩ = 1)
    (u v : Fin N) :
    let j := H.lcaLevel hN0 u v
    ∃ hj : j ≤ H.K,
      H.anc hN0 j hj u = H.anc hN0 j hj v ∧
      (∀ m (hm : m < j), H.anc hN0 m (by omega) u ≠ H.anc hN0 m (by omega) v) := by
  suffices haux : ∀ fuel m (hm : m ≤ H.K), H.K - m ≤ fuel →
      (∀ t (ht : t < m), H.anc hN0 t (by omega) u ≠ H.anc hN0 t (by omega) v) →
      ∃ hj : H.lcaLevelAux hN0 u v fuel m hm ≤ H.K,
        H.anc hN0 (H.lcaLevelAux hN0 u v fuel m hm) hj u =
          H.anc hN0 (H.lcaLevelAux hN0 u v fuel m hm) hj v ∧
        (∀ t (ht : t < H.lcaLevelAux hN0 u v fuel m hm),
          H.anc hN0 t (by omega) u ≠ H.anc hN0 t (by omega) v) from
    haux H.K 0 (Nat.zero_le _) (by omega) (fun _ ht ↦ by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro m hm hle hprev
    have hmK : m = H.K := by omega
    subst hmK
    have heqTop : H.anc hN0 H.K hm u = H.anc hN0 H.K hm v := by
      ext
      have h1 := (H.anc hN0 H.K hm u).isLt
      have h2 := (H.anc hN0 H.K hm v).isLt
      omega
    exact ⟨hm, heqTop, hprev⟩
  | succ fuel ih =>
    intro m hm hle hprev
    have htrans : ∀ {a b : ℕ}, a = b →
        (∃ hj : b ≤ H.K, H.anc hN0 b hj u = H.anc hN0 b hj v ∧
          ∀ t (ht : t < b), H.anc hN0 t (by omega) u ≠ H.anc hN0 t (by omega) v) →
        (∃ hj : a ≤ H.K, H.anc hN0 a hj u = H.anc hN0 a hj v ∧
          ∀ t (ht : t < a), H.anc hN0 t (by omega) u ≠ H.anc hN0 t (by omega) v) := by
      rintro a _ rfl h; exact h
    by_cases heq : H.anc hN0 m hm u = H.anc hN0 m hm v
    · have hj_eq : H.lcaLevelAux hN0 u v (fuel + 1) m hm = m := by
        simp only [lcaLevelAux, heq, ↓reduceIte]
      exact htrans hj_eq ⟨hm, heq, hprev⟩
    · have hlt : m < H.K := by
        by_contra hge
        have hmK : m = H.K := by omega
        subst hmK
        apply heq
        ext
        have h1 := (H.anc hN0 H.K hm u).isLt
        have h2 := (H.anc hN0 H.K hm v).isLt
        omega
      have hj_eq : H.lcaLevelAux hN0 u v (fuel + 1) m hm =
        H.lcaLevelAux hN0 u v fuel (m + 1) hlt := by
        simp only [lcaLevelAux, heq, ↓reduceIte, hlt, ↓reduceDIte]
      exact htrans hj_eq (ih (m + 1) hlt (by omega) (fun t ht ↦ by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with htm | rfl
        · exact hprev t htm
        · exact heq))

/-! ### Multi-Level HKRS Algorithm in `RealM` -/

/-- State threaded through `hkrsSSSPM`: tentative distances, predecessor pointers, active flags,
and one indexed binary min-heap per region at levels `1, ..., H.K`. -/
structure HKRSState (R : Type) (N : ℕ) (H : RegionHierarchy N) where
  /-- Current tentative shortest-path distance (or `none` if unreached) for each vertex. -/
  dist : Vector (Option R) N
  /-- Current shortest-path predecessor pointer for each vertex. -/
  pred : Vector (Option (Fin N)) N
  /-- Active flag indicating whether a vertex still resides in the priority-queue hierarchy. -/
  active : Vector Bool N
  /-- Indexed binary min-heaps for every level `lvl : Fin H.K` and region `reg`. -/
  heaps : (lvl : Fin H.K) → (reg : Fin (H.numRegions lvl.succ)) →
    IdxMinHeap R (vget (H.childCap lvl) reg)

namespace HKRSState

/-- Update a single heap at `(lvl, reg)` while leaving all other heaps untouched. -/
def setHeap {R : Type} {N : ℕ} {H : RegionHierarchy N} (st : HKRSState R N H)
    (lvl : Fin H.K) (reg : Fin (H.numRegions lvl.succ))
    (hNew : IdxMinHeap R (vget (H.childCap lvl) reg)) : HKRSState R N H :=
  { st with
    heaps := fun l r ↦
      if hl : lvl = l then
        by
          subst hl
          exact if hr : reg = r then hr ▸ hNew else st.heaps lvl r
      else st.heaps l r }

@[simp] theorem dist_setHeap {R : Type} {N : ℕ} {H : RegionHierarchy N} (st : HKRSState R N H)
    (lvl : Fin H.K) (reg : Fin (H.numRegions lvl.succ))
    (hNew : IdxMinHeap R (vget (H.childCap lvl) reg)) :
    (st.setHeap lvl reg hNew).dist = st.dist := by rfl

@[simp] theorem pred_setHeap {R : Type} {N : ℕ} {H : RegionHierarchy N} (st : HKRSState R N H)
    (lvl : Fin H.K) (reg : Fin (H.numRegions lvl.succ))
    (hNew : IdxMinHeap R (vget (H.childCap lvl) reg)) :
    (st.setHeap lvl reg hNew).pred = st.pred := by rfl

@[simp] theorem active_setHeap {R : Type} {N : ℕ} {H : RegionHierarchy N} (st : HKRSState R N H)
    (lvl : Fin H.K) (reg : Fin (H.numRegions lvl.succ))
    (hNew : IdxMinHeap R (vget (H.childCap lvl) reg)) :
    (st.setHeap lvl reg hNew).active = st.active := by rfl

@[simp] theorem heaps_setHeap_self {R : Type} {N : ℕ} {H : RegionHierarchy N}
    (st : HKRSState R N H) (lvl : Fin H.K) (reg : Fin (H.numRegions lvl.succ))
    (hNew : IdxMinHeap R (vget (H.childCap lvl) reg)) :
    (st.setHeap lvl reg hNew).heaps lvl reg = hNew := by
  unfold setHeap; simp

theorem heaps_setHeap_ne_lvl {R : Type} {N : ℕ} {H : RegionHierarchy N}
    (st : HKRSState R N H) {lvl l : Fin H.K} (reg : Fin (H.numRegions lvl.succ))
    (r : Fin (H.numRegions l.succ)) (hNew : IdxMinHeap R (vget (H.childCap lvl) reg))
    (hne : l ≠ lvl) :
    (st.setHeap lvl reg hNew).heaps l r = st.heaps l r := by
  unfold setHeap; simp [hne.symm]

theorem heaps_setHeap_ne_reg {R : Type} {N : ℕ} {H : RegionHierarchy N}
    (st : HKRSState R N H) (lvl : Fin H.K) {reg r : Fin (H.numRegions lvl.succ)}
    (hNew : IdxMinHeap R (vget (H.childCap lvl) reg)) (hne : r ≠ reg) :
    (st.setHeap lvl reg hNew).heaps lvl r = st.heaps lvl r := by
  unfold setHeap; simp [hne.symm]

end HKRSState

section HKRSAlgorithm

variable {R Q : Type}

/-- Initial minimum key of a level-`lvl` child during bottom-up heap initialization. -/
def initChildKey {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) (lvl : Fin H.K)
    (child : Fin (H.numRegions lvl.castSucc)) (st : HKRSState R N H) : Option R :=
  if h0 : lvl.val = 0 then
    let x : Fin N := Fin.cast hN0 (Fin.cast (by congr 1; exact Fin.ext h0) child)
    if vget st.active x then vget st.dist x else none
  else
    let prevLvl : Fin H.K := ⟨lvl.val - 1, by omega⟩
    let child' : Fin (H.numRegions prevLvl.succ) :=
      Fin.cast (by congr 1; exact Fin.ext (by dsimp [prevLvl]; omega)) child
    (st.heaps prevLvl child').peekMin.map Prod.snd

/-- Single child insertion step for bottom-up multi-source heap initialization at level `lvl`. -/
def initInnerStepM {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) (lvl : Fin H.K)
    (child : Fin (H.numRegions lvl.castSucc)) (st : HKRSState R N H) :
    RealM R Q (HKRSState R N H) :=
  let par := vget (H.parent lvl) child
  let slotVal := vget (H.childSlot lvl) child
  if hslot : slotVal < vget (H.childCap lvl) par then
    match initChildKey H hN0 lvl child st with
    | none => pure st
    | some k => do
      let h' ← IdxMinHeap.upsertM (st.heaps lvl par) ⟨slotVal, hslot⟩ k
      pure (st.setHeap lvl par h')
  else pure st

/-- Bottom-up `O(n)` multi-source initialization of `HKRSState` from a boolean source mask. -/
def initHKRSM {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (isSource : Vector Bool N) : RealM R Q (HKRSState R N H) := do
  let z0 ← rOfNat 0
  let st0 : HKRSState R N H :=
    { dist := Vector.replicate N none
      pred := Vector.replicate N none
      active := Vector.replicate N false
      heaps := fun lvl reg ↦ IdxMinHeap.empty' (vget (H.childCap lvl) reg) z0 }
  let st1 ← forFinM N st0 fun x st ↦
    if vget isSource x then
      pure { st with
        dist := vset st.dist x (some z0)
        active := vset st.active x true }
    else pure st
  forFinM H.K st1 fun lvl stL ↦
    forFinM (H.numRegions lvl.castSucc) stL (initInnerStepM H hN0 lvl)

theorem initInnerStepM_eq {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) (lvl : Fin H.K)
    (child : Fin (H.numRegions lvl.castSucc)) (st : HKRSState R N H) :
    initInnerStepM (R := R) (Q := Q) H hN0 lvl child st =
      (let par := vget (H.parent lvl) child
       let slotVal := vget (H.childSlot lvl) child
       if hslot : slotVal < vget (H.childCap lvl) par then
         match initChildKey H hN0 lvl child st with
         | none => pure st
         | some k => do
           let h' ← IdxMinHeap.upsertM (st.heaps lvl par) ⟨slotVal, hslot⟩ k
           pure (st.setHeap lvl par h')
       else pure st) := by rfl

theorem initHKRSM_eq {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (isSource : Vector Bool N) :
    initHKRSM (R := R) (Q := Q) H hN0 isSource =
      (do
        let z0 ← rOfNat 0
        let st0 : HKRSState R N H :=
          { dist := Vector.replicate N none
            pred := Vector.replicate N none
            active := Vector.replicate N false
            heaps := fun lvl reg ↦ IdxMinHeap.empty' (vget (H.childCap lvl) reg) z0 }
        let st1 ← forFinM N st0 fun x st ↦
          if vget isSource x then
            pure { st with
              dist := vset st.dist x (some z0)
              active := vset st.active x true }
          else pure st
        forFinM H.K st1 fun lvl stL ↦
          forFinM (H.numRegions lvl.castSucc) stL (initInnerStepM H hN0 lvl)) := by rfl

/-- Propagate a decreased distance `newD` at `curV` upward along ancestor heaps until reaching
the least common ancestor with `curU` (stopping immediately when `parU = parV`). -/
def propagateUpM {N : ℕ} (H : RegionHierarchy N) (newD : R) :
    (m : ℕ) → (hm : m ≤ H.K) →
    Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩) →
    Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩) →
    HKRSState R N H → RealM R Q (HKRSState R N H)
  | m, hm, curU, curV, st =>
    if hlt : m < H.K then
      let lvl : Fin H.K := ⟨m, hlt⟩
      let parU := vget (H.parent lvl) curU
      let parV := vget (H.parent lvl) curV
      let slotVal := vget (H.childSlot lvl) curV
      if hslot : slotVal < vget (H.childCap lvl) parV then
        let keyV : R :=
          if hm0 : m = 0 then newD
          else
            let prevLvl : Fin H.K := ⟨m - 1, by omega⟩
            let curV' : Fin (H.numRegions prevLvl.succ) :=
              Fin.cast (by congr 1; exact Fin.ext (by dsimp [prevLvl]; omega)) curV
            match (st.heaps prevLvl curV').peekMin with
            | some (_, k) => k
            | none => newD
        do
          let h' ← IdxMinHeap.upsertM (st.heaps lvl parV) ⟨slotVal, hslot⟩ keyV
          let st1 := st.setHeap lvl parV h'
          if parU = parV then
            pure st1
          else
            propagateUpM H newD (m + 1) hlt parU parV st1
      else pure st
    else pure st
termination_by m _ _ _ _ => H.K - m

theorem propagateUpM_eq {N : ℕ} (H : RegionHierarchy N) (newD : R) (m : ℕ) (hm : m ≤ H.K)
    (curU curV : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)) (st : HKRSState R N H) :
    propagateUpM (R := R) (Q := Q) H newD m hm curU curV st =
      (if hlt : m < H.K then
        let lvl : Fin H.K := ⟨m, hlt⟩
        let parU := vget (H.parent lvl) curU
        let parV := vget (H.parent lvl) curV
        let slotVal := vget (H.childSlot lvl) curV
        if hslot : slotVal < vget (H.childCap lvl) parV then
          let keyV : R :=
            if hm0 : m = 0 then newD
            else
              let prevLvl : Fin H.K := ⟨m - 1, by omega⟩
              let curV' : Fin (H.numRegions prevLvl.succ) :=
                Fin.cast (by congr 1; exact Fin.ext (by dsimp [prevLvl]; omega)) curV
              match (st.heaps prevLvl curV').peekMin with
              | some (_, k) => k
              | none => newD
          do
            let h' ← IdxMinHeap.upsertM (st.heaps lvl parV) ⟨slotVal, hslot⟩ keyV
            let st1 := st.setHeap lvl parV h'
            if parU = parV then
              pure st1
            else
              propagateUpM H newD (m + 1) hlt parU parV st1
        else pure st
      else pure st) := by
  rw [propagateUpM]; rfl

/-- Relax a single directed edge `(v, w, wt)` from vertex `v` (with distance `dv`). -/
def relaxEdgeM {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (v : Fin N) (dv : R) (w : Fin N) (wt : R) (st : HKRSState R N H) :
    RealM R Q (HKRSState R N H) := do
  let cand ← rAdd dv wt
  let improve ← match vget st.dist w with
    | none => pure true
    | some oldD => rLt cand oldD
  if improve then
    let st1 : HKRSState R N H :=
      { st with
        dist := vset st.dist w (some cand)
        pred := vset st.pred w (some v)
        active := vset st.active w true }
    propagateUpM H cand 0 (Nat.zero_le _) (Fin.cast hN0.symm v) (Fin.cast hN0.symm w) st1
  else
    pure st

theorem relaxEdgeM_eq {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (v : Fin N) (dv : R) (w : Fin N) (wt : R) (st : HKRSState R N H) :
    relaxEdgeM (R := R) (Q := Q) H hN0 v dv w wt st =
      (do
        let cand ← rAdd dv wt
        let improve ← match vget st.dist w with
          | none => pure true
          | some oldD => rLt cand oldD
        if improve then
          let st1 : HKRSState R N H :=
            { st with
              dist := vset st.dist w (some cand)
              pred := vset st.pred w (some v)
              active := vset st.active w true }
          propagateUpM H cand 0 (Nat.zero_le _) (Fin.cast hN0.symm v) (Fin.cast hN0.symm w) st1
        else
          pure st) := by rfl

/-- Relax a list of outgoing edges `(w, wt)` from vertex `v`. -/
def relaxListM {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (v : Fin N) (dv : R) : List (Fin N × R) → HKRSState R N H → RealM R Q (HKRSState R N H)
  | [], st => pure st
  | (w, wt) :: rest, st => do
    let st1 ← relaxEdgeM H hN0 v dv w wt st
    relaxListM H hN0 v dv rest st1

@[simp] theorem relaxListM_nil {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (v : Fin N) (dv : R) (st : HKRSState R N H) :
    relaxListM (R := R) (Q := Q) H hN0 v dv [] st = pure st := by rfl

@[simp] theorem relaxListM_cons {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (v : Fin N) (dv : R) (w : Fin N) (wt : R) (rest : List (Fin N × R)) (st : HKRSState R N H) :
    relaxListM (R := R) (Q := Q) H hN0 v dv ((w, wt) :: rest) st =
      (do
        let st1 ← relaxEdgeM H hN0 v dv w wt st
        relaxListM H hN0 v dv rest st1) := by rfl

/-- Process an extracted level-0 vertex `v`: deactivate `v` and relax all outgoing edges. -/
def processVertexM {N : ℕ} (g : AdjDigraph R N) (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (v : Fin N) (st : HKRSState R N H) : RealM R Q (HKRSState R N H) :=
  let st0 : HKRSState R N H := { st with active := vset st.active v false }
  match vget st0.dist v with
  | none => pure st0
  | some dv => relaxListM H hN0 v dv (vget g.outAdj v) st0

theorem processVertexM_eq {N : ℕ} (g : AdjDigraph R N) (H : RegionHierarchy N)
    (hN0 : H.numRegions 0 = N) (v : Fin N) (st : HKRSState R N H) :
    processVertexM (R := R) (Q := Q) g H hN0 v st =
      (let st0 : HKRSState R N H := { st with active := vset st.active v false }
       match vget st0.dist v with
       | none => pure st0
       | some dv => relaxListM H hN0 v dv (vget g.outAdj v) st0) := by rfl

/-- Multi-level HKRS recursive extraction on region `reg` at level `m` with step budget `limit`. -/
def extractRegionM {N : ℕ} (g : AdjDigraph R N) (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) :
    (m : ℕ) → (hm : m ≤ H.K) → Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩) →
    ℕ → HKRSState R N H → RealM R Q (HKRSState R N H)
  | 0, _, reg, _, st =>
    processVertexM g H hN0 (Fin.cast hN0 reg) st
  | m + 1, hm, reg, limit, st =>
    repeatWhileM limit st fun stCur ↦ do
      let lvl : Fin H.K := ⟨m, hm⟩
      let (omin, h') ← IdxMinHeap.extractMinM (stCur.heaps lvl reg)
      match omin with
      | none => pure none
      | some (slot, _) =>
        let st1 := stCur.setHeap lvl reg h'
        let childVal := vget (H.childStart lvl) reg + slot.val
        if hlt : childVal < H.numRegions lvl.castSucc then
          let child : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) :=
            ⟨childVal, hlt⟩
          let st2 ← extractRegionM g H hN0 m (Nat.le_of_succ_le hm) child (H.alpha lvl) st1
          match hmeq : m with
          | 0 => pure (some st2)
          | m' + 1 =>
            let prevLvl : Fin H.K := ⟨m', by omega⟩
            let child' : Fin (H.numRegions prevLvl.succ) :=
              Fin.cast (by congr 1; exact Fin.ext (by dsimp [prevLvl]; omega)) child
            match (st2.heaps prevLvl child').peekMin with
            | none => pure (some st2)
            | some (_, newK) => do
              let h'' ← IdxMinHeap.upsertM (st2.heaps lvl reg) slot newK
              pure (some (st2.setHeap lvl reg h''))
        else pure (some st1)

@[simp] theorem extractRegionM_zero {N : ℕ} (g : AdjDigraph R N) (H : RegionHierarchy N)
    (hN0 : H.numRegions 0 = N) (hm : 0 ≤ H.K) (reg : Fin (H.numRegions ⟨0, Nat.lt_succ_of_le hm⟩))
    (limit : ℕ) (st : HKRSState R N H) :
    extractRegionM (R := R) (Q := Q) g H hN0 0 hm reg limit st =
      processVertexM g H hN0 (Fin.cast hN0 reg) st := by rfl

@[simp] theorem extractRegionM_succ {N : ℕ} (g : AdjDigraph R N) (H : RegionHierarchy N)
    (hN0 : H.numRegions 0 = N) (m : ℕ) (hm : m + 1 ≤ H.K)
    (reg : Fin (H.numRegions ⟨m + 1, Nat.lt_succ_of_le hm⟩)) (limit : ℕ) (st : HKRSState R N H) :
    extractRegionM (R := R) (Q := Q) g H hN0 (m + 1) hm reg limit st =
      (repeatWhileM limit st fun stCur ↦ do
        let lvl : Fin H.K := ⟨m, hm⟩
        let (omin, h') ← IdxMinHeap.extractMinM (stCur.heaps lvl reg)
        match omin with
        | none => pure none
        | some (slot, _) =>
          let st1 := stCur.setHeap lvl reg h'
          let childVal := vget (H.childStart lvl) reg + slot.val
          if hlt : childVal < H.numRegions lvl.castSucc then
            let child : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) :=
              ⟨childVal, hlt⟩
            let st2 ← extractRegionM g H hN0 m (Nat.le_of_succ_le hm) child (H.alpha lvl) st1
            match hmeq : m with
            | 0 => pure (some st2)
            | m' + 1 =>
              let prevLvl : Fin H.K := ⟨m', by omega⟩
              let child' : Fin (H.numRegions prevLvl.succ) :=
                Fin.cast (by congr 1; exact Fin.ext (by dsimp [prevLvl]; omega)) child
              match (st2.heaps prevLvl child').peekMin with
              | none => pure (some st2)
              | some (_, newK) => do
                let h'' ← IdxMinHeap.upsertM (st2.heaps lvl reg) slot newK
                pure (some (st2.setHeap lvl reg h''))
          else pure (some st1)) := by rfl

/-- Top-level multi-source HKRS shortest-path driver with explicit top-level step budget
`topFuel`. -/
def hkrsSSSPM {N : ℕ} (g : AdjDigraph R N) (H : RegionHierarchy N)
    (hN0 : H.numRegions 0 = N) (hTop : H.numRegions ⟨H.K, Nat.lt_succ_self _⟩ = 1)
    (isSource : Vector Bool N) (topFuel : ℕ) : RealM R Q (HKRSState R N H) := do
  let st0 ← initHKRSM H hN0 isSource
  extractRegionM g H hN0 H.K le_rfl ⟨0, by omega⟩ topFuel st0

theorem hkrsSSSPM_eq {N : ℕ} (g : AdjDigraph R N) (H : RegionHierarchy N)
    (hN0 : H.numRegions 0 = N) (hTop : H.numRegions ⟨H.K, Nat.lt_succ_self _⟩ = 1)
    (isSource : Vector Bool N) (topFuel : ℕ) :
    hkrsSSSPM (R := R) (Q := Q) g H hN0 hTop isSource topFuel =
      (do
        let st0 ← initHKRSM H hN0 isSource
        extractRegionM g H hN0 H.K le_rfl ⟨0, by omega⟩ topFuel st0) := by rfl

end HKRSAlgorithm

/-! ### Core State Invariants (`DistValid`, `HeapsValid`) -/

section CoreInvariants

/-- Source predicate extracted from a boolean source mask `isSource`. -/
abbrev maskSources {N : ℕ} (isSource : Vector Bool N) (x : Fin N) : Prop :=
  vget isSource x = true

/-- Tentative distance in `EReal` (`some d ↦ d`, `none ↦ ⊤`). -/
noncomputable def optToEReal : Option ℝ → EReal
  | none => ⊤
  | some d => (d : EReal)

@[simp] theorem optToEReal_none : optToEReal none = ⊤ := by rfl

@[simp] theorem optToEReal_some (d : ℝ) : optToEReal (some d) = (d : EReal) := by rfl

/-- Exact distance soundness, relaxation invariant, and lexicographic predecessor acyclicity
(tracking a witness timestamp function `ts : Fin N → ℕ`). -/
structure DistValid {N : ℕ} (g : AdjDigraph ℝ N) (isSource : Vector Bool N)
    (dist : Vector (Option ℝ) N) (pred : Vector (Option (Fin N)) N)
    (active : Vector Bool N) : Prop where
  source_dist : ∀ x, vget isSource x = true → vget dist x = some 0
  active_some : ∀ x, vget active x = true → (vget dist x).isSome
  dist_ge_true : ∀ x, digraphDist g (maskSources isSource) x ≤ optToEReal (vget dist x)
  dist_upper : ∀ x d, vget dist x = some d →
    ∃ u, maskSources isSource u ∧ ∃ p : DWalk g u x, p.weight ≤ d
  inactive_relaxed : ∀ x dx, vget dist x = some dx → vget active x = false →
    ∀ y wt, g.HasEdge x y wt → optToEReal (vget dist y) ≤ ((dx + wt : ℝ) : EReal)
  pred_acyclic : ∃ ts : Fin N → ℕ, ∀ x dx, vget dist x = some dx →
    vget isSource x = true ∨
      ∃ u du wt, vget pred x = some u ∧ vget dist u = some du ∧ g.HasEdge u x wt ∧
        du + wt ≤ dx ∧ (du < dx ∨ (du = dx ∧ ts u < ts x))

/-- Exact global heap invariant for an active call stack rooted at level `m`, region `reg`
(regions `H.regAnc m ℓ reg` for `m ≤ ℓ < H.K` are currently popped; all other regions are present
in their parent's heap iff they contain an active vertex, with key equal to the exact minimum
active distance inside them). -/
structure HeapsValid {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N)
    (m : ℕ) (hm : m ≤ H.K) (reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩))
    (st : HKRSState ℝ N H) : Prop where
  heap_valid : ∀ (lvl : Fin H.K) (R : Fin (H.numRegions lvl.succ)), (st.heaps lvl R).Valid
  popped_not_mem : ∀ (lvl : Fin H.K) (hmℓ : m ≤ lvl.val),
    let r := H.regAnc m lvl.val hmℓ lvl.isLt.le reg
    let par := vget (H.parent lvl) r
    ∀ hslot : vget (H.childSlot lvl) r < vget (H.childCap lvl) par,
      ¬ (st.heaps lvl par).mem ⟨vget (H.childSlot lvl) r, hslot⟩
  unpopped_spec : ∀ (lvl : Fin H.K) (r : Fin (H.numRegions lvl.castSucc)),
    (∀ hmℓ : m ≤ lvl.val, r ≠ H.regAnc m lvl.val hmℓ lvl.isLt.le reg) →
    let par := vget (H.parent lvl) r
    ∀ hslot : vget (H.childSlot lvl) r < vget (H.childCap lvl) par,
      ((st.heaps lvl par).mem ⟨vget (H.childSlot lvl) r, hslot⟩ ↔
        ∃ x : Fin N, H.anc hN0 lvl.val lvl.isLt.le x = r ∧ vget st.active x = true) ∧
      ((st.heaps lvl par).mem ⟨vget (H.childSlot lvl) r, hslot⟩ →
        let k := vget (st.heaps lvl par).key ⟨vget (H.childSlot lvl) r, hslot⟩
        (∃ x : Fin N, H.anc hN0 lvl.val lvl.isLt.le x = r ∧
          vget st.active x = true ∧ vget st.dist x = some k) ∧
        (∀ x d, H.anc hN0 lvl.val lvl.isLt.le x = r →
          vget st.active x = true → vget st.dist x = some d → k ≤ d))

/-- Fundamental consequence of `HeapsValid`: for any unpopped region `r` at level `ℓ ≥ 1`,
its own heap `st.heaps ⟨ℓ - 1, _⟩ r` has `peekMin` matching the exact minimum active distance
inside `r`. -/
theorem heap_mem_of_reg_eq {N : ℕ} {H : RegionHierarchy N} {st : HKRSState ℝ N H}
    {lvl : Fin H.K} {R1 R2 : Fin (H.numRegions lvl.succ)} (hR : R1 = R2)
    {s1 : Fin (vget (H.childCap lvl) R1)} {s2 : Fin (vget (H.childCap lvl) R2)}
    (hs : s1.val = s2.val) (hmem : (st.heaps lvl R2).mem s2) :
    (st.heaps lvl R1).mem s1 := by
  subst hR
  have : s1 = s2 := Fin.ext hs
  rwa [this]

theorem heap_key_of_reg_eq {N : ℕ} {H : RegionHierarchy N} {st : HKRSState ℝ N H}
    {lvl : Fin H.K} {R1 R2 : Fin (H.numRegions lvl.succ)} (hR : R1 = R2)
    {s1 : Fin (vget (H.childCap lvl) R1)} {s2 : Fin (vget (H.childCap lvl) R2)}
    (hs : s1.val = s2.val) :
    vget (st.heaps lvl R1).key s1 = vget (st.heaps lvl R2).key s2 := by
  subst hR
  have : s1 = s2 := Fin.ext hs
  rw [this]

theorem HeapsValid.peekMin_region {N : ℕ} {g : AdjDigraph ℝ N} {P : SepParams} {n : ℕ}
    {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg)
    {m : ℕ} {hm : m ≤ H.K} {reg : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)}
    {st : HKRSState ℝ N H} (hH : HeapsValid H hV.numRegions_zero m hm reg st)
    (lvl : Fin H.K) (R : Fin (H.numRegions lvl.succ))
    (hbelow : ∀ hmℓ : m ≤
      lvl.val, H.regAnc m (lvl.val + 1) (Nat.le_succ_of_le hmℓ) lvl.isLt reg ≠ R) :
    ((st.heaps lvl R).peekMin = none ↔
      ∀ x : Fin N, H.anc hV.numRegions_zero (lvl.val + 1) lvl.isLt x = R →
        vget st.active x = false) ∧
    (∀ slot k, (st.heaps lvl R).peekMin = some (slot, k) →
      (∃ x : Fin N, H.anc hV.numRegions_zero (lvl.val + 1) lvl.isLt x = R ∧
        vget st.active x = true ∧ vget st.dist x = some k) ∧
      (∀ x d, H.anc hV.numRegions_zero (lvl.val + 1) lvl.isLt x = R →
        vget st.active x = true → vget st.dist x = some d → k ≤ d)) := by
  have hv := hH.heap_valid lvl R
  obtain ⟨hnone_iff, hsome_spec⟩ := hv.peekMin_spec
  have hchild_unpop : ∀ (r : Fin (H.numRegions lvl.castSucc)),
      vget (H.parent lvl) r = R →
      ∀ hmℓ : m ≤ lvl.val, r ≠ H.regAnc m lvl.val hmℓ lvl.isLt.le reg := by
    intro r hr hmℓ heq
    apply hbelow hmℓ
    rw [H.regAnc_succ hmℓ lvl.isLt, ← heq, hr]
  constructor
  · rw [hnone_iff]
    constructor
    · rintro ⟨_, hnomem⟩ x hx
      by_contra hact
      have hact' : vget st.active x = true := by
        cases hb : vget st.active x <;> simp_all
      set r := H.anc hV.numRegions_zero lvl.val lvl.isLt.le x
      have hrp : vget (H.parent lvl) r = R := by rw [← H.anc_succ]; exact hx
      have hslot := hV.slot_lt lvl r
      have hspec := hH.unpopped_spec lvl r (hchild_unpop r hrp) hslot
      have hmem : (st.heaps lvl (vget (H.parent lvl) r)).mem ⟨vget (H.childSlot lvl) r, hslot⟩ :=
        hspec.1.mpr ⟨x, rfl, hact'⟩
      have hmemR : (st.heaps lvl R).mem ⟨vget (H.childSlot lvl) r, by rw [← hrp]; exact hslot⟩ :=
        heap_mem_of_reg_eq hrp.symm rfl hmem
      exact hnomem _ hmemR
    · intro hall
      refine ⟨?_, fun slot hmem ↦ ?_⟩
      · by_contra hsz0
        have hpos : 0 < (st.heaps lvl R).size := Nat.pos_of_ne_zero hsz0
        have hcap : 0 < vget (H.childCap lvl) R := lt_of_lt_of_le hpos hv.size_le
        let slot0 := vget (st.heaps lvl R).heap ⟨0, hcap⟩
        have hmem0 : (st.heaps lvl R).mem slot0 :=
          IdxMinHeap.mem_iff_exists.mpr ⟨⟨0, hcap⟩, hv.heap_valid ⟨0, hcap⟩ hpos⟩
        obtain ⟨hlt, hp, hsl⟩ := hV.child_slice_bij lvl R slot0.val slot0.isLt
        let r : Fin (H.numRegions lvl.castSucc) := ⟨vget (H.childStart lvl) R + slot0.val, hlt⟩
        have hslot := hV.slot_lt lvl r
        have hspec := hH.unpopped_spec lvl r (hchild_unpop r hp) hslot
        have hmem' : (st.heaps lvl (vget (H.parent lvl) r)).mem ⟨vget (H.childSlot lvl) r,
          hslot⟩ := heap_mem_of_reg_eq hp hsl hmem0
        obtain ⟨x, hxr, hxact⟩ := hspec.1.mp hmem'
        have hxR : H.anc hV.numRegions_zero (lvl.val + 1) lvl.isLt x = R := by
          rw [H.anc_succ, hxr, hp]
        rw [hall x hxR] at hxact; cases hxact
      · obtain ⟨hlt, hp, hsl⟩ := hV.child_slice_bij lvl R slot.val slot.isLt
        let r : Fin (H.numRegions lvl.castSucc) := ⟨vget (H.childStart lvl) R + slot.val, hlt⟩
        have hslot := hV.slot_lt lvl r
        have hspec := hH.unpopped_spec lvl r (hchild_unpop r hp) hslot
        have hmem' : (st.heaps lvl (vget (H.parent lvl) r)).mem ⟨vget (H.childSlot lvl) r,
          hslot⟩ := heap_mem_of_reg_eq hp hsl hmem
        obtain ⟨x, hxr, hxact⟩ := hspec.1.mp hmem'
        have hxR : H.anc hV.numRegions_zero (lvl.val + 1) lvl.isLt x = R := by
          rw [H.anc_succ, hxr, hp]
        rw [hall x hxR] at hxact; cases hxact
  · intro slot k hsome
    obtain ⟨hmem, hkey, hmin⟩ := hsome_spec slot k hsome
    obtain ⟨hlt, hp, hsl⟩ := hV.child_slice_bij lvl R slot.val slot.isLt
    let r : Fin (H.numRegions lvl.castSucc) := ⟨vget (H.childStart lvl) R + slot.val, hlt⟩
    have hslot := hV.slot_lt lvl r
    have hspec := hH.unpopped_spec lvl r (hchild_unpop r hp) hslot
    have hmem_r : (st.heaps lvl (vget (H.parent lvl) r)).mem ⟨vget (H.childSlot lvl) r, hslot⟩ :=
      heap_mem_of_reg_eq hp hsl hmem
    have hkey_r : vget (st.heaps lvl (vget (H.parent lvl) r)).key
        ⟨vget (H.childSlot lvl) r, hslot⟩ = k :=
      (heap_key_of_reg_eq hp hsl).trans hkey
    obtain ⟨⟨x, hxr, hxact, hxd⟩, _⟩ := hspec.2 hmem_r
    rw [hkey_r] at hxd
    refine ⟨⟨x, by rw [H.anc_succ, hxr, hp], hxact, hxd⟩, fun y dy hyR hyact hyd ↦ ?_⟩
    set ry := H.anc hV.numRegions_zero lvl.val lvl.isLt.le y
    have hryp : vget (H.parent lvl) ry = R := by rw [← H.anc_succ]; exact hyR
    have hsy := hV.slot_lt lvl ry
    have hspecY := hH.unpopped_spec lvl ry (hchild_unpop ry hryp) hsy
    have hmemY : (st.heaps lvl (vget (H.parent lvl) ry)).mem ⟨vget (H.childSlot lvl) ry, hsy⟩ :=
      hspecY.1.mpr ⟨y, rfl, hyact⟩
    have hleY : vget (st.heaps lvl (vget (H.parent lvl) ry)).key ⟨vget (H.childSlot lvl) ry, hsy⟩ ≤
      dy :=
      (hspecY.2 hmemY).2 y dy rfl hyact hyd
    have hleK : k ≤
      vget (st.heaps lvl (vget (H.parent lvl) ry)).key ⟨vget (H.childSlot lvl) ry, hsy⟩ := by
      have hmemYR : (st.heaps lvl R).mem ⟨vget (H.childSlot lvl) ry,
        by rw [← hryp]; exact hsy⟩ := heap_mem_of_reg_eq hryp.symm rfl hmemY
      have h1 := hmin ⟨vget (H.childSlot lvl) ry, by rw [← hryp]; exact hsy⟩ hmemYR
      rw [heap_key_of_reg_eq hryp
        (s2 := ⟨vget (H.childSlot lvl) ry, by rw [← hryp]; exact hsy⟩) rfl]
      exact h1
    exact hleK.trans hleY

/-- When `DistValid` holds and every vertex is inactive, `vget dist x` attains the exact
shortest-path distance `digraphDist g (maskSources isSource) x` for every `x : Fin N`. -/
theorem DistValid.exact_of_all_inactive {N : ℕ} {g : AdjDigraph ℝ N}
    {isSource : Vector Bool N} {dist : Vector (Option ℝ) N} {pred : Vector (Option (Fin N)) N}
    {active : Vector Bool N} (hdv : DistValid g isSource dist pred active)
    (hinact : ∀ x : Fin N, vget active x = false) (x : Fin N) :
    optToEReal (vget dist x) = digraphDist g (maskSources isSource) x := by
  have hwalk : ∀ {a b : Fin N} (p : DWalk g a b),
      optToEReal (vget dist b) ≤ optToEReal (vget dist a) + (p.weight : EReal) := by
    intro a b p
    induction p with
    | nil => simp [DWalk.weight_nil]
    | @cons a b t wt he rest ih =>
      rw [DWalk.weight_cons]
      cases hda : vget dist a with
      | none =>
        rw [optToEReal_none, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
      | some da =>
        rw [EReal.coe_add]
        have hstep := hdv.inactive_relaxed a da hda (hinact a) b wt he
        have h1 : optToEReal (vget dist b) + (rest.weight : EReal) ≤
            ((da + wt : ℝ) : EReal) + (rest.weight : EReal) :=
          add_le_add hstep le_rfl
        have h2 : ((da + wt : ℝ) : EReal) + (rest.weight : EReal) =
            (da : EReal) + ((wt : EReal) + (rest.weight : EReal)) := by
          rw [EReal.coe_add, add_assoc]
        exact ih.trans (h1.trans h2.le)
  apply le_antisymm _ (hdv.dist_ge_true x)
  apply le_digraphDist
  intro u p hu
  have h1 := hwalk p
  rw [hdv.source_dist u hu] at h1
  simpa [optToEReal] using h1

/-- Following `pred` backwards from any finite-distance vertex under `DistValid` terminates at a
source in `< N` steps along a directed walk of weight `≤ dx` (and `= dx` when all vertices are
inactive). -/
theorem DistValid.exists_pred_walk {N : ℕ} {g : AdjDigraph ℝ N}
    {isSource : Vector Bool N} {dist : Vector (Option ℝ) N} {pred : Vector (Option (Fin N)) N}
    {active : Vector Bool N} (hdv : DistValid g isSource dist pred active) :
    ∀ (x : Fin N) (dx : ℝ), vget dist x = some dx →
      ∃ (s : Fin N) (p : DWalk g s x),
        maskSources isSource s ∧ p.length < N ∧ p.weight ≤ dx ∧
        (∀ y ∈ p.vertices, y ≠ s → ∃ u, vget pred y = some u) := by
  classical
  obtain ⟨ts, hts⟩ := hdv.pred_acyclic
  let smaller (dx : ℝ) (tx : ℕ) : Finset (Fin N) :=
    Finset.univ.filter fun y : Fin N ↦
      ∃ dy, vget dist y = some dy ∧ (dy < dx ∨ (dy = dx ∧ ts y < tx))
  have hrec : ∀ k (x t : Fin N) (dx : ℝ) (q : DWalk g x t), vget dist x = some dx →
      (smaller dx (ts x)).card = k →
      (∀ y ∈ q.vertices, y ≠ x → ∃ u, vget pred y = some u) →
      ∃ (s : Fin N) (p : DWalk g s t),
        maskSources isSource s ∧ p.length ≤ k + q.length ∧ p.weight ≤ dx + q.weight ∧
        (∀ y ∈ p.vertices, y ≠ s → ∃ u, vget pred y = some u) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x t dx q hdx hcard hqv
      rcases hts x dx hdx with hsrc | ⟨u, du, wt, hpu, hdu, he, hle, hlex⟩
      · have hdx0 : dx = 0 := by rw [hdv.source_dist x hsrc] at hdx; cases hdx; rfl
        subst hdx0
        exact ⟨x, q, hsrc, by omega, by linarith, hqv⟩
      · have hsub : smaller du (ts u) ⊂ smaller dx (ts x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
          · simp only [smaller, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            obtain ⟨dy, hdy, hlt⟩ := hy
            refine ⟨dy, hdy, ?_⟩
            rcases hlt with h1 | ⟨rfl, h1⟩ <;> rcases hlex with h2 | ⟨rfl, h2⟩
            · exact Or.inl (h1.trans h2)
            · exact Or.inl h1
            · exact Or.inl h2
            · exact Or.inr ⟨rfl, h1.trans h2⟩
          · have hu_mem : u ∈ smaller dx (ts x) := by
              simp only [smaller, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨du, hdu, hlex⟩
            rw [← heq] at hu_mem
            simp only [smaller, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
            obtain ⟨du', hdu', hlt'⟩ := hu_mem
            rw [hdu] at hdu'; cases hdu'
            rcases hlt' with hlt | ⟨_, hlt⟩
            · exact lt_irrefl _ hlt
            · exact lt_irrefl _ hlt
        have hlt_card : (smaller du (ts u)).card < k := hcard ▸ Finset.card_lt_card hsub
        have hqv' : ∀ y ∈ (DWalk.cons he q).vertices, y ≠ u → ∃ v, vget pred y = some v := by
          intro y hy hyu
          rw [DWalk.vertices_cons, List.mem_cons] at hy
          rcases hy with rfl | hmem
          · exact False.elim (hyu rfl)
          · by_cases hyx : y = x
            · subst hyx; exact ⟨u, hpu⟩
            · exact hqv y hmem hyx
        obtain ⟨s, p, hs, hplen, hpw, hpv⟩ :=
          ih _ hlt_card u t du (.cons he q) hdu rfl hqv'
        rw [DWalk.length_cons] at hplen
        rw [DWalk.weight_cons] at hpw
        exact ⟨s, p, hs, by omega, by linarith, hpv⟩
  intro x dx hdx
  have hltN : (smaller dx (ts x)).card < N := by
    have hnot : x ∉ smaller dx (ts x) := by
      simp only [smaller, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro dy hdy hlt
      rw [hdx] at hdy; cases hdy
      rcases hlt with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
    have hss : smaller dx (ts x) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ hnot (h ▸ Finset.mem_univ x)⟩
    have := Finset.card_lt_card hss
    simpa [Fintype.card_fin] using this
  obtain ⟨s, p, hs, hlen, hw, hpv⟩ :=
    hrec _ x x dx .nil hdx rfl
      (fun y hy hne ↦ by rw [DWalk.vertices_nil,
        List.mem_singleton] at hy; exact False.elim (hne hy))
  rw [DWalk.length_nil] at hlen
  rw [DWalk.weight_nil] at hw
  exact ⟨s, p, hs, by omega, by linarith, hpv⟩

end CoreInvariants

/-! ### Specifications & Cost Bounds for `initHKRSM`, `propagateUpM`, `relaxEdgeM`,
  `processVertexM` -/

section OperationSpecs

variable {Q : Type} (inp : Q → ℝ)

theorem forFinM_cost_sum {α : Type} (m : ℕ) (init : α) (f : Fin m → α → RealM ℝ Q α)
    (b : ℕ → ℕ) (hb : ∀ (i : Fin m) (a : α), (f i a).countQueries (RealOp.honest inp) ≤ b i.val) :
    (forFinM m init f).countQueries (RealOp.honest inp) ≤ m + ∑ i ∈ Finset.range m, b i := by
  rw [countQueries_forFinM]
  suffices haux : ∀ k (hk : k ≤ m),
      (forFinAux m f k hk init).countQueries (RealOp.honest inp) ≤
        k + ∑ i ∈ Finset.range k, b i from haux m le_rfl
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [countQueries_forFinAux_succ, Finset.sum_range_succ]
    have h1 := ih (Nat.le_of_succ_le hk)
    have h2 := hb ⟨k, hk⟩
      ((forFinAux m f k (Nat.le_of_succ_le hk) init).eval (RealOp.honest inp))
    dsimp only at h2
    omega

/-- `initHKRSM` establishes both `DistValid` and `HeapsValid` at the top root level `H.K`. -/
theorem initHKRSM_spec {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) (isSource : Vector Bool N) :
    let st := (initHKRSM (R := ℝ) (Q := Q) H hV.numRegions_zero isSource).eval (RealOp.honest inp)
    DistValid g isSource st.dist st.pred st.active ∧
    HeapsValid H hV.numRegions_zero H.K le_rfl ⟨0, by rw [hV.numRegions_top]; omega⟩ st := by
  classical
  unfold initHKRSM
  rw [FreeM.eval_bind, eval_rOfNat, Nat.cast_zero, FreeM.eval_bind]
  let st0 : HKRSState ℝ N H :=
    { dist := Vector.replicate N none
      pred := Vector.replicate N none
      active := Vector.replicate N false
      heaps := fun lvl reg ↦ IdxMinHeap.empty' (vget (H.childCap lvl) reg) 0 }
  let stepSrc : Fin N → HKRSState ℝ N H → RealM ℝ Q (HKRSState ℝ N H) := fun x st ↦
    if vget isSource x then
      pure { st with dist := vset st.dist x (some 0), active := vset st.active x true }
    else pure st
  set st1 := (forFinM N st0 stepSrc).eval (RealOp.honest inp)
  have hst1 : (∀ x : Fin N, vget st1.dist x = if vget isSource x then some 0 else none) ∧
      (∀ x : Fin N, vget st1.active x = vget isSource x) ∧
      (∀ x : Fin N, vget st1.pred x = none) ∧
      (st1.heaps = st0.heaps) := by
    have hinv := eval_forFinM_inv (Q := Q) inp (n := N) (init := st0) (f := stepSrc)
      (P := fun t st ↦
        (∀ x : Fin N, x.val < t → vget st.dist x = if vget isSource x then some 0 else none) ∧
        (∀ x : Fin N, t ≤ x.val → vget st.dist x = none) ∧
        (∀ x : Fin N, x.val < t → vget st.active x = vget isSource x) ∧
        (∀ x : Fin N, t ≤ x.val → vget st.active x = false) ∧
        (∀ x : Fin N, vget st.pred x = none) ∧
        st.heaps = st0.heaps)
      ⟨fun _ h ↦ by omega, fun x _ ↦ by simp [st0, vget_replicate],
        fun _ h ↦ by omega, fun x _ ↦ by simp [st0, vget_replicate],
        fun x ↦ by simp [st0, vget_replicate], rfl⟩
      (fun i st ⟨hd1, hd2, ha1, ha2, hp, hh⟩ ↦ by
        dsimp only [stepSrc]
        by_cases hs : vget isSource i = true
        · rw [ite_eq_left hs, FreeM.eval_pure]
          refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, hp, hh⟩
          · by_cases hxi : x = i
            · subst hxi; rw [vget_vset_self, ite_eq_left hs]
            · rw [vget_vset_ne _ _ (Ne.symm hxi)]
              exact hd1 x (by have : x.val ≠ i.val := fun h ↦ hxi (Fin.ext h); omega)
          · have hne : i ≠ x := fun h ↦ by subst h; omega
            rw [vget_vset_ne _ _ hne]; exact hd2 x (by omega)
          · by_cases hxi : x = i
            · subst hxi; rw [vget_vset_self, hs]
            · rw [vget_vset_ne _ _ (Ne.symm hxi)]
              exact ha1 x (by have : x.val ≠ i.val := fun h ↦ hxi (Fin.ext h); omega)
          · have hne : i ≠ x := fun h ↦ by subst h; omega
            rw [vget_vset_ne _ _ hne]; exact ha2 x (by omega)
        · have hsf : vget isSource i = false := by cases hb : vget isSource i <;> simp_all
          rw [ite_eq_right hs, FreeM.eval_pure]
          refine ⟨fun x hx ↦ ?_, fun x hx ↦ hd2 x (by omega), fun x hx ↦ ?_,
            fun x hx ↦ ha2 x (by omega), hp, hh⟩
          · by_cases hxi : x = i
            · subst hxi; rw [hd2 x le_rfl, ite_eq_right hs]
            · exact hd1 x (by have : x.val ≠ i.val := fun h ↦ hxi (Fin.ext h); omega)
          · by_cases hxi : x = i
            · subst hxi; rw [ha2 x le_rfl, hsf]
            · exact ha1 x (by have : x.val ≠ i.val := fun h ↦ hxi (Fin.ext h); omega))
    exact ⟨fun x ↦ hinv.1 x x.isLt, fun x ↦ hinv.2.2.1 x x.isLt, hinv.2.2.2.2.1, hinv.2.2.2.2.2⟩
  have hdv1 : DistValid g isSource st1.dist st1.pred st1.active := by
    refine ⟨fun x hx ↦ by rw [hst1.1 x, ite_eq_left hx],
      fun x hx ↦ by rw [hst1.2.1 x] at hx; rw [hst1.1 x, ite_eq_left hx]; rfl,
      fun x ↦ ?_, fun x d hd ↦ ?_, fun x dx hdx hact ↦ ?_, ⟨fun _ ↦ 0, fun x dx hdx ↦ ?_⟩⟩
    · rw [hst1.1 x]
      by_cases hx : vget isSource x = true
      · rw [ite_eq_left hx]; change digraphDist g _ x ≤ 0
        rw [digraphDist_source_eq_zero hg hx]
      · rw [ite_eq_right hx]; exact le_top
    · rw [hst1.1 x] at hd
      by_cases hx : vget isSource x = true
      · rw [ite_eq_left hx] at hd; cases hd
        exact ⟨x, hx, .nil, by simp⟩
      · rw [ite_eq_right hx] at hd; cases hd
    · rw [hst1.2.1 x] at hact
      rw [hst1.1 x, hact] at hdx; simp at hdx
    · rw [hst1.1 x] at hdx
      by_cases hx : vget isSource x = true
      · exact Or.inl hx
      · rw [ite_eq_right hx] at hdx; cases hdx
  -- Bottom-up loop populates heaps level `0, 1, ..., H.K - 1` without changing
  -- `dist`/`pred`/`active`.
  let LevelOk (st : HKRSState ℝ N H) (lvl : Fin H.K) (r : Fin (H.numRegions lvl.castSucc)) : Prop :=
    let par := vget (H.parent lvl) r
    ∀ hslot : vget (H.childSlot lvl) r < vget (H.childCap lvl) par,
      ((st.heaps lvl par).mem ⟨vget (H.childSlot lvl) r, hslot⟩ ↔
        ∃ x : Fin N, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = r ∧ vget st.active x = true) ∧
      ((st.heaps lvl par).mem ⟨vget (H.childSlot lvl) r, hslot⟩ →
        let k := vget (st.heaps lvl par).key ⟨vget (H.childSlot lvl) r, hslot⟩
        (∃ x : Fin N, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = r ∧
          vget st.active x = true ∧ vget st.dist x = some k) ∧
        (∀ x d, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = r →
          vget st.active x = true → vget st.dist x = some d → k ≤ d))
  let OuterInv (t : ℕ) (st : HKRSState ℝ N H) : Prop :=
    st.dist = st1.dist ∧ st.pred = st1.pred ∧ st.active = st1.active ∧
    (∀ (lvl : Fin H.K) (R : Fin (H.numRegions lvl.succ)), (st.heaps lvl R).Valid) ∧
    (∀ (lvl : Fin H.K) (r : Fin (H.numRegions lvl.castSucc)), lvl.val < t → LevelOk st lvl r) ∧
    (∀ (lvl : Fin H.K) (R : Fin (H.numRegions lvl.succ)), t ≤ lvl.val →
      ∀ slot, ¬ (st.heaps lvl R).mem slot)
  have hOuter0 : OuterInv 0 st1 :=
    ⟨rfl, rfl, rfl,
      fun lvl R ↦ by rw [hst1.2.2.2]; exact IdxMinHeap.Valid.empty' _ _,
      fun _ _ h ↦ by omega,
      fun lvl R _ slot ↦ by rw [hst1.2.2.2]; exact IdxMinHeap.mem_empty' _ _ slot⟩
  have hOuterFin := eval_forFinM_inv (Q := Q) inp (n := H.K) (init := st1)
    (f := fun lvl stL ↦ forFinM (H.numRegions lvl.castSucc) stL
      (initInnerStepM H hV.numRegions_zero lvl))
    (P := OuterInv) hOuter0 (fun lvl stL ⟨hdE, hpE, haE, hvalL, hokL, hempL⟩ ↦ by
      let InnerInv (j : ℕ) (st : HKRSState ℝ N H) : Prop :=
        st.dist = st1.dist ∧ st.pred = st1.pred ∧ st.active = st1.active ∧
        (∀ (l : Fin H.K) (R : Fin (H.numRegions l.succ)), (st.heaps l R).Valid) ∧
        (∀ (l : Fin H.K) (R : Fin (H.numRegions l.succ)), l ≠ lvl → st.heaps l R = stL.heaps l R) ∧
        (∀ (r : Fin (H.numRegions lvl.castSucc)), r.val < j → LevelOk st lvl r) ∧
        (∀ (r : Fin (H.numRegions lvl.castSucc)), j ≤ r.val →
          ∀ hslot : vget (H.childSlot lvl) r < vget (H.childCap lvl) (vget (H.parent lvl) r),
            ¬ (st.heaps lvl (vget (H.parent lvl) r)).mem ⟨vget (H.childSlot lvl) r, hslot⟩)
      have hInner0 : InnerInv 0 stL :=
        ⟨hdE, hpE, haE, hvalL, fun _ _ _ ↦ rfl, fun _ h ↦ by omega,
          fun r _ hslot ↦ hempL lvl (vget (H.parent lvl) r) le_rfl ⟨vget (H.childSlot lvl) r,
            hslot⟩⟩
      have hInnerFin := eval_forFinM_inv (Q := Q) inp (n := H.numRegions lvl.castSucc) (init := stL)
        (f := initInnerStepM H hV.numRegions_zero lvl)
        (P := InnerInv) hInner0 (fun child st ⟨hdI, hpI, haI, hvalI, hothI, hokI, hremI⟩ ↦ by
          unfold initInnerStepM
          have hslotC := hV.slot_lt lvl child
          rw [dite_eq_left hslotC]
          set par := vget (H.parent lvl) child
          set slotC : Fin (vget (H.childCap lvl) par) := ⟨vget (H.childSlot lvl) child, hslotC⟩
          -- Prove `initChildKey` matches the exact minimum active distance inside `child`!
          have hanc_val_eq : ∀ {a b : ℕ} (ha : a ≤ H.K) (hb : b ≤ H.K) (x : Fin N), a = b →
              (H.anc hV.numRegions_zero a ha x).val = (H.anc hV.numRegions_zero b hb x).val := by
            rintro a _ ha hb x rfl; rfl
          set okey : Option ℝ := initChildKey H hV.numRegions_zero lvl child st
          have hokey_spec :
              (okey = none ↔ ∀ x : Fin N, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = child →
                vget st.active x = false) ∧
              (∀ k, okey = some k →
                (∃ x : Fin N, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = child ∧
                  vget st.active x = true ∧ vget st.dist x = some k) ∧
                (∀ x d, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = child →
                  vget st.active x = true → vget st.dist x = some d → k ≤ d)) := by
            by_cases hlv : lvl.val = 0
            · let x0 : Fin N := Fin.cast hV.numRegions_zero
                (Fin.cast (by congr 1; exact Fin.ext hlv) child)
              have hkey_eq : okey = if vget st.active x0 then vget st.dist x0 else none := by
                change initChildKey H hV.numRegions_zero lvl child st = _
                unfold initChildKey
                rw [dite_eq_left hlv]
              have hanc_iff : ∀ x : Fin N,
                  H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = child ↔ x = x0 := by
                intro x
                constructor
                · intro hx
                  have h1 : (H.anc hV.numRegions_zero 0 (Nat.zero_le _) x).val = x.val := by
                    rw [RegionHierarchy.anc_zero]; rfl
                  have h2 := hanc_val_eq lvl.isLt.le (Nat.zero_le _) x hlv
                  have h3 := congrArg Fin.val hx
                  exact Fin.ext (by change x.val = child.val; omega)
                · rintro rfl
                  have h1 : (H.anc hV.numRegions_zero 0 (Nat.zero_le _) x0).val = child.val := by
                    rw [RegionHierarchy.anc_zero]; rfl
                  have h2 := hanc_val_eq lvl.isLt.le (Nat.zero_le _) x0 hlv
                  exact Fin.ext (by omega)
              constructor
              · rw [hkey_eq]
                constructor
                · intro hnone x hx
                  rw [hanc_iff x] at hx; subst hx
                  by_contra hact
                  have hact' : vget st.active x0 = true := by
                    cases hb : vget st.active x0 <;> simp_all
                  rw [ite_eq_left hact'] at hnone
                  have hsome := hdv1.active_some x0 (haI ▸ hact')
                  rw [← hdI, hnone] at hsome; simp at hsome
                · intro hall
                  rw [hall x0 ((hanc_iff x0).mpr rfl)]; rfl
              · intro k hk
                rw [hkey_eq] at hk
                by_cases hact : vget st.active x0 = true
                · rw [ite_eq_left hact] at hk
                  refine ⟨⟨x0, (hanc_iff x0).mpr rfl, hact, hk⟩, fun x d hx _ hd ↦ ?_⟩
                  rw [hanc_iff x] at hx; subst hx
                  rw [hk] at hd; cases hd; exact le_rfl
                · rw [ite_eq_right hact] at hk; cases hk
            · let prevLvl : Fin H.K := ⟨lvl.val - 1, by omega⟩
              let child' : Fin (H.numRegions prevLvl.succ) :=
                Fin.cast (by congr 1; exact Fin.ext (by dsimp [prevLvl]; omega)) child
              have hkey_eq : okey = (st.heaps prevLvl child').peekMin.map Prod.snd := by
                change initChildKey H hV.numRegions_zero lvl child st = _
                unfold initChildKey
                rw [dite_eq_right hlv]
              have hprev_heaps : ∀ (l : Fin H.K) (r : Fin (H.numRegions l.castSucc)),
                  l.val ≤ lvl.val - 1 → LevelOk st l r := by
                intro l r hl
                have hne : l ≠ lvl := fun h ↦ by subst h; omega
                have hok := hokL l r (by omega)
                intro hslot
                have heqH := hothI l (vget (H.parent l) r) hne
                rw [heqH, haI, hdI]
                simpa [haE, hdE] using hok hslot
              have hhv := hvalI prevLvl child'
              obtain ⟨hnoneP, hsomeP⟩ := hhv.peekMin_spec
              have hanc_eq : ∀ x : Fin N,
                  H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = child ↔
                  H.anc hV.numRegions_zero (prevLvl.val + 1) prevLvl.isLt x = child' := by
                intro x
                have hv1 := hanc_val_eq lvl.isLt.le prevLvl.isLt x
                  (show lvl.val = prevLvl.val + 1 by dsimp [prevLvl]; omega)
                have hv2 : child'.val = child.val := rfl
                constructor <;> intro h <;> apply Fin.ext
                · have hv3 := congrArg Fin.val h; rw [← hv1, hv3, ← hv2]
                · have hv3 := congrArg Fin.val h; rw [hv1, hv3, hv2]
              rw [hkey_eq]
              constructor
              · rw [Option.map_eq_none_iff, hnoneP]
                constructor
                · rintro ⟨_, hnomem⟩ x hx
                  rw [hanc_eq] at hx
                  by_contra hact
                  have hact' : vget st.active x = true := by
                    cases hb : vget st.active x <;> simp_all
                  set rc := H.anc hV.numRegions_zero prevLvl.val prevLvl.isLt.le x
                  have hrcp : vget (H.parent prevLvl) rc = child' := by rw [← H.anc_succ]; exact hx
                  have hsc := hV.slot_lt prevLvl rc
                  have hmem := (hprev_heaps prevLvl rc le_rfl hsc).1.mpr ⟨x, rfl, hact'⟩
                  exact hnomem ⟨vget (H.childSlot prevLvl) rc, by rw [← hrcp]; exact hsc⟩
                    (heap_mem_of_reg_eq hrcp.symm rfl hmem)
                · intro hall
                  refine ⟨?_, fun slot hmem ↦ ?_⟩
                  · by_contra hsz0
                    have hpos : 0 < (st.heaps prevLvl child').size := Nat.pos_of_ne_zero hsz0
                    have hcap : 0 < vget (H.childCap prevLvl) child' :=
                      lt_of_lt_of_le hpos hhv.size_le
                    let slot0 := vget (st.heaps prevLvl child').heap ⟨0, hcap⟩
                    have hmem0 : (st.heaps prevLvl child').mem slot0 :=
                      IdxMinHeap.mem_iff_exists.mpr ⟨⟨0, hcap⟩, hhv.heap_valid ⟨0, hcap⟩ hpos⟩
                    obtain ⟨hlt, hp, hsl⟩ := hV.child_slice_bij prevLvl child' slot0.val slot0.isLt
                    let rc : Fin (H.numRegions prevLvl.castSucc) :=
                      ⟨vget (H.childStart prevLvl) child' + slot0.val, hlt⟩
                    have hsc := hV.slot_lt prevLvl rc
                    have hmem' : (st.heaps prevLvl (vget (H.parent prevLvl) rc)).mem
                        ⟨vget (H.childSlot prevLvl) rc, hsc⟩ :=
                      heap_mem_of_reg_eq hp hsl hmem0
                    obtain ⟨x, hxr, hxact⟩ := (hprev_heaps prevLvl rc le_rfl hsc).1.mp hmem'
                    have hxC : H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = child :=
                      (hanc_eq x).mpr (by rw [H.anc_succ, hxr, hp])
                    rw [hall x hxC] at hxact; cases hxact
                  · obtain ⟨hlt, hp, hsl⟩ := hV.child_slice_bij prevLvl child' slot.val slot.isLt
                    let rc : Fin (H.numRegions prevLvl.castSucc) :=
                      ⟨vget (H.childStart prevLvl) child' + slot.val, hlt⟩
                    have hsc := hV.slot_lt prevLvl rc
                    have hmem' : (st.heaps prevLvl (vget (H.parent prevLvl) rc)).mem
                        ⟨vget (H.childSlot prevLvl) rc, hsc⟩ :=
                      heap_mem_of_reg_eq hp hsl hmem
                    obtain ⟨x, hxr, hxact⟩ := (hprev_heaps prevLvl rc le_rfl hsc).1.mp hmem'
                    have hxC : H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = child :=
                      (hanc_eq x).mpr (by rw [H.anc_succ, hxr, hp])
                    rw [hall x hxC] at hxact; cases hxact
              · intro k hk
                cases hpk : (st.heaps prevLvl child').peekMin with
                | none => rw [hpk] at hk; cases hk
                | some sk =>
                  rw [hpk] at hk; cases hk
                  obtain ⟨hmem, hkey, hmin⟩ := hsomeP sk.1 sk.2 hpk
                  obtain ⟨hlt, hp, hsl⟩ := hV.child_slice_bij prevLvl child' sk.1.val sk.1.isLt
                  let rc : Fin (H.numRegions prevLvl.castSucc) :=
                    ⟨vget (H.childStart prevLvl) child' + sk.1.val, hlt⟩
                  have hsc := hV.slot_lt prevLvl rc
                  have hmem_r : (st.heaps prevLvl (vget (H.parent prevLvl) rc)).mem
                      ⟨vget (H.childSlot prevLvl) rc, hsc⟩ :=
                    heap_mem_of_reg_eq hp hsl hmem
                  have hkey_r : vget (st.heaps prevLvl (vget (H.parent prevLvl) rc)).key
                      ⟨vget (H.childSlot prevLvl) rc, hsc⟩ = sk.2 :=
                    (heap_key_of_reg_eq hp hsl).trans hkey
                  obtain ⟨⟨x, hxr, hxact, hxd⟩, _⟩ := (hprev_heaps prevLvl rc le_rfl hsc).2 hmem_r
                  rw [hkey_r] at hxd
                  refine ⟨⟨x, (hanc_eq x).mpr (by rw [H.anc_succ, hxr, hp]), hxact, hxd⟩,
                    fun y dy hy hyact hyd ↦ ?_⟩
                  rw [hanc_eq] at hy
                  set ry := H.anc hV.numRegions_zero prevLvl.val prevLvl.isLt.le y
                  have hryp : vget (H.parent prevLvl) ry = child' := by rw [← H.anc_succ]; exact hy
                  have hsy := hV.slot_lt prevLvl ry
                  have hspecY := hprev_heaps prevLvl ry le_rfl hsy
                  have hmemY := hspecY.1.mpr ⟨y, rfl, hyact⟩
                  have hleY := (hspecY.2 hmemY).2 y dy rfl hyact hyd
                  have hleK : sk.2 ≤ vget (st.heaps prevLvl (vget (H.parent prevLvl) ry)).key
                      ⟨vget (H.childSlot prevLvl) ry, hsy⟩ := by
                    have hmemYR : (st.heaps prevLvl child').mem
                        ⟨vget (H.childSlot prevLvl) ry, by rw [← hryp]; exact hsy⟩ :=
                      heap_mem_of_reg_eq hryp.symm rfl hmemY
                    have h1 := hmin ⟨vget (H.childSlot prevLvl) ry,
                      by rw [← hryp]; exact hsy⟩ hmemYR
                    rw [heap_key_of_reg_eq hryp
                      (s2 := ⟨vget (H.childSlot prevLvl) ry, by rw [← hryp]; exact hsy⟩) rfl]
                    exact h1
                  exact hleK.trans hleY
          -- Now branch on `okey`: `none` leaves state unchanged, `some k` upserts `(slotC, k)`.
          cases hok_eq : okey with
          | none =>
            rw [FreeM.eval_pure]
            refine ⟨hdI, hpI, haI, hvalI, hothI, fun r hr hslot ↦ ?_,
              fun r hr hslot ↦ hremI r (by omega) hslot⟩
            by_cases hrc : r = child
            · subst hrc
              have hnom := hremI r le_rfl hslot
              refine ⟨⟨fun hm ↦ False.elim (hnom hm), fun ⟨x, hxr, hxact⟩ ↦ ?_⟩,
                fun hm ↦ False.elim (hnom hm)⟩
              have hfa := hokey_spec.1.mp hok_eq x hxr
              rw [hfa] at hxact; cases hxact
            · exact hokI r (by have : r.val ≠ child.val := fun h ↦ hrc (Fin.ext h); omega) hslot
          | some k =>
            rw [FreeM.eval_bind, FreeM.eval_pure]
            set h' := (IdxMinHeap.upsertM (Q := Q) (st.heaps lvl par) slotC k).eval
              (RealOp.honest inp)
            obtain ⟨hv', hmem', hmem_ne, hkey', hkey_ne⟩ :=
              IdxMinHeap.upsertM_spec inp (hvalI lvl par) slotC k
            refine ⟨hdI, hpI, haI, fun l R ↦ ?_, fun l R hne ↦ ?_,
              fun r hr hslot ↦ ?_, fun r hr hslot ↦ ?_⟩
            · by_cases hl : l = lvl
              · subst hl
                by_cases hR : R = par
                · subst hR; rw [HKRSState.heaps_setHeap_self]; exact hv'
                · rw [HKRSState.heaps_setHeap_ne_reg _ _ _ hR]; exact hvalI l R
              · rw [HKRSState.heaps_setHeap_ne_lvl _ _ _ _ hl]; exact hvalI l R
            · rw [HKRSState.heaps_setHeap_ne_lvl _ _ _ _ hne]; exact hothI l R hne
            · by_cases hrc : r = child
              · subst hrc
                obtain ⟨⟨x0, hx0r, hx0a, hx0d⟩, hmink⟩ := hokey_spec.2 k hok_eq
                change ((((st.setHeap lvl par h').heaps lvl par).mem slotC ↔ _) ∧ _)
                rw [HKRSState.heaps_setHeap_self]
                exact ⟨⟨fun _ ↦ ⟨x0, hx0r, hx0a⟩, fun _ ↦ hmem'⟩,
                  fun _ ↦ by rw [hkey']; exact ⟨⟨x0, hx0r, hx0a, hx0d⟩, hmink⟩⟩
              · have hlt : r.val < child.val := by
                  have : r.val ≠ child.val := fun h ↦ hrc (Fin.ext h); omega
                by_cases hrp : vget (H.parent lvl) r = par
                · have hsne : (⟨vget (H.childSlot lvl) r, by rw [← hrp]; exact hslot⟩ :
                      Fin (vget (H.childCap lvl) par)) ≠ slotC := by
                    intro heq
                    have hval := congrArg Fin.val heq
                    dsimp [slotC] at hval
                    have h1 := hV.child_slice_eq lvl r
                    have h2 := hV.child_slice_eq lvl child
                    change vget (H.childStart lvl) par + vget (H.childSlot lvl) child =
                      child.val at h2
                    rw [hrp] at h1
                    exact hrc (Fin.ext (by omega))
                  have hprev := hokI r hlt hslot
                  let sPar : Fin (vget (H.childCap lvl) par) :=
                    ⟨vget (H.childSlot lvl) r, by rw [← hrp]; exact hslot⟩
                  have hmem_iff :
                      ((st.setHeap lvl par h').heaps lvl (vget (H.parent lvl) r)).mem
                        ⟨vget (H.childSlot lvl) r, hslot⟩ ↔
                      (st.heaps lvl (vget (H.parent lvl) r)).mem
                        ⟨vget (H.childSlot lvl) r, hslot⟩ := by
                    constructor
                    · intro hm
                      have hm1 : ((st.setHeap lvl par h').heaps lvl par).mem sPar :=
                        heap_mem_of_reg_eq hrp.symm rfl hm
                      rw [HKRSState.heaps_setHeap_self, hmem_ne sPar hsne] at hm1
                      exact heap_mem_of_reg_eq hrp rfl hm1
                    · intro hm
                      have hm1 : (st.heaps lvl par).mem sPar :=
                        heap_mem_of_reg_eq hrp.symm rfl hm
                      have hm2 : ((st.setHeap lvl par h').heaps lvl par).mem sPar := by
                        rw [HKRSState.heaps_setHeap_self, hmem_ne sPar hsne]; exact hm1
                      exact heap_mem_of_reg_eq hrp rfl hm2
                  have hkey_eq :
                      vget ((st.setHeap lvl par h').heaps lvl (vget (H.parent lvl) r)).key
                        ⟨vget (H.childSlot lvl) r, hslot⟩ =
                      vget (st.heaps lvl (vget (H.parent lvl) r)).key
                        ⟨vget (H.childSlot lvl) r, hslot⟩ := by
                    calc
                      vget ((st.setHeap lvl par h').heaps lvl (vget (H.parent lvl) r)).key
                          ⟨vget (H.childSlot lvl) r, hslot⟩
                          = vget ((st.setHeap lvl par h').heaps lvl par).key sPar :=
                            heap_key_of_reg_eq hrp rfl
                      _ = vget (st.heaps lvl par).key sPar := by
                            rw [HKRSState.heaps_setHeap_self, hkey_ne sPar hsne]
                      _ = vget (st.heaps lvl (vget (H.parent lvl) r)).key
                          ⟨vget (H.childSlot lvl) r, hslot⟩ :=
                            heap_key_of_reg_eq hrp.symm rfl
                  change ((((st.setHeap lvl par h').heaps lvl (vget (H.parent lvl) r)).mem
                    ⟨vget (H.childSlot lvl) r, hslot⟩ ↔ _) ∧ _)
                  refine ⟨hmem_iff.trans hprev.1, fun hm ↦ ?_⟩
                  have h2 := hprev.2 (hmem_iff.mp hm)
                  dsimp only
                  rw [HKRSState.active_setHeap, HKRSState.dist_setHeap]
                  change (∃ x, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = r ∧
                    vget st.active x = true ∧
                    vget st.dist x = some
                      (vget ((st.setHeap lvl par h').heaps lvl (vget (H.parent lvl) r)).key
                        ⟨vget (H.childSlot lvl) r, hslot⟩)) ∧
                    ∀ x d, H.anc hV.numRegions_zero lvl.val lvl.isLt.le x = r →
                      vget st.active x = true → vget st.dist x = some d →
                      vget ((st.setHeap lvl par h').heaps lvl (vget (H.parent lvl) r)).key
                        ⟨vget (H.childSlot lvl) r, hslot⟩ ≤ d
                  rw [hkey_eq]
                  exact h2
                · have hprev := hokI r hlt hslot
                  change ((((st.setHeap lvl par h').heaps lvl (vget (H.parent lvl) r)).mem
                    ⟨vget (H.childSlot lvl) r, hslot⟩ ↔ _) ∧ _)
                  rw [HKRSState.heaps_setHeap_ne_reg _ _ _ hrp]
                  exact hprev
            · have hrc : r ≠ child := fun h ↦ by subst h; omega
              by_cases hrp : vget (H.parent lvl) r = par
              · have hsne : (⟨vget (H.childSlot lvl) r, by rw [← hrp]; exact hslot⟩ :
                    Fin (vget (H.childCap lvl) par)) ≠ slotC := by
                  intro heq
                  have hval := congrArg Fin.val heq
                  dsimp [slotC] at hval
                  have h1 := hV.child_slice_eq lvl r
                  have h2 := hV.child_slice_eq lvl child
                  change vget (H.childStart lvl) par + vget (H.childSlot lvl) child =
                    child.val at h2
                  rw [hrp] at h1
                  exact hrc (Fin.ext (by omega))
                have hprev := hremI r (by omega) hslot
                let sPar : Fin (vget (H.childCap lvl) par) :=
                  ⟨vget (H.childSlot lvl) r, by rw [← hrp]; exact hslot⟩
                intro hm
                have hm1 : ((st.setHeap lvl par h').heaps lvl par).mem sPar :=
                  heap_mem_of_reg_eq hrp.symm rfl hm
                rw [HKRSState.heaps_setHeap_self, hmem_ne sPar hsne] at hm1
                exact hprev (heap_mem_of_reg_eq hrp rfl hm1)
              · rw [HKRSState.heaps_setHeap_ne_reg _ _ _ hrp]
                exact hremI r (by omega) hslot)
      refine ⟨hInnerFin.1, hInnerFin.2.1, hInnerFin.2.2.1, hInnerFin.2.2.2.1,
        fun l r hl ↦ ?_, fun l R hl slot ↦ ?_⟩
      · by_cases hll : l = lvl
        · subst hll; exact hInnerFin.2.2.2.2.2.1 r r.isLt
        · intro hslot
          have hlt : l.val < lvl.val := by
            have : l.val ≠ lvl.val := fun h ↦ hll (Fin.ext h); omega
          rw [hInnerFin.2.2.2.2.1 l (vget (H.parent l) r) hll,
            hInnerFin.1, hInnerFin.2.2.1]
          simpa [hdE, haE] using hokL l r hlt hslot
      · have hne : l ≠ lvl := fun h ↦ by subst h; omega
        rw [hInnerFin.2.2.2.2.1 l R hne]
        exact hempL l R (by omega) slot)
  refine ⟨?_, ⟨hOuterFin.2.2.2.1, fun lvl hm ↦ by have := lvl.isLt; omega,
    fun lvl r _ hslot ↦ hOuterFin.2.2.2.2.1 lvl r lvl.isLt hslot⟩⟩
  rw [hOuterFin.1, hOuterFin.2.1, hOuterFin.2.2.1]
  exact hdv1

end OperationSpecs

end Papers.arxiv_1607_02184
