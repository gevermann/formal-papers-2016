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

public import Papers.arxiv_1607_02184.HKRSScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nested `r`-Division Hierarchy Builder (`RegionHierarchy`)

Builds the multi-level `RegionHierarchy` on the degree-`≤ 3` clone graph (`CloneGraphSpec.lean`)
using the HKRS scale sequence and contiguous interval partitions in `HKRSScales.lean`, in `O(n)`
Real-RAM queries (`buildRegionHierarchyM_cost`), satisfying the full validity contract
`RegionHierarchy.Valid` (`buildRegionHierarchyM_valid`).

## Main definitions

* `RegionHierarchy`, `RegionHierarchy.anc`, `RegionHierarchy.Valid`: multi-level nested division
  with `O(1)` parent, child-slot, and contiguous child-slice lookups.
* `truncRegionsM`, `linkLevelM`, `buildRegionHierarchyM`: `O(n)` Real-RAM hierarchy builder.

## Main results

* `buildRegionHierarchyM_cost`: linear `O(n)` query bound.
* `buildRegionHierarchyM_valid`: full soundness, size, region-count, child-capacity, and
  cut-edge localization proof.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### `RegionHierarchy` Structure and `O(n)` Real-RAM Builder -/

/-- Multi-level nested region hierarchy over `Fin N` with `K ≥ 1` levels (`0` = vertices,
`K` = single root region) and `O(1)` parent, child-slot, and contiguous child-slice lookups. -/
structure RegionHierarchy (N : ℕ) where
  /-- Number of hierarchy levels (`K ≥ 1`). -/
  K : ℕ
  hK : 1 ≤ K
  /-- Number of regions at each level `0, …, K`. -/
  numRegions : Fin (K + 1) → ℕ
  /-- Parent region at level `m + 1` of each level-`m` region. -/
  parent : (m : Fin K) → Vector (Fin (numRegions m.succ)) (numRegions m.castSucc)
  /-- Zero-based child slot index of each level-`m` region within its parent. -/
  childSlot : (m : Fin K) → Vector ℕ (numRegions m.castSucc)
  /-- Number of level-`m` children belonging to each level-`(m + 1)` region. -/
  childCap : (m : Fin K) → Vector ℕ (numRegions m.succ)
  /-- Contiguous starting index of each parent region's children at level `m`. -/
  childStart : (m : Fin K) → Vector ℕ (numRegions m.succ)
  /-- Per-level HKRS work-cap parameter `α_m`. -/
  alpha : Fin K → ℕ
  /-- Target region size `r_m` at level `m`. -/
  rSeq : Fin (K + 1) → ℕ

namespace RegionHierarchy

/-- Ancestor region of vertex `x : Fin N` at level `m : ℕ` (`m ≤ H.K`), given
`H.numRegions 0 = N`. -/
def anc {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) :
    (m : ℕ) → (hm : m ≤ H.K) → Fin N → Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)
  | 0, _, x => Fin.cast hN0.symm x
  | m + 1, hm, x =>
    vget (H.parent ⟨m, hm⟩) (H.anc hN0 m (Nat.le_of_succ_le hm) x)

@[simp] theorem anc_zero {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) (x : Fin N) :
    H.anc hN0 0 (Nat.zero_le _) x = Fin.cast hN0.symm x := by rfl

theorem anc_succ {N : ℕ} (H : RegionHierarchy N) (hN0 : H.numRegions 0 = N) (m : ℕ)
    (hm : m + 1 ≤ H.K) (x : Fin N) :
    H.anc hN0 (m + 1) hm x = vget (H.parent ⟨m, hm⟩) (H.anc hN0 m (Nat.le_of_succ_le hm) x) := by
  rfl

/-- Full validity contract of a `RegionHierarchy` over digraph `g` on `N` vertices (`n` original
vertices, separator parameters `P`, constants `C_div`, `C_reg`). -/
structure Valid {N : ℕ} (g : AdjDigraph ℝ N) (P : SepParams) (n : ℕ)
    (C_div : ℝ) (C_reg : ℕ) (H : RegionHierarchy N) : Prop where
  numRegions_zero : H.numRegions 0 = N
  numRegions_top : H.numRegions ⟨H.K, Nat.lt_succ_self _⟩ = 1
  numRegions_pos : ∀ m, 0 < H.numRegions m
  slot_lt : ∀ (m : Fin H.K) (r : Fin (H.numRegions m.castSucc)),
    vget (H.childSlot m) r < vget (H.childCap m) (vget (H.parent m) r)
  child_slice_eq : ∀ (m : Fin H.K) (r : Fin (H.numRegions m.castSucc)),
    vget (H.childStart m) (vget (H.parent m) r) + vget (H.childSlot m) r = r.val
  child_slice_bij : ∀ (m : Fin H.K) (R : Fin (H.numRegions m.succ)) (s : ℕ),
    s < vget (H.childCap m) R →
      ∃ hlt : vget (H.childStart m) R + s < H.numRegions m.castSucc,
        vget (H.parent m) ⟨vget (H.childStart m) R + s, hlt⟩ = R ∧
        vget (H.childSlot m) ⟨vget (H.childStart m) R + s, hlt⟩ = s
  childCap_le : ∀ (m : Fin H.K) (R : Fin (H.numRegions m.succ)),
    vget (H.childCap m) R ≤ C_reg * H.rSeq m.succ
  numRegions_le : ∀ (m : ℕ), 1 ≤ m → ∀ (hmK : m < H.K),
    (H.numRegions ⟨m, by omega⟩ : ℝ) ≤
      C_div * (n : ℝ) / (H.rSeq ⟨m, by omega⟩ : ℝ) ^ (1 - P.c)
  region_size_le : ∀ (m : ℕ), 1 ≤ m → ∀ (hmK : m < H.K)
    (R : Fin (H.numRegions ⟨m, by omega⟩)),
    ∃ B : Finset (Fin N),
      (∀ x : Fin N, x ∈ B ↔ H.anc numRegions_zero m hmK.le x = R) ∧
      B.card ≤ C_reg * H.rSeq ⟨m, by omega⟩
  cut_localized : ∀ (m : ℕ), 1 ≤ m → ∀ (hmK : m < H.K),
    ∃ S : Finset (Fin N), S.card ≤ H.numRegions ⟨m, by omega⟩ ∧
      ∀ a b d, g.HasEdge a b d →
        H.anc numRegions_zero m hmK.le a ≠ H.anc numRegions_zero m hmK.le b → a ∈ S ∨ b ∈ S
  rSeq_eq : ∀ m : Fin (H.K + 1), H.rSeq m = hkrsRSeq P m.val
  alpha_eq : ∀ m : Fin H.K, H.alpha m = hkrsAlphaSeq P m.val
  rSeq_top_ge : n ≤ H.rSeq ⟨H.K, Nat.lt_succ_self _⟩
  rSeq_mid_lt : ∀ (m : ℕ), 1 ≤ m → ∀ (hmK : m < H.K), H.rSeq ⟨m, by omega⟩ < n

end RegionHierarchy

/-! ### Counted `RealM` Construction of `RegionHierarchy` -/

section BuildRegionHierarchy

variable {R Q : Type}

/-- Counted `RealM` traversal emitting `T.truncRegions r off` in `O(truncLeafCount + truncSepSum)`
steps (never descending below size `≤ r`). -/
def truncRegionsM {V : Type} (r : ℕ) : SepTree V → ℕ → RealM R Q (List (ℕ × ℕ))
  | .leaf vs, off => do
    let _ ← rStep
    pure [(off, off + (SepTree.leaf vs).cloneCount)]
  | .node vs l r' s tl tr, off => do
    let _ ← rStep
    if vs.length ≤ r then
      pure [(off, off + (SepTree.node vs l r' s tl tr).cloneCount)]
    else do
      let sepIvs ← forFinM s.length ([] : List (ℕ × ℕ)) fun k acc ↦
        pure ((off + (s.length - 1 - k.val), off + (s.length - 1 - k.val) + 1) :: acc)
      let lIvs ← truncRegionsM r tl (off + s.length)
      let rIvs ← truncRegionsM r tr (off + s.length + tl.cloneCount)
      pure (sepIvs ++ lIvs ++ rIvs)

/-- State for single-pass linear linking of two refined contiguous partitions `L_lo → L_hi`. -/
structure LinkState (M_lo M_hi : ℕ) where
  /-- Parent region assigned to each lower-level region. -/
  parent : Vector (Fin M_hi) M_lo
  /-- Child slot index assigned to each lower-level region. -/
  childSlot : Vector ℕ M_lo
  /-- Child count accumulated for each upper-level region. -/
  childCap : Vector ℕ M_hi
  /-- First lower-level child index for each upper-level region. -/
  childStart : Vector ℕ M_hi
  /-- Current upper-level parent pointer in the two-pointer scan. -/
  curP : Fin M_hi
  /-- Current child slot offset inside `curP`. -/
  curSlot : ℕ

/-- Single step of the two-pointer linear level linker `linkLevelM`. -/
def linkStepM {M_lo M_hi : ℕ} (L_lo L_hi : List (ℕ × ℕ))
    (hlo : L_lo.length = M_lo) (hhi : L_hi.length = M_hi)
    (i : Fin M_lo) (st : LinkState M_lo M_hi) : RealM R Q (LinkState M_lo M_hi) :=
  let ivLo := L_lo[i.val]'(by omega)
  let ivHi := L_hi[st.curP.val]'(by omega)
  if ivLo.1 < ivHi.2 then
    pure { st with
      parent := vset st.parent i st.curP
      childSlot := vset st.childSlot i st.curSlot
      childCap := vset st.childCap st.curP (st.curSlot + 1)
      curSlot := st.curSlot + 1 }
  else
    let nextP : Fin M_hi :=
      if h : st.curP.val + 1 < M_hi then ⟨st.curP.val + 1, h⟩ else st.curP
    pure {
      parent := vset st.parent i nextP
      childSlot := vset st.childSlot i 0
      childCap := vset st.childCap nextP 1
      childStart := vset st.childStart nextP i.val
      curP := nextP
      curSlot := 1 }

/-- Linear-time `O(M_lo)` linking of child partition `L_lo` into parent partition `L_hi`. -/
def linkLevelM {M_lo M_hi : ℕ} (hhi0 : 0 < M_hi) (L_lo L_hi : List (ℕ × ℕ))
    (hlo : L_lo.length = M_lo) (hhi : L_hi.length = M_hi) :
    RealM R Q (LinkState M_lo M_hi) :=
  let st0 : LinkState M_lo M_hi :=
    { parent := Vector.replicate M_lo ⟨0, hhi0⟩
      childSlot := Vector.replicate M_lo 0
      childCap := Vector.replicate M_hi 0
      childStart := Vector.replicate M_hi 0
      curP := ⟨0, hhi0⟩
      curSlot := 0 }
  forFinM M_lo st0 (linkStepM L_lo L_hi hlo hhi)

/-- Counted `RealM` helper building the vector of level-`m` partitions `L_0, ..., L_K`. -/
noncomputable def buildLevelListsM {V : Type} (P : SepParams) (K : ℕ) (T : SepTree V) :
    RealM R Q (Vector (List (ℕ × ℕ)) (K + 1)) :=
  forFinM (K + 1) (Vector.replicate (K + 1) []) fun m acc ↦
    if m.val = 0 then do
      let uIvs ← forFinM T.cloneCount ([] : List (ℕ × ℕ)) fun i lst ↦
        pure ((T.cloneCount - 1 - i.val, T.cloneCount - 1 - i.val + 1) :: lst)
      pure (vset acc m uIvs)
    else do
      let ivs ← truncRegionsM (hkrsRSeq P m.val) T 0
      pure (vset acc m ivs)

/-- Build the full `RegionHierarchy` on `N = T.cloneCount` vertices in `O(n)` Real-RAM steps. -/
noncomputable def buildRegionHierarchyM {n : ℕ} (P : SepParams) (T : SepTree (Fin n))
    (_hNpos : 0 < T.cloneCount) :
    RealM R Q (RegionHierarchy T.cloneCount) := do
  let K := hkrsLevelCount P n
  have hK1 : 1 ≤ K := (hkrsLevelCount_spec P n).1
  let lists ← buildLevelListsM P K T
  let numR : Fin (K + 1) → ℕ := fun m ↦ max 1 (vget lists m).length
  let links ← forFinM K
      (fun (m : Fin K) ↦
        ({ parent := Vector.replicate (numR m.castSucc) ⟨0, Nat.le_max_left 1 _⟩
           childSlot := Vector.replicate (numR m.castSucc) 0
           childCap := Vector.replicate (numR m.succ) 0
           childStart := Vector.replicate (numR m.succ) 0
           curP := ⟨0, Nat.le_max_left 1 _⟩
           curSlot := 0 } : LinkState (numR m.castSucc) (numR m.succ)))
      fun m fn ↦ do
        let L_lo := vget lists m.castSucc
        let L_hi := vget lists m.succ
        if hlo : L_lo.length = numR m.castSucc then
          if hhi : L_hi.length = numR m.succ then do
            let st ← linkLevelM (Nat.le_max_left 1 _) L_lo L_hi hlo hhi
            pure fun j ↦ if hj : j = m then hj ▸ st else fn j
          else pure fn
        else pure fn
  pure {
    K := K
    hK := hK1
    numRegions := numR
    parent := fun m ↦ (links m).parent
    childSlot := fun m ↦ (links m).childSlot
    childCap := fun m ↦ (links m).childCap
    childStart := fun m ↦ (links m).childStart
    alpha := fun m ↦ hkrsAlphaSeq P m.val
    rSeq := fun m ↦ hkrsRSeq P m.val }

end BuildRegionHierarchy

/-! ### Correctness and `O(n)` Cost of `buildRegionHierarchyM` -/

section RegionHierarchyProofs

variable {Q : Type} (inp : Q → ℝ)

private theorem eval_revUnitLoop {len : ℕ} (off : ℕ) :
    (forFinM len ([] : List (ℕ × ℕ)) fun (k : Fin len) acc ↦
      pure (f := RealM ℝ Q) ((off + (len - 1 - k.val), off + (len - 1 - k.val) + 1) :: acc)).eval
      (RealOp.honest inp) = (List.range len).map fun k ↦ (off + k, off + k + 1) := by
  have hinv := eval_forFinM_inv (Q := Q) inp (n := len) (init := ([] : List (ℕ × ℕ)))
    (f := fun (k : Fin len) acc ↦
      pure ((off + (len - 1 - k.val), off + (len - 1 - k.val) + 1) :: acc))
    (P := fun t acc ↦ acc = (List.range t).map fun j ↦
      (off + (len - t + j), off + (len - t + j) + 1))
    (by simp)
    (fun i acc ih ↦ by
      rw [FreeM.eval_pure, ih]
      have hrange : List.range (i.val + 1) = 0 :: (List.range i.val).map (· + 1) := by
        rw [List.range_succ_eq_map]
      rw [hrange, List.map_cons, List.map_map]
      congr 1
      · ext <;> dsimp <;> omega
      · apply List.map_congr_left
        intro j _
        dsimp only [Function.comp_apply]
        ext <;> dsimp <;> omega)
  rw [hinv]
  apply List.map_congr_left
  intro j _
  ext <;> dsimp <;> omega

private theorem eval_truncRegionsM {V : Type} (r : ℕ) (T : SepTree V) (off : ℕ) :
    (truncRegionsM (R := ℝ) (Q := Q) r T off).eval (RealOp.honest inp) = T.truncRegions r off := by
  induction T generalizing off with
  | leaf vs => simp [truncRegionsM, SepTree.truncRegions_leaf]
  | node vs l r' s tl tr ihl ihr =>
    unfold truncRegionsM
    rw [SepTree.truncRegions_node, FreeM.eval_bind]
    by_cases hle : vs.length ≤ r
    · rw [ite_eq_left hle, ite_eq_left hle, FreeM.eval_pure]
    · rw [ite_eq_right hle, ite_eq_right hle, FreeM.eval_bind, eval_revUnitLoop,
        FreeM.eval_bind, ihl, FreeM.eval_bind, ihr, FreeM.eval_pure]

private theorem truncLeafCount_pos {V : Type} (r : ℕ) (T : SepTree V) :
    1 ≤ T.truncLeafCount r := by
  induction T with
  | leaf vs => rw [SepTree.truncLeafCount_leaf]
  | node vs _ _ _ tl tr ihl ihr =>
    rw [SepTree.truncLeafCount_node]
    split_ifs <;> omega

private theorem cost_truncRegionsM {V : Type} (r : ℕ) (T : SepTree V) (off : ℕ) :
    (truncRegionsM (R := ℝ) (Q := Q) r T off).countQueries (RealOp.honest inp) ≤
      2 * T.truncLeafCount r - 1 + T.truncSepSum r := by
  induction T generalizing off with
  | leaf vs =>
    simp [truncRegionsM, SepTree.truncLeafCount_leaf, SepTree.truncSepSum_leaf]
  | node vs l r' s tl tr ihl ihr =>
    unfold truncRegionsM
    rw [FreeM.countQueries_bind, cost_rStep]
    simp only [SepTree.truncLeafCount_node, SepTree.truncSepSum_node]
    by_cases hle : vs.length ≤ r
    · rw [ite_eq_left hle, ite_eq_left hle, ite_eq_left hle, FreeM.countQueries_pure]
    · rw [ite_eq_right hle, ite_eq_right hle, ite_eq_right hle, FreeM.countQueries_bind,
        FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_pure]
      have hS := cost_forFinM_le (Q := Q) inp (n := s.length) (init := ([] : List (ℕ × ℕ)))
        (f := fun k acc ↦ pure ((off + (s.length - 1 - k.val),
          off + (s.length - 1 - k.val) + 1) :: acc)) (B := 0) (fun _ _ ↦ by simp)
      simp only [Nat.zero_add, mul_one] at hS
      have hL := ihl (off + s.length)
      have hR := ihr (off + s.length + tl.cloneCount)
      have hposL := truncLeafCount_pos r tl
      have hposR := truncLeafCount_pos r tr
      omega

private theorem eval_linkLevelM {M_lo M_hi lo hi : ℕ} (hhi0 : 0 < M_hi)
    {L_lo L_hi : List (ℕ × ℕ)} (hlo : L_lo.length = M_lo) (hhi : L_hi.length = M_hi)
    (hpartLo : IsContigPart lo hi L_lo) (hpartHi : IsContigPart lo hi L_hi)
    (href : Refines L_lo L_hi) :
    let st := (linkLevelM (R := ℝ) (Q := Q) hhi0 L_lo L_hi hlo hhi).eval (RealOp.honest inp)
    (∀ i : Fin M_lo,
      let j := vget st.parent i
      (L_hi[j.val]'(by omega)).1 ≤ (L_lo[i.val]'(by omega)).1 ∧
      (L_lo[i.val]'(by omega)).2 ≤ (L_hi[j.val]'(by omega)).2 ∧
      vget st.childSlot i < vget st.childCap j ∧
      vget st.childStart j + vget st.childSlot i = i.val) ∧
    (∀ (R : Fin M_hi) (s : ℕ), s < vget st.childCap R →
      ∃ hlt : vget st.childStart R + s < M_lo,
        vget st.parent ⟨vget st.childStart R + s, hlt⟩ = R ∧
        vget st.childSlot ⟨vget st.childStart R + s, hlt⟩ = s) := by
  have hlo0 : 0 < M_lo := by rw [← hlo]; exact List.length_pos_of_ne_nil hpartLo.ne_nil
  -- Helper: given a unique parent `j` for `i`, either `i+1` stays in `j` or starts `j+1`.
  let Inv (t : ℕ) (st : LinkState M_lo M_hi) : Prop :=
    (t = 0 → st.curP.val = 0 ∧ st.curSlot = 0 ∧ vget st.childStart st.curP = 0 ∧
      ∀ R : Fin M_hi, vget st.childCap R = 0) ∧
    (∀ ht : 0 < t, ∃ htM : t ≤ M_lo,
      (L_hi[st.curP.val]'(by omega)).1 ≤ (L_lo[t - 1]'(by omega)).1 ∧
      (L_lo[t - 1]'(by omega)).2 ≤ (L_hi[st.curP.val]'(by omega)).2 ∧
      vget st.childStart st.curP + st.curSlot = t ∧
      vget st.childCap st.curP = st.curSlot ∧
      0 < st.curSlot ∧
      (∀ R : Fin M_hi, st.curP.val < R.val → vget st.childCap R = 0)) ∧
    (∀ (i : Fin M_lo), i.val < t →
      let j := vget st.parent i
      j.val ≤ st.curP.val ∧
      (L_hi[j.val]'(by omega)).1 ≤ (L_lo[i.val]'(by omega)).1 ∧
      (L_lo[i.val]'(by omega)).2 ≤ (L_hi[j.val]'(by omega)).2 ∧
      vget st.childSlot i < vget st.childCap j ∧
      vget st.childStart j + vget st.childSlot i = i.val) ∧
    (∀ (R : Fin M_hi) (s : ℕ), s < vget st.childCap R →
      ∃ hlt : vget st.childStart R + s < t,
        ∃ hltM : vget st.childStart R + s < M_lo,
          vget st.parent ⟨vget st.childStart R + s, hltM⟩ = R ∧
          vget st.childSlot ⟨vget st.childStart R + s, hltM⟩ = s)
  have hInv0 : Inv 0
      { parent := Vector.replicate M_lo ⟨0, hhi0⟩
        childSlot := Vector.replicate M_lo 0
        childCap := Vector.replicate M_hi 0
        childStart := Vector.replicate M_hi 0
        curP := ⟨0, hhi0⟩
        curSlot := 0 } := by
    refine ⟨fun _ ↦ ⟨rfl, rfl, by simp [vget_replicate], fun R ↦ by simp [vget_replicate]⟩,
      fun h ↦ by omega, fun _ hi ↦ by omega, fun R s hs ↦ by simp [vget_replicate] at hs⟩
  have hstep : ∀ (i : Fin M_lo) (st : LinkState M_lo M_hi),
      Inv i.val st →
      Inv (i.val + 1) ((linkStepM (Q := Q) L_lo L_hi hlo hhi i st).eval (RealOp.honest inp)) := by
    intro i st ⟨h0, hpos, hdone, hbij⟩
    unfold linkStepM
    dsimp only
    by_cases hstay : (L_lo[i.val]'(by omega)).1 < (L_hi[st.curP.val]'(by omega)).2
    · rw [ite_eq_left hstay, FreeM.eval_pure]
      have hcontains : (L_hi[st.curP.val]'(by omega)).1 ≤ (L_lo[i.val]'(by omega)).1 ∧
          (L_lo[i.val]'(by omega)).2 ≤ (L_hi[st.curP.val]'(by omega)).2 := by
        obtain ⟨j, hj, hj1, hj2⟩ := href i.val (by omega)
        have hjeq : j = st.curP.val := by
          by_cases hi0 : i.val = 0
          · have hcur0 := (h0 hi0).1
            by_contra hne
            have hlt : st.curP.val < j := by omega
            have hlt' := hpartHi.lt_of_lt (by omega) hj hlt
            have hlo_s : (L_lo[i.val]'(by omega)).1 = lo := by
              simp only [hi0]; exact hpartLo.start_eq
            have hhi_s : (L_hi[st.curP.val]'(by omega)).1 = lo := by
              simp only [hcur0]; exact hpartHi.start_eq
            have hhi_pos := hpartHi.pos st.curP.val (by omega)
            omega
          · obtain ⟨_, hc1, hc2, _, _, _, _⟩ := hpos (by omega)
            have hadj := hpartLo.adj (i.val - 1) (by omega)
            have hsub1 : i.val - 1 + 1 = i.val := by omega
            have hadj' : (L_lo[i.val - 1]'(by omega)).2 = (L_lo[i.val]'(by omega)).1 := by
              rw [hadj]; simp only [hsub1]
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hpartHi.lt_of_lt hj (by omega) hlt
              have hlo_p := hpartLo.pos (i.val - 1) (by omega)
              have hlo_pi := hpartLo.pos i.val (by omega)
              omega
            · have := hpartHi.lt_of_lt (by omega) hj hgt
              omega
        subst hjeq; exact ⟨hj1, hj2⟩
      obtain ⟨hst_i, hcap_i, hgt_i⟩ : vget st.childStart st.curP + st.curSlot = i.val ∧
          vget st.childCap st.curP = st.curSlot ∧
          (∀ R : Fin M_hi, st.curP.val < R.val → vget st.childCap R = 0) := by
        by_cases hi0 : i.val = 0
        · obtain ⟨hcp, hcs, hst0, hcap⟩ := h0 hi0
          exact ⟨by omega, by rw [hcap, hcs], fun R _ ↦ hcap R⟩
        · obtain ⟨_, _, _, hst, hcap, _, hgt⟩ := hpos (by omega)
          exact ⟨hst, hcap, hgt⟩
      refine ⟨fun h ↦ by omega, fun _ ↦ ⟨i.isLt, hcontains.1, hcontains.2,
        by dsimp only; omega, by dsimp only; exact vget_vset_self _ _ _, by dsimp only; omega,
        fun R hR ↦ by
          dsimp only at hR ⊢
          rw [vget_vset_ne _ _ (fun h ↦ by subst h; omega)]
          exact hgt_i R hR⟩,
        fun k hk ↦ ?_, fun R s hs ↦ ?_⟩
      · dsimp only
        by_cases hki : k = i
        · subst hki
          simp only [vget_vset_self]
          exact ⟨le_rfl, hcontains.1, hcontains.2, by omega, hst_i⟩
        · have hlt : k.val < i.val := by have : k.val ≠ i.val := fun h ↦ hki (Fin.ext h); omega
          have hd := hdone k hlt
          simp only [vget_vset_ne _ _ (Ne.symm hki)]
          refine ⟨hd.1, hd.2.1, hd.2.2.1, ?_, hd.2.2.2.2⟩
          by_cases hjp : vget st.parent k = st.curP
          · have hd4 := hd.2.2.2.1
            rw [hjp, vget_vset_self]; rw [hjp, hcap_i] at hd4; omega
          · rw [vget_vset_ne _ _ (Ne.symm hjp)]; exact hd.2.2.2.1
      · dsimp only at hs ⊢
        by_cases hRp : R = st.curP
        · subst hRp
          rw [vget_vset_self] at hs
          by_cases hss : s = st.curSlot
          · subst hss
            refine ⟨by omega, by omega, ?_, ?_⟩
            · have heq : (⟨vget st.childStart st.curP + st.curSlot, by omega⟩ : Fin M_lo) = i :=
                Fin.ext hst_i
              rw [heq, vget_vset_self]
            · have heq : (⟨vget st.childStart st.curP + st.curSlot, by omega⟩ : Fin M_lo) = i :=
                Fin.ext hst_i
              rw [heq, vget_vset_self]
          · obtain ⟨hlt, hltM, hp, hsl⟩ := hbij st.curP s (by omega)
            have hne : (⟨vget st.childStart st.curP + s, hltM⟩ : Fin M_lo) ≠ i := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            exact ⟨by omega, hltM, by rw [vget_vset_ne _ _ hne.symm]; exact hp,
              by rw [vget_vset_ne _ _ hne.symm]; exact hsl⟩
        · rw [vget_vset_ne _ _ (Ne.symm hRp)] at hs
          obtain ⟨hlt, hltM, hp, hsl⟩ := hbij R s hs
          have hne : (⟨vget st.childStart R + s, hltM⟩ : Fin M_lo) ≠ i := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          exact ⟨by omega, hltM, by rw [vget_vset_ne _ _ hne.symm]; exact hp,
            by rw [vget_vset_ne _ _ hne.symm]; exact hsl⟩
    · -- Advance to `curP + 1`!
      rw [ite_eq_right hstay, FreeM.eval_pure]
      have hi_pos : 0 < i.val := by
        by_contra hi0
        have hi0' : i.val = 0 := by omega
        have hcp0 := (h0 hi0').1
        have h1 : (L_lo[i.val]'(by omega)).1 = lo := by simp only [hi0']; exact hpartLo.start_eq
        have h2 : (L_hi[st.curP.val]'(by omega)).1 = lo := by
          simp only [hcp0]; exact hpartHi.start_eq
        have h3 := hpartHi.pos st.curP.val (by omega)
        omega
      obtain ⟨_, hc1, hc2, hst_eq, hcap_eq, _, hgt0⟩ := hpos hi_pos
      have hadjLo : (L_lo[i.val - 1]'(by omega)).2 = (L_lo[i.val]'(by omega)).1 := by
        have hsub1 : i.val - 1 + 1 = i.val := by omega
        rw [hpartLo.adj (i.val - 1) (by omega)]; simp only [hsub1]
      have hlo_eq_hi : (L_lo[i.val]'(by omega)).1 = (L_hi[st.curP.val]'(by omega)).2 := by omega
      have hnext_lt : st.curP.val + 1 < M_hi := by
        by_contra hge
        have hlast : st.curP.val = L_hi.length - 1 := by omega
        have hend : (L_hi[st.curP.val]'(by omega)).2 = hi := by
          simp only [hlast]; exact hpartHi.end_eq
        have hlo_b := hpartLo.bounds (i := i.val) (by omega)
        have hlo_p := hpartLo.pos i.val (by omega)
        omega
      rw [dite_eq_left hnext_lt]
      set nextP : Fin M_hi := ⟨st.curP.val + 1, hnext_lt⟩
      have hnextP_val : nextP.val = st.curP.val + 1 := rfl
      have hcontains : (L_hi[nextP.val]'(by omega)).1 ≤ (L_lo[i.val]'(by omega)).1 ∧
          (L_lo[i.val]'(by omega)).2 ≤ (L_hi[nextP.val]'(by omega)).2 := by
        obtain ⟨j, hj, hj1, hj2⟩ := href i.val (by omega)
        have hnext_start : (L_hi[nextP.val]'(by omega)).1 = (L_lo[i.val]'(by omega)).1 := by
          rw [hlo_eq_hi]
          exact (hpartHi.adj st.curP.val (by omega)).symm
        have hjeq : j = nextP.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle_cur : j ≤ st.curP.val := by omega
            have hle_end : (L_hi[j]'hj).2 ≤ (L_hi[st.curP.val]'(by omega)).2 := by
              by_cases hje : j = st.curP.val
              · subst hje; exact le_rfl
              · have := hpartHi.lt_of_lt (i := j) (j := st.curP.val) hj
                  (by rw [hhi]; exact st.curP.isLt) (by omega)
                have := hpartHi.pos st.curP.val (by omega)
                omega
            have := hpartLo.pos i.val (by omega)
            omega
          · have := hpartHi.lt_of_lt (by omega) hj hgt
            have := hpartHi.pos nextP.val (by omega)
            omega
        subst hjeq; exact ⟨hj1, hj2⟩
      refine ⟨fun h ↦ by omega, fun _ ↦ ⟨i.isLt, hcontains.1, hcontains.2,
        by dsimp only; rw [vget_vset_self], by dsimp only; exact vget_vset_self _ _ _,
        by dsimp only; omega, fun R hR ↦ by
          dsimp only at hR ⊢
          rw [vget_vset_ne _ _ (fun h ↦ by rw [h] at hR; omega)]
          exact hgt0 R (by omega)⟩,
        fun k hk ↦ ?_, fun R s hs ↦ ?_⟩
      · dsimp only
        by_cases hki : k = i
        · subst hki
          simp only [vget_vset_self]
          exact ⟨le_rfl, hcontains.1, hcontains.2, by omega, by omega⟩
        · have hlt : k.val < i.val := by have : k.val ≠ i.val := fun h ↦ hki (Fin.ext h); omega
          have hd := hdone k hlt
          have hjne : vget st.parent k ≠ nextP := fun h ↦ by
            have := congrArg Fin.val h; omega
          simp only [vget_vset_ne _ _ (Ne.symm hki), vget_vset_ne _ _ hjne.symm]
          exact ⟨by omega, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
      · dsimp only at hs ⊢
        by_cases hRn : R = nextP
        · subst hRn
          rw [vget_vset_self] at hs
          have hs0 : s = 0 := by omega
          subst hs0
          rw [vget_vset_self]
          refine ⟨by omega, by omega, ?_, ?_⟩
          · have heq : (⟨i.val + 0, by omega⟩ : Fin M_lo) = i := Fin.ext (Nat.add_zero i.val)
            rw [heq, vget_vset_self]
          · have heq : (⟨i.val + 0, by omega⟩ : Fin M_lo) = i := Fin.ext (Nat.add_zero i.val)
            rw [heq, vget_vset_self]
        · rw [vget_vset_ne _ _ (Ne.symm hRn)] at hs
          rw [vget_vset_ne _ _ (Ne.symm hRn)]
          obtain ⟨hlt, hltM, hp, hsl⟩ := hbij R s hs
          have hne : (⟨vget st.childStart R + s, hltM⟩ : Fin M_lo) ≠ i := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          exact ⟨by omega, hltM, by rw [vget_vset_ne _ _ hne.symm]; exact hp,
            by rw [vget_vset_ne _ _ hne.symm]; exact hsl⟩
  have hfin := eval_forFinM_inv (Q := Q) inp (n := M_lo)
    (init :=
      { parent := Vector.replicate M_lo ⟨0, hhi0⟩
        childSlot := Vector.replicate M_lo 0
        childCap := Vector.replicate M_hi 0
        childStart := Vector.replicate M_hi 0
        curP := ⟨0, hhi0⟩
        curSlot := 0 })
    (f := linkStepM (Q := Q) L_lo L_hi hlo hhi) (P := Inv) hInv0 hstep
  refine ⟨fun i ↦ ?_, fun R s hs ↦ ?_⟩
  · have hd := hfin.2.2.1 i i.isLt
    exact ⟨hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  · obtain ⟨_, hltM, hp, hsl⟩ := hfin.2.2.2 R s hs
    exact ⟨hltM, hp, hsl⟩

private theorem cost_linkLevelM {M_lo M_hi : ℕ} (hhi0 : 0 < M_hi) (L_lo L_hi : List (ℕ × ℕ))
    (hlo : L_lo.length = M_lo) (hhi : L_hi.length = M_hi) :
    (linkLevelM (R := ℝ) (Q := Q) hhi0 L_lo L_hi hlo hhi).countQueries (RealOp.honest inp) ≤
      M_lo := by
  unfold linkLevelM
  have h := cost_forFinM_le (Q := Q) inp (n := M_lo)
    (init :=
      { parent := Vector.replicate M_lo ⟨0, hhi0⟩
        childSlot := Vector.replicate M_lo 0
        childCap := Vector.replicate M_hi 0
        childStart := Vector.replicate M_hi 0
        curP := ⟨0, hhi0⟩
        curSlot := 0 })
    (f := linkStepM (Q := Q) L_lo L_hi hlo hhi) (B := 0) (fun i st ↦ by
      unfold linkStepM; dsimp only; split_ifs <;> simp)
  simpa using h

private theorem childCap_le_width {M_lo M_hi lo hi : ℕ} {L_lo L_hi : List (ℕ × ℕ)}
    (hlo : L_lo.length = M_lo) (hhi : L_hi.length = M_hi)
    (hpartLo : IsContigPart lo hi L_lo) (st : LinkState M_lo M_hi)
    (hsub : ∀ i : Fin M_lo,
      let j := vget st.parent i
      (L_hi[j.val]'(by omega)).1 ≤ (L_lo[i.val]'(by omega)).1 ∧
      (L_lo[i.val]'(by omega)).2 ≤ (L_hi[j.val]'(by omega)).2)
    (hbij : ∀ (R : Fin M_hi) (s : ℕ), s < vget st.childCap R →
      ∃ hlt : vget st.childStart R + s < M_lo,
        vget st.parent ⟨vget st.childStart R + s, hlt⟩ = R ∧
        vget st.childSlot ⟨vget st.childStart R + s, hlt⟩ = s)
    (R : Fin M_hi) :
    vget st.childCap R ≤ (L_hi[R.val]'(by omega)).2 - (L_hi[R.val]'(by omega)).1 := by
  set cap := vget st.childCap R
  by_cases hcap0 : cap = 0
  · omega
  · have hprog : ∀ s, s < cap → ∃ hlt : vget st.childStart R + s < M_lo,
        (L_hi[R.val]'(by omega)).1 + (s + 1) ≤ (L_lo[vget st.childStart R + s]'(by omega)).2 ∧
        (L_lo[vget st.childStart R + s]'(by omega)).2 ≤ (L_hi[R.val]'(by omega)).2 := by
      intro s
      induction s with
      | zero =>
        intro hs
        obtain ⟨hlt, hp, _⟩ := hbij R 0 hs
        have h1 := hsub ⟨vget st.childStart R + 0, hlt⟩
        dsimp only at h1; simp only [hp] at h1
        have hpos := hpartLo.pos (vget st.childStart R + 0) (by omega)
        exact ⟨hlt, by omega, h1.2⟩
      | succ s ih =>
        intro hs
        obtain ⟨hltPrev, h1p, _⟩ := ih (by omega)
        obtain ⟨hlt, hp, _⟩ := hbij R (s + 1) hs
        have h1 := hsub ⟨vget st.childStart R + (s + 1), hlt⟩
        dsimp only at h1; simp only [hp] at h1
        have hpos := hpartLo.pos (vget st.childStart R + (s + 1)) (by omega)
        have hadj := hpartLo.adj (vget st.childStart R + s) (by omega)
        have hsub1 : vget st.childStart R + s + 1 = vget st.childStart R + (s + 1) := by omega
        have hadj' : (L_lo[vget st.childStart R + s]'(by omega)).2 =
            (L_lo[vget st.childStart R + (s + 1)]'(by omega)).1 := by
          simpa only [hsub1] using hadj
        exact ⟨hlt, by omega, h1.2⟩
    obtain ⟨_, h1, h2⟩ := hprog (cap - 1) (by omega)
    omega

/-- Division constant `C_div = 1 + P.cutConst` bounding `|R_m| ≤ C_div * n / r_m^{1 - c}`. -/
noncomputable def hkrsDivConst (P : SepParams) : ℝ :=
  1 + P.cutConst

/-- Region-size / child-capacity constant `C_reg` bounding `|R|, childCap ≤ C_reg * r_m`. -/
noncomputable def hkrsRegConst (P : SepParams) : ℕ :=
  max 1 (Nat.ceil (max P.cloneConst (1 + P.cutConst)))

/-- Linear cost constant for `buildRegionHierarchyM`. -/
noncomputable def hkrsBuildConst (P : SepParams) : ℝ :=
  9 + 3 * P.cloneConst +
    4 * (1 + P.cutConst) * (1 - (2 : ℝ) ^ (-(1 - P.c)))⁻¹ *
      ((hkrsRSeq P 1 : ℝ) ^ (1 - P.c))⁻¹

private theorem eval_buildLevelListsM {V : Type} (P : SepParams) (K : ℕ) (T : SepTree V)
    (m : Fin (K + 1)) :
    vget ((buildLevelListsM (R := ℝ) (Q := Q) P K T).eval (RealOp.honest inp)) m =
      if m.val = 0 then (List.range T.cloneCount).map fun k ↦ (k, k + 1)
      else T.truncRegions (hkrsRSeq P m.val) 0 := by
  unfold buildLevelListsM
  have hinv := eval_forFinM_inv (Q := Q) inp (n := K + 1) (init := Vector.replicate (K + 1) [])
    (f := fun m acc ↦
      if m.val = 0 then do
        let uIvs ← forFinM T.cloneCount ([] : List (ℕ × ℕ)) fun i lst ↦
          pure ((T.cloneCount - 1 - i.val, T.cloneCount - 1 - i.val + 1) :: lst)
        pure (vset acc m uIvs)
      else do
        let ivs ← truncRegionsM (hkrsRSeq P m.val) T 0
        pure (vset acc m ivs))
    (P := fun t acc ↦ ∀ j : Fin (K + 1), j.val < t →
      vget acc j = if j.val = 0 then (List.range T.cloneCount).map fun k ↦ (k, k + 1)
        else T.truncRegions (hkrsRSeq P j.val) 0)
    (fun _ hj ↦ by omega)
    (fun i acc ih j hj ↦ by
      by_cases hi0 : i.val = 0
      · have hrev0 := eval_revUnitLoop (Q := Q) inp (len := T.cloneCount) 0
        simp only [zero_add] at hrev0
        rw [ite_eq_left hi0, FreeM.eval_bind, hrev0, FreeM.eval_pure]
        by_cases hji : j = i
        · subst hji; rw [vget_vset_self, ite_eq_left hi0]
        · rw [vget_vset_ne _ _ (Ne.symm hji)]
          exact ih j (by have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h); omega)
      · rw [ite_eq_right hi0, FreeM.eval_bind, eval_truncRegionsM, FreeM.eval_pure]
        by_cases hji : j = i
        · subst hji; rw [vget_vset_self, ite_eq_right hi0]
        · rw [vget_vset_ne _ _ (Ne.symm hji)]
          exact ih j (by have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h); omega))
  exact hinv m m.isLt

/-- `buildRegionHierarchyM` produces a valid `RegionHierarchy` over the clone graph `st.graph`. -/
theorem buildRegionHierarchyM_valid {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} {P : SepParams} {w : Fin n → Fin n → Option ℝ}
    {T : SepTree (Fin n)} (hT : IsSepHierarchy G P T)
    {st : CloneBuildState ℝ n T.cloneCount} (hspec : CloneGraphSpec G w T st) :
    let hT' : IsSepHierarchyOn G P Finset.univ T := (isSepHierarchy_iff).mp hT
    let hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let hNpos : 0 < T.cloneCount := hT'.cloneCount_pos hU
    (buildRegionHierarchyM (R := ℝ) (Q := Q) P T hNpos).eval (RealOp.honest inp) |>.Valid
      st.graph P n (hkrsDivConst P) (hkrsRegConst P) := by
  classical
  have hT' : IsSepHierarchyOn G P Finset.univ T := (isSepHierarchy_iff).mp hT
  have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hNpos : 0 < T.cloneCount := hT'.cloneCount_pos hU
  have hsz : T.size = n := by rw [hT'.size_eq_card, Finset.card_univ, Fintype.card_fin]
  set K := hkrsLevelCount P n
  obtain ⟨hK1, _, hKr_ge, hKr_lt⟩ := hkrsLevelCount_spec P n
  set lists := (buildLevelListsM (R := ℝ) (Q := Q) P K T).eval (RealOp.honest inp)
  have hlist_eq : ∀ m : Fin (K + 1), vget lists m =
      if m.val = 0 then (List.range T.cloneCount).map fun k ↦ (k, k + 1)
      else T.truncRegions (hkrsRSeq P m.val) 0 :=
    fun m ↦ eval_buildLevelListsM inp P K T m
  have hpart : ∀ m : Fin (K + 1), IsContigPart 0 T.cloneCount (vget lists m) := by
    intro m
    rw [hlist_eq m]
    by_cases hm0 : m.val = 0
    · rw [ite_eq_left hm0]
      simpa using IsContigPart.unitRange 0 T.cloneCount hNpos
    · rw [ite_eq_right hm0]
      simpa using SepTree.truncRegions_isContigPart hT' hU (hkrsRSeq P m.val) 0
  have href : ∀ m : Fin K, Refines (vget lists m.castSucc) (vget lists m.succ) := by
    intro m
    by_cases hm0 : m.val = 0
    · intro i hi
      have hL0 : vget lists m.castSucc = (List.range T.cloneCount).map fun k ↦ (k, k + 1) := by
        rw [hlist_eq m.castSucc]; exact ite_eq_left hm0
      have hlen0 : (vget lists m.castSucc).length = T.cloneCount := by rw [hL0]; simp
      have hhi := hpart m.succ
      obtain ⟨j, ⟨hj1, hj2⟩, _⟩ := hhi.exists_unique_mem (x := i) (Nat.zero_le _) (by omega)
      refine ⟨j.val, j.isLt, ?_, ?_⟩
      · have hiv : ((vget lists m.castSucc)[i]'hi) = (i, i + 1) := by
          simp [hL0]
        rw [hiv]; exact hj1
      · have hiv : ((vget lists m.castSucc)[i]'hi) = (i, i + 1) := by
          simp [hL0]
        rw [hiv]; omega
    · rw [hlist_eq m.castSucc, hlist_eq m.succ]
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [ite_eq_right hm0, ite_eq_right (Nat.succ_ne_zero m.val)]
      exact SepTree.truncRegions_refines hT' hU (hkrsRSeq_mono P (Nat.le_succ m.val)) 0
  have hlen_pos : ∀ m : Fin (K + 1), 0 < (vget lists m).length :=
    fun m ↦ List.length_pos_of_ne_nil (hpart m).ne_nil
  let numR : Fin (K + 1) → ℕ := fun m ↦ max 1 (vget lists m).length
  have hnum_eq : ∀ m : Fin (K + 1), numR m = (vget lists m).length :=
    fun m ↦ max_eq_right (hlen_pos m)
  let linksInit : (m : Fin K) → LinkState (numR m.castSucc) (numR m.succ) := fun m ↦
    { parent := Vector.replicate (numR m.castSucc) ⟨0, Nat.le_max_left 1 _⟩
      childSlot := Vector.replicate (numR m.castSucc) 0
      childCap := Vector.replicate (numR m.succ) 0
      childStart := Vector.replicate (numR m.succ) 0
      curP := ⟨0, Nat.le_max_left 1 _⟩
      curSlot := 0 }
  let linkStep : (m : Fin K) →
      ((j : Fin K) → LinkState (numR j.castSucc) (numR j.succ)) →
      RealM ℝ Q ((j : Fin K) → LinkState (numR j.castSucc) (numR j.succ)) :=
    fun m fn ↦ do
      let L_lo := vget lists m.castSucc
      let L_hi := vget lists m.succ
      if hlo : L_lo.length = numR m.castSucc then
        if hhi : L_hi.length = numR m.succ then do
          let st ← linkLevelM (Nat.le_max_left 1 _) L_lo L_hi hlo hhi
          pure fun j ↦ if hj : j = m then hj ▸ st else fn j
        else pure fn
      else pure fn
  set links := (forFinM K linksInit linkStep).eval (RealOp.honest inp)
  have hlinks_eq : ∀ m : Fin K,
      links m = (linkLevelM (R := ℝ) (Q := Q) (Nat.le_max_left 1 _)
        (vget lists m.castSucc) (vget lists m.succ)
        (hnum_eq m.castSucc).symm (hnum_eq m.succ).symm).eval (RealOp.honest inp) := by
    have hinv := eval_forFinM_inv (Q := Q) inp (n := K) (init := linksInit) (f := linkStep)
      (P := fun t fn ↦ ∀ j : Fin K, j.val < t →
        fn j = (linkLevelM (R := ℝ) (Q := Q) (Nat.le_max_left 1 _)
          (vget lists j.castSucc) (vget lists j.succ)
          (hnum_eq j.castSucc).symm (hnum_eq j.succ).symm).eval (RealOp.honest inp))
      (fun _ hj ↦ by omega)
      (fun i fn ih j hj ↦ by
        dsimp only [linkStep]
        rw [dite_eq_left (hnum_eq i.castSucc).symm, dite_eq_left (hnum_eq i.succ).symm,
          FreeM.eval_bind, FreeM.eval_pure]
        by_cases hji : j = i
        · subst hji; rw [dite_eq_left rfl]
        · rw [dite_eq_right hji]
          exact ih j (by have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h); omega))
    exact fun m ↦ hinv m m.isLt
  have hH_eq : (buildRegionHierarchyM (R := ℝ) (Q := Q) P T hNpos).eval (RealOp.honest inp) =
      { K := K
        hK := hK1
        numRegions := numR
        parent := fun m ↦ (links m).parent
        childSlot := fun m ↦ (links m).childSlot
        childCap := fun m ↦ (links m).childCap
        childStart := fun m ↦ (links m).childStart
        alpha := fun m ↦ hkrsAlphaSeq P m.val
        rSeq := fun m ↦ hkrsRSeq P m.val } := by
    unfold buildRegionHierarchyM
    simp only [FreeM.eval_bind, FreeM.eval_pure]
    rfl
  dsimp only
  rw [hH_eq]
  let H : RegionHierarchy T.cloneCount :=
    { K := K
      hK := hK1
      numRegions := numR
      parent := fun m ↦ (links m).parent
      childSlot := fun m ↦ (links m).childSlot
      childCap := fun m ↦ (links m).childCap
      childStart := fun m ↦ (links m).childStart
      alpha := fun m ↦ hkrsAlphaSeq P m.val
      rSeq := fun m ↦ hkrsRSeq P m.val }
  have hN0 : H.numRegions 0 = T.cloneCount := by
    change numR 0 = T.cloneCount
    rw [hnum_eq 0, hlist_eq 0]; simp
  have hTop : H.numRegions ⟨H.K, Nat.lt_succ_self _⟩ = 1 := by
    change numR ⟨K, Nat.lt_succ_self _⟩ = 1
    rw [hnum_eq ⟨K, Nat.lt_succ_self _⟩, hlist_eq ⟨K, Nat.lt_succ_self _⟩,
      ite_eq_right (by omega : K ≠ 0), SepTree.truncRegions_top (by rw [hsz]; exact hKr_ge)]
    rfl
  have hlinkSpec : ∀ m : Fin K,
      (∀ i : Fin (numR m.castSucc),
        let j := vget (links m).parent i
        ((vget lists m.succ)[j.val]'(by rw [← hnum_eq]; exact j.isLt)).1 ≤
          ((vget lists m.castSucc)[i.val]'(by rw [← hnum_eq]; exact i.isLt)).1 ∧
        ((vget lists m.castSucc)[i.val]'(by rw [← hnum_eq]; exact i.isLt)).2 ≤
          ((vget lists m.succ)[j.val]'(by rw [← hnum_eq]; exact j.isLt)).2 ∧
        vget (links m).childSlot i < vget (links m).childCap j ∧
        vget (links m).childStart j + vget (links m).childSlot i = i.val) ∧
      (∀ (R : Fin (numR m.succ)) (s : ℕ), s < vget (links m).childCap R →
        ∃ hlt : vget (links m).childStart R + s < numR m.castSucc,
          vget (links m).parent ⟨vget (links m).childStart R + s, hlt⟩ = R ∧
          vget (links m).childSlot ⟨vget (links m).childStart R + s, hlt⟩ = s) := by
    intro m
    rw [hlinks_eq m]
    exact eval_linkLevelM inp (Nat.le_max_left 1 _) (hnum_eq m.castSucc).symm (hnum_eq m.succ).symm
      (hpart m.castSucc) (hpart m.succ) (href m)
  have hanc_mem : ∀ (m : ℕ) (hm : m ≤ K) (x : Fin T.cloneCount),
      let r := H.anc hN0 m hm x
      let iv := (vget lists ⟨m, Nat.lt_succ_of_le hm⟩)[r.val]'(by rw [← hnum_eq]; exact r.isLt)
      iv.1 ≤ x.val ∧ x.val < iv.2 := by
    intro m
    induction m with
    | zero =>
      intro _ x
      dsimp only
      have h0 : vget lists ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ =
          (List.range T.cloneCount).map fun k ↦ (k, k + 1) := by
        rw [hlist_eq ⟨0, _⟩]; simp
      simp only [h0, RegionHierarchy.anc_zero, Fin.val_cast, List.getElem_map, List.getElem_range]
      exact ⟨le_rfl, Nat.lt_succ_self _⟩
    | succ m ih =>
      intro hm x
      have hprev := ih (Nat.le_of_succ_le hm) x
      have hstep := (hlinkSpec ⟨m, hm⟩).1 (H.anc hN0 m (Nat.le_of_succ_le hm) x)
      exact ⟨hstep.1.trans hprev.1, lt_of_lt_of_le hprev.2 hstep.2.1⟩
  have hCreg_clone : P.cloneConst ≤ (hkrsRegConst P : ℝ) := by
    calc
      P.cloneConst ≤ max P.cloneConst (1 + P.cutConst) := le_max_left _ _
      _ ≤ (Nat.ceil (max P.cloneConst (1 + P.cutConst)) : ℝ) := Nat.le_ceil _
      _ ≤ (hkrsRegConst P : ℝ) := by exact_mod_cast le_max_right 1 _
  have hCreg_cut : 1 + P.cutConst ≤ (hkrsRegConst P : ℝ) := by
    calc
      1 + P.cutConst ≤ max P.cloneConst (1 + P.cutConst) := le_max_right _ _
      _ ≤ (Nat.ceil (max P.cloneConst (1 + P.cutConst)) : ℝ) := Nat.le_ceil _
      _ ≤ (hkrsRegConst P : ℝ) := by exact_mod_cast le_max_right 1 _
  have hCreg_ge1 : (1 : ℝ) ≤ (hkrsRegConst P : ℝ) := by exact_mod_cast le_max_left 1 _
  have hwidth_bound : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmK : m ≤ K)
      (R : Fin (numR ⟨m, Nat.lt_succ_of_le hmK⟩)),
      let iv := (vget lists ⟨m, Nat.lt_succ_of_le hmK⟩)[R.val]'(by rw [← hnum_eq]; exact R.isLt)
      iv.2 - iv.1 ≤ hkrsRegConst P * hkrsRSeq P m := by
    intro m hm1 hmK R
    dsimp only
    have hrp0 : P.p₀ ≤ hkrsRSeq P m := (hkrsRBase_ge_p0 P).trans (hkrsRSeq_ge_base P hm1)
    have hr1 : (1 : ℝ) ≤ (hkrsRSeq P m : ℝ) := by
      have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm1)
      exact_mod_cast (by omega : 1 ≤ hkrsRSeq P m)
    have hmem : ((vget lists ⟨m, Nat.lt_succ_of_le hmK⟩)[R.val]'(by rw [← hnum_eq]; exact R.isLt)) ∈
        T.truncRegions (hkrsRSeq P m) 0 := by
      have heq := hlist_eq ⟨m, Nat.lt_succ_of_le hmK⟩
      rw [ite_eq_right (by omega : m ≠ 0)] at heq
      rw [← heq]
      exact List.getElem_mem _
    have hw := SepTree.truncRegions_width_le hT' hrp0 0 _ hmem
    have hmax : max 1 (P.cloneConst * (hkrsRSeq P m : ℝ)) ≤
        (hkrsRegConst P : ℝ) * (hkrsRSeq P m : ℝ) := by
      apply max_le
      · nlinarith
      · exact mul_le_mul_of_nonneg_right hCreg_clone (Nat.cast_nonneg _)
    exact_mod_cast hw.trans hmax
  refine ⟨hN0, hTop, fun m ↦ Nat.le_max_left 1 _,
    fun m r ↦ ((hlinkSpec m).1 r).2.2.1,
    fun m r ↦ ((hlinkSpec m).1 r).2.2.2,
    fun m R s hs ↦ (hlinkSpec m).2 R s hs,
    fun m R ↦ ?_, fun m hm1 hmK ↦ ?_, fun m hm1 hmK R ↦ ?_, fun m hm1 hmK ↦ ?_,
    fun _ ↦ rfl, fun _ ↦ rfl, hKr_ge, fun m hm1 hmK ↦ hKr_lt m hm1 hmK⟩
  · -- `childCap_le`: for `m : Fin K`, `childCap m R ≤ C_reg * rSeq (m + 1)`.
    have hm_lt : m.val < K := m.isLt
    by_cases htop : m.val + 1 = K
    · -- Top level `m.succ = K`: `childCap m R ≤ numR m.castSucc ≤ C_reg * rSeq K`.
      have hcap_le_Mlo : vget (links m).childCap R ≤ numR m.castSucc := by
        by_cases h0 : vget (links m).childCap R = 0
        · omega
        · obtain ⟨hlt, _, _⟩ := (hlinkSpec m).2 R (vget (links m).childCap R - 1) (by omega)
          omega
      have hMlo_le : (numR m.castSucc : ℝ) ≤ (hkrsRegConst P : ℝ) * (hkrsRSeq P K : ℝ) := by
        by_cases hm0 : m.val = 0
        · have hN_eq : numR m.castSucc = T.cloneCount := by
            rw [hnum_eq m.castSucc, hlist_eq m.castSucc]
            simp only [Fin.val_castSucc, hm0, ↓reduceIte, List.length_map, List.length_range]
          rw [hN_eq]
          have hcl := cloneCount_le hT'
          rw [hsz] at hcl
          have hn_le : (n : ℝ) ≤ (hkrsRSeq P K : ℝ) := by exact_mod_cast hKr_ge
          calc
            (T.cloneCount : ℝ) ≤ P.cloneConst * (n : ℝ) := hcl
            _ ≤ (hkrsRegConst P : ℝ) * (hkrsRSeq P K : ℝ) :=
              mul_le_mul hCreg_clone hn_le (Nat.cast_nonneg _) (by positivity)
        · have hrm1 : 1 ≤ hkrsRSeq P m.val :=
            le_trans (by decide : 1 ≤ 16)
              ((hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P (by omega)))
          have hrm_lt : hkrsRSeq P m.val ≤ T.size := by
            rw [hsz]; exact (hKr_lt m.val (by omega) hm_lt).le
          have hcut := sepTree_cut_bound_of_le hT' hrm1 hrm_lt
          rw [hsz] at hcut
          have hnumM : numR m.castSucc =
              T.truncLeafCount (hkrsRSeq P m.val) + T.truncSepSum (hkrsRSeq P m.val) := by
            rw [hnum_eq m.castSucc, hlist_eq m.castSucc]
            simp only [Fin.val_castSucc, hm0, ↓reduceIte, SepTree.truncRegions_length]
          have hpow_ge1 : (1 : ℝ) ≤ (hkrsRSeq P m.val : ℝ) ^ (1 - P.c) :=
            Real.one_le_rpow (by exact_mod_cast hrm1) (by linarith [P.hc1])
          have hdiv_le : (1 + P.cutConst) * (n : ℝ) / (hkrsRSeq P m.val : ℝ) ^ (1 - P.c) ≤
              (1 + P.cutConst) * (n : ℝ) :=
            div_le_self (mul_nonneg (by linarith [P.cutConst_pos]) (Nat.cast_nonneg _)) hpow_ge1
          have hn_le : (n : ℝ) ≤ (hkrsRSeq P K : ℝ) := by exact_mod_cast hKr_ge
          rw [hnumM, Nat.cast_add]
          calc
            (T.truncLeafCount (hkrsRSeq P m.val) : ℝ) + (T.truncSepSum (hkrsRSeq P m.val) : ℝ)
                ≤ (1 + P.cutConst) * (n : ℝ) := hcut.trans hdiv_le
            _ ≤ (hkrsRegConst P : ℝ) * (hkrsRSeq P K : ℝ) :=
              mul_le_mul hCreg_cut hn_le (Nat.cast_nonneg _) (by positivity)
      have hle_R : ((vget (links m).childCap R : ℕ) : ℝ) ≤
          (hkrsRegConst P : ℝ) * (hkrsRSeq P K : ℝ) :=
        (by exact_mod_cast hcap_le_Mlo : ((vget (links m).childCap R : ℕ) : ℝ) ≤ _).trans hMlo_le
      have hsucc : m.succ.val = K := htop
      change vget (links m).childCap R ≤ hkrsRegConst P * hkrsRSeq P m.succ.val
      rw [hsucc]
      exact_mod_cast hle_R
    · -- Non-top level: `childCap m R ≤ width(L_{m+1}[R]) ≤ C_reg * rSeq (m + 1)`.
      have hw := childCap_le_width (hnum_eq m.castSucc).symm (hnum_eq m.succ).symm
        (hpart m.castSucc) (links m)
        (fun i ↦ ⟨((hlinkSpec m).1 i).1, ((hlinkSpec m).1 i).2.1⟩) (hlinkSpec m).2 R
      exact hw.trans (hwidth_bound (m.val + 1) (by omega) (by omega) R)
  · -- `numRegions_le`: `|R_m| ≤ (1 + P.cutConst) * n / r_m^{1 - c}`.
    change m < K at hmK
    have hnumM : numR ⟨m, by omega⟩ =
        T.truncLeafCount (hkrsRSeq P m) + T.truncSepSum (hkrsRSeq P m) := by
      rw [hnum_eq ⟨m, by omega⟩, hlist_eq ⟨m, by omega⟩, ite_eq_right (by dsimp; omega),
        SepTree.truncRegions_length]
    have hrm1 : 1 ≤ hkrsRSeq P m := by
      have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm1); omega
    have hrm_le : hkrsRSeq P m ≤ T.size := by rw [hsz]; exact (hKr_lt m hm1 hmK).le
    have hcut := sepTree_cut_bound_of_le hT' hrm1 hrm_le
    rw [hsz] at hcut
    change (numR ⟨m, by omega⟩ : ℝ) ≤ hkrsDivConst P * (n : ℝ) / (hkrsRSeq P m : ℝ) ^ (1 - P.c)
    rw [hnumM, Nat.cast_add]
    exact hcut
  · -- `region_size_le`: `|{x | H.anc m x = R}| ≤ width(L_m[R]) ≤ C_reg * r_m`.
    change m < K at hmK
    set iv := (vget lists ⟨m, by omega⟩)[R.val]'(by rw [← hnum_eq]; exact R.isLt)
    refine ⟨Finset.univ.filter fun x : Fin T.cloneCount ↦ H.anc hN0 m hmK.le x = R,
      fun x ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩, ?_⟩
    have hsub : (Finset.univ.filter fun x : Fin T.cloneCount ↦ H.anc hN0 m hmK.le x = R) ⊆
        (Finset.Ico iv.1 iv.2).attach.image (fun y ↦
          (⟨y.1, lt_of_lt_of_le (Finset.mem_Ico.mp y.2).2
            ((hpart ⟨m, by omega⟩).bounds (i := R.val) (by rw [← hnum_eq]; exact R.isLt)).2⟩ :
            Fin T.cloneCount)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hmem := hanc_mem m hmK.le x
      rw [hx] at hmem
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨x.val, Finset.mem_Ico.mpr hmem, by ext; rfl⟩
    calc
      (Finset.univ.filter fun x : Fin T.cloneCount ↦ H.anc hN0 m hmK.le x = R).card
          ≤ ((Finset.Ico iv.1 iv.2).attach.image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.Ico iv.1 iv.2).attach.card := Finset.card_image_le
      _ = (Finset.Ico iv.1 iv.2).card := Finset.card_attach
      _ = iv.2 - iv.1 := Nat.card_Ico iv.1 iv.2
      _ ≤ hkrsRegConst P * hkrsRSeq P m := hwidth_bound m hm1 hmK.le R
  · -- `cut_localized`: high-separator clones cover every cut edge of level `m`.
    change m < K at hmK
    obtain ⟨S, hSmem, hScard⟩ :=
      SepTree.exists_finset_isHighSep (N := T.cloneCount) (hkrsRSeq P m) T 0 (by omega)
    have hnumM : numR ⟨m, by omega⟩ =
        T.truncLeafCount (hkrsRSeq P m) + T.truncSepSum (hkrsRSeq P m) := by
      rw [hnum_eq ⟨m, by omega⟩, hlist_eq ⟨m, by omega⟩, ite_eq_right (by dsimp; omega),
        SepTree.truncRegions_length]
    refine ⟨S, by change S.card ≤ numR ⟨m, by omega⟩; rw [hScard, hnumM]; omega, ?_⟩
    intro a b d he hne
    rcases hspec.cut_localized (hkrsRSeq P m) a b d he with hsame | ha | hb
    · exfalso
      apply hne
      obtain ⟨j, hj, h1, h2, h3, h4⟩ := T.truncRegions_same_of_inSameTruncLeaf hsame
      have hlm : vget lists ⟨m, by omega⟩ = T.truncRegions (hkrsRSeq P m) 0 := by
        rw [hlist_eq ⟨m, by omega⟩, ite_eq_right (by dsimp; omega)]
      have hj' : j < (vget lists ⟨m, by omega⟩).length := by rw [hlm]; exact hj
      have ha_mem := hanc_mem m hmK.le a
      have hb_mem := hanc_mem m hmK.le b
      have hpartM := hpart ⟨m, by omega⟩
      have ha_eq : (H.anc hN0 m hmK.le a).val = j := by
        obtain ⟨u, _, huniq⟩ := hpartM.exists_unique_mem (Nat.zero_le a.val) a.isLt
        have h1' := huniq ⟨(H.anc hN0 m hmK.le a).val,
          by rw [← hnum_eq]; exact (H.anc hN0 m hmK.le a).isLt⟩ ha_mem
        have h2' := huniq ⟨j, hj'⟩ (by simp only [hlm]; exact ⟨h1, h2⟩)
        exact congrArg Fin.val (h1'.trans h2'.symm)
      have hb_eq : (H.anc hN0 m hmK.le b).val = j := by
        obtain ⟨u, _, huniq⟩ := hpartM.exists_unique_mem (Nat.zero_le b.val) b.isLt
        have h1' := huniq ⟨(H.anc hN0 m hmK.le b).val,
          by rw [← hnum_eq]; exact (H.anc hN0 m hmK.le b).isLt⟩ hb_mem
        have h2' := huniq ⟨j, hj'⟩ (by simp only [hlm]; exact ⟨h3, h4⟩)
        exact congrArg Fin.val (h1'.trans h2'.symm)
      exact Fin.ext (ha_eq.trans hb_eq.symm)
    · exact Or.inl ((hSmem a).mpr ha)
    · exact Or.inr ((hSmem b).mpr hb)

/-- `buildRegionHierarchyM` runs in `O(n)` Real-RAM queries. -/
theorem buildRegionHierarchyM_cost {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} {P : SepParams} {T : SepTree (Fin n)}
    (hT : IsSepHierarchy G P T) :
    let hT' : IsSepHierarchyOn G P Finset.univ T := (isSepHierarchy_iff).mp hT
    let hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let hNpos : 0 < T.cloneCount := hT'.cloneCount_pos hU
    ((buildRegionHierarchyM (R := ℝ) (Q := Q) P T hNpos).countQueries (RealOp.honest inp) : ℝ) ≤
      hkrsBuildConst P * (n : ℝ) := by
  classical
  have hT' : IsSepHierarchyOn G P Finset.univ T := (isSepHierarchy_iff).mp hT
  have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hNpos : 0 < T.cloneCount := hT'.cloneCount_pos hU
  have hsz : T.size = n := by rw [hT'.size_eq_card, Finset.card_univ, Fintype.card_fin]
  let K := hkrsLevelCount P n
  obtain ⟨hK1, hKle, hKr_ge, hKr_lt⟩ := hkrsLevelCount_spec P n
  -- Bound `forFinM` by summing per-step query costs using `countQueries_forFinAux_succ`.
  have hsum_forFinM : ∀ {α : Type} (m : ℕ) (init : α) (f : Fin m → α → RealM ℝ Q α)
      (g : ℕ → ℕ),
      (∀ (i : Fin m) (a : α), (f i a).countQueries (RealOp.honest inp) ≤ g i.val) →
      (forFinM m init f).countQueries (RealOp.honest inp) ≤ m + ∑ i ∈ Finset.range m, g i := by
    intro α m init f g hg
    rw [countQueries_forFinM]
    suffices haux : ∀ k (hk : k ≤ m),
        (forFinAux m f k hk init).countQueries (RealOp.honest inp) ≤
          k + ∑ i ∈ Finset.range k, g i from haux m le_rfl
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [countQueries_forFinAux_succ, Finset.sum_range_succ]
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hg ⟨k, hk⟩
        ((forFinAux m f k (Nat.le_of_succ_le hk) init).eval (RealOp.honest inp))
      dsimp only at h2
      omega
  unfold buildRegionHierarchyM
  dsimp only
  rw [FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_pure]
  set lists := (buildLevelListsM (R := ℝ) (Q := Q) P K T).eval (RealOp.honest inp)
  have hlist_eq : ∀ m : Fin (K + 1), vget lists m =
      if m.val = 0 then (List.range T.cloneCount).map fun k ↦ (k, k + 1)
      else T.truncRegions (hkrsRSeq P m.val) 0 :=
    fun m ↦ eval_buildLevelListsM inp P K T m
  have hpart : ∀ m : Fin (K + 1), IsContigPart 0 T.cloneCount (vget lists m) := by
    intro m
    rw [hlist_eq m]
    by_cases hm0 : m.val = 0
    · rw [ite_eq_left hm0]
      simpa using IsContigPart.unitRange 0 T.cloneCount hNpos
    · rw [ite_eq_right hm0]
      simpa using SepTree.truncRegions_isContigPart hT' hU (hkrsRSeq P m.val) 0
  have hnum_eq : ∀ m : Fin (K + 1), max 1 (vget lists m).length = (vget lists m).length :=
    fun m ↦ max_eq_right (List.length_pos_of_ne_nil (hpart m).ne_nil)
  let g1 : ℕ → ℕ := fun m ↦
    if m = 0 then T.cloneCount
    else if m < K then 2 * T.truncLeafCount (hkrsRSeq P m) + T.truncSepSum (hkrsRSeq P m)
    else 2
  have hcost1 : (buildLevelListsM (R := ℝ) (Q := Q) P K T).countQueries (RealOp.honest inp) ≤
      (K + 1) + ∑ m ∈ Finset.range (K + 1), g1 m := by
    unfold buildLevelListsM
    apply hsum_forFinM
    intro m acc
    dsimp only [g1]
    by_cases hm0 : m.val = 0
    · rw [ite_eq_left hm0, ite_eq_left hm0, FreeM.countQueries_bind, FreeM.countQueries_pure]
      have h := cost_forFinM_le (Q := Q) inp (n := T.cloneCount) (init := ([] : List (ℕ × ℕ)))
        (f := fun i lst ↦ pure ((T.cloneCount - 1 - i.val, T.cloneCount - 1 - i.val + 1) :: lst))
        (B := 0) (fun _ _ ↦ by simp)
      simpa using h
    · rw [ite_eq_right hm0, ite_eq_right hm0, FreeM.countQueries_bind, FreeM.countQueries_pure]
      have htr := cost_truncRegionsM (Q := Q) inp (hkrsRSeq P m.val) T 0
      by_cases hmK : m.val < K
      · rw [ite_eq_left hmK]; omega
      · rw [ite_eq_right hmK]
        have hm_eq : m.val = K := by omega
        rw [hm_eq] at htr ⊢
        have hKr_ge' : n ≤ hkrsRSeq P K := hKr_ge
        have htopL : T.truncLeafCount (hkrsRSeq P K) = 1 := by
          cases hTeq : T with
          | leaf _ => exact SepTree.truncLeafCount_leaf _ _
          | node vs _ _ _ _ _ =>
            rw [hTeq, SepTree.size_node] at hsz
            rw [SepTree.truncLeafCount_node, ite_eq_left (by omega)]
        have htopS : T.truncSepSum (hkrsRSeq P K) = 0 := by
          cases hTeq : T with
          | leaf _ => exact SepTree.truncSepSum_leaf _ _
          | node vs _ _ _ _ _ =>
            rw [hTeq, SepTree.size_node] at hsz
            rw [SepTree.truncSepSum_node, ite_eq_left (by omega)]
        rw [htopL, htopS] at htr; omega
  let g2 : ℕ → ℕ := fun m ↦
    if m = 0 then T.cloneCount
    else T.truncLeafCount (hkrsRSeq P m) + T.truncSepSum (hkrsRSeq P m)
  have hcost2 : (forFinM K
      (fun (m : Fin K) ↦
        ({ parent := Vector.replicate (max 1 (vget lists m.castSucc).length)
             ⟨0, Nat.le_max_left 1 _⟩
           childSlot := Vector.replicate (max 1 (vget lists m.castSucc).length) 0
           childCap := Vector.replicate (max 1 (vget lists m.succ).length) 0
           childStart := Vector.replicate (max 1 (vget lists m.succ).length) 0
           curP := ⟨0, Nat.le_max_left 1 _⟩
           curSlot := 0 } :
          LinkState (max 1 (vget lists m.castSucc).length) (max 1 (vget lists m.succ).length)))
      fun m fn ↦ do
        let L_lo := vget lists m.castSucc
        let L_hi := vget lists m.succ
        if hlo : L_lo.length = max 1 (vget lists m.castSucc).length then
          if hhi : L_hi.length = max 1 (vget lists m.succ).length then do
            let st ← linkLevelM (Nat.le_max_left 1 _) L_lo L_hi hlo hhi
            pure fun j ↦ if hj : j = m then hj ▸ st else fn j
          else pure fn
        else pure fn).countQueries (RealOp.honest inp) ≤ K + ∑ m ∈ Finset.range K, g2 m := by
    apply hsum_forFinM
    intro m fn
    rw [dite_eq_left (hnum_eq m.castSucc).symm, dite_eq_left (hnum_eq m.succ).symm,
      FreeM.countQueries_bind, FreeM.countQueries_pure]
    have hl := cost_linkLevelM (Q := Q) inp (Nat.le_max_left 1 _)
      (vget lists m.castSucc) (vget lists m.succ) (hnum_eq m.castSucc).symm (hnum_eq m.succ).symm
    have hlen : max 1 (vget lists m.castSucc).length = g2 m.val := by
      rw [hnum_eq m.castSucc, hlist_eq m.castSucc]
      simp only [Fin.val_castSucc]
      dsimp only [g2]
      by_cases hm0 : m.val = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0]; simp
      · rw [ite_eq_right hm0, ite_eq_right hm0, SepTree.truncRegions_length]
    rw [← hlen]; simpa using hl
  have hrange1 : ∑ m ∈ Finset.range (K + 1), g1 m =
      T.cloneCount + 2 +
        ∑ m ∈ Finset.Icc 1 (K - 1),
          (2 * T.truncLeafCount (hkrsRSeq P m) + T.truncSepSum (hkrsRSeq P m)) := by
    rw [Finset.sum_range_succ]
    have hg1_0 : g1 0 = T.cloneCount := by simp [g1]
    have hg1_K : g1 K = 2 := by simp [g1, show K ≠ 0 by omega]
    have hmid : ∑ k ∈ Finset.range (K - 1), g1 (k + 1) =
        ∑ m ∈ Finset.Icc 1 (K - 1),
          (2 * T.truncLeafCount (hkrsRSeq P m) + T.truncSepSum (hkrsRSeq P m)) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [g1, Nat.succ_ne_zero, ite_false, show k + 1 < K by omega, ite_true]
    have hsub : K - 1 + 1 = K := by omega
    conv_lhs => arg 1; rw [← hsub, Finset.sum_range_succ']
    rw [hg1_0, hg1_K, hmid]
    omega
  have hrange2 : ∑ m ∈ Finset.range K, g2 m =
      T.cloneCount +
        ∑ m ∈ Finset.Icc 1 (K - 1),
          (T.truncLeafCount (hkrsRSeq P m) + T.truncSepSum (hkrsRSeq P m)) := by
    have hsub : K - 1 + 1 = K := by omega
    conv_lhs => rw [← hsub, Finset.sum_range_succ']
    have hg2_0 : g2 0 = T.cloneCount := by simp [g2]
    have hmid : ∑ k ∈ Finset.range (K - 1), g2 (k + 1) =
        ∑ m ∈ Finset.Icc 1 (K - 1),
          (T.truncLeafCount (hkrsRSeq P m) + T.truncSepSum (hkrsRSeq P m)) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        simp only [g2, Nat.succ_ne_zero, ite_false]
    rw [hg2_0, hmid]; omega
  have htot_nat : (buildLevelListsM (R := ℝ) (Q := Q) P K T).countQueries (RealOp.honest inp) +
      (forFinM K
        (fun (m : Fin K) ↦
          ({ parent := Vector.replicate (max 1 (vget lists m.castSucc).length)
               ⟨0, Nat.le_max_left 1 _⟩
             childSlot := Vector.replicate (max 1 (vget lists m.castSucc).length) 0
             childCap := Vector.replicate (max 1 (vget lists m.succ).length) 0
             childStart := Vector.replicate (max 1 (vget lists m.succ).length) 0
             curP := ⟨0, Nat.le_max_left 1 _⟩
             curSlot := 0 } :
            LinkState (max 1 (vget lists m.castSucc).length) (max 1 (vget lists m.succ).length)))
        fun m fn ↦ do
          let L_lo := vget lists m.castSucc
          let L_hi := vget lists m.succ
          if hlo : L_lo.length = max 1 (vget lists m.castSucc).length then
            if hhi : L_hi.length = max 1 (vget lists m.succ).length then do
              let st ← linkLevelM (Nat.le_max_left 1 _) L_lo L_hi hlo hhi
              pure fun j ↦ if hj : j = m then hj ▸ st else fn j
            else pure fn
          else pure fn).countQueries (RealOp.honest inp) + 0 ≤
      2 * K + 3 + 2 * T.cloneCount +
        3 * ∑ m ∈ Finset.Icc 1 (K - 1),
          (T.truncLeafCount (hkrsRSeq P m) + T.truncSepSum (hkrsRSeq P m)) := by
    have hsum_le : ∑ m ∈ Finset.Icc 1 (K - 1),
        (2 * T.truncLeafCount (hkrsRSeq P m) + T.truncSepSum (hkrsRSeq P m)) ≤
        2 * ∑ m ∈ Finset.Icc 1 (K - 1),
          (T.truncLeafCount (hkrsRSeq P m) + T.truncSepSum (hkrsRSeq P m)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦ by omega
    omega
  have htot_R : ((buildLevelListsM (R := ℝ) (Q := Q) P K T).countQueries (RealOp.honest inp) +
      (forFinM K
        (fun (m : Fin K) ↦
          ({ parent := Vector.replicate (max 1 (vget lists m.castSucc).length)
               ⟨0, Nat.le_max_left 1 _⟩
             childSlot := Vector.replicate (max 1 (vget lists m.castSucc).length) 0
             childCap := Vector.replicate (max 1 (vget lists m.succ).length) 0
             childStart := Vector.replicate (max 1 (vget lists m.succ).length) 0
             curP := ⟨0, Nat.le_max_left 1 _⟩
             curSlot := 0 } :
            LinkState (max 1 (vget lists m.castSucc).length) (max 1 (vget lists m.succ).length)))
        fun m fn ↦ do
          let L_lo := vget lists m.castSucc
          let L_hi := vget lists m.succ
          if hlo : L_lo.length = max 1 (vget lists m.castSucc).length then
            if hhi : L_hi.length = max 1 (vget lists m.succ).length then do
              let st ← linkLevelM (Nat.le_max_left 1 _) L_lo L_hi hlo hhi
              pure fun j ↦ if hj : j = m then hj ▸ st else fn j
            else pure fn
          else pure fn).countQueries (RealOp.honest inp) + 0 : ℝ) ≤
      2 * (K : ℝ) + 3 + 2 * (T.cloneCount : ℝ) +
        3 * ∑ m ∈ Finset.Icc 1 (K - 1),
          ((T.truncLeafCount (hkrsRSeq P m) : ℝ) + (T.truncSepSum (hkrsRSeq P m) : ℝ)) := by
    exact_mod_cast htot_nat
  have hcut_sum : ∑ m ∈ Finset.Icc 1 (K - 1),
      ((T.truncLeafCount (hkrsRSeq P m) : ℝ) + (T.truncSepSum (hkrsRSeq P m) : ℝ)) ≤
      (1 + P.cutConst) * (n : ℝ) *
        ∑ m ∈ Finset.Icc 1 (K - 1), ((hkrsRSeq P m : ℝ) ^ (1 - P.c))⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hrm1 : 1 ≤ hkrsRSeq P m := by
      have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm.1); omega
    have hrm_le : hkrsRSeq P m ≤ T.size := by rw [hsz]; exact (hKr_lt m hm.1 (by omega)).le
    have hc := sepTree_cut_bound_of_le hT' hrm1 hrm_le
    rw [hsz, div_eq_mul_inv] at hc
    exact hc
  have hgeom := hkrsGeomSum_le P (e := 1 - P.c) (by linarith [P.hc1]) (a := 1) le_rfl (K - 1)
  have hcl := cloneCount_le hT'
  rw [hsz] at hcl
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hKleR : (K : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hKle
  have hcc_nn : 0 ≤ (1 + P.cutConst) * (n : ℝ) :=
    mul_nonneg (by linarith [P.cutConst_pos]) (Nat.cast_nonneg _)
  have hgeom_mul : (1 + P.cutConst) * (n : ℝ) *
        ∑ m ∈ Finset.Icc 1 (K - 1), ((hkrsRSeq P m : ℝ) ^ (1 - P.c))⁻¹ ≤
      (1 + P.cutConst) * (n : ℝ) *
        ((1 - (2 : ℝ) ^ (-(1 - P.c)))⁻¹ * ((hkrsRSeq P 1 : ℝ) ^ (1 - P.c))⁻¹) :=
    mul_le_mul_of_nonneg_left hgeom hcc_nn
  have hcl_nn : 0 ≤ P.cloneConst * (n : ℝ) := mul_nonneg P.cloneConst_nonneg (Nat.cast_nonneg _)
  have hgeom_nn : 0 ≤ (1 + P.cutConst) * (1 - (2 : ℝ) ^ (-(1 - P.c)))⁻¹ *
      ((hkrsRSeq P 1 : ℝ) ^ (1 - P.c))⁻¹ * (n : ℝ) := by
    have h1mc : 0 < 1 - P.c := by linarith [P.hc1]
    have h2lt : (2 : ℝ) ^ (-(1 - P.c)) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) h1mc)
    have hden : 0 < 1 - (2 : ℝ) ^ (-(1 - P.c)) := by linarith
    have h1 := P.cutConst_pos
    positivity
  -- Combine all linear terms against `hkrsBuildConst P * n`
  have hK_bound : 2 * (K : ℝ) + 3 ≤ 5 * (n : ℝ) + 4 := by linarith
  -- Wait: `2 * (n + 2) + 3 = 2n + 7 ≤ 9n`; check `hkrsBuildConst`!
  -- Let's make sure `hkrsBuildConst` has `9 + 3 * P.cloneConst + ...`!
  unfold hkrsBuildConst
  have hfin_rew : (9 + 3 * P.cloneConst +
      4 * (1 + P.cutConst) * (1 - (2 : ℝ) ^ (-(1 - P.c)))⁻¹ *
        ((hkrsRSeq P 1 : ℝ) ^ (1 - P.c))⁻¹) * (n : ℝ) =
      9 * (n : ℝ) + 3 * (P.cloneConst * (n : ℝ)) +
        4 * ((1 + P.cutConst) * (n : ℝ) *
          ((1 - (2 : ℝ) ^ (-(1 - P.c)))⁻¹ * ((hkrsRSeq P 1 : ℝ) ^ (1 - P.c))⁻¹)) := by ring
  push_cast
  linarith

end RegionHierarchyProofs

end Papers.arxiv_1607_02184
