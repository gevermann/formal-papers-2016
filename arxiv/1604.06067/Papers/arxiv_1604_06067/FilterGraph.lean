module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Cuckoo Filter:
   Simplification and Analysis", arXiv:1604.06067v1, https://arxiv.org/abs/1604.06067v1. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_1604_06067.Defs
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Filter Graphs and Subtable Independence

This module formalizes Section 3 (*"The simplification and its graph"*, `main.tex:126-149`) and
the probabilistic subtable-conditioning reduction of Section 4 (`main.tex:152, 159, 181`) of
David Eppstein's *"Cuckoo Filter: Simplification and Analysis"* (`arXiv:1604.06067v1`).

## Main definitions

* `Papers.arxiv_1604_06067.simplifiedFilterGraph`: the cell-pair graph of the simplified
  cuckoo filter on `M * 2 ^ f` cells.
* `Papers.arxiv_1604_06067.originalFilterGraph`: the cell-pair graph of the original cuckoo
  filter on `2 ^ k` cells with second hash `h₂`.
* `Papers.arxiv_1604_06067.finTwoPowToBitVec`, `bitVecEquivFinTwoPow`: the `ZMod 2`-vector
  representation of `Fin (2 ^ k)` in which bitwise XOR is vector addition.
* `Papers.arxiv_1604_06067.filterHashEquiv`: the exact bijection splitting `n` global hashes
  `(h₁, φ)` into independent subtable assignments `q : Fin n → Fin M` and intra-subtable ordered
  distinct pairs `d : Fin n → DistinctPair (2 ^ f)`.

## Main results

* `Papers.arxiv_1604_06067.simplifiedFilterGraph_adj_iff`,
  `simplifiedFilterGraph_reachable_iff`, `simplifiedFilterGraph_induce_subtable_iso_top`,
  `simplifiedFilterGraph_connectedComponent_equiv`, `simplifiedFilterGraph_connected_iff`:
  the simplified filter graph is a disjoint union of `M = N / 2 ^ f` cliques `K_{2^f}`, connected
  iff `M = 1`.
* `Papers.arxiv_1604_06067.originalFilterGraph_degree`, `originalFilterGraph_xor_aut`,
  `originalFilterGraph_component_iso_hypercube`: regularity, XOR-translation symmetry, and
  hypercube component structure of the original cuckoo filter graph when `h₂` has linearly
  independent values over `ZMod 2`.
* `Papers.arxiv_1604_06067.uniformFilterPMF_prob_eq_avg` and
  `subtableFailure_slice_prob_eq`: conditioning on subtable assignment yields i.i.d. uniform
  distinct cell pairs inside each subtable.
-/

public section

namespace Papers.arxiv_1604_06067

open Finset

/-! ### Section 3: Graph of the simplified cuckoo filter -/

/-- The fingerprint-edge graph of the simplified cuckoo filter on `M * 2 ^ f` cells: two cells are
adjacent iff they form the pair `{u, u ⊕ φ}` for some nonzero `f`-bit fingerprint `φ`
(`main.tex:137-138`). -/
@[expose] def simplifiedFilterGraph (M f : ℕ) : SimpleGraph (Fin (M * 2 ^ f)) where
  Adj u v := ∃ φ : NonzeroFP f, xorCell u φ = v
  symm := ⟨fun u _ ⟨φ, h⟩ => ⟨φ, h ▸ xorCell_xorCell u φ⟩⟩
  loopless := ⟨fun u ⟨φ, h⟩ => xorCell_ne u φ h⟩

private theorem xor_div_two_pow_eq (a b f : ℕ) :
    (a ^^^ b) / 2 ^ f = (a / 2 ^ f) ^^^ (b / 2 ^ f) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem xor_lt_two_pow_of_div_eq {a b f : ℕ} (hdiv : a / 2 ^ f = b / 2 ^ f) :
    a ^^^ b < 2 ^ f := by
  have hzero : (a ^^^ b) / 2 ^ f = 0 := by
    rw [xor_div_two_pow_eq, hdiv, Nat.xor_self]
  rcases Nat.div_eq_zero_iff.mp hzero with h0 | hlt
  · exact absurd h0 (Nat.ne_of_gt (Nat.two_pow_pos f))
  · exact hlt

/-- Two cells in the simplified cuckoo filter graph are adjacent iff they are distinct and lie in
the same subtable (`main.tex:138, 152`). -/
theorem simplifiedFilterGraph_adj_iff {M f : ℕ} (u v : Fin (M * 2 ^ f)) :
    (simplifiedFilterGraph M f).Adj u v ↔ u ≠ v ∧ subtableOf u = subtableOf v := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨(xorCell_ne u φ).symm, (subtableOf_xorCell u φ).symm⟩
  · rintro ⟨hne, hsub⟩
    have hdiv : u.val / 2 ^ f = v.val / 2 ^ f := congrArg Fin.val hsub
    have hlt : u.val ^^^ v.val < 2 ^ f := xor_lt_two_pow_of_div_eq hdiv
    have hpos : 0 < u.val ^^^ v.val := by
      by_contra h0
      have hx : u.val ^^^ v.val = 0 := by omega
      have huv : u.val = v.val := by
        have := congrArg (u.val ^^^ ·) hx
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at this
        exact this.symm
      exact hne (Fin.ext huv)
    refine ⟨⟨u.val ^^^ v.val, hpos, hlt⟩, ?_⟩
    ext
    rw [xorCell_val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Two cells in the simplified cuckoo filter graph lie in the same connected component iff they
belong to the same subtable (`main.tex:138, 152`). -/
theorem simplifiedFilterGraph_reachable_iff {M f : ℕ} (u v : Fin (M * 2 ^ f)) :
    (simplifiedFilterGraph M f).Reachable u v ↔ subtableOf u = subtableOf v := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      exact ((simplifiedFilterGraph_adj_iff _ _).mp hadj).2.trans ih
  · intro hsub
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ((simplifiedFilterGraph_adj_iff u v).mpr ⟨huv, hsub⟩)

/-- Every subtable induces a complete graph (clique) `K_{2^f}` in `simplifiedFilterGraph M f`
(`main.tex:138, 152`). -/
@[expose] def simplifiedFilterGraph_induce_subtable_iso_top (M f : ℕ) (s : Fin M) :
    (simplifiedFilterGraph M f).induce { u : Fin (M * 2 ^ f) | subtableOf u = s } ≃g
      (⊤ : SimpleGraph (Fin (2 ^ f))) where
  toFun u := localCellOf u.1
  invFun r := ⟨(cellEquivSubtableLocal M f).symm (s, r), by
    change subtableOf ((cellEquivSubtableLocal M f).symm (s, r)) = s
    exact congrArg Prod.fst ((cellEquivSubtableLocal M f).apply_symm_apply (s, r))⟩
  left_inv u := by
    apply Subtype.ext
    dsimp only
    have h1 : (s, localCellOf u.1) = (cellEquivSubtableLocal M f) u.1 :=
      Prod.ext u.2.symm rfl
    rw [h1]
    exact (cellEquivSubtableLocal M f).symm_apply_apply u.1
  right_inv r :=
    congrArg Prod.snd ((cellEquivSubtableLocal M f).apply_symm_apply (s, r))
  map_rel_iff' := by
    intro a b
    change (localCellOf a.1 ≠ localCellOf b.1) ↔
      (simplifiedFilterGraph M f).Adj a.1 b.1
    rw [simplifiedFilterGraph_adj_iff]
    constructor
    · intro hne
      refine ⟨fun hab => hne (congrArg localCellOf hab), a.2.trans b.2.symm⟩
    · rintro ⟨hne, _⟩ heq
      apply hne
      apply (cellEquivSubtableLocal M f).injective
      exact Prod.ext (a.2.trans b.2.symm) heq

/-- The connected components of `simplifiedFilterGraph M f` are in bijection with the `M` subtables
(`main.tex:138, 152`). -/
noncomputable def simplifiedFilterGraph_connectedComponent_equiv (M f : ℕ) :
    (simplifiedFilterGraph M f).ConnectedComponent ≃ Fin M where
  toFun c := c.lift subtableOf fun _ _ w _ =>
    (simplifiedFilterGraph_reachable_iff _ _).mp w.reachable
  invFun s := (simplifiedFilterGraph M f).connectedComponentMk
    ((cellEquivSubtableLocal M f).symm (s, ⟨0, Nat.two_pow_pos f⟩))
  left_inv c := by
    refine SimpleGraph.ConnectedComponent.ind (fun u => ?_) c
    dsimp only
    rw [SimpleGraph.ConnectedComponent.lift_mk, SimpleGraph.ConnectedComponent.eq,
      simplifiedFilterGraph_reachable_iff]
    exact congrArg Prod.fst
      ((cellEquivSubtableLocal M f).apply_symm_apply (subtableOf u, ⟨0, Nat.two_pow_pos f⟩))
  right_inv s := by
    dsimp only
    rw [SimpleGraph.ConnectedComponent.lift_mk]
    exact congrArg Prod.fst
      ((cellEquivSubtableLocal M f).apply_symm_apply (s, ⟨0, Nat.two_pow_pos f⟩))

/-- The simplified cuckoo filter graph on `M * 2 ^ f` cells (`0 < M`) is connected iff `M = 1`
(`main.tex:138`). -/
theorem simplifiedFilterGraph_connected_iff {M f : ℕ} (hM : 0 < M) :
    (simplifiedFilterGraph M f).Connected ↔ M = 1 := by
  have hne : Nonempty (Fin (M * 2 ^ f)) := ⟨⟨0, Nat.mul_pos hM (Nat.two_pow_pos f)⟩⟩
  constructor
  · intro hconn
    by_contra hMne
    have h1lt : 1 < M := by omega
    let u₀ : Fin (M * 2 ^ f) :=
      (cellEquivSubtableLocal M f).symm (⟨0, hM⟩, ⟨0, Nat.two_pow_pos f⟩)
    let u₁ : Fin (M * 2 ^ f) :=
      (cellEquivSubtableLocal M f).symm (⟨1, h1lt⟩, ⟨0, Nat.two_pow_pos f⟩)
    have hreach := (simplifiedFilterGraph_reachable_iff u₀ u₁).mp (hconn.preconnected u₀ u₁)
    have hs₀ : subtableOf u₀ = ⟨0, hM⟩ :=
      congrArg Prod.fst ((cellEquivSubtableLocal M f).apply_symm_apply _)
    have hs₁ : subtableOf u₁ = ⟨1, h1lt⟩ :=
      congrArg Prod.fst ((cellEquivSubtableLocal M f).apply_symm_apply _)
    rw [hs₀, hs₁] at hreach
    have hval := congrArg Fin.val hreach
    dsimp at hval
    omega
  · rintro rfl
    refine ⟨fun u v => ?_⟩
    rw [simplifiedFilterGraph_reachable_iff]
    exact Subsingleton.elim _ _

/-! ### Section 3: Graph of the original cuckoo filter and hypercube decomposition -/

/-- The fingerprint-edge graph of the original cuckoo filter on `2 ^ k` cells with nonzero hash
`h₂ : NonzeroFP f → Fin (2 ^ k)` (`main.tex:137`). -/
@[expose] def originalFilterGraph {k f : ℕ} (h₂ : NonzeroFP f → Fin (2 ^ k))
    (hh₂ : ∀ φ, (h₂ φ).val ≠ 0) : SimpleGraph (Fin (2 ^ k)) where
  Adj u v := ∃ φ : NonzeroFP f, originalXorCell h₂ u φ = v
  symm := ⟨fun u _ ⟨φ, h⟩ => ⟨φ, h ▸ originalXorCell_involution h₂ u φ⟩⟩
  loopless := ⟨fun u ⟨φ, h⟩ => originalXorCell_ne u φ (hh₂ φ) h⟩

/-- Bitwise XOR translation `u ↦ u ⊕ a` is a graph automorphism of `originalFilterGraph`, exhibiting
its Cayley-graph symmetry (`main.tex:137`). -/
@[expose] def originalFilterGraph_xor_aut {k f : ℕ} (h₂ : NonzeroFP f → Fin (2 ^ k))
    (hh₂ : ∀ φ, (h₂ φ).val ≠ 0) (a : Fin (2 ^ k)) :
    (originalFilterGraph h₂ hh₂) ≃g (originalFilterGraph h₂ hh₂) where
  toFun u := ⟨u.val ^^^ a.val, Nat.xor_lt_two_pow u.isLt a.isLt⟩
  invFun u := ⟨u.val ^^^ a.val, Nat.xor_lt_two_pow u.isLt a.isLt⟩
  left_inv u := by
    ext
    dsimp
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  right_inv u := by
    ext
    dsimp
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  map_rel_iff' := by
    intro u v
    constructor
    · rintro ⟨φ, hφ⟩
      refine ⟨φ, ?_⟩
      ext
      rw [originalXorCell_val]
      have hv : (u.val ^^^ a.val) ^^^ (h₂ φ).val = v.val ^^^ a.val := congrArg Fin.val hφ
      have hv2 : (u.val ^^^ (h₂ φ).val) ^^^ a.val = v.val ^^^ a.val := by
        rw [Nat.xor_assoc, Nat.xor_comm (h₂ φ).val a.val, ← Nat.xor_assoc]
        exact hv
      have hres := congrArg (· ^^^ a.val) hv2
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self,
        Nat.xor_zero] at hres
      exact hres
    · rintro ⟨φ, rfl⟩
      refine ⟨φ, ?_⟩
      ext
      change (u.val ^^^ a.val) ^^^ (h₂ φ).val = (originalXorCell h₂ u φ).val ^^^ a.val
      rw [originalXorCell_val, Nat.xor_assoc, Nat.xor_comm a.val (h₂ φ).val, ← Nat.xor_assoc]

/-- When `h₂` is injective and nonzero, `originalFilterGraph` is `(2 ^ f - 1)`-regular
(`main.tex:137`). -/
theorem originalFilterGraph_degree {k f : ℕ} (h₂ : NonzeroFP f → Fin (2 ^ k))
    (hinj : Function.Injective h₂) (u : Fin (2 ^ k)) :
    (Finset.univ.filter fun v => ∃ φ : NonzeroFP f, originalXorCell h₂ u φ = v).card =
      2 ^ f - 1 := by
  have hEq :
      (Finset.univ.filter fun v => ∃ φ : NonzeroFP f, originalXorCell h₂ u φ = v) =
      Finset.univ.image (originalXorCell h₂ u) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  rw [hEq, Finset.card_image_of_injective, Finset.card_univ, card_nonzeroFP]
  intro φ₁ φ₂ h
  apply hinj
  ext
  have hv : u.val ^^^ (h₂ φ₁).val = u.val ^^^ (h₂ φ₂).val := congrArg Fin.val h
  have hres := congrArg (u.val ^^^ ·) hv
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, ← Nat.xor_assoc, Nat.xor_self,
    Nat.zero_xor] at hres
  exact hres

/-- Map `Fin (2 ^ k)` to its `k`-bit vector in `Fin k → ZMod 2`. -/
@[expose] def finTwoPowToBitVec {k : ℕ} (u : Fin (2 ^ k)) : Fin k → ZMod 2 :=
  fun i => if u.val.testBit i.val then 1 else 0

private theorem zmod2_add_ite (a b : Bool) :
    ((if a then (1 : ZMod 2) else 0) + (if b then (1 : ZMod 2) else 0)) =
      (if a ^^ b then (1 : ZMod 2) else 0) := by
  cases a <;> cases b <;> decide

/-- Bitwise XOR on `Fin (2 ^ k)` corresponds to vector addition in `Fin k → ZMod 2`. -/
theorem finTwoPowToBitVec_xor {k : ℕ} (u v : Fin (2 ^ k)) :
    finTwoPowToBitVec ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow u.isLt v.isLt⟩ =
      finTwoPowToBitVec u + finTwoPowToBitVec v := by
  funext i
  dsimp [finTwoPowToBitVec]
  rw [Nat.testBit_xor, zmod2_add_ite]

/-- `finTwoPowToBitVec` is injective. -/
theorem finTwoPowToBitVec_injective {k : ℕ} :
    Function.Injective (@finTwoPowToBitVec k) := by
  intro u v huv
  ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have h := congrFun huv ⟨i, hi⟩
    dsimp [finTwoPowToBitVec] at h
    cases hu : u.val.testBit i <;> cases hv : v.val.testBit i <;> simp_all
  · rw [Nat.testBit_lt_two_pow (u.isLt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (v.isLt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]

private theorem finTwoPowToBitVec_bijective (k : ℕ) :
    Function.Bijective (@finTwoPowToBitVec k) := by
  refine (Fintype.bijective_iff_injective_and_card (@finTwoPowToBitVec k)).mpr
    ⟨finTwoPowToBitVec_injective, ?_⟩
  rw [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ZMod.card]

/-- `finTwoPowToBitVec` is a bijection `(Fin k → ZMod 2) ≃ Fin (2 ^ k)`. -/
noncomputable def bitVecEquivFinTwoPow (k : ℕ) : (Fin k → ZMod 2) ≃ Fin (2 ^ k) :=
  (Equiv.ofBijective (@finTwoPowToBitVec k) (finTwoPowToBitVec_bijective k)).symm

/-- When the `ZMod 2`-vectors `h₂(φ)` are linearly independent over `ZMod 2`, every connected
component of `originalFilterGraph` is isomorphic to the `(2 ^ f - 1)`-dimensional hypercube graph
`SimpleGraph.hypercubeGraph (2 ^ f - 1)` (`main.tex:137`). -/
noncomputable def originalFilterGraph_component_iso_hypercube {k f : ℕ}
    (h₂ : NonzeroFP f → Fin (2 ^ k)) (hh₂ : ∀ φ, (h₂ φ).val ≠ 0)
    (hli : LinearIndependent (ZMod 2) (fun φ => finTwoPowToBitVec (h₂ φ)))
    (u₀ : Fin (2 ^ k)) :
    (originalFilterGraph h₂ hh₂).induce
      { v : Fin (2 ^ k) | (originalFilterGraph h₂ hh₂).Reachable u₀ v } ≃g
    SimpleGraph.hypercubeGraph (2 ^ f - 1) := by
  let vec : NonzeroFP f → (Fin k → ZMod 2) := fun φ => finTwoPowToBitVec (h₂ φ)
  let evalMask : (Fin (2 ^ f - 1) → Bool) → Fin (2 ^ k) := fun mask =>
    bitVecEquivFinTwoPow k (finTwoPowToBitVec u₀ +
      ∑ i : Fin (2 ^ f - 1), if mask i then vec ((nonzeroFPEquivFin f).symm i) else 0)
  have heval_bitvec : ∀ mask, finTwoPowToBitVec (evalMask mask) =
      finTwoPowToBitVec u₀ +
        ∑ i : Fin (2 ^ f - 1), if mask i then vec ((nonzeroFPEquivFin f).symm i) else 0 := by
    intro mask
    exact (Equiv.ofBijective (@finTwoPowToBitVec k) (finTwoPowToBitVec_bijective k)).right_inv _
  have heval_update : ∀ (mask : Fin (2 ^ f - 1) → Bool) (i : Fin (2 ^ f - 1)),
      evalMask (Function.update mask i (!mask i)) =
        originalXorCell h₂ (evalMask mask) ((nonzeroFPEquivFin f).symm i) := by
    intro mask i
    apply finTwoPowToBitVec_injective
    rw [heval_bitvec, show originalXorCell h₂ (evalMask mask) ((nonzeroFPEquivFin f).symm i) =
      ⟨(evalMask mask).val ^^^ (h₂ ((nonzeroFPEquivFin f).symm i)).val,
        Nat.xor_lt_two_pow (evalMask mask).isLt (h₂ _).isLt⟩ from rfl,
      finTwoPowToBitVec_xor, heval_bitvec]
    have hsum :
        (∑ j : Fin (2 ^ f - 1),
          if Function.update mask i (!mask i) j then vec ((nonzeroFPEquivFin f).symm j) else 0) =
        (∑ j : Fin (2 ^ f - 1),
          if mask j then vec ((nonzeroFPEquivFin f).symm j) else 0) +
          vec ((nonzeroFPEquivFin f).symm i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest :
          ∑ j ∈ Finset.univ.erase i,
            (if Function.update mask i (!mask i) j then vec ((nonzeroFPEquivFin f).symm j) else 0) =
          ∑ j ∈ Finset.univ.erase i,
            (if mask j then vec ((nonzeroFPEquivFin f).symm j) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, Function.update_self]
      cases hmi : mask i
      · simp [add_comm]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
        funext t
        have hz : vec ((nonzeroFPEquivFin f).symm i) t + vec ((nonzeroFPEquivFin f).symm i) t = 0 :=
          CharTwo.add_self_eq_zero _
        simp only [Pi.add_apply]
        rw [add_comm (vec ((nonzeroFPEquivFin f).symm i) t) _, add_assoc, hz, add_zero]
    rw [hsum, add_assoc]
  have heval_reach : ∀ mask, (originalFilterGraph h₂ hh₂).Reachable u₀ (evalMask mask) := by
    intro mask
    have hcount : ∀ (S : Finset (Fin (2 ^ f - 1))),
        (originalFilterGraph h₂ hh₂).Reachable u₀ (evalMask (fun i => decide (i ∈ S))) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h0 : evalMask (fun _ => false) = u₀ := by
          apply finTwoPowToBitVec_injective
          rw [heval_bitvec]
          simp
        simp [h0]
      | insert a s ha ih =>
        have hupd : (fun i => decide (i ∈ insert a s)) =
            Function.update (fun i => decide (i ∈ s)) a (!(decide (a ∈ s))) := by
          funext i
          by_cases hia : i = a
          · subst hia; simp [ha]
          · simp [hia]
        rw [hupd, heval_update]
        exact ih.trans (SimpleGraph.Adj.reachable ⟨(nonzeroFPEquivFin f).symm a, rfl⟩)
    have hmask : mask = fun i => decide (i ∈ Finset.univ.filter fun j => mask j = true) := by
      funext i
      cases hmi : mask i <;> simp [hmi]
    rw [hmask]
    exact hcount _
  have heval_inj : Function.Injective evalMask := by
    intro m₁ m₂ h
    have hv := congrArg finTwoPowToBitVec h
    rw [heval_bitvec, heval_bitvec] at hv
    have hsum :
        (∑ i : Fin (2 ^ f - 1), if m₁ i then vec ((nonzeroFPEquivFin f).symm i) else 0) =
        (∑ i : Fin (2 ^ f - 1), if m₂ i then vec ((nonzeroFPEquivFin f).symm i) else 0) :=
      add_left_cancel hv
    have hsub :
        (∑ φ : NonzeroFP f,
          ((if m₁ (nonzeroFPEquivFin f φ) then (1 : ZMod 2) else 0) -
            (if m₂ (nonzeroFPEquivFin f φ) then (1 : ZMod 2) else 0)) • vec φ) = 0 := by
      have hre :
          ∀ m : Fin (2 ^ f - 1) → Bool,
            (∑ φ : NonzeroFP f, (if m (nonzeroFPEquivFin f φ) then (1 : ZMod 2) else 0) • vec φ) =
            ∑ i : Fin (2 ^ f - 1), if m i then vec ((nonzeroFPEquivFin f).symm i) else 0 := by
        intro m
        rw [← Equiv.sum_comp (nonzeroFPEquivFin f).symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Equiv.apply_symm_apply]
        cases m i <;> simp
      simp only [sub_smul, Finset.sum_sub_distrib, hre, hsum, sub_self]
    have hcoeff := Fintype.linearIndependent_iff.mp hli _ hsub
    funext i
    have hi := hcoeff ((nonzeroFPEquivFin f).symm i)
    simp only [Equiv.apply_symm_apply] at hi
    cases hm1 : m₁ i <;> cases hm2 : m₂ i <;> simp_all
  have heval_surj : ∀ v, (originalFilterGraph h₂ hh₂).Reachable u₀ v →
      ∃ mask, evalMask mask = v := by
    have hwalk : ∀ {a b : Fin (2 ^ k)}, (originalFilterGraph h₂ hh₂).Walk a b →
        ∃ mask : Fin (2 ^ f - 1) → Bool,
          finTwoPowToBitVec b = finTwoPowToBitVec a +
            ∑ i : Fin (2 ^ f - 1), if mask i then vec ((nonzeroFPEquivFin f).symm i) else 0 := by
      intro a b w
      induction w with
      | nil => exact ⟨fun _ => false, by simp⟩
      | @cons a b c hadj _ ih =>
        obtain ⟨φ, rfl⟩ := hadj
        obtain ⟨mask, hmask⟩ := ih
        let i₀ : Fin (2 ^ f - 1) := nonzeroFPEquivFin f φ
        refine ⟨Function.update mask i₀ (!mask i₀), ?_⟩
        rw [hmask, show originalXorCell h₂ a φ =
          ⟨a.val ^^^ (h₂ φ).val, Nat.xor_lt_two_pow a.isLt (h₂ φ).isLt⟩ from rfl,
          finTwoPowToBitVec_xor, add_assoc]
        congr 1
        have hstep := congrArg finTwoPowToBitVec (heval_update mask i₀)
        rw [heval_bitvec, show originalXorCell h₂ (evalMask mask)
            ((nonzeroFPEquivFin f).symm i₀) =
          ⟨(evalMask mask).val ^^^ (h₂ ((nonzeroFPEquivFin f).symm i₀)).val,
            Nat.xor_lt_two_pow (evalMask mask).isLt (h₂ _).isLt⟩ from rfl,
          finTwoPowToBitVec_xor, heval_bitvec, add_assoc] at hstep
        have hsumEq := add_left_cancel hstep
        simp only [i₀, Equiv.symm_apply_apply] at hsumEq
        rw [hsumEq, add_comm]
    rintro v ⟨w⟩
    obtain ⟨mask, hmask⟩ := hwalk w
    refine ⟨mask, finTwoPowToBitVec_injective ?_⟩
    rw [heval_bitvec, hmask]
  let e : (Fin (2 ^ f - 1) → Bool) ≃
      { v : Fin (2 ^ k) | (originalFilterGraph h₂ hh₂).Reachable u₀ v } :=
    Equiv.ofBijective (fun mask => ⟨evalMask mask, heval_reach mask⟩)
      ⟨fun _ _ h => heval_inj (congrArg Subtype.val h),
       fun ⟨v, hv⟩ => by
         obtain ⟨mask, hm⟩ := heval_surj v hv
         exact ⟨mask, Subtype.ext hm⟩⟩
  refine
    { toEquiv := e.symm
      map_rel_iff' := by
        intro x y
        change (SimpleGraph.hypercubeGraph (2 ^ f - 1)).Adj (e.symm x) (e.symm y) ↔
          (originalFilterGraph h₂ hh₂).Adj x.1 y.1
        rw [SimpleGraph.hypercubeGraph_adj_iff_exists_update_not]
        constructor
        · rintro ⟨i, hi⟩
          have hx : evalMask (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
          have hy : evalMask (e.symm y) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
          refine ⟨(nonzeroFPEquivFin f).symm i, ?_⟩
          rw [← hx, ← hy, hi, heval_update]
        · rintro ⟨φ, hφ⟩
          have hx : evalMask (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
          have hy : evalMask (e.symm y) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
          refine ⟨nonzeroFPEquivFin f φ, ?_⟩
          apply heval_inj
          rw [hy, heval_update, Equiv.symm_apply_apply, hx, hφ] }

/-! ### Section 4: Subtable independence and distinct-pair conditioning -/

/-- Exact bijection separating `n` global simplified-filter hashes `(h₁, φ)` into:
1. the subtable assignment `q : Fin n → Fin M` (`subtableOf (h₁ i)`), and
2. the intra-subtable ordered pairs of distinct cells `d : Fin n → DistinctPair (2 ^ f)`
   (`(localCellOf (h₁ i), localCellOf (h₁ i) ⊕ φ i)`) (`main.tex:159, 181`). -/
@[expose] def filterHashEquiv (n M f : ℕ) :
    (Fin n → Fin (M * 2 ^ f) × NonzeroFP f) ≃
      (Fin n → Fin M) × (Fin n → DistinctPair (2 ^ f)) where
  toFun h :=
    (fun i => subtableOf (h i).1,
     fun i => localFPEquivDistinctPair f (localCellOf (h i).1, (h i).2))
  invFun p i :=
    let rφ := (localFPEquivDistinctPair f).symm (p.2 i)
    ((cellEquivSubtableLocal M f).symm (p.1 i, rφ.1), rφ.2)
  left_inv h := by
    funext i
    dsimp only
    simp only [Equiv.symm_apply_apply]
    exact Prod.ext ((cellEquivSubtableLocal M f).symm_apply_apply (h i).1) rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      dsimp only
      exact congrArg Prod.fst ((cellEquivSubtableLocal M f).apply_symm_apply _)
    · funext i
      dsimp only
      have hloc :
          localCellOf ((cellEquivSubtableLocal M f).symm
            (p.1 i, ((localFPEquivDistinctPair f).symm (p.2 i)).1)) =
          ((localFPEquivDistinctPair f).symm (p.2 i)).1 :=
        congrArg Prod.snd ((cellEquivSubtableLocal M f).apply_symm_apply _)
      have hpair :
          (localCellOf ((cellEquivSubtableLocal M f).symm
              (p.1 i, ((localFPEquivDistinctPair f).symm (p.2 i)).1)),
            ((localFPEquivDistinctPair f).symm (p.2 i)).2) =
          (localFPEquivDistinctPair f).symm (p.2 i) :=
        Prod.ext hloc rfl
      rw [hpair, Equiv.apply_symm_apply]

/-- Pushing `uniformFilterPMF` along `filterHashEquiv` yields independent uniform subtable
assignments and uniform intra-subtable distinct pairs. -/
theorem uniformFilterPMF_map_filterHashEquiv (n M f : ℕ) [NeZero M] (hf : 1 ≤ f) :
    have : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
    have : Nonempty (DistinctPair (2 ^ f)) :=
      nonempty_distinctPair (by
        have : 2 ^ 1 ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hf
        omega)
    (uniformFilterPMF n M f hf).map (filterHashEquiv n M f) =
      Cslib.Probability.PMF.uniformOfFintype
        ((Fin n → Fin M) × (Fin n → DistinctPair (2 ^ f))) := by
  intro hM hD
  have : Nonempty (Fin (M * 2 ^ f)) :=
    ⟨⟨0, Nat.mul_pos (NeZero.pos M) (Nat.two_pow_pos f)⟩⟩
  have : Nonempty (NonzeroFP f) := nonempty_nonzeroFP hf
  rw [uniformFilterPMF_eq_uniformOfFintype]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (filterHashEquiv n M f)

/-- Law of total probability over the subtable assignment `q : Fin n → Fin M`: the probability of
any event `E` under `uniformFilterPMF` is the average over `q` of the intra-subtable probability
at fixed `q` (`main.tex:181`). -/
theorem uniformFilterPMF_prob_eq_avg {n M f : ℕ} [NeZero M] (hf : 1 ≤ f)
    (E : Set (Fin n → Fin (M * 2 ^ f) × NonzeroFP f)) :
    have : Nonempty (DistinctPair (2 ^ f)) :=
      nonempty_distinctPair (by
        have : 2 ^ 1 ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hf
        omega)
    ((uniformFilterPMF n M f hf).toOuterMeasure E).toReal =
      (∑ q : Fin n → Fin M,
        ((Cslib.Probability.PMF.uniformOfFintype (Fin n → DistinctPair (2 ^ f))).toOuterMeasure
          { d | (filterHashEquiv n M f).symm (q, d) ∈ E }).toReal) /
        (Fintype.card (Fin n → Fin M) : ℝ) := by
  classical
  intro hDpos
  have hMpos : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
  let e := filterHashEquiv n M f
  have hLHS : ((uniformFilterPMF n M f hf).toOuterMeasure E).toReal =
      ((Cslib.Probability.PMF.uniformOfFintype
        ((Fin n → Fin M) × (Fin n → DistinctPair (2 ^ f)))).toOuterMeasure
        { p | e.symm p ∈ E }).toReal := by
    rw [← uniformFilterPMF_map_filterHashEquiv n M f hf,
      PMF.toOuterMeasure_map_apply]
    congr 2
    ext h
    simp [e]
  rw [hLHS, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp_rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq]
  rw [Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  have hcard :
      ((Finset.univ.filter fun p : (Fin n → Fin M) × (Fin n → DistinctPair (2 ^ f)) =>
        e.symm p ∈ E).card : ℝ) =
      ∑ q : Fin n → Fin M,
        ((Finset.univ.filter fun d : Fin n → DistinctPair (2 ^ f) =>
          e.symm (q, d) ∈ E).card : ℝ) := by
    norm_cast
    rw [← Finset.card_sigma]
    refine Finset.card_nbij (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
    · intro a _ b _ h
      have h1 : a.1 = b.1 := congrArg Sigma.fst h
      have h2 : a.2 = b.2 := eq_of_heq (Sigma.mk.inj h).2
      exact Prod.ext h1 h2
    · rintro ⟨q, d⟩ hqd
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        true_and] at hqd
      exact ⟨(q, d), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqd⟩), rfl⟩
  rw [hcard, div_div, mul_comm (Fintype.card (Fin n → Fin M) : ℝ)]

/-- For any fixed subtable assignment `q : Fin n → Fin M` and any subtable `s : Fin M` receiving
`r = #{i | q i = s}` elements, the probability over uniform `d : Fin n → DistinctPair (2 ^ f)`
that `SubtableSuccess b (filterHashEquiv.symm (q, d)) s` fails is identically equal to the failure
probability of a standalone blocked cuckoo hash table on `2 ^ f` cells with `r` i.i.d. uniform
distinct cell pairs (`main.tex:181`). -/
theorem subtableFailure_slice_prob_eq {n M f : ℕ} (hf : 1 ≤ f) (b : ℕ)
    (q : Fin n → Fin M) (s : Fin M) :
    let I := Finset.univ.filter fun i : Fin n => q i = s
    have : Nonempty (DistinctPair (2 ^ f)) :=
      nonempty_distinctPair (by
        have : 2 ^ 1 ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hf
        omega)
    ((Cslib.Probability.PMF.uniformOfFintype (Fin n → DistinctPair (2 ^ f))).toOuterMeasure
      { d | ¬ SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) s }).toReal =
    ((Cslib.Probability.PMF.uniformOfFintype (Fin I.card → DistinctPair (2 ^ f))).toOuterMeasure
      { loc | ¬ HasValidDistinctPlacement b loc }).toReal := by
  classical
  intro I hDpos
  let eI : Fin I.card ≃ { i : Fin n // i ∈ I } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let proj : (Fin n → DistinctPair (2 ^ f)) → (Fin I.card → DistinctPair (2 ^ f)) :=
    fun d j => d (eI j).1
  have hsubEq : ∀ d : Fin n → DistinctPair (2 ^ f),
      subtableElements ((filterHashEquiv n M f).symm (q, d)) s = I := by
    intro d
    ext i
    rw [mem_subtableElements_iff]
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    change subtableOf ((cellEquivSubtableLocal M f).symm (q i, _)) = s ↔ q i = s
    have hq := congrArg Prod.fst ((cellEquivSubtableLocal M f).apply_symm_apply
      (q i, ((localFPEquivDistinctPair f).symm (d i)).1))
    change subtableOf _ = q i at hq
    rw [hq]
  have hpred : ∀ d : Fin n → DistinctPair (2 ^ f),
      SubtableSuccess b ((filterHashEquiv n M f).symm (q, d)) s ↔
        HasValidDistinctPlacement b (proj d) := by
    intro d
    have hpair : ∀ i : Fin n,
        (localCellOf (((filterHashEquiv n M f).symm (q, d) i).1),
          xorLocal (localCellOf (((filterHashEquiv n M f).symm (q, d) i).1))
            (((filterHashEquiv n M f).symm (q, d) i).2)) =
        ((d i).fst, (d i).snd) := by
      intro i
      have hloc :
          localCellOf (((filterHashEquiv n M f).symm (q, d) i).1) =
          ((localFPEquivDistinctPair f).symm (d i)).1 :=
        congrArg Prod.snd ((cellEquivSubtableLocal M f).apply_symm_apply _)
      have hfp :
          (((filterHashEquiv n M f).symm (q, d) i).2) =
          ((localFPEquivDistinctPair f).symm (d i)).2 := rfl
      have hback : localFPEquivDistinctPair f ((localFPEquivDistinctPair f).symm (d i)) = d i :=
        (localFPEquivDistinctPair f).apply_symm_apply (d i)
      have hfst : ((localFPEquivDistinctPair f).symm (d i)).1 = (d i).fst := rfl
      have hsnd :
          xorLocal ((localFPEquivDistinctPair f).symm (d i)).1
            ((localFPEquivDistinctPair f).symm (d i)).2 = (d i).snd :=
        congrArg DistinctPair.snd hback
      rw [hloc, hfp]
      exact Prod.ext hfst hsnd
    rw [subtableSuccess_iff, hasValidDistinctPlacement_iff, hasValidPlacement_iff]
    constructor
    · rintro ⟨assign, hmem, hcap⟩
      refine ⟨fun j => assign ⟨(eI j).1, (hsubEq d).symm ▸ (eI j).2⟩, ?_, ?_⟩
      · intro j
        have hm := hmem ⟨(eI j).1, (hsubEq d).symm ▸ (eI j).2⟩
        have hp := hpair (eI j).1
        simp only [DistinctPair.toProd_fst, DistinctPair.toProd_snd, proj]
        rw [← (Prod.mk.inj hp).1, ← (Prod.mk.inj hp).2]
        exact hm
      · intro c
        have hcard :
            (Finset.univ.filter fun j : Fin I.card =>
              assign ⟨(eI j).1, (hsubEq d).symm ▸ (eI j).2⟩ = c).card ≤
            (Finset.univ.filter fun i : { i : Fin n // i ∈ subtableElements
                ((filterHashEquiv n M f).symm (q, d)) s } => assign i = c).card := by
          refine Finset.card_le_card_of_injOn
            (fun j => ⟨(eI j).1, (hsubEq d).symm ▸ (eI j).2⟩) ?_ ?_
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj
          · intro a _ b _ hab
            apply eI.injective
            exact Subtype.ext (Subtype.mk.inj hab)
        exact hcard.trans (hcap c)
    · rintro ⟨assign, hmem, hcap⟩
      refine ⟨fun i => assign (eI.symm ⟨i.1, (hsubEq d) ▸ i.2⟩), ?_, ?_⟩
      · intro i
        have hm := hmem (eI.symm ⟨i.1, (hsubEq d) ▸ i.2⟩)
        have hidx : (eI (eI.symm ⟨i.1, (hsubEq d) ▸ i.2⟩)).1 = i.1 :=
          congrArg Subtype.val (eI.apply_symm_apply _)
        have hp := hpair i.1
        simp only [DistinctPair.toProd_fst, DistinctPair.toProd_snd, proj] at hm
        rw [hidx, ← (Prod.mk.inj hp).1, ← (Prod.mk.inj hp).2] at hm
        exact hm
      · intro c
        have hcard :
            (Finset.univ.filter fun i : { i : Fin n // i ∈ subtableElements
                ((filterHashEquiv n M f).symm (q, d)) s } =>
              assign (eI.symm ⟨i.1, (hsubEq d) ▸ i.2⟩) = c).card ≤
            (Finset.univ.filter fun j : Fin I.card => assign j = c).card := by
          refine Finset.card_le_card_of_injOn
            (fun i => eI.symm ⟨i.1, (hsubEq d) ▸ i.2⟩) ?_ ?_
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi
          · intro a _ b _ hab
            have h1 := eI.symm.injective hab
            exact Subtype.ext (Subtype.mk.inj h1)
        exact hcard.trans (hcap c)
  let splitEquiv : (Fin n → DistinctPair (2 ^ f)) ≃
      (Fin I.card → DistinctPair (2 ^ f)) × ({ i : Fin n // i ∉ I } → DistinctPair (2 ^ f)) :=
    { toFun := fun d => (proj d, fun i => d i.1)
      invFun := fun p i =>
        if hi : i ∈ I then p.1 (eI.symm ⟨i, hi⟩) else p.2 ⟨i, hi⟩
      left_inv := fun d => by
        funext i
        by_cases hi : i ∈ I
        · simp only [dite_eq_left hi, proj]
          congr 1
          exact congrArg Subtype.val (eI.apply_symm_apply ⟨i, hi⟩)
        · simp only [dite_eq_right hi]
      right_inv := fun p => by
        apply Prod.ext
        · funext j
          dsimp only [proj]
          rw [dite_eq_left (eI j).2]
          exact congrArg p.1 (eI.symm_apply_apply j)
        · funext j
          dsimp only
          rw [dite_eq_right j.2] }
  have hmap :
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → DistinctPair (2 ^ f))).map proj =
      Cslib.Probability.PMF.uniformOfFintype (Fin I.card → DistinctPair (2 ^ f)) := by
    have hcomp : proj = Prod.fst ∘ splitEquiv := rfl
    rw [hcomp, ← PMF.map_comp,
      Cslib.Probability.PMF.uniformOfFintype_map_equiv splitEquiv]
    exact Cslib.Probability.PMF.uniformOfFintype_prod_map_fst
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  congr 2
  ext d
  simp [hpred d]

end Papers.arxiv_1604_06067
