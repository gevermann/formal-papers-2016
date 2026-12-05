module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Daniel Lokshtanov, "A
   $2\ell k$ Kernel for $\ell$-Component Order Connectivity", arXiv:1610.04711,
   https://arxiv.org/abs/1610.04711. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_1610_04711.Defs
public import Papers.arxiv_1610_04711.GraphPolyTime
public import Papers.arxiv_1610_04711.QExpansionPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Data.List.GetD
import Papers.arxiv_1610_04711.ReduciblePair
import Papers.arxiv_1610_04711.WeightedExpansion

/-!
# Polynomial-Time Weighted $q$-Expansion and Reducible-Pair Search in $(A, B)$

This module builds executable polynomial-time algorithms for:
- **Lemma 6**: `findWeightedQExpansion`, reducing weighted $q$-expansion search on
  a bipartite graph with unary right capacities `w_b` to unweighted $q$-expansion search on the
  right-twin graph via `findQExpansionCore`;
- **Lemma 8**: `findWeightedQExpansion_of_weighted_expansion_hyp`,
  certifying that under the weighted expansion hypotheses `findWeightedQExpansion` succeeds;
- **Lemma 9**: `findReduciblePairInAB`, computing the filtered component-quotient
  graph of `(A, B)` and invoking `findWeightedQExpansion` with `q = 2ℓ - 1` to find a reducible
  pair `(X, Y)` with `X ⊆ A`, `Y ⊆ B`.

All polynomial-time certificates are proved directly against `ComputableInPolyTime` on multi-tape
Turing machines under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section WeightedQExpansionDefs

/-- Owner vertex in `0 .. nB - 1` for each right-twin copy when vertex `b` has capacity
`w_b.getD b 0`. -/
@[expose] def twinOwners (nB : ℕ) (w_b : List ℕ) : List ℕ :=
  (List.range nB).flatMap fun b => (List.range (w_b.getD b 0)).map fun _ => b

/-- Adjacency table of the right-twin graph `T_{AB}` (`nA` rows × `(twinOwners nB w_b).length`
columns). -/
@[expose] def buildRightTwinAdj (nA nB : ℕ) (adj : List (List Bool)) (w_b : List ℕ) :
    List (List Bool) :=
  let owners := twinOwners nB w_b
  (List.range nA).map fun a => owners.map fun b => (adj.getD a []).getD b false

/-- Executable **Lemma 6**: find nonempty `X ⊆ {0, ..., nA - 1}` and
`Y ⊆ {0, ..., nB - 1}` with `N(Y) ⊆ X` and a weighted $q$-expansion in the bipartite graph
represented by `adj` and unary capacities `w_b`. -/
@[expose] def findWeightedQExpansion (q nA nB : ℕ) (adj : List (List Bool)) (w_b : List ℕ) :
    Option (List ℕ × List ℕ) :=
  let owners := twinOwners nB w_b
  let tadj := buildRightTwinAdj nA nB adj w_b
  (findQExpansionCore q nA owners.length tadj).map fun p =>
    (p.1, (List.range nB).filter fun b => p.2.any fun t => decide (owners.getD t 0 = b))

theorem findWeightedQExpansion_eq (q nA nB : ℕ) (adj : List (List Bool)) (w_b : List ℕ) :
    findWeightedQExpansion q nA nB adj w_b =
      (findQExpansionCore q nA (twinOwners nB w_b).length
        (buildRightTwinAdj nA nB adj w_b)).map fun p =>
        (p.1, (List.range nB).filter fun b =>
          p.2.any fun t => decide ((twinOwners nB w_b).getD t 0 = b)) := rfl

theorem mem_twinOwners_lt {nB : ℕ} {w_b : List ℕ} {x : ℕ} (hx : x ∈ twinOwners nB w_b) :
    x < nB := by
  simp only [twinOwners, List.mem_flatMap, List.mem_range, List.mem_map] at hx
  obtain ⟨b, hb, _, _, rfl⟩ := hx
  exact hb

theorem getD_buildRightTwinAdj {nA nB : ℕ} {adj : List (List Bool)} {w_b : List ℕ} {a t : ℕ}
    (ha : a < nA) (ht : t < (twinOwners nB w_b).length) :
    ((buildRightTwinAdj nA nB adj w_b).getD a []).getD t false =
      (adj.getD a []).getD ((twinOwners nB w_b).getD t 0) false := by
  have ha' : a < (buildRightTwinAdj nA nB adj w_b).length := by simp [buildRightTwinAdj, ha]
  rw [List.getD_eq_getElem _ _ ha']
  simp only [buildRightTwinAdj, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ht), List.getElem_map,
    ← List.getD_eq_getElem (twinOwners nB w_b) 0 ht]

end WeightedQExpansionDefs

section WeightedQExpansionCorrectness

/-- Prefix sum of the first `k` capacities in `w_b`. -/
private def twinPrefixSum (w_b : List ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map fun b => w_b.getD b 0).sum

private theorem twinPrefixSum_zero (w_b : List ℕ) : twinPrefixSum w_b 0 = 0 := rfl

private theorem twinPrefixSum_succ (w_b : List ℕ) (k : ℕ) :
    twinPrefixSum w_b (k + 1) = twinPrefixSum w_b k + w_b.getD k 0 := by
  simp [twinPrefixSum, List.range_succ]

private theorem twinPrefixSum_mono (w_b : List ℕ) {a b : ℕ} (h : a ≤ b) :
    twinPrefixSum w_b a ≤ twinPrefixSum w_b b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, twinPrefixSum_succ]
    omega

private theorem twinOwners_zero (w_b : List ℕ) : twinOwners 0 w_b = [] := rfl

theorem twinOwners_succ (nB : ℕ) (w_b : List ℕ) :
    twinOwners (nB + 1) w_b =
      twinOwners nB w_b ++ (List.range (w_b.getD nB 0)).map fun _ => nB := by
  simp [twinOwners, List.range_succ, List.flatMap_append]

private theorem length_twinOwners (nB : ℕ) (w_b : List ℕ) :
    (twinOwners nB w_b).length = twinPrefixSum w_b nB := by
  induction nB with
  | zero => rfl
  | succ n ih =>
    rw [twinOwners_succ, List.length_append, List.length_map, List.length_range, ih,
      twinPrefixSum_succ]

private theorem twinPrefixSum_eq_fin_sum (nB : ℕ) (w_b : List ℕ) :
    twinPrefixSum w_b nB = ∑ b : Fin nB, w_b.getD b.1 0 := by
  induction nB with
  | zero => simp [twinPrefixSum]
  | succ n ih =>
    rw [twinPrefixSum_succ, ih, Fin.sum_univ_castSucc]
    rfl

private theorem getElem_twinOwners (nB : ℕ) (w_b : List ℕ) {b i : ℕ}
    (hb : b < nB) (hi : i < w_b.getD b 0)
    (hlt : twinPrefixSum w_b b + i < (twinOwners nB w_b).length) :
    (twinOwners nB w_b)[twinPrefixSum w_b b + i]'hlt = b := by
  induction nB with
  | zero => omega
  | succ n ih =>
    by_cases hbn : b < n
    · have hlt' : twinPrefixSum w_b b + i < (twinOwners n w_b).length := by
        rw [length_twinOwners]
        have h1 : twinPrefixSum w_b (b + 1) ≤ twinPrefixSum w_b n := twinPrefixSum_mono w_b hbn
        rw [twinPrefixSum_succ] at h1
        omega
      have hsub := ih hbn hlt'
      simp only [twinOwners_succ]
      rw [List.getElem_append_left hlt']
      exact hsub
    · have hbeq : b = n := by omega
      subst hbeq
      have hge : (twinOwners b w_b).length ≤ twinPrefixSum w_b b + i := by
        rw [length_twinOwners]; omega
      simp only [twinOwners_succ]
      rw [List.getElem_append_right hge]
      simp

/-- Canonical bijection between right-twin indices `Fin (twinOwners nB w_b).length` and the
mathematical right-twin vertex type `Σ b : Fin nB, Fin (w_b.getD b.1 0)`. -/
private noncomputable def twinOwnersEquiv (nB : ℕ) (w_b : List ℕ) :
    (Σ b : Fin nB, Fin (w_b.getD b.1 0)) ≃ Fin (twinOwners nB w_b).length := by
  let f : (Σ b : Fin nB, Fin (w_b.getD b.1 0)) → Fin (twinOwners nB w_b).length := fun p =>
    ⟨twinPrefixSum w_b p.1.1 + p.2.1, by
      rw [length_twinOwners]
      have h1 : twinPrefixSum w_b (p.1.1 + 1) ≤ twinPrefixSum w_b nB :=
        twinPrefixSum_mono w_b p.1.isLt
      rw [twinPrefixSum_succ] at h1
      have h2 := p.2.isLt
      omega⟩
  have hfinj : Function.Injective f := by
    rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
    have hval : twinPrefixSum w_b b₁.1 + i₁.1 = twinPrefixSum w_b b₂.1 + i₂.1 :=
      congrArg Fin.val heq
    have hb : b₁ = b₂ := by
      rcases lt_trichotomy b₁.1 b₂.1 with hlt | heqb | hgt
      · have h1 := twinPrefixSum_mono w_b hlt
        rw [twinPrefixSum_succ] at h1
        have := i₁.isLt; omega
      · exact Fin.ext heqb
      · have h1 := twinPrefixSum_mono w_b hgt
        rw [twinPrefixSum_succ] at h1
        have := i₂.isLt; omega
    subst hb
    have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hi
    rfl
  have hcard : Fintype.card (Σ b : Fin nB, Fin (w_b.getD b.1 0)) =
      Fintype.card (Fin (twinOwners nB w_b).length) := by
    rw [Fintype.card_sigma, Fintype.card_fin, length_twinOwners, twinPrefixSum_eq_fin_sum]
    simp
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩)

private theorem twinOwners_getD_equiv (nB : ℕ) (w_b : List ℕ)
    (p : Σ b : Fin nB, Fin (w_b.getD b.1 0)) :
    (twinOwners nB w_b).getD (twinOwnersEquiv nB w_b p).1 0 = p.1.1 := by
  have hlt : (twinOwnersEquiv nB w_b p).1 < (twinOwners nB w_b).length :=
    (twinOwnersEquiv nB w_b p).isLt
  rw [List.getD_eq_getElem _ _ hlt]
  exact getElem_twinOwners nB w_b p.1.isLt p.2.isLt hlt

private theorem twinOwners_getD_symm (nB : ℕ) (w_b : List ℕ)
    (t : Fin (twinOwners nB w_b).length) :
    (twinOwners nB w_b).getD t.1 0 = ((twinOwnersEquiv nB w_b).symm t).1.1 := by
  have h := twinOwners_getD_equiv nB w_b ((twinOwnersEquiv nB w_b).symm t)
  simpa using h

private theorem buildRightTwinAdj_adj_iff (nA nB : ℕ) (adj : List (List Bool)) (w_b : List ℕ)
    (a : Fin nA) (t : Fin (twinOwners nB w_b).length) :
    (bipGraphOfAdj nA (twinOwners nB w_b).length (buildRightTwinAdj nA nB adj w_b)).Adj
      (.inl a) (.inr t) ↔
    (twinGraph (bipGraphOfAdj nA nB adj) (fun b : Fin nB => w_b.getD b.1 0)).Adj
      (.inl a) (.inr ((twinOwnersEquiv nB w_b).symm t)) := by
  rw [bipGraphOfAdj_adj_inl_inr, twinGraph_adj_inl_inr, bipGraphOfAdj_adj_inl_inr,
    getD_buildRightTwinAdj a.isLt t.isLt, twinOwners_getD_symm]

/-- Soundness of `findWeightedQExpansion` (**Lemma 6 `\label{qexp}`**): if `1 ≤ q` and
`findWeightedQExpansion q nA nB adj w_b = some (X, Y)`, then `(X, Y)` is a nonempty closed
weighted $q$-expansion pair in `bipGraphOfAdj nA nB adj` with capacities `w_b`. -/
theorem findWeightedQExpansion_sound {q nA nB : ℕ} (hq : 1 ≤ q)
    {adj : List (List Bool)} {w_b : List ℕ} {X Y : List ℕ}
    (h : findWeightedQExpansion q nA nB adj w_b = some (X, Y)) :
    X.Nodup ∧ (∀ a ∈ X, a < nA) ∧ X.length > 0 ∧
    Y.Nodup ∧ (∀ b ∈ Y, b < nB) ∧ Y.length > 0 ∧
    leftNeighbors (bipGraphOfAdj nA nB adj) (Finset.univ.filter fun b : Fin nB => b.1 ∈ Y) ⊆
      (Finset.univ.filter fun a : Fin nA => a.1 ∈ X) ∧
    ∃ f, IsWeightedQExpansion
      (bipartiteRestrict (bipGraphOfAdj nA nB adj)
        (Finset.univ.filter fun a : Fin nA => a.1 ∈ X)
        (Finset.univ.filter fun b : Fin nB => b.1 ∈ Y))
      (fun y => w_b.getD y.1.1 0) q f := by
  classical
  unfold findWeightedQExpansion at h
  cases hcore : findQExpansionCore q nA (twinOwners nB w_b).length
      (buildRightTwinAdj nA nB adj w_b) with
  | none => simp [hcore] at h
  | some p =>
    simp only [hcore, Option.map_some, Option.some.injEq] at h
    rcases p with ⟨X₀, Yt⟩
    obtain ⟨hXeq, hYeq⟩ := Prod.mk.inj h
    subst hXeq
    obtain ⟨hXnodup, hXlt, hXpos, hYtnodup, hYtlt, hYtpos, hclosedT, hexpT⟩ :=
      findQExpansionCore_sound hq hcore
    let e := twinOwnersEquiv nB w_b
    let Xfin : Finset (Fin nA) := Finset.univ.filter fun a => a.1 ∈ X₀
    let Ytfin : Finset (Fin (twinOwners nB w_b).length) := Finset.univ.filter fun t => t.1 ∈ Yt
    let Y' : Finset (Σ b : Fin nB, Fin (w_b.getD b.1 0)) := Ytfin.image e.symm
    let Yfin : Finset (Fin nB) := Finset.univ.filter fun b => b.1 ∈ Y
    have hYnodup : Y.Nodup := hYeq ▸ List.nodup_range.filter _
    have hYlt : ∀ b ∈ Y, b < nB := fun b hb => by
      rw [← hYeq] at hb; exact List.mem_range.mp (List.mem_filter.mp hb).1
    have hYfin_eq : Yfin = Y'.image Sigma.fst := by
      ext b
      simp only [Yfin, Y', Ytfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [← hYeq, List.mem_filter, List.mem_range, List.any_eq_true]
      constructor
      · rintro ⟨_, t, htYt, htb⟩
        simp only [decide_eq_true_eq] at htb
        have htlt : t < (twinOwners nB w_b).length := hYtlt t htYt
        refine ⟨e.symm ⟨t, htlt⟩, ⟨⟨t, htlt⟩, htYt, rfl⟩, ?_⟩
        exact Fin.ext ((twinOwners_getD_symm nB w_b ⟨t, htlt⟩).symm.trans htb)
      · rintro ⟨p, ⟨t, htYt, rfl⟩, rfl⟩
        exact ⟨(e.symm t).1.isLt, t.1, htYt,
          decide_eq_true (twinOwners_getD_symm nB w_b t)⟩
    have hYtfin_ne : Ytfin.Nonempty := by
      obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos hYtpos
      exact ⟨⟨t, hYtlt t ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
    have hYpos : Y.length > 0 := by
      obtain ⟨p, hp⟩ := hYtfin_ne.image e.symm
      have hb : p.1 ∈ Yfin := hYfin_eq ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hmem : p.1.1 ∈ Y := (Finset.mem_filter.mp hb).2
      exact List.length_pos_of_mem hmem
    have hclosed : leftNeighbors (bipGraphOfAdj nA nB adj) Yfin ⊆ Xfin := by
      intro a ha
      obtain ⟨b, hbYfin, hadj⟩ := mem_leftNeighbors.mp ha
      rw [hYfin_eq] at hbYfin
      obtain ⟨p, hpY', rfl⟩ := Finset.mem_image.mp hbYfin
      obtain ⟨t, htYtfin, rfl⟩ := Finset.mem_image.mp hpY'
      have hadjT : (bipGraphOfAdj nA (twinOwners nB w_b).length
          (buildRightTwinAdj nA nB adj w_b)).Adj (.inl a) (.inr t) :=
        (buildRightTwinAdj_adj_iff nA nB adj w_b a t).mpr hadj
      exact hclosedT (mem_leftNeighbors.mpr ⟨t, htYtfin, hadjT⟩)
    refine ⟨hXnodup, hXlt, hXpos, hYnodup, hYlt, hYpos, hclosed, ?_⟩
    rw [exists_weightedQExpansion_iff_twinGraph_hasQExpansion]
    obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hexpT
    let liftT : Ytfin ↪ (Σ y : Yfin, Fin (w_b.getD y.1.1 0)) :=
      ⟨fun t =>
        ⟨⟨(e.symm t.1).1, hYfin_eq ▸ Finset.mem_image.mpr
          ⟨e.symm t.1, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩, rfl⟩⟩, (e.symm t.1).2⟩, by
        rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
        have hfst : (e.symm t₁).1 = (e.symm t₂).1 := congrArg (fun q => q.1.1) heq
        have hsnd : HEq (e.symm t₁).2 (e.symm t₂).2 := (Sigma.mk.inj_iff.mp heq).2
        exact Subtype.ext (e.symm.injective (Sigma.ext hfst hsnd))⟩
    rw [hasQExpansion_iff]
    refine ⟨fun x => (V x).map liftT, ?_, ?_, ?_⟩
    · intro x r hr
      obtain ⟨t, htV, rfl⟩ := Finset.mem_map.mp hr
      have hadj := hVadj x t htV
      rw [bipartiteRestrict_adj_inl_inr] at hadj
      have hadj' := (buildRightTwinAdj_adj_iff nA nB adj w_b x.1 t.1).mp hadj
      exact hadj'
    · intro x
      rw [Finset.card_map]
      exact hVcard x
    · intro x₁ x₂ hne
      rw [Finset.disjoint_left]
      intro r h1 h2
      obtain ⟨t₁, ht₁, h1eq⟩ := Finset.mem_map.mp h1
      obtain ⟨t₂, ht₂, h2eq⟩ := Finset.mem_map.mp h2
      have ht12 : t₁ = t₂ := liftT.injective (h1eq.trans h2eq.symm)
      exact Finset.disjoint_left.mp (hVdisj hne) ht₁ (ht12 ▸ ht₂)

/-- Completeness of `findWeightedQExpansion` (**Lemma 6 `\label{qexp}`**): if `1 ≤ q` and there
exists any nonempty closed weighted $q$-expansion pair `(X₀, Y₀)` in `bipGraphOfAdj nA nB adj`
with capacities `w_b`, then `findWeightedQExpansion` returns `some (X, Y)`. -/
theorem findWeightedQExpansion_complete {q nA nB : ℕ} (hq : 1 ≤ q)
    {adj : List (List Bool)} {w_b : List ℕ}
    {X₀ : Finset (Fin nA)} {Y₀ : Finset (Fin nB)}
    (hX₀ : X₀.Nonempty) (hY₀ : Y₀.Nonempty)
    (hclosed : leftNeighbors (bipGraphOfAdj nA nB adj) Y₀ ⊆ X₀)
    (hexp : ∃ f, IsWeightedQExpansion
      (bipartiteRestrict (bipGraphOfAdj nA nB adj) X₀ Y₀) (fun y => w_b.getD y.1.1 0) q f) :
    ∃ X Y, findWeightedQExpansion q nA nB adj w_b = some (X, Y) := by
  classical
  let G := bipGraphOfAdj nA nB adj
  let wb : Fin nB → ℕ := fun b => w_b.getD b.1 0
  obtain ⟨X₁, Y₁, hX₁ne, hY₁ne, hclosed₁, hexp₁⟩ :=
    (exists_weightedQExpansion_pair_iff_twinGraph G wb hq).mp ⟨X₀, Y₀, hX₀, hY₀, hclosed, hexp⟩
  let e := twinOwnersEquiv nB w_b
  let Yt : Finset (Fin (twinOwners nB w_b).length) := Y₁.image e
  have hclosedT : leftNeighbors
      (bipGraphOfAdj nA (twinOwners nB w_b).length (buildRightTwinAdj nA nB adj w_b)) Yt ⊆ X₁ := by
    intro a ha
    obtain ⟨t, htYt, hadj⟩ := mem_leftNeighbors.mp ha
    obtain ⟨p, hpY₁, rfl⟩ := Finset.mem_image.mp htYt
    have hadj' := (buildRightTwinAdj_adj_iff nA nB adj w_b a (e p)).mp hadj
    rw [Equiv.symm_apply_apply] at hadj'
    exact hclosed₁ (mem_leftNeighbors.mpr ⟨p, hpY₁, hadj'⟩)
  have hexpT : HasQExpansion (bipartiteRestrict
      (bipGraphOfAdj nA (twinOwners nB w_b).length (buildRightTwinAdj nA nB adj w_b)) X₁ Yt) q := by
    obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hexp₁
    let liftE : Y₁ ↪ Yt :=
      ⟨fun p => ⟨e p.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩,
        fun p₁ p₂ h => Subtype.ext (e.injective (congrArg Subtype.val h))⟩
    rw [hasQExpansion_iff]
    refine ⟨fun x => (V x).map liftE, ?_, ?_, ?_⟩
    · intro x t ht
      obtain ⟨p, hpV, rfl⟩ := Finset.mem_map.mp ht
      have hadj := hVadj x p hpV
      rw [bipartiteRestrict_adj_inl_inr] at hadj ⊢
      exact (buildRightTwinAdj_adj_iff nA nB adj w_b x.1 (e p.1)).mpr
        (by rw [Equiv.symm_apply_apply]; exact hadj)
    · intro x; rw [Finset.card_map]; exact hVcard x
    · intro x₁ x₂ hne
      rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨p₁, hp₁, h1eq⟩ := Finset.mem_map.mp h1
      obtain ⟨p₂, hp₂, h2eq⟩ := Finset.mem_map.mp h2
      exact Finset.disjoint_left.mp (hVdisj hne) hp₁
        ((liftE.injective (h1eq.trans h2eq.symm)) ▸ hp₂)
  obtain ⟨⟨X, Y'⟩, hcore⟩ := Option.ne_none_iff_exists'.mp
    (findQExpansionCore_complete hq hX₁ne hclosedT hexpT)
  exact ⟨X, (List.range nB).filter fun b =>
      Y'.any fun t => decide ((twinOwners nB w_b).getD t 0 = b),
    by rw [findWeightedQExpansion, hcore]; rfl⟩

/-- Executable **Lemma 8 (Weighted Expansion Lemma)**: under the weighted
expansion hypotheses, `findWeightedQExpansion (q + W - 1) nA nB adj w_b` succeeds and returns a
nonempty closed pair `(X, Y)` admitting an unsplitting `W`-strict weighted `q`-expansion. -/
theorem findWeightedQExpansion_of_weighted_expansion_hyp {q W nA nB : ℕ}
    (hq : 1 ≤ q) (hWpos : 1 ≤ W) (hnA : 1 ≤ nA)
    {adj : List (List Bool)} {w_b : List ℕ}
    (hw_range : ∀ b : Fin nB, 1 ≤ w_b.getD b.1 0 ∧ w_b.getD b.1 0 ≤ W)
    (hsum : (q + W - 1) * nA ≤ ∑ b : Fin nB, w_b.getD b.1 0)
    (hnoiso : NoRightIsolated (bipGraphOfAdj nA nB adj)) :
    ∃ X Y,
      findWeightedQExpansion (q + W - 1) nA nB adj w_b = some (X, Y) ∧
      X.Nodup ∧ (∀ a ∈ X, a < nA) ∧ X.length > 0 ∧
      Y.Nodup ∧ (∀ b ∈ Y, b < nB) ∧ Y.length > 0 ∧
      leftNeighbors (bipGraphOfAdj nA nB adj) (Finset.univ.filter fun b : Fin nB => b.1 ∈ Y) ⊆
        (Finset.univ.filter fun a : Fin nA => a.1 ∈ X) ∧
      ∃ h, IsUnsplitting h ∧
        IsWStrictWeightedQExpansion
          (bipartiteRestrict (bipGraphOfAdj nA nB adj)
            (Finset.univ.filter fun a : Fin nA => a.1 ∈ X)
            (Finset.univ.filter fun b : Fin nB => b.1 ∈ Y))
          (fun y => w_b.getD y.1.1 0) W q h := by
  let q' := q + W - 1
  have hq' : 1 ≤ q' := by omega
  have hA : Nonempty (Fin nA) := ⟨⟨0, hnA⟩⟩
  have hcardB' : q' * Fintype.card (Fin nA) ≤
      Fintype.card (Σ b : Fin nB, Fin (w_b.getD b.1 0)) := by
    simpa [q', Fintype.card_sigma, Fintype.card_fin] using hsum
  have hnoiso' : NoRightIsolated
      (twinGraph (bipGraphOfAdj nA nB adj) (fun b : Fin nB => w_b.getD b.1 0)) := by
    rw [noRightIsolated_iff]
    rintro ⟨b, _⟩
    exact noRightIsolated_iff.mp hnoiso b
  obtain ⟨X₀, Y₀', hX₀ne, hY₀'ne, hclosed₀', hexp₀'⟩ :=
    expansion_lemma (twinGraph (bipGraphOfAdj nA nB adj) (fun b : Fin nB => w_b.getD b.1 0))
      hq' hA hcardB' hnoiso'
  obtain ⟨X₁, Y₁, hX₁ne, hY₁ne, hclosed₁, hexp₁⟩ :=
    (exists_weightedQExpansion_pair_iff_twinGraph
      (bipGraphOfAdj nA nB adj) (fun b : Fin nB => w_b.getD b.1 0) hq').mpr
      ⟨X₀, Y₀', hX₀ne, hY₀'ne, hclosed₀', hexp₀'⟩
  obtain ⟨X, Y, hfind⟩ := findWeightedQExpansion_complete hq' hX₁ne hY₁ne hclosed₁ hexp₁
  obtain ⟨hXn, hXlt, hXpos, hYn, hYlt, hYpos, hclosed, f, hf⟩ :=
    findWeightedQExpansion_sound hq' hfind
  have hXne : Nonempty (Finset.univ.filter fun a : Fin nA => a.1 ∈ X) := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos hXpos
    exact ⟨⟨⟨a, hXlt a ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩⟩
  obtain ⟨h, hunspl, hstrict⟩ :=
    exists_wStrict_unsplitting_of_weightedQExpansion (W := W) (q := q') hXne
      (fun y : (Finset.univ.filter fun b : Fin nB => b.1 ∈ Y) => (hw_range y.1).2) (by omega) hf
  have hqeq : q' - (W - 1) = q := by omega
  rw [hqeq] at hstrict
  exact ⟨X, Y, hfind, hXn, hXlt, hXpos, hYn, hYlt, hYpos, hclosed, h, hunspl, hstrict⟩

end WeightedQExpansionCorrectness

section WeightedQExpansionPolyTime

attribute [local irreducible] encNat encUnary encList encPair encBool encOption

private abbrev WExpIn := ℕ × ℕ × ℕ × List (List Bool) × List ℕ

private abbrev encWExpIn : WExpIn ↪ List Bool :=
  encPair encUnary
    (encPair encUnary (encPair encUnary (encPair (encList (encList encBool)) (encList encUnary))))

theorem poly_twinOwners :
    ComputableInPolyTime (fun p : ℕ × List ℕ => twinOwners p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
  let encIn := encPair encUnary (encList encUnary)
  refine flatMapWithInput (unary_range' (fst _ _)) ?_
  let enc1 := encPair encIn encUnary
  have hwb1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ => x.1.2) enc1 (encList encUnary) :=
    poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hcnt : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ => x.1.2.getD x.2 0) enc1 encUnary :=
    listGetDWithInput hwb1 (snd _ _) 0
  exact mapWithInput (f := fun (x : (ℕ × List ℕ) × ℕ) (_ : ℕ) => x.2) (unary_range' hcnt)
    (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl)

theorem poly_buildRightTwinAdj :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List Bool) × List ℕ => buildRightTwinAdj p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair (encList (encList encBool)) (encList encUnary))))
      (encList (encList encBool)) := by
  let InTy := ℕ × ℕ × List (List Bool) × List ℕ
  let encIn :=
    encPair encUnary (encPair encUnary (encPair (encList (encList encBool)) (encList encUnary)))
  have hnA : ComputableInPolyTime (fun p : InTy => p.1) encIn encUnary := fst _ _
  have hnB : ComputableInPolyTime (fun p : InTy => p.2.1) encIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hadj : ComputableInPolyTime (fun p : InTy => p.2.2.1) encIn (encList (encList encBool)) :=
    poly_of_fun_eq ((fst _ _).comp ((snd _ _).comp (snd _ _))) fun _ => rfl
  have hwb : ComputableInPolyTime (fun p : InTy => p.2.2.2) encIn (encList encUnary) :=
    poly_of_fun_eq ((snd _ _).comp ((snd _ _).comp (snd _ _))) fun _ => rfl
  have howners : ComputableInPolyTime (fun p : InTy => twinOwners p.2.1 p.2.2.2)
      encIn (encList encUnary) :=
    poly_of_fun_eq (poly_twinOwners.comp (hnB.prod hwb)) fun _ => by simp only [Function.comp_apply]
  refine mapWithInput (unary_range' hnA) ?_
  let enc1 := encPair encIn encUnary
  have howners1 : ComputableInPolyTime (fun x : InTy × ℕ => twinOwners x.1.2.1 x.1.2.2.2)
      enc1 (encList encUnary) := poly_of_fun_eq (howners.comp (fst _ _)) fun _ => rfl
  refine mapWithInput howners1 ?_
  let enc2 := encPair enc1 encUnary
  have hadj2 : ComputableInPolyTime (fun y : (InTy × ℕ) × ℕ => y.1.1.2.2.1)
      enc2 (encList (encList encBool)) :=
    poly_of_fun_eq (hadj.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have ha2 : ComputableInPolyTime (fun y : (InTy × ℕ) × ℕ => y.1.2) enc2 encUnary :=
    poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  exact listGetDWithInput (listGetDWithInput hadj2 ha2 []) (snd _ _) false

/-- **Polynomial-time certificate for Lemmas 6 and 8**:
`findWeightedQExpansion` is computable in polynomial time with unary `q, nA, nB, w_b`. -/
theorem computableInPolyTime_findWeightedQExpansion :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List Bool) × List ℕ =>
        findWeightedQExpansion p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary
        (encPair encUnary
          (encPair encUnary (encPair (encList (encList encBool)) (encList encUnary)))))
      (encOption (encPair (encList encUnary) (encList encUnary))) := by
  have hq : ComputableInPolyTime (fun p : WExpIn => p.1) encWExpIn encUnary := fst _ _
  have hnA : ComputableInPolyTime (fun p : WExpIn => p.2.1) encWExpIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hnB : ComputableInPolyTime (fun p : WExpIn => p.2.2.1) encWExpIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp ((snd _ _).comp (snd _ _))) fun _ => rfl
  have hadj : ComputableInPolyTime (fun p : WExpIn => p.2.2.2.1)
      encWExpIn (encList (encList encBool)) :=
    poly_of_fun_eq ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))) fun _ => rfl
  have hwb : ComputableInPolyTime (fun p : WExpIn => p.2.2.2.2) encWExpIn (encList encUnary) :=
    poly_of_fun_eq ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))) fun _ => rfl
  have howners : ComputableInPolyTime (fun p : WExpIn => twinOwners p.2.2.1 p.2.2.2.2)
      encWExpIn (encList encUnary) :=
    poly_of_fun_eq (poly_twinOwners.comp (hnB.prod hwb)) fun _ => by simp only [Function.comp_apply]
  have hownersLen : ComputableInPolyTime (fun p : WExpIn => (twinOwners p.2.2.1 p.2.2.2.2).length)
      encWExpIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp howners)
      fun _ => by simp only [Function.comp_apply]
  have htadj : ComputableInPolyTime
      (fun p : WExpIn => buildRightTwinAdj p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encWExpIn (encList (encList encBool)) :=
    poly_of_fun_eq (poly_buildRightTwinAdj.comp (hnA.prod (hnB.prod (hadj.prod hwb))))
      fun _ => by simp only [Function.comp_apply]
  have hcore : ComputableInPolyTime
      (fun p : WExpIn =>
        findQExpansionCore p.1 p.2.1 (twinOwners p.2.2.1 p.2.2.2.2).length
          (buildRightTwinAdj p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
      encWExpIn (encOption (encPair (encList encUnary) (encList encUnary))) :=
    poly_of_fun_eq
      (computableInPolyTime_findQExpansionCore.comp (hq.prod (hnA.prod (hownersLen.prod htadj))))
      fun _ => by simp only [Function.comp_apply]
  let encSt := encPair (encList encUnary) (encList encUnary)
  refine poly_of_fun_eq (optionMapWithInput hcore ?_) fun p => by
    unfold findWeightedQExpansion; rfl
  let enc1 := encPair encWExpIn encSt
  have hX : ComputableInPolyTime (fun x : WExpIn × List ℕ × List ℕ => x.2.1)
      enc1 (encList encUnary) := poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hY' : ComputableInPolyTime (fun x : WExpIn × List ℕ × List ℕ => x.2.2)
      enc1 (encList encUnary) := poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
  have hnB1 : ComputableInPolyTime (fun x : WExpIn × List ℕ × List ℕ => x.1.2.2.1)
      enc1 encUnary := poly_of_fun_eq (hnB.comp (fst _ _)) fun _ => rfl
  have howners1 : ComputableInPolyTime
      (fun x : WExpIn × List ℕ × List ℕ => twinOwners x.1.2.2.1 x.1.2.2.2.2)
      enc1 (encList encUnary) := poly_of_fun_eq (howners.comp (fst _ _)) fun _ => rfl
  have hY : ComputableInPolyTime
      (fun x : WExpIn × List ℕ × List ℕ =>
        (List.range x.1.2.2.1).filter fun b =>
          x.2.2.any fun t => decide ((twinOwners x.1.2.2.1 x.1.2.2.2.2).getD t 0 = b))
      enc1 (encList encUnary) := by
    refine filterWithInput (unary_range' hnB1) ?_
    let enc2 := encPair enc1 encUnary
    have hY'2 : ComputableInPolyTime (fun y : (WExpIn × List ℕ × List ℕ) × ℕ => y.1.2.2)
        enc2 (encList encUnary) := poly_of_fun_eq (hY'.comp (fst _ _)) fun _ => rfl
    refine anyWithInput hY'2 ?_
    let enc3 := encPair enc2 encUnary
    have howners3 : ComputableInPolyTime
        (fun z : ((WExpIn × List ℕ × List ℕ) × ℕ) × ℕ => twinOwners z.1.1.1.2.2.1 z.1.1.1.2.2.2.2)
        enc3 (encList encUnary) :=
      poly_of_fun_eq (howners1.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hb3 : ComputableInPolyTime (fun z : ((WExpIn × List ℕ × List ℕ) × ℕ) × ℕ => z.1.2)
        enc3 encUnary := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
    exact unary_eq' (listGetDWithInput howners3 (snd _ _) 0) hb3
  exact hX.prod hY

end WeightedQExpansionPolyTime

section ReduciblePairInABDefs

/-- Canonical representative indices in `0 .. B.length - 1` for connected components of `G[B]`:
each `i` is the smallest index in `B` belonging to its connected component. -/
@[expose] def compReps (G : Graph) (B : List ℕ) : List ℕ :=
  (List.range B.length).filter fun i =>
    !((List.range i).any fun j =>
      (reachIn G B (B.getD i 0)).any fun w => decide (w = B.getD j 0))

/-- Good component representatives of `G[B]` relative to `A`: those components of size `≤ ℓ`
whose open neighborhood in `G` is contained in `A`. -/
@[expose] def goodCompReps (ℓ : ℕ) (G : Graph) (A B : List ℕ) : List ℕ :=
  (compReps G B).filter fun i =>
    let C := reachIn G B (B.getD i 0)
    decide (C.length ≤ ℓ) &&
      G.distinctVertices.all fun u =>
        !(C.any fun v => G.adjBool u v) ||
          C.any (fun w => decide (w = u)) ||
          A.any (fun a => decide (a = u))

/-- Bipartite adjacency table between `A` and `goodCompReps ℓ G A B`. -/
@[expose] def quotAdj (ℓ : ℕ) (G : Graph) (A B : List ℕ) : List (List Bool) :=
  let reps := goodCompReps ℓ G A B
  A.map fun a => reps.map fun i => (reachIn G B (B.getD i 0)).any fun v => G.adjBool a v

/-- Component weights (sizes) for `goodCompReps ℓ G A B`. -/
@[expose] def quotWeights (ℓ : ℕ) (G : Graph) (A B : List ℕ) : List ℕ :=
  (goodCompReps ℓ G A B).map fun i => (reachIn G B (B.getD i 0)).length

/-- Executable **Lemma 9**: given disjoint vertex lists `A, B` of `G`, search
for a reducible pair `(X, Y)` with `X ⊆ A` and `Y ⊆ B`. -/
@[expose] def findReduciblePairInAB (ℓ : ℕ) (G : Graph) (A B : List ℕ) :
    Option (List ℕ × List ℕ) :=
  let reps := goodCompReps ℓ G A B
  let adj := quotAdj ℓ G A B
  let w_b := quotWeights ℓ G A B
  (findWeightedQExpansion (2 * ℓ - 1) A.length reps.length adj w_b).map fun p =>
    (p.1.map fun idx => A.getD idx 0,
      B.filter fun b =>
        p.2.any fun rIdx =>
          (reachIn G B (B.getD (reps.getD rIdx 0) 0)).any fun w => decide (w = b))

end ReduciblePairInABDefs

section ReduciblePairInABCorrectness

private theorem reachIn_finset_eq_compVertices {G : Graph} {B : List ℕ}
    (hB_sub : ∀ b ∈ B, b ∈ G.vertices) {u : ℕ} (hu : u ∈ B) :
    finsetOfList G (reachIn G B u) =
      compVertices G.induced (finsetOfList G B : Set {x // x ∈ G.vertices})
        ((G.induced.induce (finsetOfList G B : Set {x // x ∈ G.vertices})).connectedComponentMk
          ⟨⟨u, hB_sub u hu⟩, mem_finsetOfList.mpr hu⟩) := by
  let Bfin := finsetOfList G B
  let hom1 : (G.toSimpleGraph.induce {x | x ∈ B}) →g
      (G.induced.induce (Bfin : Set {x // x ∈ G.vertices})) :=
    ⟨fun x => ⟨⟨x.1, hB_sub x.1 x.2⟩, mem_finsetOfList.mpr x.2⟩, fun h => h⟩
  let hom2 : (G.induced.induce (Bfin : Set {x // x ∈ G.vertices})) →g
      (G.toSimpleGraph.induce {x | x ∈ B}) :=
    ⟨fun x => ⟨x.1.1, mem_finsetOfList.mp x.2⟩, fun h => h⟩
  ext v
  rw [mem_finsetOfList, mem_reachIn_iff hu, mem_compVertices]
  constructor
  · rintro ⟨hvB, hreach⟩
    refine ⟨mem_finsetOfList.mpr hvB, ?_⟩
    exact SimpleGraph.ConnectedComponent.sound (hreach.symm.map hom1)
  · rintro ⟨hvBfin, hceq⟩
    have hvB : v.1 ∈ B := mem_finsetOfList.mp hvBfin
    have hreach := (SimpleGraph.ConnectedComponent.exact hceq.symm).map hom2
    exact ⟨hvB, hreach⟩

private theorem length_reachIn_eq_componentWeight {G : Graph} {B : List ℕ}
    (hB_nodup : B.Nodup) (hB_sub : ∀ b ∈ B, b ∈ G.vertices) {u : ℕ} (hu : u ∈ B) :
    (reachIn G B u).length =
      componentWeight G.induced (finsetOfList G B)
        ((G.induced.induce (finsetOfList G B : Set {x // x ∈ G.vertices})).connectedComponentMk
          ⟨⟨u, hB_sub u hu⟩, mem_finsetOfList.mpr hu⟩) := by
  rw [componentWeight_eq, ← compVertices_card_eq_ncard, ← reachIn_finset_eq_compVertices hB_sub hu,
    card_finsetOfList (nodup_reachIn hB_nodup u) (fun v hv => hB_sub v (reachIn_subset hv))]

private theorem mem_goodCompReps_iff {ℓ : ℕ} {G : Graph} {A B : List ℕ}
    (hB_nodup : B.Nodup) (hB_sub : ∀ b ∈ B, b ∈ G.vertices) {i : ℕ} :
    i ∈ goodCompReps ℓ G A B ↔
      ∃ (hi : i < B.length),
        let u : {x // x ∈ G.vertices} := ⟨B.getD i 0, hB_sub _ (by
          rw [List.getD_eq_getElem B 0 hi]; exact List.getElem_mem hi)⟩
        let huB : u ∈ finsetOfList G B := mem_finsetOfList.mpr (by
          dsimp only [u]; rw [List.getD_eq_getElem B 0 hi]; exact List.getElem_mem hi)
        let c := (G.induced.induce
            (finsetOfList G B : Set {x // x ∈ G.vertices})).connectedComponentMk ⟨u, huB⟩
        (∀ j < i, B.getD j 0 ∉ reachIn G B (B.getD i 0)) ∧
        c ∈ goodComps G.induced ℓ (finsetOfList G A) (finsetOfList G B) := by
  classical
  have hmem_getD : ∀ {k : ℕ} (hk : k < B.length), B.getD k 0 ∈ B := fun hk => by
    rw [List.getD_eq_getElem B 0 hk]; exact List.getElem_mem hk
  unfold goodCompReps compReps
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨hi, hmin⟩, hlen, hnbrs⟩
    have huB : B.getD i 0 ∈ B := hmem_getD hi
    refine ⟨hi, fun j hj hreach => hmin j hj ⟨B.getD j 0, hreach, rfl⟩, ?_⟩
    rw [mem_goodComps]
    refine ⟨?_, ?_⟩
    · rw [← length_reachIn_eq_componentWeight hB_nodup hB_sub huB]
      exact hlen
    · intro w hw
      rw [← reachIn_finset_eq_compVertices hB_sub huB] at hw
      obtain ⟨hwnotC, v, hvC, hadj⟩ := mem_openNbrs.mp hw
      have hwdist : w.1 ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr w.2
      rcases hnbrs w.1 hwdist with (hno | ⟨u', hu'C, hu'eq⟩) | ⟨a, haA, haeq⟩
      · exact absurd ((G.adjBool_eq_true_iff _ _).mpr hadj.symm)
          (hno v.1 (mem_finsetOfList.mp hvC))
      · exact absurd (mem_finsetOfList.mpr (hu'eq ▸ hu'C)) hwnotC
      · exact mem_finsetOfList.mpr (haeq ▸ haA)
  · rintro ⟨hi, hmin, hgood⟩
    have huB : B.getD i 0 ∈ B := hmem_getD hi
    rw [mem_goodComps] at hgood
    refine ⟨⟨hi, fun j hj ⟨w, hw, hweq⟩ => hmin j hj (hweq ▸ hw)⟩, ?_, ?_⟩
    · rw [length_reachIn_eq_componentWeight hB_nodup hB_sub huB]
      exact hgood.1
    · intro u hu
      have huV : u ∈ G.vertices := Graph.mem_distinctVertices.mp hu
      by_cases huC : u ∈ reachIn G B (B.getD i 0)
      · exact Or.inl (Or.inr ⟨u, huC, rfl⟩)
      · by_cases hadj_ex : ∃ v ∈ reachIn G B (B.getD i 0), G.adjBool u v = true
        · obtain ⟨v, hvC, hadjv⟩ := hadj_ex
          have hvV : v ∈ G.vertices := hB_sub v (reachIn_subset hvC)
          have hmem_open : (⟨u, huV⟩ : {x // x ∈ G.vertices}) ∈
              openNbrs G.induced (finsetOfList G (reachIn G B (B.getD i 0))) :=
            mem_openNbrs.mpr ⟨fun hm => huC (mem_finsetOfList.mp hm), ⟨v, hvV⟩,
              mem_finsetOfList.mpr hvC, ((G.adjBool_eq_true_iff _ _).mp hadjv).symm⟩
          rw [reachIn_finset_eq_compVertices hB_sub huB] at hmem_open
          have huA : u ∈ A := mem_finsetOfList.mp (hgood.2 hmem_open)
          exact Or.inr ⟨u, huA, rfl⟩
        · push Not at hadj_ex
          exact Or.inl (Or.inl fun v hvC => hadj_ex v hvC)

/-- Bijection between `Fin (goodCompReps ℓ G A B).length` and
`goodComps G.induced ℓ (finsetOfList G A) (finsetOfList G B)`. -/
private noncomputable def goodCompRepsEquiv {ℓ : ℕ} {G : Graph} {A B : List ℕ}
    (hB_nodup : B.Nodup) (hB_sub : ∀ b ∈ B, b ∈ G.vertices) :
    Fin (goodCompReps ℓ G A B).length ≃
      goodComps G.induced ℓ (finsetOfList G A) (finsetOfList G B) := by
  classical
  have hrep_spec : ∀ r : Fin (goodCompReps ℓ G A B).length,
      (goodCompReps ℓ G A B).getD r.1 0 ∈ goodCompReps ℓ G A B := fun r => by
    rw [List.getD_eq_getElem _ _ r.isLt]; exact List.getElem_mem r.isLt
  have hmem_getD : ∀ {k : ℕ} (hk : k < B.length), B.getD k 0 ∈ B := fun hk => by
    rw [List.getD_eq_getElem B 0 hk]; exact List.getElem_mem hk
  let toComp : Fin (goodCompReps ℓ G A B).length →
      goodComps G.induced ℓ (finsetOfList G A) (finsetOfList G B) := fun r =>
    have h := (mem_goodCompReps_iff hB_nodup hB_sub).mp (hrep_spec r)
    ⟨(G.induced.induce (finsetOfList G B : Set {x // x ∈ G.vertices})).connectedComponentMk
      ⟨⟨B.getD ((goodCompReps ℓ G A B).getD r.1 0) 0, hB_sub _ (hmem_getD h.1)⟩,
        mem_finsetOfList.mpr (hmem_getD h.1)⟩, h.2.2⟩
  have hnodup_reps : (goodCompReps ℓ G A B).Nodup :=
    (List.nodup_range.filter _).filter _
  have hinj : Function.Injective toComp := by
    intro r₁ r₂ heq
    set i₁ := (goodCompReps ℓ G A B).getD r₁.1 0
    set i₂ := (goodCompReps ℓ G A B).getD r₂.1 0
    have h1 := (mem_goodCompReps_iff hB_nodup hB_sub).mp (hrep_spec r₁)
    have h2 := (mem_goodCompReps_iff hB_nodup hB_sub).mp (hrep_spec r₂)
    have hceq : (G.induced.induce (finsetOfList G B : Set _)).connectedComponentMk
        ⟨⟨B.getD i₁ 0, hB_sub _ (hmem_getD h1.1)⟩, mem_finsetOfList.mpr (hmem_getD h1.1)⟩ =
      (G.induced.induce (finsetOfList G B : Set _)).connectedComponentMk
        ⟨⟨B.getD i₂ 0, hB_sub _ (hmem_getD h2.1)⟩, mem_finsetOfList.mpr (hmem_getD h2.1)⟩ :=
      congrArg Subtype.val heq
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | hsame | hgt
      · exfalso
        have hmem : (⟨B.getD i₁ 0, hB_sub _ (hmem_getD h1.1)⟩ : {x // x ∈ G.vertices}) ∈
            finsetOfList G (reachIn G B (B.getD i₂ 0)) := by
          rw [reachIn_finset_eq_compVertices hB_sub (hmem_getD h2.1), mem_compVertices]
          exact ⟨mem_finsetOfList.mpr (hmem_getD h1.1), hceq⟩
        exact h2.2.1 i₁ hlt (mem_finsetOfList.mp hmem)
      · exact hsame
      · exfalso
        have hmem : (⟨B.getD i₂ 0, hB_sub _ (hmem_getD h2.1)⟩ : {x // x ∈ G.vertices}) ∈
            finsetOfList G (reachIn G B (B.getD i₁ 0)) := by
          rw [reachIn_finset_eq_compVertices hB_sub (hmem_getD h1.1), mem_compVertices]
          exact ⟨mem_finsetOfList.mpr (hmem_getD h2.1), hceq.symm⟩
        exact h1.2.1 i₂ hgt (mem_finsetOfList.mp hmem)
    dsimp only [i₁, i₂] at hi_eq
    rw [List.getD_eq_getElem _ _ r₁.isLt, List.getD_eq_getElem _ _ r₂.isLt] at hi_eq
    exact Fin.ext (hnodup_reps.getElem_inj_iff.mp hi_eq)
  have hsurj : Function.Surjective toComp := by
    intro c
    obtain ⟨v₀, hv₀⟩ := compVertices_nonempty G.induced (finsetOfList G B : Set _) c.1
    obtain ⟨hv₀B, hcv₀⟩ := mem_compVertices.mp hv₀
    obtain ⟨j₀, hj₀, hv₀j₀⟩ := List.getElem_of_mem (mem_finsetOfList.mp hv₀B)
    let P : ℕ → Prop := fun j => ∃ hj : j < B.length,
      (G.induced.induce (finsetOfList G B : Set _)).connectedComponentMk
        ⟨⟨B.getD j 0, hB_sub _ (hmem_getD hj)⟩, mem_finsetOfList.mpr (hmem_getD hj)⟩ = c.1
    have hexP : ∃ j, P j := ⟨j₀, hj₀, by
      have heqB : B.getD j₀ 0 = v₀.1 := (List.getD_eq_getElem B 0 hj₀).trans hv₀j₀
      have hsub : (⟨⟨B.getD j₀ 0, hB_sub _ (hmem_getD hj₀)⟩,
          mem_finsetOfList.mpr (hmem_getD hj₀)⟩ : (finsetOfList G B : Set _)) = ⟨v₀, hv₀B⟩ :=
        Subtype.ext (Subtype.ext heqB)
      rw [hsub]; exact hcv₀⟩
    let i₀ := Nat.find hexP
    obtain ⟨hi₀, hci₀⟩ := Nat.find_spec hexP
    have hi₀_good : i₀ ∈ goodCompReps ℓ G A B := by
      rw [mem_goodCompReps_iff hB_nodup hB_sub]
      refine ⟨hi₀, fun j hj hreach => ?_, hci₀.symm ▸ c.2⟩
      have hjlt : j < B.length := lt_trans hj hi₀
      have hmem : (⟨B.getD j 0, hB_sub _ (hmem_getD hjlt)⟩ : {x // x ∈ G.vertices}) ∈
          finsetOfList G (reachIn G B (B.getD i₀ 0)) := mem_finsetOfList.mpr hreach
      rw [reachIn_finset_eq_compVertices hB_sub (hmem_getD hi₀), mem_compVertices] at hmem
      exact Nat.find_min hexP hj ⟨hjlt, hmem.2.trans hci₀⟩
    obtain ⟨r, hr, hri₀⟩ := List.getElem_of_mem hi₀_good
    refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
    dsimp only [toComp]
    have hget : (goodCompReps ℓ G A B).getD r 0 = i₀ :=
      (List.getD_eq_getElem _ _ hr).trans hri₀
    convert hci₀ using 1
    congr 1
    exact Subtype.ext (Subtype.ext (congrArg (fun k => B.getD k 0) hget))
  exact Equiv.ofBijective toComp ⟨hinj, hsurj⟩

private theorem goodCompRepsEquiv_compVertices {ℓ : ℕ} {G : Graph} {A B : List ℕ}
    (hB_nodup : B.Nodup) (hB_sub : ∀ b ∈ B, b ∈ G.vertices)
    (r : Fin (goodCompReps ℓ G A B).length) :
    compVertices G.induced (finsetOfList G B : Set {x // x ∈ G.vertices})
        (goodCompRepsEquiv (ℓ := ℓ) (A := A) hB_nodup hB_sub r).1 =
      finsetOfList G (reachIn G B (B.getD ((goodCompReps ℓ G A B).getD r.1 0) 0)) := by
  have hr_mem : (goodCompReps ℓ G A B).getD r.1 0 ∈ goodCompReps ℓ G A B := by
    rw [List.getD_eq_getElem _ _ r.isLt]; exact List.getElem_mem r.isLt
  have hi := ((mem_goodCompReps_iff hB_nodup hB_sub).mp hr_mem).1
  have huB : B.getD ((goodCompReps ℓ G A B).getD r.1 0) 0 ∈ B := by
    rw [List.getD_eq_getElem B 0 hi]; exact List.getElem_mem hi
  dsimp only [goodCompRepsEquiv, Equiv.ofBijective_apply]
  exact (reachIn_finset_eq_compVertices hB_sub huB).symm

private theorem goodCompRepsEquiv_weight {ℓ : ℕ} {G : Graph} {A B : List ℕ}
    (hB_nodup : B.Nodup) (hB_sub : ∀ b ∈ B, b ∈ G.vertices)
    (r : Fin (goodCompReps ℓ G A B).length) :
    (quotWeights ℓ G A B).getD r.1 0 =
      componentWeight G.induced (finsetOfList G B)
        (goodCompRepsEquiv (ℓ := ℓ) (A := A) hB_nodup hB_sub r).1 := by
  have hr_mem : (goodCompReps ℓ G A B).getD r.1 0 ∈ goodCompReps ℓ G A B := by
    rw [List.getD_eq_getElem _ _ r.isLt]; exact List.getElem_mem r.isLt
  have hi := ((mem_goodCompReps_iff hB_nodup hB_sub).mp hr_mem).1
  have huB : B.getD ((goodCompReps ℓ G A B).getD r.1 0) 0 ∈ B := by
    rw [List.getD_eq_getElem B 0 hi]; exact List.getElem_mem hi
  have hlt : r.1 < (quotWeights ℓ G A B).length := by simp [quotWeights]
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [quotWeights, List.getElem_map]
  rw [← List.getD_eq_getElem (goodCompReps ℓ G A B) 0 r.isLt]
  dsimp only [goodCompRepsEquiv, Equiv.ofBijective_apply]
  exact length_reachIn_eq_componentWeight hB_nodup hB_sub huB

/-- Bijection between `Fin A.length` and `finsetOfList G A`. -/
private noncomputable def finListEquiv {G : Graph} {A : List ℕ}
    (hA_nodup : A.Nodup) (hA_sub : ∀ a ∈ A, a ∈ G.vertices) :
    Fin A.length ≃ finsetOfList G A := by
  have hmem : ∀ i : Fin A.length, A.getD i.1 0 ∈ A := fun i => by
    rw [List.getD_eq_getElem A 0 i.isLt]; exact List.getElem_mem i.isLt
  refine Equiv.ofBijective
    (fun i => ⟨⟨A.getD i.1 0, hA_sub _ (hmem i)⟩, mem_finsetOfList.mpr (hmem i)⟩) ⟨?_, ?_⟩
  · intro i₁ i₂ heq
    have hval : A.getD i₁.1 0 = A.getD i₂.1 0 := congrArg (fun x => x.1.1) heq
    rw [List.getD_eq_getElem A 0 i₁.isLt, List.getD_eq_getElem A 0 i₂.isLt] at hval
    exact Fin.ext (hA_nodup.getElem_inj_iff.mp hval)
  · intro x
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem (mem_finsetOfList.mp x.2)
    refine ⟨⟨i, hi⟩, Subtype.ext (Subtype.ext ?_)⟩
    exact (List.getD_eq_getElem A 0 hi).trans hix

private theorem quotAdj_adj_iff {ℓ : ℕ} {G : Graph} {A B : List ℕ}
    (hA_nodup : A.Nodup) (hA_sub : ∀ a ∈ A, a ∈ G.vertices)
    (hB_nodup : B.Nodup) (hB_sub : ∀ b ∈ B, b ∈ G.vertices)
    (i : Fin A.length) (r : Fin (goodCompReps ℓ G A B).length) :
    (bipGraphOfAdj A.length (goodCompReps ℓ G A B).length (quotAdj ℓ G A B)).Adj
      (.inl i) (.inr r) ↔
    (componentQuotientGraph G.induced (finsetOfList G A) (finsetOfList G B)).Adj
      (.inl (finListEquiv hA_nodup hA_sub i))
      (.inr (goodCompRepsEquiv (ℓ := ℓ) (A := A) hB_nodup hB_sub r).1) := by
  rw [bipGraphOfAdj_adj_inl_inr, componentQuotientGraph_adj_inl_inr]
  have hi : i.1 < (quotAdj ℓ G A B).length := by simp [quotAdj]
  rw [List.getD_eq_getElem _ _ hi]
  simp only [quotAdj, List.getElem_map]
  have hr : r.1 < ((goodCompReps ℓ G A B).map fun k =>
      (reachIn G B (B.getD k 0)).any fun v => G.adjBool A[i.1] v).length := by simp
  rw [List.getD_eq_getElem _ _ hr, List.getElem_map, List.any_eq_true]
  rw [← List.getD_eq_getElem (goodCompReps ℓ G A B) 0 r.isLt]
  have hcomp := goodCompRepsEquiv_compVertices (ℓ := ℓ) (A := A) hB_nodup hB_sub r
  constructor
  · rintro ⟨v, hvC, hadj⟩
    have hvV : v ∈ G.vertices := hB_sub v (reachIn_subset hvC)
    have hvComp : (⟨v, hvV⟩ : {x // x ∈ G.vertices}) ∈
        compVertices G.induced (finsetOfList G B : Set _)
          (goodCompRepsEquiv (ℓ := ℓ) (A := A) hB_nodup hB_sub r).1 :=
      hcomp ▸ mem_finsetOfList.mpr hvC
    obtain ⟨hvBfin, hcv⟩ := mem_compVertices.mp hvComp
    refine ⟨⟨⟨v, hvV⟩, hvBfin⟩, hcv, ?_⟩
    have hadj' : G.induced.Adj ⟨A[i.1], hA_sub _ (List.getElem_mem i.isLt)⟩ ⟨v, hvV⟩ :=
      (G.adjBool_eq_true_iff _ _).mp hadj
    have hAi : A.getD i.1 0 = A[i.1] := List.getD_eq_getElem A 0 i.isLt
    change G.induced.Adj ⟨A.getD i.1 0, _⟩ ⟨v, hvV⟩
    simpa [hAi] using hadj'
  · rintro ⟨y, hcy, hadj⟩
    have hyC : y.1.1 ∈ reachIn G B (B.getD ((goodCompReps ℓ G A B).getD r.1 0) 0) :=
      mem_finsetOfList.mp (hcomp ▸ mem_compVertices.mpr ⟨y.2, hcy⟩)
    refine ⟨y.1.1, hyC, (G.adjBool_eq_true_iff _ _).mpr ?_⟩
    have hAi : A.getD i.1 0 = A[i.1] := List.getD_eq_getElem A 0 i.isLt
    change G.induced.Adj ⟨A.getD i.1 0, _⟩ y.1 at hadj
    simpa [hAi] using hadj

/-- Soundness of `findReduciblePairInAB` (**Lemma 9 `\label{biker}`**): any returned `(X, Y)`
is a valid reducible pair in `G.induced` with `X ⊆ A`, `Y ⊆ B`, `X.Nodup`, `Y.Nodup`, and
`X.length > 0`. -/
theorem findReduciblePairInAB_sound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {G : Graph} {A B X Y : List ℕ}
    (hA_nodup : A.Nodup) (hA_sub : ∀ a ∈ A, a ∈ G.vertices)
    (hB_nodup : B.Nodup) (hB_sub : ∀ b ∈ B, b ∈ G.vertices)
    (hdisj : ∀ a ∈ A, a ∉ B)
    (h : findReduciblePairInAB ℓ G A B = some (X, Y)) :
    X.Nodup ∧ (∀ x ∈ X, x ∈ A) ∧ X.length > 0 ∧
    Y.Nodup ∧ (∀ y ∈ Y, y ∈ B) ∧
    IsReduciblePair G.induced ℓ (finsetOfList G X) (finsetOfList G Y) := by
  classical
  unfold findReduciblePairInAB at h
  cases hw : findWeightedQExpansion (2 * ℓ - 1) A.length (goodCompReps ℓ G A B).length
      (quotAdj ℓ G A B) (quotWeights ℓ G A B) with
  | none => simp [hw] at h
  | some p =>
    simp only [hw, Option.map_some, Option.some.injEq] at h
    rcases p with ⟨Xidx, Yidx⟩
    obtain ⟨hXeq, hYeq⟩ := Prod.mk.inj h
    have hq : 1 ≤ 2 * ℓ - 1 := by omega
    obtain ⟨hXidx_nodup, hXidx_lt, hXidx_pos, hYidx_nodup, hYidx_lt, hYidx_pos, hclosedW, fW,
        hfW⟩ := findWeightedQExpansion_sound hq hw
    have hXsub : ∀ x ∈ X, x ∈ A := fun x hx => by
      rw [← hXeq] at hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hx
      rw [List.getD_eq_getElem A 0 (hXidx_lt idx hidx)]
      exact List.getElem_mem _
    have hXnodup : X.Nodup := by
      rw [← hXeq]
      exact hXidx_nodup.map_on fun i₁ hi₁ i₂ hi₂ heq => by
        rw [List.getD_eq_getElem A 0 (hXidx_lt i₁ hi₁),
          List.getD_eq_getElem A 0 (hXidx_lt i₂ hi₂)] at heq
        exact hA_nodup.getElem_inj_iff.mp heq
    have hXpos : X.length > 0 := by rw [← hXeq, List.length_map]; exact hXidx_pos
    have hYnodup : Y.Nodup := hYeq ▸ hB_nodup.filter _
    have hYsub : ∀ y ∈ Y, y ∈ B := fun y hy => by
      rw [← hYeq] at hy; exact (List.mem_filter.mp hy).1
    refine ⟨hXnodup, hXsub, hXpos, hYnodup, hYsub, ?_⟩
    let Afin := finsetOfList G A
    let Bfin := finsetOfList G B
    let Xfin := finsetOfList G X
    let Yfin := finsetOfList G Y
    let eA := finListEquiv hA_nodup hA_sub
    let eR := goodCompRepsEquiv (ℓ := ℓ) (A := A) hB_nodup hB_sub
    let XidxF : Finset (Fin A.length) := Finset.univ.filter fun i => i.1 ∈ Xidx
    let YidxF : Finset (Fin (goodCompReps ℓ G A B).length) := Finset.univ.filter fun r => r.1 ∈ Yidx
    let S : Finset (G.induced.induce (Bfin : Set _)).ConnectedComponent :=
      YidxF.image fun r => (eR r).1
    have hXA : Xfin ⊆ Afin := fun v hv => mem_finsetOfList.mpr (hXsub v.1 (mem_finsetOfList.mp hv))
    have hYB : Yfin ⊆ Bfin := fun v hv => mem_finsetOfList.mpr (hYsub v.1 (mem_finsetOfList.mp hv))
    have hdisjAB : Disjoint Afin Bfin := Finset.disjoint_left.mpr fun v hvA hvB =>
      hdisj v.1 (mem_finsetOfList.mp hvA) (mem_finsetOfList.mp hvB)
    have hYfin_eq : Yfin = S.biUnion (compVertices G.induced (Bfin : Set _)) := by
      ext v
      simp only [Yfin, S, mem_finsetOfList, Finset.mem_biUnion, Finset.mem_image]
      rw [← hYeq, List.mem_filter, List.any_eq_true]
      constructor
      · rintro ⟨hvB, rIdx, hrIdx, hvReach⟩
        rw [List.any_eq_true] at hvReach
        obtain ⟨w, hwC, hweq⟩ := hvReach
        simp only [decide_eq_true_eq] at hweq
        subst hweq
        have hrlt : rIdx < (goodCompReps ℓ G A B).length := hYidx_lt rIdx hrIdx
        refine ⟨(eR ⟨rIdx, hrlt⟩).1, ⟨⟨rIdx, hrlt⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hrIdx⟩, rfl⟩, ?_⟩
        rw [goodCompRepsEquiv_compVertices]
        exact mem_finsetOfList.mpr hwC
      · rintro ⟨c, ⟨r, hrY, rfl⟩, hvc⟩
        rw [goodCompRepsEquiv_compVertices] at hvc
        have hvC := mem_finsetOfList.mp hvc
        exact ⟨reachIn_subset hvC, r.1, (Finset.mem_filter.mp hrY).2,
          List.any_eq_true.mpr ⟨v.1, hvC, decide_eq_true rfl⟩⟩
    have hXfin_ne : Xfin.Nonempty := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hXpos
      exact ⟨⟨x, hA_sub x (hXsub x hx)⟩, mem_finsetOfList.mpr hx⟩
    have hYclosed : openNbrs G.induced Yfin ⊆ Xfin := by
      intro w hw
      obtain ⟨hwnotY, u, huY, hadj⟩ := mem_openNbrs.mp hw
      rw [hYfin_eq] at huY
      obtain ⟨c, hcS, huc⟩ := Finset.mem_biUnion.mp huY
      obtain ⟨r, hrY, rfl⟩ := Finset.mem_image.mp hcS
      have hwnotc : w ∉ compVertices G.induced (Bfin : Set _) (eR r).1 := fun h =>
        hwnotY (hYfin_eq ▸ Finset.mem_biUnion.mpr ⟨(eR r).1,
          Finset.mem_image.mpr ⟨r, hrY, rfl⟩, h⟩)
      have hwA : w ∈ Afin :=
        (mem_goodComps.mp (eR r).2).2 (mem_openNbrs.mpr ⟨hwnotc, u, huc, hadj⟩)
      obtain ⟨huB, hcu⟩ := mem_compVertices.mp huc
      let i := eA.symm ⟨w, hwA⟩
      have hadjQ : (componentQuotientGraph G.induced Afin Bfin).Adj
          (.inl (eA i)) (.inr (eR r).1) := by
        rw [Equiv.apply_symm_apply, componentQuotientGraph_adj_inl_inr]
        exact ⟨⟨u, huB⟩, hcu, hadj.symm⟩
      have hadjBip := (quotAdj_adj_iff hA_nodup hA_sub hB_nodup hB_sub i r).mpr hadjQ
      have hiX : i ∈ XidxF := hclosedW (mem_leftNeighbors.mpr ⟨r, hrY, hadjBip⟩)
      have hwi : A.getD i.1 0 = w.1 := congrArg (fun z => z.1.1) (eA.apply_symm_apply ⟨w, hwA⟩)
      exact mem_finsetOfList.mpr (hXeq ▸ List.mem_map.mpr
        ⟨i.1, (Finset.mem_filter.mp hiX).2, hwi⟩)
    obtain ⟨eS, heS⟩ := compUnion_equiv G.induced Bfin S
    have heR_inj : Function.Injective (fun r : YidxF => (eR r.1).1) :=
      fun r₁ r₂ h => Subtype.ext (eR.injective (Subtype.ext h))
    let eYS : YidxF ≃ S :=
      Equiv.ofBijective
        (fun r => ⟨(eR r.1).1, Finset.mem_image.mpr ⟨r.1, r.2, rfl⟩⟩)
        ⟨fun r₁ r₂ h => heR_inj (congrArg (fun z : S => z.1) h),
         fun s => by
           obtain ⟨r, hr, hval⟩ := Finset.mem_image.mp s.2
           exact ⟨⟨r, hr⟩, Subtype.ext hval⟩⟩
    let eY : YidxF ≃ (G.induced.induce (Yfin : Set _)).ConnectedComponent :=
      eYS.trans (hYfin_eq.symm ▸ eS)
    have heY_eq : ∀ r : YidxF,
        compVertices G.induced (Yfin : Set _) (eY r) =
          compVertices G.induced (Bfin : Set _) (eR r.1).1 := by
      intro r
      have h1 := heS (eYS r)
      dsimp only [eY, Equiv.trans_apply]
      dsimp only [eYS, Equiv.ofBijective_apply] at h1
      generalize hZ : S.biUnion (compVertices G.induced (Bfin : Set _)) = Z at eS h1 hYfin_eq
      cases hYfin_eq
      exact h1
    let eX : XidxF ≃ Xfin :=
      Equiv.ofBijective
        (fun i => ⟨(eA i.1).1, mem_finsetOfList.mpr (hXeq ▸ List.mem_map.mpr
          ⟨i.1.1, (Finset.mem_filter.mp i.2).2, rfl⟩)⟩)
        ⟨fun i₁ i₂ h => Subtype.ext (eA.injective (Subtype.ext (congrArg (fun z : Xfin => z.1) h))),
         fun x => by
           have hxX : x.1.1 ∈ X := mem_finsetOfList.mp x.2
           rw [← hXeq] at hxX
           obtain ⟨k, hk, hkx⟩ := List.mem_map.mp hxX
           have hklt : k < A.length := hXidx_lt k hk
           refine ⟨⟨⟨k, hklt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩,
             Subtype.ext (Subtype.ext hkx)⟩⟩
    refine isReduciblePair_iff.mpr ⟨hXfin_ne, Disjoint.mono hXA hYB hdisjAB, hYclosed, ?_, ?_⟩
    · intro cY
      rw [componentWeight_eq, ← compVertices_card_eq_ncard, ← eY.apply_symm_apply cY,
        heY_eq, compVertices_card_eq_ncard, ← componentWeight_eq]
      exact (mem_goodComps.mp (eR (eY.symm cY).1).2).1
    · have := Fintype.ofFinite (G.induced.induce (Yfin : Set _)).ConnectedComponent
      obtain ⟨hf_edge, hf_cap, hf_dem⟩ := isWeightedQExpansion_iff.mp hfW
      refine ⟨fun x cY => fW (eX.symm x) (eY.symm cY), isWeightedQExpansion_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · rw [isEdgeWeight_iff]
        intro x cY hna
        refine isEdgeWeight_iff.mp hf_edge (eX.symm x) (eY.symm cY) fun hadjBip => hna ?_
        have hadjQ := (quotAdj_adj_iff hA_nodup hA_sub hB_nodup hB_sub
          (eX.symm x).1 (eY.symm cY).1).mp hadjBip
        rw [componentQuotientGraph_adj_inl_inr] at hadjQ
        obtain ⟨y, hcy, hadjG⟩ := hadjQ
        have hyY := (heY_eq (eY.symm cY)).symm ▸ mem_compVertices.mpr ⟨y.2, hcy⟩
        rw [eY.apply_symm_apply] at hyY
        obtain ⟨hyY_mem, hcyY⟩ := mem_compVertices.mp hyY
        have hxval : (eA (eX.symm x).1).1 = x.1 := congrArg Subtype.val (eX.apply_symm_apply x)
        exact ⟨⟨y.1, hyY_mem⟩, hcyY, hxval ▸ hadjG⟩
      · rw [satisfiesCapacity_iff]
        intro cY
        rw [Fintype.sum_equiv eX.symm (fun a => fW (eX.symm a) (eY.symm cY))
          (fun a => fW a (eY.symm cY)) fun _ => rfl]
        have hwt : componentWeight G.induced Yfin cY =
            (quotWeights ℓ G A B).getD (eY.symm cY).1.1 0 := by
          rw [goodCompRepsEquiv_weight hB_nodup hB_sub, componentWeight_eq, componentWeight_eq,
            ← compVertices_card_eq_ncard, ← compVertices_card_eq_ncard, ← eY.apply_symm_apply cY,
            heY_eq, Equiv.symm_apply_apply]
        rw [hwt]
        exact satisfiesCapacity_iff.mp hf_cap (eY.symm cY)
      · rw [satisfiesDemand_iff]
        intro x
        rw [Fintype.sum_equiv eY.symm (fun r => fW (eX.symm x) (eY.symm r))
          (fun r => fW (eX.symm x) r) fun _ => rfl]
        exact satisfiesDemand_iff.mp hf_dem (eX.symm x)

/-- Completeness of `findReduciblePairInAB` (**Lemma 9 `\label{biker}`**): if `1 ≤ ℓ` and there
exists any reducible pair `(X₀, Y₀)` in `G.induced` with `X₀ ⊆ A`, `Y₀ ⊆ B`, then
`findReduciblePairInAB ℓ G A B` returns `some (X, Y)`. -/
theorem findReduciblePairInAB_complete {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {G : Graph} {A B : List ℕ}
    (hA_nodup : A.Nodup) (hA_sub : ∀ a ∈ A, a ∈ G.vertices)
    (hB_nodup : B.Nodup) (hB_sub : ∀ b ∈ B, b ∈ G.vertices)
    (hdisj : ∀ a ∈ A, a ∉ B)
    (hex : ∃ X₀ Y₀ : Finset {v // v ∈ G.vertices},
      X₀ ⊆ finsetOfList G A ∧ Y₀ ⊆ finsetOfList G B ∧ IsReduciblePair G.induced ℓ X₀ Y₀) :
    ∃ X Y, findReduciblePairInAB ℓ G A B = some (X, Y) := by
  classical
  let Afin := finsetOfList G A
  let Bfin := finsetOfList G B
  have hdisjAB : Disjoint Afin Bfin := Finset.disjoint_left.mpr fun v hvA hvB =>
    hdisj v.1 (mem_finsetOfList.mp hvA) (mem_finsetOfList.mp hvB)
  obtain ⟨X', Y', hX'ne, hY'ne, hclosed', f', hf'⟩ :=
    (exists_reduciblePair_subset_iff G.induced hℓ hdisjAB).mp hex
  let eA := finListEquiv hA_nodup hA_sub
  let eR := goodCompRepsEquiv (ℓ := ℓ) (A := A) hB_nodup hB_sub
  let Xidx : Finset (Fin A.length) := X'.image eA.symm
  let Yidx : Finset (Fin (goodCompReps ℓ G A B).length) := Y'.image eR.symm
  have hclosedBip : leftNeighbors
      (bipGraphOfAdj A.length (goodCompReps ℓ G A B).length (quotAdj ℓ G A B)) Yidx ⊆ Xidx := by
    intro i hi
    obtain ⟨r, hrY, hadjBip⟩ := mem_leftNeighbors.mp hi
    obtain ⟨c, hcY', rfl⟩ := Finset.mem_image.mp hrY
    have hadjQ := (quotAdj_adj_iff hA_nodup hA_sub hB_nodup hB_sub i (eR.symm c)).mp hadjBip
    rw [Equiv.apply_symm_apply] at hadjQ
    have haX' := hclosed' (eA i) c hcY' hadjQ
    exact Finset.mem_image.mpr ⟨eA i, haX', eA.symm_apply_apply i⟩
  have hexpBip : ∃ f, IsWeightedQExpansion
      (bipartiteRestrict (bipGraphOfAdj A.length (goodCompReps ℓ G A B).length (quotAdj ℓ G A B))
        Xidx Yidx)
      (fun y => (quotWeights ℓ G A B).getD y.1.1 0) (2 * ℓ - 1) f := by
    let eX : Xidx ≃ X' :=
      { toFun := fun i => ⟨eA i.1, by
          obtain ⟨a, ha, hval⟩ := Finset.mem_image.mp i.2
          have : eA i.1 = a := by rw [← hval, Equiv.apply_symm_apply]
          exact this ▸ ha⟩
        invFun := fun a => ⟨eA.symm a.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩
        left_inv := fun i => Subtype.ext (eA.symm_apply_apply i.1)
        right_inv := fun a => Subtype.ext (eA.apply_symm_apply a.1) }
    let eY : Yidx ≃ Y' :=
      { toFun := fun r => ⟨eR r.1, by
          obtain ⟨c, hc, hval⟩ := Finset.mem_image.mp r.2
          have : eR r.1 = c := by rw [← hval, Equiv.apply_symm_apply]
          exact this ▸ hc⟩
        invFun := fun c => ⟨eR.symm c.1, Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩⟩
        left_inv := fun r => Subtype.ext (eR.symm_apply_apply r.1)
        right_inv := fun c => Subtype.ext (eR.apply_symm_apply c.1) }
    obtain ⟨hf_edge, hf_cap, hf_dem⟩ := isWeightedQExpansion_iff.mp hf'
    refine ⟨fun i r => f' (eX i) (eY r), isWeightedQExpansion_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [isEdgeWeight_iff]
      intro i r hna
      refine isEdgeWeight_iff.mp hf_edge (eX i) (eY r) fun hadjQ => hna ?_
      exact (quotAdj_adj_iff hA_nodup hA_sub hB_nodup hB_sub i.1 r.1).mpr hadjQ
    · rw [satisfiesCapacity_iff]
      intro r
      rw [Fintype.sum_equiv eX (fun i => f' (eX i) (eY r)) (fun a => f' a (eY r)) fun _ => rfl,
        goodCompRepsEquiv_weight hB_nodup hB_sub]
      exact satisfiesCapacity_iff.mp hf_cap (eY r)
    · rw [satisfiesDemand_iff]
      intro i
      rw [Fintype.sum_equiv eY (fun r => f' (eX i) (eY r)) (fun c => f' (eX i) c) fun _ => rfl]
      exact satisfiesDemand_iff.mp hf_dem (eX i)
  obtain ⟨XidxOut, YidxOut, hw⟩ := findWeightedQExpansion_complete (q := 2 * ℓ - 1) (by omega)
    (hX'ne.image eA.symm) (hY'ne.image eR.symm) hclosedBip hexpBip
  exact ⟨_, _, by rw [findReduciblePairInAB, hw]; rfl⟩

end ReduciblePairInABCorrectness

section ReduciblePairInABPolyTime

attribute [local irreducible] encGraph encNat encUnary encList encPair encBool encOption

private abbrev RedABIn := ℕ × Graph × List ℕ × List ℕ

private abbrev encRedABIn : RedABIn ↪ List Bool :=
  encPair encUnary (encPair encGraph (encPair (encList encNat) (encList encNat)))

private theorem poly_compReps :
    ComputableInPolyTime (fun p : Graph × List ℕ => compReps p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encUnary) := by
  let encIn := encPair encGraph (encList encNat)
  have hlenB : ComputableInPolyTime (fun p : Graph × List ℕ => p.2.length) encIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp (snd _ _))
      fun _ => by simp only [Function.comp_apply]
  refine filterWithInput (unary_range' hlenB) ?_
  let enc1 := encPair encIn encUnary
  have hG1 : ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => x.1.1) enc1 encGraph :=
    poly_of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl
  have hB1 : ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => x.1.2) enc1 (encList encNat) :=
    poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hBi : ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => x.1.2.getD x.2 0) enc1 encNat :=
    listGetDWithInput hB1 (snd _ _) 0
  have hreach1 : ComputableInPolyTime
      (fun x : (Graph × List ℕ) × ℕ => reachIn x.1.1 x.1.2 (x.1.2.getD x.2 0))
      enc1 (encList encNat) :=
    poly_of_fun_eq (computableInPolyTime_reachIn.comp ((hG1.prod hB1).prod hBi))
      fun _ => by simp only [Function.comp_apply]
  have hany : ComputableInPolyTime
      (fun x : (Graph × List ℕ) × ℕ =>
        (List.range x.2).any fun j =>
          (reachIn x.1.1 x.1.2 (x.1.2.getD x.2 0)).any fun w => decide (w = x.1.2.getD j 0))
      enc1 encBool := by
    refine anyWithInput (unary_range' (snd _ _)) ?_
    let enc2 := encPair enc1 encUnary
    have hreach2 : ComputableInPolyTime
        (fun y : ((Graph × List ℕ) × ℕ) × ℕ => reachIn y.1.1.1 y.1.1.2 (y.1.1.2.getD y.1.2 0))
        enc2 (encList encNat) := poly_of_fun_eq (hreach1.comp (fst _ _)) fun _ => rfl
    have hBj2 : ComputableInPolyTime
        (fun y : ((Graph × List ℕ) × ℕ) × ℕ => y.1.1.2.getD y.2 0) enc2 encNat :=
      listGetDWithInput (poly_of_fun_eq (hB1.comp (fst _ _)) fun _ => rfl) (snd _ _) 0
    refine anyWithInput hreach2 ?_
    exact decide_eq' (snd _ _) (poly_of_fun_eq (hBj2.comp (fst _ _)) fun _ => rfl)
  exact poly_of_fun_eq (bool_not.comp hany) fun _ => by simp only [Function.comp_apply]

private theorem poly_redAB_G :
    ComputableInPolyTime (fun p : RedABIn => p.2.1) encRedABIn encGraph :=
  poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl

private theorem poly_redAB_A :
    ComputableInPolyTime (fun p : RedABIn => p.2.2.1) encRedABIn (encList encNat) :=
  poly_of_fun_eq ((fst _ _).comp ((snd _ _).comp (snd _ _))) fun _ => rfl

private theorem poly_redAB_B :
    ComputableInPolyTime (fun p : RedABIn => p.2.2.2) encRedABIn (encList encNat) :=
  poly_of_fun_eq ((snd _ _).comp ((snd _ _).comp (snd _ _))) fun _ => rfl

private theorem poly_goodCompReps :
    ComputableInPolyTime (fun p : RedABIn => goodCompReps p.1 p.2.1 p.2.2.1 p.2.2.2)
      encRedABIn (encList encUnary) := by
  have hℓ : ComputableInPolyTime (fun p : RedABIn => p.1) encRedABIn encUnary := fst _ _
  have hreps : ComputableInPolyTime (fun p : RedABIn => compReps p.2.1 p.2.2.2)
      encRedABIn (encList encUnary) :=
    poly_of_fun_eq (poly_compReps.comp (poly_redAB_G.prod poly_redAB_B))
      fun _ => by simp only [Function.comp_apply]
  refine filterWithInput hreps ?_
  let enc1 := encPair encRedABIn encUnary
  have hℓ1 : ComputableInPolyTime (fun x : RedABIn × ℕ => x.1.1) enc1 encUnary :=
    poly_of_fun_eq (hℓ.comp (fst _ _)) fun _ => rfl
  have hG1 : ComputableInPolyTime (fun x : RedABIn × ℕ => x.1.2.1) enc1 encGraph :=
    poly_of_fun_eq (poly_redAB_G.comp (fst _ _)) fun _ => rfl
  have hA1 : ComputableInPolyTime (fun x : RedABIn × ℕ => x.1.2.2.1) enc1 (encList encNat) :=
    poly_of_fun_eq (poly_redAB_A.comp (fst _ _)) fun _ => rfl
  have hB1 : ComputableInPolyTime (fun x : RedABIn × ℕ => x.1.2.2.2) enc1 (encList encNat) :=
    poly_of_fun_eq (poly_redAB_B.comp (fst _ _)) fun _ => rfl
  have hC : ComputableInPolyTime
      (fun x : RedABIn × ℕ => reachIn x.1.2.1 x.1.2.2.2 (x.1.2.2.2.getD x.2 0))
      enc1 (encList encNat) :=
    poly_of_fun_eq
      (computableInPolyTime_reachIn.comp ((hG1.prod hB1).prod (listGetDWithInput hB1 (snd _ _) 0)))
      fun _ => by simp only [Function.comp_apply]
  have hClen : ComputableInPolyTime
      (fun x : RedABIn × ℕ => (reachIn x.1.2.1 x.1.2.2.2 (x.1.2.2.2.getD x.2 0)).length)
      enc1 encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hC)
      fun _ => by simp only [Function.comp_apply]
  have hle : ComputableInPolyTime
      (fun x : RedABIn × ℕ =>
        decide ((reachIn x.1.2.1 x.1.2.2.2 (x.1.2.2.2.getD x.2 0)).length ≤ x.1.1))
      enc1 encBool := poly_unary_le' hClen hℓ1
  have hdist1 : ComputableInPolyTime (fun x : RedABIn × ℕ => x.1.2.1.distinctVertices)
      enc1 (encList encNat) :=
    poly_of_fun_eq (Graph.computableInPolyTime_distinctVertices.comp hG1)
      fun _ => by simp only [Function.comp_apply]
  have hall : ComputableInPolyTime
      (fun x : RedABIn × ℕ =>
        let C := reachIn x.1.2.1 x.1.2.2.2 (x.1.2.2.2.getD x.2 0)
        x.1.2.1.distinctVertices.all fun u =>
          !(C.any fun v => x.1.2.1.adjBool u v) ||
            C.any (fun w => decide (w = u)) ||
            x.1.2.2.1.any (fun a => decide (a = u)))
      enc1 encBool := by
    refine allWithInput hdist1 ?_
    let enc2 := encPair enc1 encNat
    have hG2 : ComputableInPolyTime (fun y : (RedABIn × ℕ) × ℕ => y.1.1.2.1) enc2 encGraph :=
      poly_of_fun_eq (hG1.comp (fst _ _)) fun _ => rfl
    have hA2 : ComputableInPolyTime (fun y : (RedABIn × ℕ) × ℕ => y.1.1.2.2.1)
        enc2 (encList encNat) := poly_of_fun_eq (hA1.comp (fst _ _)) fun _ => rfl
    have hC2 : ComputableInPolyTime
        (fun y : (RedABIn × ℕ) × ℕ => reachIn y.1.1.2.1 y.1.1.2.2.2 (y.1.1.2.2.2.getD y.1.2 0))
        enc2 (encList encNat) := poly_of_fun_eq (hC.comp (fst _ _)) fun _ => rfl
    have h1 : ComputableInPolyTime
        (fun y : (RedABIn × ℕ) × ℕ =>
          !((reachIn y.1.1.2.1 y.1.1.2.2.2 (y.1.1.2.2.2.getD y.1.2 0)).any fun v =>
            y.1.1.2.1.adjBool y.2 v))
        enc2 encBool := by
      have ha : ComputableInPolyTime
          (fun y : (RedABIn × ℕ) × ℕ =>
            (reachIn y.1.1.2.1 y.1.1.2.2.2 (y.1.1.2.2.2.getD y.1.2 0)).any fun v =>
              y.1.1.2.1.adjBool y.2 v)
          enc2 encBool := by
        refine anyWithInput hC2 ?_
        let enc3 := encPair enc2 encNat
        have hG3 : ComputableInPolyTime (fun z : ((RedABIn × ℕ) × ℕ) × ℕ => z.1.1.1.2.1)
            enc3 encGraph := poly_of_fun_eq (hG2.comp (fst _ _)) fun _ => rfl
        have hu3 : ComputableInPolyTime (fun z : ((RedABIn × ℕ) × ℕ) × ℕ => z.1.2)
            enc3 encNat := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
        exact poly_of_fun_eq (Graph.computableInPolyTime_adjBool.comp
          ((hG3.prod hu3).prod (snd _ _))) fun _ => by simp only [Function.comp_apply]
      exact poly_of_fun_eq (bool_not.comp ha) fun _ => by simp only [Function.comp_apply]
    have h2 : ComputableInPolyTime
        (fun y : (RedABIn × ℕ) × ℕ =>
          (reachIn y.1.1.2.1 y.1.1.2.2.2 (y.1.1.2.2.2.getD y.1.2 0)).any fun w => decide (w = y.2))
        enc2 encBool :=
      anyWithInput hC2
        (decide_eq' (snd _ _) (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl))
    have h3 : ComputableInPolyTime
        (fun y : (RedABIn × ℕ) × ℕ => y.1.1.2.2.1.any fun a => decide (a = y.2)) enc2 encBool :=
      anyWithInput hA2
        (decide_eq' (snd _ _) (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl))
    exact bool_or' (bool_or' h1 h2) h3
  exact bool_and' hle hall

private theorem poly_quotAdj :
    ComputableInPolyTime (fun p : RedABIn => quotAdj p.1 p.2.1 p.2.2.1 p.2.2.2)
      encRedABIn (encList (encList encBool)) := by
  refine mapWithInput poly_redAB_A ?_
  let enc1 := encPair encRedABIn encNat
  have hreps1 : ComputableInPolyTime
      (fun x : RedABIn × ℕ => goodCompReps x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2)
      enc1 (encList encUnary) := poly_of_fun_eq (poly_goodCompReps.comp (fst _ _)) fun _ => rfl
  refine mapWithInput hreps1 ?_
  let enc2 := encPair enc1 encUnary
  have hG2 : ComputableInPolyTime (fun y : (RedABIn × ℕ) × ℕ => y.1.1.2.1) enc2 encGraph :=
    poly_of_fun_eq (poly_redAB_G.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have hB2 : ComputableInPolyTime (fun y : (RedABIn × ℕ) × ℕ => y.1.1.2.2.2)
      enc2 (encList encNat) :=
    poly_of_fun_eq (poly_redAB_B.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have hC2 : ComputableInPolyTime
      (fun y : (RedABIn × ℕ) × ℕ => reachIn y.1.1.2.1 y.1.1.2.2.2 (y.1.1.2.2.2.getD y.2 0))
      enc2 (encList encNat) :=
    poly_of_fun_eq
      (computableInPolyTime_reachIn.comp ((hG2.prod hB2).prod (listGetDWithInput hB2 (snd _ _) 0)))
      fun _ => by simp only [Function.comp_apply]
  refine anyWithInput hC2 ?_
  let enc3 := encPair enc2 encNat
  have hG3 : ComputableInPolyTime (fun z : ((RedABIn × ℕ) × ℕ) × ℕ => z.1.1.1.2.1) enc3 encGraph :=
    poly_of_fun_eq (hG2.comp (fst _ _)) fun _ => rfl
  have ha3 : ComputableInPolyTime (fun z : ((RedABIn × ℕ) × ℕ) × ℕ => z.1.1.2) enc3 encNat :=
    poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  exact poly_of_fun_eq (Graph.computableInPolyTime_adjBool.comp ((hG3.prod ha3).prod (snd _ _)))
    fun _ => by simp only [Function.comp_apply]

private theorem poly_quotWeights :
    ComputableInPolyTime (fun p : RedABIn => quotWeights p.1 p.2.1 p.2.2.1 p.2.2.2)
      encRedABIn (encList encUnary) := by
  have hG : ComputableInPolyTime (fun p : RedABIn => p.2.1) encRedABIn encGraph :=
    poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hB : ComputableInPolyTime (fun p : RedABIn => p.2.2.2) encRedABIn (encList encNat) :=
    poly_of_fun_eq ((snd _ _).comp ((snd _ _).comp (snd _ _))) fun _ => rfl
  refine mapWithInput poly_goodCompReps ?_
  let enc1 := encPair encRedABIn encUnary
  have hG1 : ComputableInPolyTime (fun x : RedABIn × ℕ => x.1.2.1) enc1 encGraph :=
    poly_of_fun_eq (hG.comp (fst _ _)) fun _ => rfl
  have hB1 : ComputableInPolyTime (fun x : RedABIn × ℕ => x.1.2.2.2) enc1 (encList encNat) :=
    poly_of_fun_eq (hB.comp (fst _ _)) fun _ => rfl
  have hC1 : ComputableInPolyTime
      (fun x : RedABIn × ℕ => reachIn x.1.2.1 x.1.2.2.2 (x.1.2.2.2.getD x.2 0))
      enc1 (encList encNat) :=
    poly_of_fun_eq
      (computableInPolyTime_reachIn.comp ((hG1.prod hB1).prod (listGetDWithInput hB1 (snd _ _) 0)))
      fun _ => by simp only [Function.comp_apply]
  exact poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hC1)
    fun _ => by simp only [Function.comp_apply]

/-- **Polynomial-time certificate for Lemma 9**: `findReduciblePairInAB` runs
in polynomial time (uniformly in unary `ℓ`). -/
theorem computableInPolyTime_findReduciblePairInAB :
    ComputableInPolyTime
      (fun p : ℕ × Graph × List ℕ × List ℕ => findReduciblePairInAB p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encGraph (encPair (encList encNat) (encList encNat))))
      (encOption (encPair (encList encNat) (encList encNat))) := by
  have hℓ : ComputableInPolyTime (fun p : RedABIn => p.1) encRedABIn encUnary := fst _ _
  have hG := poly_redAB_G
  have hA := poly_redAB_A
  have hB := poly_redAB_B
  have hq : ComputableInPolyTime (fun p : RedABIn => 2 * p.1 - 1) encRedABIn encUnary :=
    unary_sub' (unary_mul' (const 2) hℓ) (const 1)
  have hnA : ComputableInPolyTime (fun p : RedABIn => p.2.2.1.length) encRedABIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hA)
      fun _ => by simp only [Function.comp_apply]
  have hnR : ComputableInPolyTime
      (fun p : RedABIn => (goodCompReps p.1 p.2.1 p.2.2.1 p.2.2.2).length) encRedABIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp poly_goodCompReps)
      fun _ => by simp only [Function.comp_apply]
  have hwe : ComputableInPolyTime
      (fun p : RedABIn =>
        findWeightedQExpansion (2 * p.1 - 1) p.2.2.1.length
          (goodCompReps p.1 p.2.1 p.2.2.1 p.2.2.2).length
          (quotAdj p.1 p.2.1 p.2.2.1 p.2.2.2) (quotWeights p.1 p.2.1 p.2.2.1 p.2.2.2))
      encRedABIn (encOption (encPair (encList encUnary) (encList encUnary))) :=
    poly_of_fun_eq
      (computableInPolyTime_findWeightedQExpansion.comp
        (hq.prod (hnA.prod (hnR.prod (poly_quotAdj.prod poly_quotWeights)))))
      fun _ => by simp only [Function.comp_apply]
  let encUSt := encPair (encList encUnary) (encList encUnary)
  refine poly_of_fun_eq (optionMapWithInput hwe ?_) fun p => by
    unfold findReduciblePairInAB; rfl
  let enc1 := encPair encRedABIn encUSt
  have hA1 : ComputableInPolyTime (fun x : RedABIn × List ℕ × List ℕ => x.1.2.2.1)
      enc1 (encList encNat) := poly_of_fun_eq (hA.comp (fst _ _)) fun _ => rfl
  have hB1 : ComputableInPolyTime (fun x : RedABIn × List ℕ × List ℕ => x.1.2.2.2)
      enc1 (encList encNat) := poly_of_fun_eq (hB.comp (fst _ _)) fun _ => rfl
  have hG1 : ComputableInPolyTime (fun x : RedABIn × List ℕ × List ℕ => x.1.2.1)
      enc1 encGraph := poly_of_fun_eq (hG.comp (fst _ _)) fun _ => rfl
  have hreps1 : ComputableInPolyTime
      (fun x : RedABIn × List ℕ × List ℕ => goodCompReps x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2)
      enc1 (encList encUnary) := poly_of_fun_eq (poly_goodCompReps.comp (fst _ _)) fun _ => rfl
  have hXidx : ComputableInPolyTime (fun x : RedABIn × List ℕ × List ℕ => x.2.1)
      enc1 (encList encUnary) := poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hYidx : ComputableInPolyTime (fun x : RedABIn × List ℕ × List ℕ => x.2.2)
      enc1 (encList encUnary) := poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
  have hXout : ComputableInPolyTime
      (fun x : RedABIn × List ℕ × List ℕ => x.2.1.map fun idx => x.1.2.2.1.getD idx 0)
      enc1 (encList encNat) :=
    mapWithInput hXidx
      (listGetDWithInput (poly_of_fun_eq (hA1.comp (fst _ _)) fun _ => rfl) (snd _ _) 0)
  have hYout : ComputableInPolyTime
      (fun x : RedABIn × List ℕ × List ℕ =>
        x.1.2.2.2.filter fun b =>
          x.2.2.any fun rIdx =>
            (reachIn x.1.2.1 x.1.2.2.2
              (x.1.2.2.2.getD
                ((goodCompReps x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2).getD rIdx 0) 0)).any
              fun w => decide (w = b))
      enc1 (encList encNat) := by
    refine filterWithInput hB1 ?_
    let enc2 := encPair enc1 encNat
    have hYidx2 : ComputableInPolyTime (fun y : (RedABIn × List ℕ × List ℕ) × ℕ => y.1.2.2)
        enc2 (encList encUnary) := poly_of_fun_eq (hYidx.comp (fst _ _)) fun _ => rfl
    refine anyWithInput hYidx2 ?_
    let enc3 := encPair enc2 encUnary
    have hG3 : ComputableInPolyTime (fun z : ((RedABIn × List ℕ × List ℕ) × ℕ) × ℕ => z.1.1.1.2.1)
        enc3 encGraph := poly_of_fun_eq (hG1.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hB3 : ComputableInPolyTime
        (fun z : ((RedABIn × List ℕ × List ℕ) × ℕ) × ℕ => z.1.1.1.2.2.2) enc3 (encList encNat) :=
      poly_of_fun_eq (hB1.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hreps3 : ComputableInPolyTime
        (fun z : ((RedABIn × List ℕ × List ℕ) × ℕ) × ℕ =>
          goodCompReps z.1.1.1.1 z.1.1.1.2.1 z.1.1.1.2.2.1 z.1.1.1.2.2.2)
        enc3 (encList encUnary) :=
      poly_of_fun_eq (hreps1.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hrVal : ComputableInPolyTime
        (fun z : ((RedABIn × List ℕ × List ℕ) × ℕ) × ℕ =>
          z.1.1.1.2.2.2.getD
            ((goodCompReps z.1.1.1.1 z.1.1.1.2.1 z.1.1.1.2.2.1 z.1.1.1.2.2.2).getD z.2 0) 0)
        enc3 encNat :=
      listGetDWithInput hB3 (listGetDWithInput hreps3 (snd _ _) 0) 0
    have hC3 : ComputableInPolyTime
        (fun z : ((RedABIn × List ℕ × List ℕ) × ℕ) × ℕ =>
          reachIn z.1.1.1.2.1 z.1.1.1.2.2.2
            (z.1.1.1.2.2.2.getD
              ((goodCompReps z.1.1.1.1 z.1.1.1.2.1 z.1.1.1.2.2.1 z.1.1.1.2.2.2).getD z.2 0) 0))
        enc3 (encList encNat) :=
      poly_of_fun_eq (computableInPolyTime_reachIn.comp ((hG3.prod hB3).prod hrVal))
        fun _ => by simp only [Function.comp_apply]
    refine anyWithInput hC3 ?_
    exact decide_eq' (snd _ _)
      (poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl)
  exact hXout.prod hYout

end ReduciblePairInABPolyTime

end Papers.arxiv_1610_04711
