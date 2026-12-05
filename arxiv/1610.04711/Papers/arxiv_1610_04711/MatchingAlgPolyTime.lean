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
public import Papers.arxiv_1610_04711.ExpansionPolyTime
public import Papers.arxiv_1610_04711.GraphPolyTime
public import Papers.arxiv_1610_04711.QExpansionPolyTime
import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Algorithm
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Data.List.GetD
import Papers.arxiv_1610_04711.WeightedExpansion

/-!
# Polynomial-Time Hall Violator Search (Lemma 3) and Explicit Weighted $q$-Expansion (Lemma 6)

This module complements `QExpansionPolyTime.lean` and `ExpansionPolyTime.lean` with executable
multi-tape Turing machine polynomial-time algorithms for:
- **Lemma 3**: `findHallViolator`, deciding whether a bipartite graph admits a
  $q$-expansion and, when none exists, returning a Hall-violating subset `X ⊆ A` with
  `|N(X)| < q * |X|` via alternating-path reachability from unmatched left-twin vertices;
- **Lemma 6**: `findWeightedQExpansionWithAlloc`, extending
  `findWeightedQExpansion` to also output the explicit integer edge-weight matrix `f` witnessing
  the weighted $q$-expansion in `G[X ∪ Y]`.
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib.Complexity Cslib.Algorithms.Lean.MaxFlow Turing.MultiTapeTM ComputableInPolyTime

section HallViolatorDefs

/-- One alternating-path layer step on left-twin vertex indices `0 .. q * nA - 1` relative to a
matching `M` on `buildLeftTwinGraph q adj (List.range nA) (List.range nB)`. -/
@[expose] def hallAltStep (q nA nB : ℕ) (adj : List (List Bool)) (M : List (ℕ × ℕ))
    (zL : List ℕ) : List ℕ :=
  let zR := (List.range nB).filter fun b =>
    (List.range nA).any fun a =>
      (adj.getD a []).getD b false &&
      (List.range q).any fun r => zL.any fun u => decide (u = a * q + r)
  (List.range (q * nA)).filter fun u =>
    zL.any (fun u' => decide (u' = u)) ||
    zR.any fun b =>
      M.any fun e =>
        (decide (e.1 = u) && decide (e.2 = q * nA + b)) ||
        (decide (e.1 = q * nA + b) && decide (e.2 = u))

/-- Executable **Lemma 3**: returns `none` iff `bipGraphOfAdj nA nB adj` has a
$q$-expansion from `Fin nA` into `Fin nB`, and `some X` with `|N(X)| < q * |X|` otherwise. -/
@[expose] def findHallViolator (q nA nB : ℕ) (adj : List (List Bool)) : Option (List ℕ) :=
  let M := (buildLeftTwinGraph q adj (List.range nA) (List.range nB)).maximumMatching
  let z0 := (List.range (q * nA)).filter fun u =>
    !(M.any fun e => decide (e.1 = u) || decide (e.2 = u))
  if decide (z0.length = 0) then none
  else
    let zL := (hallAltStep q nA nB adj M)^[q * nA] z0
    some ((List.range nA).filter fun a =>
      (List.range q).any fun r => zL.any fun u => decide (u = a * q + r))

end HallViolatorDefs

section HallViolatorCorrectness

private theorem hall_matching_bridge {q nA nB : ℕ} (hq : 1 ≤ q) (adj : List (List Bool)) :
    let T := buildLeftTwinGraph q adj (List.range nA) (List.range nB)
    let M : Finset ((Fin nA × Fin q) × Fin nB) :=
      Finset.univ.filter fun p =>
        (p.1.1.1 * q + p.1.2.1, q * nA + p.2.1) ∈ T.maximumMatching ∨
        (q * nA + p.2.1, p.1.1.1 * q + p.1.2.1) ∈ T.maximumMatching
    IsMaxMatching (leftTwinBool (bipGraphOfAdj nA nB adj) q) M ∧
    ∀ (i : Fin nA) (r : Fin q),
      (∃ j : Fin nB, ((i, r), j) ∈ M) ↔
        T.maximumMatching.any (fun e =>
          decide (e.1 = i.1 * q + r.1) || decide (e.2 = i.1 * q + r.1)) = true := by
  intro T M
  classical
  have hbr := buildLeftTwinGraph_maxMatching_bridge hq
    (adj := adj) (As := List.range nA) (Bs := List.range nB)
  have hlenA : (List.range nA).length = nA := List.length_range
  have hlenB : (List.range nB).length = nB := List.length_range
  let eA : Fin (List.range nA).length ≃ Fin nA := finCongr hlenA
  let eB : Fin (List.range nB).length ≃ Fin nB := finCongr hlenB
  have hH_eq : ∀ (i : Fin (List.range nA).length) (j : Fin (List.range nB).length),
      ((adj.getD ((List.range nA).getD i.1 0) []).getD ((List.range nB).getD j.1 0) false = true) ↔
      ((adj.getD (eA i).1 []).getD (eB j).1 false = true) := fun i j => by
    rw [List.getD_eq_getElem _ _ i.isLt, List.getElem_range,
      List.getD_eq_getElem _ _ j.isLt, List.getElem_range]
    rfl
  obtain ⟨hmax0, hiff0⟩ := hbr
  let M0 : Finset ((Fin (List.range nA).length × Fin q) × Fin (List.range nB).length) :=
    Finset.univ.filter fun p =>
      (p.1.1.1 * q + p.1.2.1, q * (List.range nA).length + p.2.1) ∈ T.maximumMatching ∨
      (q * (List.range nA).length + p.2.1, p.1.1.1 * q + p.1.2.1) ∈ T.maximumMatching
  let eP : ((Fin (List.range nA).length × Fin q) × Fin (List.range nB).length) ≃
      ((Fin nA × Fin q) × Fin nB) :=
    (eA.prodCongr (Equiv.refl _)).prodCongr eB
  have hM_img : M = M0.map eP.toEmbedding := by
    ext ⟨⟨i, r⟩, j⟩
    simp only [M, M0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨((eA.symm i, r), eB.symm j), ?_, by simp [eP]⟩
      simpa [eA, eB, hlenA] using h
    · rintro ⟨⟨⟨i₀, r₀⟩, j₀⟩, h, heq⟩
      obtain ⟨h1, rfl⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      simpa [eA, eB, hlenA] using h
  have hG_iff : ∀ p, leftTwinBool (bipGraphOfAdj nA nB adj) q (eP p) =
      leftTwinBool (bipartiteOfRel fun (i : Fin (List.range nA).length)
        (j : Fin (List.range nB).length) =>
        (adj.getD ((List.range nA).getD i.1 0) []).getD
          ((List.range nB).getD j.1 0) false = true) q p := by
    rintro ⟨⟨i, r⟩, j⟩
    rw [leftTwinBool_apply, leftTwinBool_apply]
    simp only [bipGraphOfAdj_adj_inl_inr, bipartiteOfRel_adj_inl_inr, eP]
    exact decide_eq_decide.mpr (hH_eq i j).symm
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun M' hM' => ?_⟩, fun i r => ?_⟩
  · intro p hp
    rw [hM_img, Finset.mem_map] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    rw [Equiv.toEmbedding_apply, hG_iff]
    exact hmax0.1.1 p₀ hp₀
  · intro u b₁ b₂ h1 h2
    rw [hM_img, Finset.mem_map] at h1 h2
    obtain ⟨⟨u₁, j₁⟩, hp₁, heq₁⟩ := h1
    obtain ⟨⟨u₂, j₂⟩, hp₂, heq₂⟩ := h2
    obtain ⟨hu₁, rfl⟩ := Prod.mk.inj heq₁
    obtain ⟨hu₂, rfl⟩ := Prod.mk.inj heq₂
    have hu : u₁ = u₂ := (eA.prodCongr (Equiv.refl _)).injective (hu₁.trans hu₂.symm)
    subst hu
    exact congrArg eB (hmax0.1.2.1 u₁ j₁ j₂ hp₁ hp₂)
  · intro u₁ u₂ b h1 h2
    rw [hM_img, Finset.mem_map] at h1 h2
    obtain ⟨⟨u₁', j₁⟩, hp₁, heq₁⟩ := h1
    obtain ⟨⟨u₂', j₂⟩, hp₂, heq₂⟩ := h2
    obtain ⟨rfl, hj₁⟩ := Prod.mk.inj heq₁
    obtain ⟨rfl, hj₂⟩ := Prod.mk.inj heq₂
    have hj : j₁ = j₂ := eB.injective (hj₁.trans hj₂.symm)
    subst hj
    exact congrArg (eA.prodCongr (Equiv.refl _)) (hmax0.1.2.2 u₁' u₂' j₁ hp₁ hp₂)
  · let M0' := M'.map eP.symm.toEmbedding
    have hM0' : IsMatching (leftTwinBool (bipartiteOfRel fun (i : Fin (List.range nA).length)
        (j : Fin (List.range nB).length) =>
        (adj.getD ((List.range nA).getD i.1 0) []).getD
          ((List.range nB).getD j.1 0) false = true) q) M0' := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hp
        rw [Equiv.toEmbedding_apply, ← hG_iff, Equiv.apply_symm_apply]
        exact hM'.1 q' hq'
      · intro u b₁ b₂ h1 h2
        obtain ⟨⟨u₁, j₁⟩, hp₁, heq₁⟩ := Finset.mem_map.mp h1
        obtain ⟨⟨u₂, j₂⟩, hp₂, heq₂⟩ := Finset.mem_map.mp h2
        obtain ⟨hu₁, rfl⟩ := Prod.mk.inj heq₁
        obtain ⟨hu₂, rfl⟩ := Prod.mk.inj heq₂
        have hu : u₁ = u₂ := (eA.prodCongr (Equiv.refl _)).symm.injective (hu₁.trans hu₂.symm)
        subst hu
        exact congrArg eB.symm (hM'.2.1 u₁ j₁ j₂ hp₁ hp₂)
      · intro u₁ u₂ b h1 h2
        obtain ⟨⟨u₁', j₁⟩, hp₁, heq₁⟩ := Finset.mem_map.mp h1
        obtain ⟨⟨u₂', j₂⟩, hp₂, heq₂⟩ := Finset.mem_map.mp h2
        obtain ⟨rfl, hj₁⟩ := Prod.mk.inj heq₁
        obtain ⟨rfl, hj₂⟩ := Prod.mk.inj heq₂
        have hj : j₁ = j₂ := eB.symm.injective (hj₁.trans hj₂.symm)
        subst hj
        exact congrArg (eA.prodCongr (Equiv.refl _)).symm (hM'.2.2 u₁' u₂' j₁ hp₁ hp₂)
    have hle := hmax0.2 M0' hM0'
    rw [hM_img, Finset.card_map]
    exact (Finset.card_map eP.symm.toEmbedding).symm ▸ hle
  · have h1 := hiff0 (eA.symm i) r
    have hLHS : (∃ j : Fin nB, ((i, r), j) ∈ M) ↔
        ∃ j : Fin (List.range nB).length, ((eA.symm i, r), j) ∈ M0 := by
      constructor
      · rintro ⟨j, hj⟩
        rw [hM_img, Finset.mem_map] at hj
        obtain ⟨⟨⟨i₀, r₀⟩, j₀⟩, hm, heq⟩ := hj
        obtain ⟨h1', rfl⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
        exact ⟨j₀, by simpa using hm⟩
      · rintro ⟨j, hj⟩
        exact ⟨eB j, hM_img ▸ Finset.mem_map.mpr ⟨((eA.symm i, r), j), hj, by simp [eP]⟩⟩
    rw [hLHS, h1]
    simp [eA, T]

/-- **Completeness / exact decision equivalence for Lemma 3**: for `1 ≤ q`,
`findHallViolator q nA nB adj = none` iff `bipGraphOfAdj nA nB adj` has a $q$-expansion. -/
theorem findHallViolator_eq_none_iff {q nA nB : ℕ} (hq : 1 ≤ q) (adj : List (List Bool)) :
    findHallViolator q nA nB adj = none ↔ HasQExpansion (bipGraphOfAdj nA nB adj) q := by
  classical
  let H := bipGraphOfAdj nA nB adj
  let T := buildLeftTwinGraph q adj (List.range nA) (List.range nB)
  let M : Finset ((Fin nA × Fin q) × Fin nB) :=
    Finset.univ.filter fun p =>
      (p.1.1.1 * q + p.1.2.1, q * nA + p.2.1) ∈ T.maximumMatching ∨
      (q * nA + p.2.1, p.1.1.1 * q + p.1.2.1) ∈ T.maximumMatching
  obtain ⟨hmaxM, hmatch_iff⟩ := hall_matching_bridge hq adj
  have hlt_off : ∀ (a : Fin nA) (r : Fin q), a.1 * q + r.1 < q * nA := fun a r => by
    have h1 : (a.1 + 1) * q ≤ nA * q := Nat.mul_le_mul_right q a.isLt
    have h2 : a.1 * q + q = (a.1 + 1) * q := by ring
    have h3 : q * nA = nA * q := mul_comm _ _
    omega
  have hz0_iff :
      ((List.range (q * nA)).filter fun u =>
        !(T.maximumMatching.any fun e => decide (e.1 = u) || decide (e.2 = u))).length = 0 ↔
      ∀ (a : Fin nA) (r : Fin q), ∃ j : Fin nB, ((a, r), j) ∈ M := by
    rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    constructor
    · intro h a r
      have hnot := h (a.1 * q + r.1)
      simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', not_and] at hnot
      have htrue := hnot (hlt_off a r)
      cases hb : T.maximumMatching.any (fun e =>
          decide (e.1 = a.1 * q + r.1) || decide (e.2 = a.1 * q + r.1)) with
      | true => exact (hmatch_iff a r).mpr hb
      | false => exact absurd hb htrue
    · intro hall u hu
      simp only [List.mem_filter, List.mem_range, Bool.not_eq_true'] at hu
      obtain ⟨hu_lt, hu_un⟩ := hu
      have hqpos : 0 < q := by omega
      have ha_lt : u / q < nA := by
        rw [Nat.div_lt_iff_lt_mul hqpos]; rw [mul_comm]; exact hu_lt
      have hr_lt : u % q < q := Nat.mod_lt u hqpos
      have hu_eq : (u / q) * q + u % q = u := by
        have := Nat.div_add_mod u q; rw [mul_comm] at this; exact this
      have hsat :=
        (hmatch_iff ⟨u / q, ha_lt⟩ ⟨u % q, hr_lt⟩).mp (hall ⟨u / q, ha_lt⟩ ⟨u % q, hr_lt⟩)
      rw [hu_eq] at hsat
      rw [hsat] at hu_un
      exact Bool.noConfusion hu_un
  unfold findHallViolator
  dsimp only
  rw [show (if decide (((List.range (q * nA)).filter fun u =>
      !(T.maximumMatching.any fun e => decide (e.1 = u) || decide (e.2 = u))).length = 0) = true
      then none else some _) = none ↔
      ((List.range (q * nA)).filter fun u =>
        !(T.maximumMatching.any fun e => decide (e.1 = u) || decide (e.2 = u))).length = 0 by
    by_cases h : ((List.range (q * nA)).filter fun u =>
        !(T.maximumMatching.any fun e => decide (e.1 = u) || decide (e.2 = u))).length = 0
    · simp [h]
    · simp [h]]
  rw [hz0_iff]
  constructor
  · intro hall
    rw [hasQExpansion_iff]
    let f : Fin nA × Fin q → Fin nB := fun p => Classical.choose (hall p.1 p.2)
    have hf : ∀ p, (p, f p) ∈ M := fun p => Classical.choose_spec (hall p.1 p.2)
    have hfinj : Function.Injective f := fun p₁ p₂ heq =>
      hmaxM.1.2.2 p₁ p₂ (f p₁) (hf p₁) (heq ▸ hf p₂)
    refine ⟨fun a => Finset.univ.image fun r : Fin q => f (a, r), ?_, ?_, ?_⟩
    · intro a b hb
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hb
      have hadj := hmaxM.1.1 ((a, r), f (a, r)) (hf (a, r))
      exact (leftTwinBool_eq_true_iff _ _ _).mp hadj
    · intro a
      rw [Finset.card_image_of_injective _ fun r₁ r₂ h => (Prod.mk.inj (hfinj h)).2]
      simp
    · intro a₁ a₂ hne
      rw [Finset.disjoint_left]
      intro b h1 h2
      obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨r₂, -, heq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj (hfinj heq.symm)).1
  · intro hexp
    obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hexp
    -- Build a matching `M'` of size `q * nA` from `V`.
    have hex_emb : ∀ a : Fin nA, ∃ e : Fin q ↪ Fin nB, ∀ r, e r ∈ V a := fun a => by
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hVcard a)
      let eqS : S ≃ Fin q := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hScard)
      exact ⟨eqS.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩,
        fun r => hSsub (eqS.symm r).2⟩
    let emb : Fin nA → (Fin q ↪ Fin nB) := fun a => Classical.choose (hex_emb a)
    have hemb : ∀ a r, emb a r ∈ V a := fun a => Classical.choose_spec (hex_emb a)
    let M' : Finset ((Fin nA × Fin q) × Fin nB) :=
      Finset.univ.image fun p : Fin nA × Fin q => (p, emb p.1 p.2)
    have hM'_match : IsMatching (leftTwinBool H q) M' := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨⟨a, r⟩, -, rfl⟩ := Finset.mem_image.mp hp
        exact (leftTwinBool_eq_true_iff _ _ _).mpr (hVadj a (emb a r) (hemb a r))
      · intro u b₁ b₂ h1 h2
        obtain ⟨u₁, -, heq1⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, -, heq2⟩ := Finset.mem_image.mp h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
        rfl
      · intro u₁ u₂ b h1 h2
        obtain ⟨⟨a₁, r₁⟩, -, heq1⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨a₂, r₂⟩, -, heq2⟩ := Finset.mem_image.mp h2
        obtain ⟨rfl, hb1⟩ := Prod.mk.inj heq1
        obtain ⟨rfl, hb2⟩ := Prod.mk.inj heq2
        have ha : a₁ = a₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hVdisj hne) (hemb a₁ r₁)
            ((hb1.trans hb2.symm) ▸ hemb a₂ r₂)
        subst ha
        exact Prod.ext rfl ((emb a₁).injective (hb1.trans hb2.symm))
    have hM'_card : M'.card = q * nA := by
      rw [Finset.card_image_of_injective _ fun p₁ p₂ h => (Prod.mk.inj h).1]
      simp [mul_comm]
    have hM_card : M.card = q * nA := by
      have hge : q * nA ≤ M.card := hM'_card ▸ hmaxM.2 M' hM'_match
      have hle : M.card ≤ q * nA := calc
        M.card ≤ Fintype.card (Fin nA × Fin q) := hmaxM.1.card_le_card_left
        _ = q * nA := by simp [mul_comm]
      omega
    have hml_eq : matchedLeft M = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [card_matchedLeft hmaxM.1, hM_card]
      simp [mul_comm]
    intro a r
    exact mem_matchedLeft.mp (hml_eq ▸ Finset.mem_univ (a, r))

/-- **Soundness of executable Lemma 3**: whenever `findHallViolator q nA nB adj`
returns `some X` (`1 ≤ q`), `X` is a duplicate-free subset of `{0, ..., nA - 1}` violating the
$q$-expansion Hall condition: `|N(X)| < q * |X|`. -/
theorem findHallViolator_sound {q nA nB : ℕ} (hq : 1 ≤ q) {adj : List (List Bool)} {X : List ℕ}
    (h : findHallViolator q nA nB adj = some X) :
    X.Nodup ∧ (∀ a ∈ X, a < nA) ∧
    (rightNeighbors (bipGraphOfAdj nA nB adj)
      (Finset.univ.filter fun a : Fin nA => a.1 ∈ X)).card <
      q * (Finset.univ.filter fun a : Fin nA => a.1 ∈ X).card := by
  classical
  let H := bipGraphOfAdj nA nB adj
  let G := leftTwinBool H q
  let T := buildLeftTwinGraph q adj (List.range nA) (List.range nB)
  let M : Finset ((Fin nA × Fin q) × Fin nB) :=
    Finset.univ.filter fun p =>
      (p.1.1.1 * q + p.1.2.1, q * nA + p.2.1) ∈ T.maximumMatching ∨
      (q * nA + p.2.1, p.1.1.1 * q + p.1.2.1) ∈ T.maximumMatching
  obtain ⟨hmaxM, hmatch_iff⟩ := hall_matching_bridge hq adj
  let z0 := (List.range (q * nA)).filter fun u =>
    !(T.maximumMatching.any fun e => decide (e.1 = u) || decide (e.2 = u))
  have hlt_off : ∀ (a : Fin nA) (r : Fin q), a.1 * q + r.1 < q * nA := fun a r => by
    have h1 : (a.1 + 1) * q ≤ nA * q := Nat.mul_le_mul_right q a.isLt
    have h2 : a.1 * q + q = (a.1 + 1) * q := by ring
    have h3 : q * nA = nA * q := mul_comm _ _
    omega
  have hL_inj : ∀ {a₁ a₂ : Fin nA} {r₁ r₂ : Fin q},
      a₁.1 * q + r₁.1 = a₂.1 * q + r₂.1 → a₁ = a₂ ∧ r₁ = r₂ := by
    intro a₁ a₂ r₁ r₂ heq
    have hdiv : a₁.1 = a₂.1 := by
      have h1 := congrArg (· / q) heq
      rw [mul_comm a₁.1 q, mul_comm a₂.1 q,
        Nat.mul_add_div (by omega : 0 < q), Nat.mul_add_div (by omega : 0 < q),
        Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt, add_zero, add_zero] at h1
      exact h1
    have hmul : a₁.1 * q = a₂.1 * q := congrArg (· * q) hdiv
    exact ⟨Fin.ext hdiv, Fin.ext (by omega)⟩
  unfold findHallViolator at h
  dsimp only at h
  by_cases hz0_nil : z0.length = 0
  · rw [show ((List.range (q * nA)).filter fun u =>
        !(T.maximumMatching.any fun e => decide (e.1 = u) || decide (e.2 = u))).length = 0
        from hz0_nil] at h
    simp at h
  · have hz0_ne : z0 ≠ [] := fun hn => hz0_nil (by simp [hn])
    have hXeq : X = (List.range nA).filter fun a =>
        (List.range q).any fun r =>
          ((hallAltStep q nA nB adj T.maximumMatching)^[q * nA] z0).any fun u =>
            decide (u = a * q + r) := by
      rw [show decide (((List.range (q * nA)).filter fun u =>
            !(T.maximumMatching.any fun e => decide (e.1 = u) || decide (e.2 = u))).length = 0)
            = false from decide_eq_false hz0_nil] at h
      simpa [z0] using h.symm
    have hXnd : X.Nodup := hXeq ▸ List.nodup_range.filter _
    have hXlt : ∀ a ∈ X, a < nA := fun a ha => by
      rw [hXeq] at ha; exact List.mem_range.mp (List.mem_filter.mp ha).1
    refine ⟨hXnd, hXlt, ?_⟩
    -- Bridge `hallAltStep^[j] z0` to `altLeft G M j`.
    have halt_bridge : ∀ j (a : Fin nA) (r : Fin q),
        a.1 * q + r.1 ∈ (hallAltStep q nA nB adj T.maximumMatching)^[j] z0 ↔
          (a, r) ∈ altLeft G M j := by
      intro j
      induction j with
      | zero =>
        intro a r
        simp only [Function.iterate_zero, id_eq, z0, List.mem_filter, List.mem_range,
          hlt_off a r, true_and, Bool.not_eq_true', mem_altLeft_zero, mem_matchedLeft]
        rw [hmatch_iff a r]
        cases T.maximumMatching.any fun e =>
            decide (e.1 = a.1 * q + r.1) || decide (e.2 = a.1 * q + r.1) <;> simp
      | succ j ih =>
        intro a r
        rw [Function.iterate_succ_apply', mem_altLeft_succ]
        unfold hallAltStep
        simp only [List.mem_filter, List.mem_range, hlt_off a r, true_and, Bool.or_eq_true,
          List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨u', hu', hu'eq⟩ |
            ⟨b, ⟨hb, a', ha', hadj_b, r', hr', u', hu', hu'eq⟩, e, heM, he_eq⟩)
          · exact Or.inl ((ih a r).mp (hu'eq ▸ hu'))
          · right
            refine ⟨⟨b, hb⟩, ?_, ?_⟩
            · simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl (by rwa [← h1, ← h2])
              · exact Or.inr (by rwa [← h1, ← h2])
            · rw [mem_altRight]
              refine ⟨(⟨a', ha'⟩, ⟨r', hr'⟩), (ih ⟨a', ha'⟩ ⟨r', hr'⟩).mp (hu'eq ▸ hu'), ?_⟩
              exact (leftTwinBool_eq_true_iff H q _).mpr ((bipGraphOfAdj_adj_inl_inr ..).mpr hadj_b)
        · rintro (hprev | ⟨b, hbM, hbR⟩)
          · exact Or.inl ⟨a.1 * q + r.1, (ih a r).mpr hprev, rfl⟩
          · right
            rw [mem_altRight] at hbR
            obtain ⟨⟨a', r'⟩, ha'r', hadj'⟩ := hbR
            have hadj_b : (adj.getD a'.1 []).getD b.1 false = true :=
              (bipGraphOfAdj_adj_inl_inr ..).mp ((leftTwinBool_eq_true_iff H q _).mp hadj')
            refine ⟨b.1, ⟨b.isLt, a'.1, a'.isLt, hadj_b, r'.1, r'.isLt,
              a'.1 * q + r'.1, (ih a' r').mpr ha'r', rfl⟩, ?_⟩
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hbM
            rcases hbM with h1 | h2
            · exact ⟨(a.1 * q + r.1, q * nA + b.1), h1, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨(q * nA + b.1, a.1 * q + r.1), h2, Or.inr ⟨rfl, rfl⟩⟩
    -- Stabilization at `j = q * nA`.
    have hno_aug : ∀ p, ¬ IsAugmentingPath G M p := fun _ => hmaxM.not_isAugmentingPath
    have hnoShort := noShortAug_of_forall_not_isAugmentingPath hmaxM.1 hno_aug (q * nA + 1)
    have hstable : altLeft G M (q * nA + 1) = altLeft G M (q * nA) := by
      have hex_eq : ∃ k ≤ q * nA, altLeft G M (k + 1) = altLeft G M k := by
        by_contra hnone
        push Not at hnone
        have hlt : ∀ k ≤ q * nA + 1, k ≤ (altLeft G M k).card := by
          intro k
          induction k with
          | zero => intro _; exact Nat.zero_le _
          | succ k ih =>
            intro hk
            have h1 := ih (by omega)
            have hsub : altLeft G M k ⊆ altLeft G M (k + 1) := altLeft_mono (Nat.le_succ k)
            have hssub : altLeft G M k ⊂ altLeft G M (k + 1) :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnone k (by omega) h.symm⟩
            have hcard_lt := Finset.card_lt_card hssub
            omega
        have hbound := hlt (q * nA + 1) le_rfl
        have huniv : (altLeft G M (q * nA + 1)).card ≤ q * nA := by
          have := Finset.card_le_univ (altLeft G M (q * nA + 1))
          simpa [mul_comm] using this
        omega
      obtain ⟨k₀, hk₀_le, hk₀_eq⟩ := hex_eq
      have hconst : ∀ d, altLeft G M (k₀ + d) = altLeft G M k₀ := by
        intro d
        induction d with
        | zero => rfl
        | succ d ih =>
          ext u
          rw [← Nat.add_assoc, mem_altLeft_succ, altRight, ih, ← altRight, ← mem_altLeft_succ,
            hk₀_eq]
      have h1 := hconst (q * nA + 1 - k₀)
      have h2 := hconst (q * nA - k₀)
      rw [Nat.add_sub_of_le (by omega : k₀ ≤ q * nA + 1)] at h1
      rw [Nat.add_sub_of_le hk₀_le] at h2
      exact h1.trans h2.symm
    have hRsub : altRight G M (q * nA) ⊆ matchedRight M := hnoShort (q * nA) (by omega)
    -- `altLeft 0` is nonempty because `z0 ≠ []`.
    have hz0_nonempty : (altLeft G M 0).Nonempty := by
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil z0 hz0_ne
      have hult : u < q * nA := List.mem_range.mp (List.mem_filter.mp hu).1
      have hqpos : 0 < q := by omega
      have ha_lt : u / q < nA := by
        rw [Nat.div_lt_iff_lt_mul hqpos]; rw [mul_comm]; exact hult
      have hr_lt : u % q < q := Nat.mod_lt u hqpos
      have hu_eq : (u / q) * q + u % q = u := by
        have := Nat.div_add_mod u q; rw [mul_comm] at this; exact this
      exact ⟨(⟨u / q, ha_lt⟩, ⟨u % q, hr_lt⟩), (halt_bridge 0 _ _).mp (by simpa [hu_eq] using hu)⟩
    -- Compare `(altRight (q * nA)).card` with `(altLeft (q * nA)).card`.
    have hR_lt_L : (altRight G M (q * nA)).card < (altLeft G M (q * nA)).card := by
      obtain ⟨u₀, hu₀⟩ := hz0_nonempty
      let matchedInL : Finset (Fin nA × Fin q) := altLeft G M (q * nA) ∩ matchedLeft M
      have hR_le : (altRight G M (q * nA)).card ≤ matchedInL.card := by
        have hmem_iff := fun v => mem_altRight_iff_of_stable hmaxM.1 hstable hRsub (v := v)
        let partner : Fin nB → Fin nA × Fin q := fun b =>
          if hb : b ∈ altRight G M (q * nA) then Classical.choose ((hmem_iff b).mp hb)
          else u₀
        refine Finset.card_le_card_of_injOn partner (fun b hb => ?_) (fun b₁ hb₁ b₂ hb₂ heq => ?_)
        · rw [Finset.mem_coe] at hb
          simp only [Finset.mem_coe, partner, hb, ↓reduceDIte, matchedInL, Finset.mem_inter,
            mem_matchedLeft]
          have hspec := Classical.choose_spec ((hmem_iff b).mp hb)
          exact ⟨hspec.2, b, hspec.1⟩
        · rw [Finset.mem_coe] at hb₁ hb₂
          simp only [partner, hb₁, hb₂, ↓reduceDIte] at heq
          have h1 := (Classical.choose_spec ((hmem_iff b₁).mp hb₁)).1
          have h2 := (Classical.choose_spec ((hmem_iff b₂).mp hb₂)).1
          exact hmaxM.1.2.1 _ b₁ b₂ h1 (heq ▸ h2)
      have hu₀_in : u₀ ∈ altLeft G M (q * nA) := altLeft_mono (Nat.zero_le _) hu₀
      have hu₀_not : u₀ ∉ matchedInL := fun hm =>
        (mem_altLeft_zero.mp hu₀) (Finset.mem_inter.mp hm).2
      have hssub : matchedInL ⊂ altLeft G M (q * nA) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h => hu₀_not (h ▸ hu₀_in)⟩
      exact lt_of_le_of_lt hR_le (Finset.card_lt_card hssub)
    -- Relate `Xfin` to `(altLeft G M (q * nA)).image Prod.fst`.
    let Xfin : Finset (Fin nA) := Finset.univ.filter fun a => a.1 ∈ X
    have hXfin_eq : Xfin = (altLeft G M (q * nA)).image Prod.fst := by
      ext a
      simp only [Xfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hXeq,
        List.mem_filter, List.mem_range, a.isLt, List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨r, hr, u, hu, rfl⟩
        exact ⟨(a, ⟨r, hr⟩), (halt_bridge (q * nA) a ⟨r, hr⟩).mp hu, rfl⟩
      · rintro ⟨⟨a', r⟩, hmem, rfl⟩
        exact ⟨r.1, r.isLt, a'.1 * q + r.1, (halt_bridge (q * nA) a' r).mpr hmem, rfl⟩
    have hL_le_qX : (altLeft G M (q * nA)).card ≤ q * Xfin.card := by
      have hsub : altLeft G M (q * nA) ⊆ Xfin ×ˢ (Finset.univ : Finset (Fin q)) := by
        intro p hp
        exact Finset.mem_product.mpr
          ⟨hXfin_eq ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_univ _⟩
      calc (altLeft G M (q * nA)).card
          ≤ (Xfin ×ˢ (Finset.univ : Finset (Fin q))).card := Finset.card_le_card hsub
        _ = q * Xfin.card := by simp [mul_comm]
    have hN_sub : rightNeighbors H Xfin ⊆ altRight G M (q * nA) := by
      intro b hb
      obtain ⟨a, haX, hadj⟩ := mem_rightNeighbors.mp hb
      rw [hXfin_eq] at haX
      obtain ⟨⟨a', r⟩, hmem, rfl⟩ := Finset.mem_image.mp haX
      rw [mem_altRight]
      exact ⟨(a', r), hmem, (leftTwinBool_eq_true_iff H q _).mpr hadj⟩
    exact lt_of_le_of_lt (Finset.card_le_card hN_sub) (lt_of_lt_of_le hR_lt_L hL_le_qX)

end HallViolatorCorrectness

section HallViolatorPolyTime

attribute [local irreducible] encGraph encNat encUnary encList encPair encBool encOption

private abbrev HallPar := (ℕ × ℕ × ℕ) × (List (List Bool) × List (ℕ × ℕ))

private abbrev encHallPar : HallPar ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encList (encList encBool)) (encList (encPair encNat encNat)))

private theorem poly_hallAltStep :
    ComputableInPolyTime
      (fun p : HallPar × List ℕ =>
        hallAltStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2)
      (encPair encHallPar (encList encUnary)) (encList encUnary) := by
  let InTy := HallPar × List ℕ
  let encIn := encPair encHallPar (encList encUnary)
  have hq : ComputableInPolyTime (fun p : InTy => p.1.1.1) encIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
  have hnA : ComputableInPolyTime (fun p : InTy => p.1.1.2.1) encIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))) fun _ => rfl
  have hnB : ComputableInPolyTime (fun p : InTy => p.1.1.2.2) encIn encUnary :=
    poly_of_fun_eq ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))) fun _ => rfl
  have hadj : ComputableInPolyTime (fun p : InTy => p.1.2.1) encIn (encList (encList encBool)) :=
    poly_of_fun_eq ((fst _ _).comp ((snd _ _).comp (fst _ _))) fun _ => rfl
  have hM : ComputableInPolyTime (fun p : InTy => p.1.2.2)
      encIn (encList (encPair encNat encNat)) :=
    poly_of_fun_eq ((snd _ _).comp ((snd _ _).comp (fst _ _))) fun _ => rfl
  have hzL : ComputableInPolyTime (fun p : InTy => p.2) encIn (encList encUnary) := snd _ _
  have hzR : ComputableInPolyTime
      (fun p : InTy =>
        (List.range p.1.1.2.2).filter fun b =>
          (List.range p.1.1.2.1).any fun a =>
            (p.1.2.1.getD a []).getD b false &&
            (List.range p.1.1.1).any fun r => p.2.any fun u => decide (u = a * p.1.1.1 + r))
      encIn (encList encUnary) := by
    refine filterWithInput (unary_range' hnB) ?_
    let enc1 := encPair encIn encUnary
    have hnA1 : ComputableInPolyTime (fun x : InTy × ℕ => x.1.1.1.2.1) enc1 encUnary :=
      poly_of_fun_eq (hnA.comp (fst _ _)) fun _ => rfl
    refine anyWithInput (unary_range' hnA1) ?_
    let enc2 := encPair enc1 encUnary
    have hadj2 : ComputableInPolyTime (fun y : (InTy × ℕ) × ℕ => y.1.1.1.2.1)
        enc2 (encList (encList encBool)) :=
      poly_of_fun_eq (hadj.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hb2 : ComputableInPolyTime (fun y : (InTy × ℕ) × ℕ => y.1.2) enc2 encUnary :=
      poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
    have hq2 : ComputableInPolyTime (fun y : (InTy × ℕ) × ℕ => y.1.1.1.1.1) enc2 encUnary :=
      poly_of_fun_eq (hq.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hEdge : ComputableInPolyTime
        (fun y : (InTy × ℕ) × ℕ => (y.1.1.1.2.1.getD y.2 []).getD y.1.2 false) enc2 encBool :=
      listGetDWithInput (listGetDWithInput hadj2 (snd _ _) []) hb2 false
    have hAnyR : ComputableInPolyTime
        (fun y : (InTy × ℕ) × ℕ =>
          (List.range y.1.1.1.1.1).any fun r =>
            y.1.1.2.any fun u => decide (u = y.2 * y.1.1.1.1.1 + r))
        enc2 encBool := by
      refine anyWithInput (unary_range' hq2) ?_
      let enc3 := encPair enc2 encUnary
      have hzL3 : ComputableInPolyTime (fun z : ((InTy × ℕ) × ℕ) × ℕ => z.1.1.1.2)
          enc3 (encList encUnary) :=
        poly_of_fun_eq (hzL.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))) fun _ => rfl
      have htarget3 : ComputableInPolyTime
          (fun z : ((InTy × ℕ) × ℕ) × ℕ => z.1.2 * z.1.1.1.1.1.1 + z.2) enc3 encUnary :=
        unary_add'
          (unary_mul' (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl)
            (poly_of_fun_eq (hq2.comp (fst _ _)) fun _ => rfl))
          (snd _ _)
      exact anyWithInput hzL3
        (unary_eq' (snd _ _) (poly_of_fun_eq (htarget3.comp (fst _ _)) fun _ => rfl))
    exact bool_and' hEdge hAnyR
  refine poly_of_fun_eq (filterWithInput (unary_range' (unary_mul' hq hnA)) ?_) fun p => by
    rw [hallAltStep]
  let enc1 := encPair encIn encUnary
  have h1 : ComputableInPolyTime
      (fun x : InTy × ℕ => x.1.2.any fun u' => decide (u' = x.2)) enc1 encBool :=
    anyWithInput (poly_of_fun_eq (hzL.comp (fst _ _)) fun _ => rfl)
      (unary_eq' (snd _ _) (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl))
  have hzR1 : ComputableInPolyTime
      (fun x : InTy × ℕ =>
        (List.range x.1.1.1.2.2).filter fun b =>
          (List.range x.1.1.1.2.1).any fun a =>
            (x.1.1.2.1.getD a []).getD b false &&
            (List.range x.1.1.1.1).any fun r =>
              x.1.2.any fun u => decide (u = a * x.1.1.1.1 + r))
      enc1 (encList encUnary) :=
    poly_of_fun_eq (hzR.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
  have h2 : ComputableInPolyTime
      (fun x : InTy × ℕ =>
        ((List.range x.1.1.1.2.2).filter fun b =>
          (List.range x.1.1.1.2.1).any fun a =>
            (x.1.1.2.1.getD a []).getD b false &&
            (List.range x.1.1.1.1).any fun r =>
              x.1.2.any fun u => decide (u = a * x.1.1.1.1 + r)).any fun b =>
          x.1.1.2.2.any fun e =>
            (decide (e.1 = x.2) && decide (e.2 = x.1.1.1.1 * x.1.1.1.2.1 + b)) ||
            (decide (e.1 = x.1.1.1.1 * x.1.1.1.2.1 + b) && decide (e.2 = x.2)))
      enc1 encBool := by
    refine anyWithInput hzR1 ?_
    let enc2 := encPair enc1 encUnary
    have hM2 : ComputableInPolyTime (fun y : (InTy × ℕ) × ℕ => y.1.1.1.2.2)
        enc2 (encList (encPair encNat encNat)) :=
      poly_of_fun_eq (hM.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hu2 : ComputableInPolyTime (fun y : (InTy × ℕ) × ℕ => y.1.2) enc2 encNat :=
      poly_of_fun_eq (unary_to_binary.comp ((snd _ _).comp (fst _ _)))
        fun _ => by simp only [Function.comp_apply]
    have hq2 : ComputableInPolyTime (fun y : (InTy × ℕ) × ℕ => y.1.1.1.1.1) enc2 encUnary :=
      poly_of_fun_eq (hq.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hnA2 : ComputableInPolyTime (fun y : (InTy × ℕ) × ℕ => y.1.1.1.1.2.1) enc2 encUnary :=
      poly_of_fun_eq (hnA.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hrhs2 : ComputableInPolyTime
        (fun y : (InTy × ℕ) × ℕ => y.1.1.1.1.1 * y.1.1.1.1.2.1 + y.2) enc2 encNat :=
      poly_of_fun_eq (unary_to_binary.comp (unary_add' (unary_mul' hq2 hnA2) (snd _ _)))
        fun _ => by simp only [Function.comp_apply]
    refine anyWithInput hM2 ?_
    let enc3 := encPair enc2 (encPair encNat encNat)
    have he1 : ComputableInPolyTime (fun z : ((InTy × ℕ) × ℕ) × ℕ × ℕ => z.2.1) enc3 encNat :=
      poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
    have he2 : ComputableInPolyTime (fun z : ((InTy × ℕ) × ℕ) × ℕ × ℕ => z.2.2) enc3 encNat :=
      poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
    have hu3 : ComputableInPolyTime (fun z : ((InTy × ℕ) × ℕ) × ℕ × ℕ => z.1.1.2) enc3 encNat :=
      poly_of_fun_eq (hu2.comp (fst _ _)) fun _ => rfl
    have hrhs3 : ComputableInPolyTime
        (fun z : ((InTy × ℕ) × ℕ) × ℕ × ℕ => z.1.1.1.1.1.1 * z.1.1.1.1.1.2.1 + z.1.2)
        enc3 encNat := poly_of_fun_eq (hrhs2.comp (fst _ _)) fun _ => rfl
    exact bool_or' (bool_and' (decide_eq' he1 hu3) (decide_eq' he2 hrhs3))
      (bool_and' (decide_eq' he1 hrhs3) (decide_eq' he2 hu3))
  exact bool_or' h1 h2

/-- **Polynomial-time certificate for Lemma 3**: `findHallViolator` runs in
polynomial time on unary `q, nA, nB` and adjacency matrix `adj`. -/
theorem computableInPolyTime_findHallViolator :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List Bool) => findHallViolator p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary (encList (encList encBool)))))
      (encOption (encList encUnary)) := by
  let QIn := ℕ × ℕ × ℕ × List (List Bool)
  let encQIn := encPair encUnary (encPair encUnary (encPair encUnary (encList (encList encBool))))
  have hq : ComputableInPolyTime (fun p : QIn => p.1) encQIn encUnary := fst _ _
  have hnA : ComputableInPolyTime (fun p : QIn => p.2.1) encQIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hnB : ComputableInPolyTime (fun p : QIn => p.2.2.1) encQIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp ((snd _ _).comp (snd _ _))) fun _ => rfl
  have hadj : ComputableInPolyTime (fun p : QIn => p.2.2.2)
      encQIn (encList (encList encBool)) :=
    poly_of_fun_eq ((snd _ _).comp ((snd _ _).comp (snd _ _))) fun _ => rfl
  have hM : ComputableInPolyTime
      (fun p : QIn =>
        (buildLeftTwinGraph p.1 p.2.2.2 (List.range p.2.1) (List.range p.2.2.1)).maximumMatching)
      encQIn (encList (encPair encNat encNat)) :=
    poly_of_fun_eq
      (Graph.computableInPolyTime_maximumMatching.comp
        (poly_buildLeftTwinGraph.comp
          ((hq.prod hadj).prod ((unary_range' hnA).prod (unary_range' hnB)))))
      fun _ => by simp only [Function.comp_apply]
  have hqnA : ComputableInPolyTime (fun p : QIn => p.1 * p.2.1) encQIn encUnary :=
    unary_mul' hq hnA
  have hz0 : ComputableInPolyTime
      (fun p : QIn =>
        (List.range (p.1 * p.2.1)).filter fun u =>
          !((buildLeftTwinGraph p.1 p.2.2.2 (List.range p.2.1)
            (List.range p.2.2.1)).maximumMatching.any fun e =>
              decide (e.1 = u) || decide (e.2 = u)))
      encQIn (encList encUnary) := by
    refine filterWithInput (unary_range' hqnA) ?_
    let enc1 := encPair encQIn encUnary
    have hM1 : ComputableInPolyTime
        (fun x : QIn × ℕ =>
          (buildLeftTwinGraph x.1.1 x.1.2.2.2 (List.range x.1.2.1)
            (List.range x.1.2.2.1)).maximumMatching)
        enc1 (encList (encPair encNat encNat)) :=
      poly_of_fun_eq (hM.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
    have hu1 : ComputableInPolyTime (fun x : QIn × ℕ => x.2) enc1 encNat :=
      poly_of_fun_eq (unary_to_binary.comp (snd _ _)) fun _ => by simp only [Function.comp_apply]
    have hany : ComputableInPolyTime
        (fun x : QIn × ℕ =>
          (buildLeftTwinGraph x.1.1 x.1.2.2.2 (List.range x.1.2.1)
            (List.range x.1.2.2.1)).maximumMatching.any fun e =>
              decide (e.1 = x.2) || decide (e.2 = x.2))
        enc1 encBool := by
      refine anyWithInput hM1 ?_
      let enc2 := encPair enc1 (encPair encNat encNat)
      have he1 : ComputableInPolyTime (fun y : (QIn × ℕ) × ℕ × ℕ => y.2.1) enc2 encNat :=
        poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
      have he2 : ComputableInPolyTime (fun y : (QIn × ℕ) × ℕ × ℕ => y.2.2) enc2 encNat :=
        poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
      have hu2 : ComputableInPolyTime (fun y : (QIn × ℕ) × ℕ × ℕ => y.1.2) enc2 encNat :=
        poly_of_fun_eq (hu1.comp (fst _ _)) fun _ => rfl
      exact bool_or' (decide_eq' he1 hu2) (decide_eq' he2 hu2)
    exact poly_of_fun_eq (bool_not.comp hany) fun _ => by simp only [Function.comp_apply]
  have hpar : ComputableInPolyTime
      (fun p : QIn =>
        ((p.1, p.2.1, p.2.2.1),
          (p.2.2.2, (buildLeftTwinGraph p.1 p.2.2.2 (List.range p.2.1)
            (List.range p.2.2.1)).maximumMatching)))
      encQIn encHallPar :=
    (hq.prod (hnA.prod hnB)).prod (hadj.prod hM)
  let bnd : QIn → ℕ := fun p => p.1 * p.2.1 * (2 * (p.1 * p.2.1) + 1)
  have hbnd : ComputableInPolyTime bnd encQIn encUnary :=
    unary_mul' hqnA (unary_add' (unary_mul' (const 2) hqnA) (const 1))
  have hiter : ComputableInPolyTime
      (fun p : QIn =>
        let M := (buildLeftTwinGraph p.1 p.2.2.2 (List.range p.2.1)
          (List.range p.2.2.1)).maximumMatching
        let z0 := (List.range (p.1 * p.2.1)).filter fun u =>
          !(M.any fun e => decide (e.1 = u) || decide (e.2 = u))
        (hallAltStep p.1 p.2.1 p.2.2.1 p.2.2.2 M)^[p.1 * p.2.1] z0)
      encQIn (encList encUnary) :=
    iterateWith (step := fun par => hallAltStep par.1.1 par.1.2.1 par.1.2.2 par.2.1 par.2.2)
      hpar hqnA hz0 poly_hallAltStep (bound := bnd) hbnd.polyBounded fun p i _ => by
        have hsub : ∀ k,
            let st := (hallAltStep p.1 p.2.1 p.2.2.1 p.2.2.2
              (buildLeftTwinGraph p.1 p.2.2.2 (List.range p.2.1)
                (List.range p.2.2.1)).maximumMatching)^[k]
              ((List.range (p.1 * p.2.1)).filter fun u =>
                !((buildLeftTwinGraph p.1 p.2.2.2 (List.range p.2.1)
                  (List.range p.2.2.1)).maximumMatching.any fun e =>
                    decide (e.1 = u) || decide (e.2 = u)))
            st.length ≤ p.1 * p.2.1 ∧ ∀ u ∈ st, u ≤ p.1 * p.2.1 := by
          intro k
          cases k with
          | zero =>
            simp only [Function.iterate_zero, id_eq]
            exact ⟨(List.length_filter_le _ _).trans (by simp),
              fun _ hu => (List.mem_range.mp (List.mem_filter.mp hu).1).le⟩
          | succ k =>
            rw [Function.iterate_succ_apply']
            unfold hallAltStep
            exact ⟨(List.length_filter_le _ _).trans (by simp),
              fun _ hu => (List.mem_range.mp (List.mem_filter.mp hu).1).le⟩
        obtain ⟨h1, h2⟩ := hsub i
        exact (length_encList_unary_le _ h2).trans (Nat.mul_le_mul_right _ h1)
  have hX : ComputableInPolyTime
      (fun p : QIn =>
        let M := (buildLeftTwinGraph p.1 p.2.2.2 (List.range p.2.1)
          (List.range p.2.2.1)).maximumMatching
        let z0 := (List.range (p.1 * p.2.1)).filter fun u =>
          !(M.any fun e => decide (e.1 = u) || decide (e.2 = u))
        let zL := (hallAltStep p.1 p.2.1 p.2.2.1 p.2.2.2 M)^[p.1 * p.2.1] z0
        (List.range p.2.1).filter fun a =>
          (List.range p.1).any fun r => zL.any fun u => decide (u = a * p.1 + r))
      encQIn (encList encUnary) := by
    refine filterWithInput (unary_range' hnA) ?_
    let enc1 := encPair encQIn encUnary
    have hq1 : ComputableInPolyTime (fun x : QIn × ℕ => x.1.1) enc1 encUnary :=
      poly_of_fun_eq (hq.comp (fst _ _)) fun _ => rfl
    refine anyWithInput (unary_range' hq1) ?_
    let enc2 := encPair enc1 encUnary
    have hzL2 : ComputableInPolyTime
        (fun y : (QIn × ℕ) × ℕ =>
          let M := (buildLeftTwinGraph y.1.1.1 y.1.1.2.2.2 (List.range y.1.1.2.1)
            (List.range y.1.1.2.2.1)).maximumMatching
          let z0 := (List.range (y.1.1.1 * y.1.1.2.1)).filter fun u =>
            !(M.any fun e => decide (e.1 = u) || decide (e.2 = u))
          (hallAltStep y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 M)^[y.1.1.1 * y.1.1.2.1] z0)
        enc2 (encList encUnary) :=
      poly_of_fun_eq (hiter.comp ((fst _ _).comp (fst _ _)))
        fun _ => by simp only [Function.comp_apply]
    have htarget : ComputableInPolyTime
        (fun y : (QIn × ℕ) × ℕ => y.1.2 * y.1.1.1 + y.2) enc2 encUnary :=
      unary_add'
        (unary_mul' (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl)
          (poly_of_fun_eq (hq1.comp (fst _ _)) fun _ => rfl))
        (snd _ _)
    exact anyWithInput hzL2
      (unary_eq' (snd _ _) (poly_of_fun_eq (htarget.comp (fst _ _)) fun _ => rfl))
  have hz0_len : ComputableInPolyTime
      (fun p : QIn =>
        ((List.range (p.1 * p.2.1)).filter fun u =>
          !((buildLeftTwinGraph p.1 p.2.2.2 (List.range p.2.1)
            (List.range p.2.2.1)).maximumMatching.any fun e =>
              decide (e.1 = u) || decide (e.2 = u))).length)
      encQIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp hz0)
      fun _ => by simp only [Function.comp_apply]
  have hsome : ComputableInPolyTime
      (fun p : QIn =>
        let M := (buildLeftTwinGraph p.1 p.2.2.2 (List.range p.2.1)
          (List.range p.2.2.1)).maximumMatching
        let z0 := (List.range (p.1 * p.2.1)).filter fun u =>
          !(M.any fun e => decide (e.1 = u) || decide (e.2 = u))
        let zL := (hallAltStep p.1 p.2.1 p.2.2.1 p.2.2.2 M)^[p.1 * p.2.1] z0
        some ((List.range p.2.1).filter fun a =>
          (List.range p.1).any fun r => zL.any fun u => decide (u = a * p.1 + r)))
      encQIn (encOption (encList encUnary)) :=
    poly_of_fun_eq ((optionSome (encList encUnary)).comp hX)
      fun _ => by simp only [Function.comp_apply]
  exact poly_of_fun_eq ((unary_eq' hz0_len (const 0)).ite (const none) hsome) fun p => by
    rw [findHallViolator]

end HallViolatorPolyTime

section WeightedQExpansionWithAlloc

/-- Executable **Lemma 6 (`\label{qexp}`, full output)**: returns `some ((X, Y), fMat)` where
`(X, Y)` is a nonempty closed weighted $q$-expansion pair and `fMat` is the explicit
`|X| × |Y|` edge-weight matrix witnessing `IsWeightedQExpansion` in `G[X ∪ Y]`. -/
@[expose] def findWeightedQExpansionWithAlloc (q nA nB : ℕ) (adj : List (List Bool))
    (w_b : List ℕ) : Option ((List ℕ × List ℕ) × List (List ℕ)) :=
  let owners := twinOwners nB w_b
  let tadj := buildRightTwinAdj nA nB adj w_b
  (findQExpansionCore q nA owners.length tadj).map fun p =>
    let X := p.1
    let Y' := p.2
    let Y := (List.range nB).filter fun b => Y'.any fun t => decide (owners.getD t 0 = b)
    let M := (buildLeftTwinGraph q tadj X Y').maximumMatching
    let fMat := (List.range X.length).map fun aIdx =>
      Y.map fun b =>
        ((List.range q).flatMap fun r =>
          (List.range Y'.length).filter fun tIdx =>
            decide (owners.getD (Y'.getD tIdx 0) 0 = b) &&
            M.any fun e =>
              (decide (e.1 = aIdx * q + r) && decide (e.2 = q * X.length + tIdx)) ||
              (decide (e.1 = q * X.length + tIdx) && decide (e.2 = aIdx * q + r))).length
    ((X, Y), fMat)

private theorem count_twinOwners (nB : ℕ) (w_b : List ℕ) {b : ℕ} (hb : b < nB) :
    (twinOwners nB w_b).count b = w_b.getD b 0 := by
  induction nB with
  | zero => omega
  | succ n ih =>
    rw [twinOwners_succ, List.count_append]
    by_cases hbn : b < n
    · have hne : n ≠ b := by omega
      have h0 : ((List.range (w_b.getD n 0)).map fun _ => n).count b = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hmem
        exact hne heq
      rw [h0, add_zero]
      exact ih hbn
    · have hbeq : b = n := by omega
      subst hbeq
      have h0 : (twinOwners b w_b).count b = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        have := mem_twinOwners_lt hmem
        omega
      have hrep : ((List.range (w_b.getD b 0)).map fun _ => b).count b = w_b.getD b 0 := by
        rw [List.count_eq_length.mpr (by intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl)]
        simp
      rw [h0, zero_add, hrep]

/-- **Soundness of `findWeightedQExpansionWithAlloc` (Lemma 6 `\label{qexp}`)**: if `1 ≤ q` and
`findWeightedQExpansionWithAlloc q nA nB adj w_b = some ((X, Y), fMat)`, then `(X, Y)` is a
nonempty closed pair and `fMat` explicitly witnesses `IsWeightedQExpansion` on `G[X ∪ Y]`. -/
theorem findWeightedQExpansionWithAlloc_sound {q nA nB : ℕ} (hq : 1 ≤ q)
    {adj : List (List Bool)} {w_b : List ℕ} {X Y : List ℕ} {fMat : List (List ℕ)}
    (h : findWeightedQExpansionWithAlloc q nA nB adj w_b = some ((X, Y), fMat)) :
    X.Nodup ∧ (∀ a ∈ X, a < nA) ∧ X.length > 0 ∧
    Y.Nodup ∧ (∀ b ∈ Y, b < nB) ∧ Y.length > 0 ∧
    fMat.length = X.length ∧ (∀ row ∈ fMat, row.length = Y.length) ∧
    leftNeighbors (bipGraphOfAdj nA nB adj) (Finset.univ.filter fun b : Fin nB => b.1 ∈ Y) ⊆
      (Finset.univ.filter fun a : Fin nA => a.1 ∈ X) ∧
    IsWeightedQExpansion
      (bipartiteRestrict (bipGraphOfAdj nA nB adj)
        (Finset.univ.filter fun a : Fin nA => a.1 ∈ X)
        (Finset.univ.filter fun b : Fin nB => b.1 ∈ Y))
      (fun y => w_b.getD y.1.1 0) q
      (fun x y =>
        (fMat.getD (X.idxOf x.1.1) []).getD (Y.idxOf y.1.1) 0) := by
  classical
  set owners := twinOwners nB w_b
  set tadj := buildRightTwinAdj nA nB adj w_b
  unfold findWeightedQExpansionWithAlloc at h
  cases hcore : findQExpansionCore q nA owners.length tadj with
  | none => simp [owners, tadj, hcore] at h
  | some p =>
    rcases p with ⟨X₀, Y'⟩
    simp only [owners, tadj, hcore, Option.map_some, Option.some.injEq] at h
    obtain ⟨hXYeq, hfMat_eq⟩ := Prod.mk.inj h
    obtain ⟨hXeq, hYeq⟩ := Prod.mk.inj hXYeq
    subst hXeq
    have hfw : findWeightedQExpansion q nA nB adj w_b = some (X₀, Y) := by
      rw [findWeightedQExpansion_eq, show twinOwners nB w_b = owners from rfl,
        show buildRightTwinAdj nA nB adj w_b = tadj from rfl, hcore]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      exact hYeq
    obtain ⟨hXnd, hXlt, hXpos, hYnd, hYlt, hYpos, hclosed, _⟩ :=
      findWeightedQExpansion_sound hq hfw
    obtain ⟨_, _, _, hY'nd, hY'lt, _, _, hexpT⟩ := findQExpansionCore_sound hq hcore
    have hfLen : fMat.length = X₀.length := by rw [← hfMat_eq]; simp
    have hfRows : ∀ row ∈ fMat, row.length = Y.length := by
      intro row hrow
      rw [← hfMat_eq] at hrow
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow
      rw [List.length_map, hYeq]
    refine ⟨hXnd, hXlt, hXpos, hYnd, hYlt, hYpos, hfLen, hfRows, hclosed, ?_⟩
    -- Bridge the maximum matching on `buildLeftTwinGraph q tadj X₀ Y'` to `IsMaxMatching`.
    obtain ⟨hmaxM, _⟩ := buildLeftTwinGraph_maxMatching_bridge hq
      (adj := tadj) (As := X₀) (Bs := Y')
    let T := buildLeftTwinGraph q tadj X₀ Y'
    let Hxy : SimpleGraph (Fin X₀.length ⊕ Fin Y'.length) :=
      bipartiteOfRel fun (i : Fin X₀.length) (j : Fin Y'.length) =>
        (tadj.getD (X₀.getD i.1 0) []).getD (Y'.getD j.1 0) false = true
    let M : Finset ((Fin X₀.length × Fin q) × Fin Y'.length) :=
      Finset.univ.filter fun p =>
        (p.1.1.1 * q + p.1.2.1, q * X₀.length + p.2.1) ∈ T.maximumMatching ∨
        (q * X₀.length + p.2.1, p.1.1.1 * q + p.1.2.1) ∈ T.maximumMatching
    -- Since `hexpT` holds on `(X₀, Y')`, `Hxy` has a `q`-expansion and `M` saturates left twins.
    have hM_sat : ∀ (a : Fin X₀.length) (r : Fin q), ∃ t : Fin Y'.length, ((a, r), t) ∈ M := by
      obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hexpT
      have hXmem : ∀ i : Fin X₀.length, X₀.getD i.1 0 ∈ X₀ := fun i => by
        rw [List.getD_eq_getElem _ _ i.isLt]; exact List.getElem_mem _
      have hY'mem : ∀ j : Fin Y'.length, Y'.getD j.1 0 ∈ Y' := fun j => by
        rw [List.getD_eq_getElem _ _ j.isLt]; exact List.getElem_mem _
      let eX : Fin X₀.length ≃ (Finset.univ.filter fun a : Fin nA => a.1 ∈ X₀) :=
        Equiv.ofBijective
          (fun i => ⟨⟨X₀.getD i.1 0, hXlt _ (hXmem i)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXmem i⟩⟩)
          ⟨fun i₁ i₂ heq => by
            have h1 : X₀.getD i₁.1 0 = X₀.getD i₂.1 0 := congrArg (fun z => z.1.1) heq
            rw [List.getD_eq_getElem _ _ i₁.isLt, List.getD_eq_getElem _ _ i₂.isLt] at h1
            exact Fin.ext (hXnd.getElem_inj_iff.mp h1),
           fun x => by
            obtain ⟨i, hi, hix⟩ := List.getElem_of_mem (Finset.mem_filter.mp x.2).2
            exact ⟨⟨i, hi⟩, Subtype.ext (Fin.ext ((List.getD_eq_getElem _ _ hi).trans hix))⟩⟩
      let eY' : Fin Y'.length ≃ (Finset.univ.filter fun t : Fin owners.length => t.1 ∈ Y') :=
        Equiv.ofBijective
          (fun j => ⟨⟨Y'.getD j.1 0, hY'lt _ (hY'mem j)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY'mem j⟩⟩)
          ⟨fun j₁ j₂ heq => by
            have h1 : Y'.getD j₁.1 0 = Y'.getD j₂.1 0 := congrArg (fun z => z.1.1) heq
            rw [List.getD_eq_getElem _ _ j₁.isLt, List.getD_eq_getElem _ _ j₂.isLt] at h1
            exact Fin.ext (hY'nd.getElem_inj_iff.mp h1),
           fun y => by
            obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem (Finset.mem_filter.mp y.2).2
            exact ⟨⟨j, hj⟩, Subtype.ext (Fin.ext ((List.getD_eq_getElem _ _ hj).trans hjy))⟩⟩
      have hex_emb : ∀ i : Fin X₀.length, ∃ e : Fin q ↪ Fin Y'.length,
          ∀ r, eY' (e r) ∈ V (eX i) := fun i => by
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hVcard (eX i))
        let eqS : S ≃ Fin q := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hScard)
        refine ⟨eqS.symm.toEmbedding.trans
          ⟨fun z => eY'.symm z.1, fun _ _ h => Subtype.ext (eY'.symm.injective h)⟩, fun r => ?_⟩
        change eY' (eY'.symm (eqS.symm r).1) ∈ V (eX i)
        rw [Equiv.apply_symm_apply]
        exact hSsub (eqS.symm r).2
      let emb : Fin X₀.length → (Fin q ↪ Fin Y'.length) := fun i => Classical.choose (hex_emb i)
      have hemb : ∀ i r, eY' (emb i r) ∈ V (eX i) := fun i => Classical.choose_spec (hex_emb i)
      let M' : Finset ((Fin X₀.length × Fin q) × Fin Y'.length) :=
        Finset.univ.image fun p : Fin X₀.length × Fin q => (p, emb p.1 p.2)
      have hM'_match : IsMatching (leftTwinBool Hxy q) M' := by
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          obtain ⟨⟨i, r⟩, -, rfl⟩ := Finset.mem_image.mp hp
          have hadj := hVadj (eX i) (eY' (emb i r)) (hemb i r)
          rw [bipartiteRestrict_adj_inl_inr, bipGraphOfAdj_adj_inl_inr] at hadj
          exact (leftTwinBool_eq_true_iff Hxy q _).mpr ((bipartiteOfRel_adj_inl_inr ..).mpr hadj)
        · intro u b₁ b₂ h1 h2
          obtain ⟨u₁, -, heq1⟩ := Finset.mem_image.mp h1
          obtain ⟨u₂, -, heq2⟩ := Finset.mem_image.mp h2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
          rfl
        · intro u₁ u₂ b h1 h2
          obtain ⟨⟨i₁, r₁⟩, -, heq1⟩ := Finset.mem_image.mp h1
          obtain ⟨⟨i₂, r₂⟩, -, heq2⟩ := Finset.mem_image.mp h2
          obtain ⟨rfl, hb1⟩ := Prod.mk.inj heq1
          obtain ⟨rfl, hb2⟩ := Prod.mk.inj heq2
          have hi : i₁ = i₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hVdisj fun h => hne (eX.injective h))
              (hemb i₁ r₁) ((congrArg eY' (hb1.trans hb2.symm)) ▸ hemb i₂ r₂)
          subst hi
          exact Prod.ext rfl ((emb i₁).injective (hb1.trans hb2.symm))
      have hM'_card : M'.card = q * X₀.length := by
        rw [Finset.card_image_of_injective _ fun p₁ p₂ h => (Prod.mk.inj h).1]
        simp [mul_comm]
      have hM_card : M.card = q * X₀.length := by
        have hge : q * X₀.length ≤ M.card := hM'_card ▸ hmaxM.2 M' hM'_match
        have hle : M.card ≤ q * X₀.length := calc
          M.card ≤ Fintype.card (Fin X₀.length × Fin q) := hmaxM.1.card_le_card_left
          _ = q * X₀.length := by simp [mul_comm]
        omega
      have hml_eq : matchedLeft M = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [card_matchedLeft hmaxM.1, hM_card]
        simp [mul_comm]
      intro a r
      exact mem_matchedLeft.mp (hml_eq ▸ Finset.mem_univ (a, r))
    -- Express `(fMat.getD (X₀.idxOf x.1.1) []).getD (Y.idxOf y.1.1) 0` as a Finset card over `M`.
    have hidxX : ∀ x : (Finset.univ.filter fun a : Fin nA => a.1 ∈ X₀),
        X₀.idxOf x.1.1 < X₀.length ∧ X₀.getD (X₀.idxOf x.1.1) 0 = x.1.1 := fun x => by
      have hx : x.1.1 ∈ X₀ := (Finset.mem_filter.mp x.2).2
      have hlt : X₀.idxOf x.1.1 < X₀.length := List.idxOf_lt_length_of_mem hx
      exact ⟨hlt, (List.getD_eq_getElem X₀ 0 hlt).trans (List.getElem_idxOf hlt)⟩
    have hidxY : ∀ y : (Finset.univ.filter fun b : Fin nB => b.1 ∈ Y),
        Y.idxOf y.1.1 < Y.length ∧ Y.getD (Y.idxOf y.1.1) 0 = y.1.1 := fun y => by
      have hy : y.1.1 ∈ Y := (Finset.mem_filter.mp y.2).2
      have hlt : Y.idxOf y.1.1 < Y.length := List.idxOf_lt_length_of_mem hy
      exact ⟨hlt, (List.getD_eq_getElem Y 0 hlt).trans (List.getElem_idxOf hlt)⟩
    have hf_card : ∀ (x : Finset.univ.filter fun a : Fin nA => a.1 ∈ X₀)
        (y : Finset.univ.filter fun b : Fin nB => b.1 ∈ Y),
        (fMat.getD (X₀.idxOf x.1.1) []).getD (Y.idxOf y.1.1) 0 =
          (Finset.univ.filter fun p : Fin q × Fin Y'.length =>
            owners.getD (Y'.getD p.2.1 0) 0 = y.1.1 ∧
            ((⟨X₀.idxOf x.1.1, (hidxX x).1⟩, p.1), p.2) ∈ M).card := by
      intro x y
      have hxlt := (hidxX x).1
      have hylt := (hidxY y).1
      have hrow_eq : fMat.getD (X₀.idxOf x.1.1) [] = Y.map fun b =>
          ((List.range q).flatMap fun r =>
            (List.range Y'.length).filter fun tIdx =>
              decide (owners.getD (Y'.getD tIdx 0) 0 = b) &&
              T.maximumMatching.any fun e =>
                (decide (e.1 = X₀.idxOf x.1.1 * q + r) && decide (e.2 = q * X₀.length + tIdx)) ||
                (decide (e.1 = q * X₀.length + tIdx) &&
                  decide (e.2 = X₀.idxOf x.1.1 * q + r))).length := by
        rw [← hfMat_eq, hYeq,
          List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hxlt),
          List.getElem_map, List.getElem_range]
      rw [hrow_eq, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hylt),
        List.getElem_map, List.getElem_idxOf hylt]
      -- Match list flatMap length to Finset card.
      rw [List.length_flatMap]
      have hsum_eq : (List.map (fun r =>
          (List.filter (fun tIdx =>
            decide (owners.getD (Y'.getD tIdx 0) 0 = y.1.1) &&
            T.maximumMatching.any fun e =>
              (decide (e.1 = X₀.idxOf x.1.1 * q + r) && decide (e.2 = q * X₀.length + tIdx)) ||
              (decide (e.1 = q * X₀.length + tIdx) && decide (e.2 = X₀.idxOf x.1.1 * q + r)))
            (List.range Y'.length)).length) (List.range q)).sum =
          ∑ r : Fin q,
            (Finset.univ.filter fun t : Fin Y'.length =>
              owners.getD (Y'.getD t.1 0) 0 = y.1.1 ∧
              ((⟨X₀.idxOf x.1.1, hxlt⟩, r), t) ∈ M).card := by
        rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
          ← Fin.sum_univ_eq_sum_range (f := fun r =>
          (List.filter (fun tIdx =>
            decide (owners.getD (Y'.getD tIdx 0) 0 = y.1.1) &&
            T.maximumMatching.any fun e =>
              (decide (e.1 = X₀.idxOf x.1.1 * q + r) && decide (e.2 = q * X₀.length + tIdx)) ||
              (decide (e.1 = q * X₀.length + tIdx) && decide (e.2 = X₀.idxOf x.1.1 * q + r)))
            (List.range Y'.length)).length) q]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        refine Finset.card_bij (fun t ht => ⟨t, List.mem_range.mp
            (List.mem_filter.mp (List.mem_toFinset.mp ht)).1⟩)
          (fun t ht => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun t ht => ?_)
        · have hf := (List.mem_filter.mp (List.mem_toFinset.mp ht)).2
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true] at hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, M]
          refine ⟨hf.1, ?_⟩
          obtain ⟨e, heM, h1 | h2⟩ := hf.2
          · exact Or.inl (by rwa [← h1.1, ← h1.2])
          · exact Or.inr (by rwa [← h2.1, ← h2.2])
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, M] at ht
          refine ⟨t.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr t.isLt, ?_⟩),
            rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true]
          refine ⟨ht.1, ?_⟩
          rcases ht.2 with h1 | h2
          · exact ⟨_, h1, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨_, h2, Or.inr ⟨rfl, rfl⟩⟩
      rw [hsum_eq, ← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => (p.1, p.2))
        (fun p hp => by
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
          exact hp)
        (fun _ _ _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
        (fun p hp => ⟨⟨p.1, p.2⟩, by
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
          exact hp, rfl⟩)
    rw [isWeightedQExpansion_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [isEdgeWeight_iff]
      intro x y hna
      rw [hf_card x y, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨r, t⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hadjT := hmaxM.1.1 _ hmem.2
      rw [leftTwinBool_eq_true_iff, bipartiteOfRel_adj_inl_inr] at hadjT
      dsimp only at hadjT
      rw [(hidxX x).2] at hadjT
      have htlt : Y'.getD t.1 0 < owners.length := hY'lt _ (by
        rw [List.getD_eq_getElem _ _ t.isLt]; exact List.getElem_mem _)
      rw [show tadj = buildRightTwinAdj nA nB adj w_b from rfl,
        getD_buildRightTwinAdj x.1.isLt htlt, hmem.1] at hadjT
      exact hna hadjT
    · rw [satisfiesCapacity_iff]
      intro y
      simp_rw [hf_card]
      let S : Finset (Fin Y'.length) :=
        Finset.univ.filter fun t => owners.getD (Y'.getD t.1 0) 0 = y.1.1
      have hsum_le_S :
          ∑ x : (Finset.univ.filter fun a : Fin nA => a.1 ∈ X₀),
            (Finset.univ.filter fun p : Fin q × Fin Y'.length =>
              owners.getD (Y'.getD p.2.1 0) 0 = y.1.1 ∧
              ((⟨X₀.idxOf x.1.1, (hidxX x).1⟩, p.1), p.2) ∈ M).card ≤ S.card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn (fun z => z.2.2) (fun z hz => ?_)
          (fun z₁ hz₁ z₂ hz₂ heq => ?_)
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
            Finset.mem_filter, S] at hz ⊢
          exact hz.1
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
            Finset.mem_filter] at hz₁ hz₂
          dsimp only at heq
          have hz2' : ((⟨X₀.idxOf z₂.1.1.1, (hidxX z₂.1).1⟩, z₂.2.1), z₁.2.2) ∈ M := by
            rw [heq]; exact hz₂.2
          have hpair := hmaxM.1.2.2 _ _ z₁.2.2 hz₁.2 hz2'
          obtain ⟨hx_idx, hr_eq⟩ := Prod.mk.inj hpair
          have hidx_eq : X₀.idxOf z₁.1.1.1 = X₀.idxOf z₂.1.1.1 := congrArg Fin.val hx_idx
          have hx_eq : z₁.1 = z₂.1 := by
            apply Subtype.ext; apply Fin.ext
            rw [← (hidxX z₁.1).2, ← (hidxX z₂.1).2, hidx_eq]
          exact Sigma.ext hx_eq (heq_of_eq (Prod.ext hr_eq heq))
      have hS_le_w : S.card ≤ w_b.getD y.1.1 0 := by
        rw [← count_twinOwners nB w_b y.1.isLt]
        let posSet : Finset (Fin owners.length) :=
          Finset.univ.filter fun k => owners.getD k.1 0 = y.1.1
        have hS_le_pos : S.card ≤ posSet.card := by
          refine Finset.card_le_card_of_injOn
            (fun t : Fin Y'.length => ⟨Y'.getD t.1 0, hY'lt _ (by
              rw [List.getD_eq_getElem _ _ t.isLt]; exact List.getElem_mem _)⟩)
            (fun t ht => by
              simp only [Finset.mem_coe, S, posSet, Finset.mem_filter, Finset.mem_univ,
                true_and] at ht ⊢
              exact ht)
            (fun t₁ _ t₂ _ heq => by
              have hval : Y'.getD t₁.1 0 = Y'.getD t₂.1 0 := congrArg Fin.val heq
              rw [List.getD_eq_getElem _ _ t₁.isLt, List.getD_eq_getElem _ _ t₂.isLt] at hval
              exact Fin.ext (hY'nd.getElem_inj_iff.mp hval))
        have hpos_eq : posSet.card = owners.count y.1.1 := by
          rw [List.count_eq_length_filter]
          have h1 : (owners.filter (· == y.1.1)).length =
              ((List.range owners.length).filter
                fun k => decide (owners.getD k 0 = y.1.1)).length := by
            have hmap : owners = (List.range owners.length).map fun k => owners.getD k 0 := by
              refine List.ext_getElem (by simp) fun i hi _ => ?_
              simp only [List.getElem_map, List.getElem_range]
              exact (List.getD_eq_getElem owners 0 (by simpa using hi)).symm
            conv_lhs => rw [hmap]
            rw [List.filter_map, List.length_map]
            congr 1
          rw [h1, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          refine Finset.card_bij (fun k _ => k.1)
            (fun k hk => by
              simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact List.mem_toFinset.mpr (List.mem_filter.mpr
                ⟨List.mem_range.mpr k.isLt, decide_eq_true hk⟩))
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => by
              have hk' := List.mem_filter.mp (List.mem_toFinset.mp hk)
              exact ⟨⟨k, List.mem_range.mp hk'.1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true hk'.2⟩, rfl⟩)
        exact hS_le_pos.trans hpos_eq.le
      exact hsum_le_S.trans hS_le_w
    · rw [satisfiesDemand_iff]
      intro x
      simp_rw [hf_card]
      rw [← Finset.card_sigma]
      have hq_le : (Finset.univ : Finset (Fin q)).card ≤
          (Finset.univ.sigma fun y : (Finset.univ.filter fun b : Fin nB => b.1 ∈ Y) =>
            Finset.univ.filter fun p : Fin q × Fin Y'.length =>
              owners.getD (Y'.getD p.2.1 0) 0 = y.1.1 ∧
              ((⟨X₀.idxOf x.1.1, (hidxX x).1⟩, p.1), p.2) ∈ M).card := by
        let pickT : Fin q → Fin Y'.length := fun r =>
          Classical.choose (hM_sat ⟨X₀.idxOf x.1.1, (hidxX x).1⟩ r)
        have hpickT : ∀ r, ((⟨X₀.idxOf x.1.1, (hidxX x).1⟩, r), pickT r) ∈ M := fun r =>
          Classical.choose_spec (hM_sat ⟨X₀.idxOf x.1.1, (hidxX x).1⟩ r)
        have hpick_owner_lt : ∀ r, owners.getD (Y'.getD (pickT r).1 0) 0 < nB := fun r => by
          have htlt : Y'.getD (pickT r).1 0 < owners.length := hY'lt _ (by
            rw [List.getD_eq_getElem _ _ (pickT r).isLt]; exact List.getElem_mem _)
          have hmem : owners.getD (Y'.getD (pickT r).1 0) 0 ∈ owners := by
            rw [List.getD_eq_getElem _ _ htlt]; exact List.getElem_mem _
          exact mem_twinOwners_lt hmem
        have hpick_owner_mem : ∀ r, owners.getD (Y'.getD (pickT r).1 0) 0 ∈ Y := fun r => by
          rw [← hYeq, List.mem_filter, List.mem_range]
          refine ⟨hpick_owner_lt r, List.any_eq_true.mpr
            ⟨Y'.getD (pickT r).1 0, ?_, decide_eq_true rfl⟩⟩
          rw [List.getD_eq_getElem _ _ (pickT r).isLt]; exact List.getElem_mem _
        refine Finset.card_le_card_of_injOn
          (fun r : Fin q =>
            ⟨⟨⟨owners.getD (Y'.getD (pickT r).1 0) 0, hpick_owner_lt r⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpick_owner_mem r⟩⟩,
              (r, pickT r)⟩)
          (fun r _ => by
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
              Finset.mem_filter]
            exact hpickT r)
          (fun r₁ _ r₂ _ heq => by
            have h2 := congrArg (fun z => z.2.1) heq
            exact h2)
      simpa using hq_le

/-- Completeness of `findWeightedQExpansionWithAlloc` (Lemma 6 `\label{qexp}`). -/
theorem findWeightedQExpansionWithAlloc_complete {q nA nB : ℕ} (hq : 1 ≤ q)
    {adj : List (List Bool)} {w_b : List ℕ}
    {X₀ : Finset (Fin nA)} {Y₀ : Finset (Fin nB)}
    (hX₀ : X₀.Nonempty) (hY₀ : Y₀.Nonempty)
    (hclosed : leftNeighbors (bipGraphOfAdj nA nB adj) Y₀ ⊆ X₀)
    (hexp : ∃ f, IsWeightedQExpansion
      (bipartiteRestrict (bipGraphOfAdj nA nB adj) X₀ Y₀) (fun y => w_b.getD y.1.1 0) q f) :
    ∃ X Y fMat, findWeightedQExpansionWithAlloc q nA nB adj w_b = some ((X, Y), fMat) := by
  obtain ⟨X, Y, hfw⟩ := findWeightedQExpansion_complete hq hX₀ hY₀ hclosed hexp
  rw [findWeightedQExpansion_eq] at hfw
  cases hcore : findQExpansionCore q nA (twinOwners nB w_b).length
      (buildRightTwinAdj nA nB adj w_b) with
  | none => simp [hcore] at hfw
  | some p =>
    exact ⟨_, _, _, by unfold findWeightedQExpansionWithAlloc; dsimp only; rw [hcore]; rfl⟩

/-- **Polynomial-time certificate for Lemma 6 (`\label{qexp}`, full output)**:
`findWeightedQExpansionWithAlloc` runs in polynomial time with unary `q, nA, nB, w_b`. -/
theorem computableInPolyTime_findWeightedQExpansionWithAlloc :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List Bool) × List ℕ =>
        findWeightedQExpansionWithAlloc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary
        (encPair encUnary
          (encPair encUnary (encPair (encList (encList encBool)) (encList encUnary)))))
      (encOption (encPair (encPair (encList encUnary) (encList encUnary))
        (encList (encList encUnary)))) := by
  let WIn := ℕ × ℕ × ℕ × List (List Bool) × List ℕ
  let encWIn := encPair encUnary
    (encPair encUnary (encPair encUnary (encPair (encList (encList encBool)) (encList encUnary))))
  have hq : ComputableInPolyTime (fun p : WIn => p.1) encWIn encUnary := fst _ _
  have hnA : ComputableInPolyTime (fun p : WIn => p.2.1) encWIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hnB : ComputableInPolyTime (fun p : WIn => p.2.2.1) encWIn encUnary :=
    poly_of_fun_eq ((fst _ _).comp ((snd _ _).comp (snd _ _))) fun _ => rfl
  have hadj : ComputableInPolyTime (fun p : WIn => p.2.2.2.1)
      encWIn (encList (encList encBool)) :=
    poly_of_fun_eq ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))) fun _ => rfl
  have hwb : ComputableInPolyTime (fun p : WIn => p.2.2.2.2) encWIn (encList encUnary) :=
    poly_of_fun_eq ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))) fun _ => rfl
  have howners : ComputableInPolyTime (fun p : WIn => twinOwners p.2.2.1 p.2.2.2.2)
      encWIn (encList encUnary) :=
    poly_of_fun_eq (poly_twinOwners.comp (hnB.prod hwb)) fun _ => by simp only [Function.comp_apply]
  have hownersLen : ComputableInPolyTime (fun p : WIn => (twinOwners p.2.2.1 p.2.2.2.2).length)
      encWIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp howners)
      fun _ => by simp only [Function.comp_apply]
  have htadj : ComputableInPolyTime
      (fun p : WIn => buildRightTwinAdj p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encWIn (encList (encList encBool)) :=
    poly_of_fun_eq (poly_buildRightTwinAdj.comp (hnA.prod (hnB.prod (hadj.prod hwb))))
      fun _ => by simp only [Function.comp_apply]
  have hcore : ComputableInPolyTime
      (fun p : WIn =>
        findQExpansionCore p.1 p.2.1 (twinOwners p.2.2.1 p.2.2.2.2).length
          (buildRightTwinAdj p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
      encWIn (encOption (encPair (encList encUnary) (encList encUnary))) :=
    poly_of_fun_eq
      (computableInPolyTime_findQExpansionCore.comp (hq.prod (hnA.prod (hownersLen.prod htadj))))
      fun _ => by simp only [Function.comp_apply]
  let encSt := encPair (encList encUnary) (encList encUnary)
  refine poly_of_fun_eq (optionMapWithInput hcore ?_) fun p => by
    unfold findWeightedQExpansionWithAlloc; rfl
  let enc1 := encPair encWIn encSt
  have hq1 : ComputableInPolyTime (fun x : WIn × List ℕ × List ℕ => x.1.1) enc1 encUnary :=
    poly_of_fun_eq (hq.comp (fst _ _)) fun _ => rfl
  have hnB1 : ComputableInPolyTime (fun x : WIn × List ℕ × List ℕ => x.1.2.2.1) enc1 encUnary :=
    poly_of_fun_eq (hnB.comp (fst _ _)) fun _ => rfl
  have howners1 : ComputableInPolyTime
      (fun x : WIn × List ℕ × List ℕ => twinOwners x.1.2.2.1 x.1.2.2.2.2)
      enc1 (encList encUnary) :=
    poly_of_fun_eq (howners.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
  have htadj1 : ComputableInPolyTime
      (fun x : WIn × List ℕ × List ℕ =>
        buildRightTwinAdj x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2)
      enc1 (encList (encList encBool)) :=
    poly_of_fun_eq (htadj.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
  have hX1 : ComputableInPolyTime (fun x : WIn × List ℕ × List ℕ => x.2.1)
      enc1 (encList encUnary) := poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
  have hY'1 : ComputableInPolyTime (fun x : WIn × List ℕ × List ℕ => x.2.2)
      enc1 (encList encUnary) := poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
  have hXlen1 : ComputableInPolyTime (fun x : WIn × List ℕ × List ℕ => x.2.1.length)
      enc1 encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp hX1)
      fun _ => by simp only [Function.comp_apply]
  have hY'len1 : ComputableInPolyTime (fun x : WIn × List ℕ × List ℕ => x.2.2.length)
      enc1 encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp hY'1)
      fun _ => by simp only [Function.comp_apply]
  have hY1 : ComputableInPolyTime
      (fun x : WIn × List ℕ × List ℕ =>
        (List.range x.1.2.2.1).filter fun b =>
          x.2.2.any fun t => decide ((twinOwners x.1.2.2.1 x.1.2.2.2.2).getD t 0 = b))
      enc1 (encList encUnary) := by
    refine filterWithInput (unary_range' hnB1) ?_
    let enc2 := encPair enc1 encUnary
    refine anyWithInput (poly_of_fun_eq (hY'1.comp (fst _ _)) fun _ => rfl) ?_
    let enc3 := encPair enc2 encUnary
    have howners3 : ComputableInPolyTime
        (fun z : ((WIn × List ℕ × List ℕ) × ℕ) × ℕ => twinOwners z.1.1.1.2.2.1 z.1.1.1.2.2.2.2)
        enc3 (encList encUnary) :=
      poly_of_fun_eq (howners1.comp ((fst _ _).comp (fst _ _)))
        fun _ => by simp only [Function.comp_apply]
    have hb3 : ComputableInPolyTime (fun z : ((WIn × List ℕ × List ℕ) × ℕ) × ℕ => z.1.2)
        enc3 encUnary := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
    exact unary_eq' (listGetDWithInput howners3 (snd _ _) 0) hb3
  have hM1 : ComputableInPolyTime
      (fun x : WIn × List ℕ × List ℕ =>
        (buildLeftTwinGraph x.1.1
          (buildRightTwinAdj x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2)
          x.2.1 x.2.2).maximumMatching)
      enc1 (encList (encPair encNat encNat)) :=
    poly_of_fun_eq
      (Graph.computableInPolyTime_maximumMatching.comp
        (poly_buildLeftTwinGraph.comp ((hq1.prod htadj1).prod (hX1.prod hY'1))))
      fun _ => by simp only [Function.comp_apply]
  have hfMat : ComputableInPolyTime
      (fun x : WIn × List ℕ × List ℕ =>
        let owners := twinOwners x.1.2.2.1 x.1.2.2.2.2
        let tadj := buildRightTwinAdj x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2
        let Y := (List.range x.1.2.2.1).filter fun b =>
          x.2.2.any fun t => decide (owners.getD t 0 = b)
        let M := (buildLeftTwinGraph x.1.1 tadj x.2.1 x.2.2).maximumMatching
        (List.range x.2.1.length).map fun aIdx =>
          Y.map fun b =>
            ((List.range x.1.1).flatMap fun r =>
              (List.range x.2.2.length).filter fun tIdx =>
                decide (owners.getD (x.2.2.getD tIdx 0) 0 = b) &&
                M.any fun e =>
                  (decide (e.1 = aIdx * x.1.1 + r) && decide (e.2 = x.1.1 * x.2.1.length + tIdx)) ||
                  (decide (e.1 = x.1.1 * x.2.1.length + tIdx) &&
                    decide (e.2 = aIdx * x.1.1 + r))).length)
      enc1 (encList (encList encUnary)) := by
    refine mapWithInput (unary_range' hXlen1) ?_
    let enc2 := encPair enc1 encUnary
    have hY2 : ComputableInPolyTime
        (fun y : (WIn × List ℕ × List ℕ) × ℕ =>
          (List.range y.1.1.2.2.1).filter fun b =>
            y.1.2.2.any fun t => decide ((twinOwners y.1.1.2.2.1 y.1.1.2.2.2.2).getD t 0 = b))
        enc2 (encList encUnary) :=
      poly_of_fun_eq (hY1.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
    refine mapWithInput hY2 ?_
    let enc3 := encPair enc2 encUnary
    have hq3 : ComputableInPolyTime (fun z : ((WIn × List ℕ × List ℕ) × ℕ) × ℕ => z.1.1.1.1)
        enc3 encUnary := poly_of_fun_eq (hq1.comp ((fst _ _).comp (fst _ _))) fun _ => rfl
    have hflat : ComputableInPolyTime
        (fun z : ((WIn × List ℕ × List ℕ) × ℕ) × ℕ =>
          let owners := twinOwners z.1.1.1.2.2.1 z.1.1.1.2.2.2.2
          let tadj := buildRightTwinAdj z.1.1.1.2.1 z.1.1.1.2.2.1 z.1.1.1.2.2.2.1 z.1.1.1.2.2.2.2
          let M := (buildLeftTwinGraph z.1.1.1.1 tadj z.1.1.2.1 z.1.1.2.2).maximumMatching
          (List.range z.1.1.1.1).flatMap fun r =>
            (List.range z.1.1.2.2.length).filter fun tIdx =>
              decide (owners.getD (z.1.1.2.2.getD tIdx 0) 0 = z.2) &&
              M.any fun e =>
                (decide (e.1 = z.1.2 * z.1.1.1.1 + r) &&
                  decide (e.2 = z.1.1.1.1 * z.1.1.2.1.length + tIdx)) ||
                (decide (e.1 = z.1.1.1.1 * z.1.1.2.1.length + tIdx) &&
                  decide (e.2 = z.1.2 * z.1.1.1.1 + r)))
        enc3 (encList encUnary) := by
      refine flatMapWithInput (unary_range' hq3) ?_
      let enc4 := encPair enc3 encUnary
      have hY'len4 : ComputableInPolyTime
          (fun w : (((WIn × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => w.1.1.1.2.2.length)
          enc4 encUnary :=
        poly_of_fun_eq (hY'len1.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
          fun _ => by simp only [Function.comp_apply]
      refine filterWithInput (unary_range' hY'len4) ?_
      let enc5 := encPair enc4 encUnary
      have hx5 : ComputableInPolyTime
          (fun v : ((((WIn × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => v.1.1.1.1)
          enc5 enc1 :=
        poly_of_fun_eq ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))) fun _ => rfl
      have howners5 : ComputableInPolyTime
          (fun v : ((((WIn × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
            twinOwners v.1.1.1.1.1.2.2.1 v.1.1.1.1.1.2.2.2.2)
          enc5 (encList encUnary) :=
        poly_of_fun_eq (howners1.comp hx5) fun _ => by simp only [Function.comp_apply]
      have hY'5 : ComputableInPolyTime
          (fun v : ((((WIn × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => v.1.1.1.1.2.2)
          enc5 (encList encUnary) :=
        poly_of_fun_eq (hY'1.comp hx5) fun _ => rfl
      have hb5 : ComputableInPolyTime
          (fun v : ((((WIn × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => v.1.1.2) enc5 encUnary :=
        poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp (fst _ _))) fun _ => rfl
      have hcondOwn : ComputableInPolyTime
          (fun v : ((((WIn × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
            decide ((twinOwners v.1.1.1.1.1.2.2.1 v.1.1.1.1.1.2.2.2.2).getD
              (v.1.1.1.1.2.2.getD v.2 0) 0 = v.1.1.2))
          enc5 encBool :=
        unary_eq' (listGetDWithInput howners5 (listGetDWithInput hY'5 (snd _ _) 0) 0) hb5
      have hM5 : ComputableInPolyTime
          (fun v : ((((WIn × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
            (buildLeftTwinGraph v.1.1.1.1.1.1
              (buildRightTwinAdj v.1.1.1.1.1.2.1 v.1.1.1.1.1.2.2.1
                v.1.1.1.1.1.2.2.2.1 v.1.1.1.1.1.2.2.2.2)
              v.1.1.1.1.2.1 v.1.1.1.1.2.2).maximumMatching)
          enc5 (encList (encPair encNat encNat)) :=
        poly_of_fun_eq (hM1.comp hx5) fun _ => by simp only [Function.comp_apply]
      have hl5 : ComputableInPolyTime
          (fun v : ((((WIn × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
            v.1.1.1.2 * v.1.1.1.1.1.1 + v.1.2) enc5 encNat :=
        poly_of_fun_eq
          (unary_to_binary.comp (unary_add'
            (unary_mul'
              (poly_of_fun_eq ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
                fun _ => rfl)
              (poly_of_fun_eq (hq1.comp hx5) fun _ => rfl))
            (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl)))
          fun _ => by simp only [Function.comp_apply]
      have hXlen5 : ComputableInPolyTime
          (fun v : ((((WIn × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => v.1.1.1.1.2.1.length)
          enc5 encUnary :=
        poly_of_fun_eq (hXlen1.comp hx5) fun _ => by simp only [Function.comp_apply]
      have hr5 : ComputableInPolyTime
          (fun v : ((((WIn × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
            v.1.1.1.1.1.1 * v.1.1.1.1.2.1.length + v.2) enc5 encNat :=
        poly_of_fun_eq
          (unary_to_binary.comp (unary_add'
            (unary_mul' (poly_of_fun_eq (hq1.comp hx5) fun _ => rfl) hXlen5)
            (snd _ _)))
          fun _ => by simp only [Function.comp_apply]
      have hanyM : ComputableInPolyTime
          (fun v : ((((WIn × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
            (buildLeftTwinGraph v.1.1.1.1.1.1
              (buildRightTwinAdj v.1.1.1.1.1.2.1 v.1.1.1.1.1.2.2.1
                v.1.1.1.1.1.2.2.2.1 v.1.1.1.1.1.2.2.2.2)
              v.1.1.1.1.2.1 v.1.1.1.1.2.2).maximumMatching.any fun e =>
              (decide (e.1 = v.1.1.1.2 * v.1.1.1.1.1.1 + v.1.2) &&
                decide (e.2 = v.1.1.1.1.1.1 * v.1.1.1.1.2.1.length + v.2)) ||
              (decide (e.1 = v.1.1.1.1.1.1 * v.1.1.1.1.2.1.length + v.2) &&
                decide (e.2 = v.1.1.1.2 * v.1.1.1.1.1.1 + v.1.2)))
          enc5 encBool := by
        refine anyWithInput hM5 ?_
        let enc6 := encPair enc5 (encPair encNat encNat)
        let Ty6 := (((((WIn × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ × ℕ
        have he1 : ComputableInPolyTime (fun u : Ty6 => u.2.1) enc6 encNat :=
          poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
        have he2 : ComputableInPolyTime (fun u : Ty6 => u.2.2) enc6 encNat :=
          poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
        have hl6 : ComputableInPolyTime
            (fun u : Ty6 => u.1.1.1.1.2 * u.1.1.1.1.1.1.1 + u.1.1.2) enc6 encNat :=
          poly_of_fun_eq (hl5.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
        have hr6 : ComputableInPolyTime
            (fun u : Ty6 => u.1.1.1.1.1.1.1 * u.1.1.1.1.1.2.1.length + u.1.2) enc6 encNat :=
          poly_of_fun_eq (hr5.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
        exact bool_or' (bool_and' (decide_eq' he1 hl6) (decide_eq' he2 hr6))
          (bool_and' (decide_eq' he1 hr6) (decide_eq' he2 hl6))
      exact bool_and' hcondOwn hanyM
    exact poly_of_fun_eq ((ComputableInPolyTime.length_list encUnary).comp hflat)
      fun _ => by simp only [Function.comp_apply]
  exact (hX1.prod hY1).prod hfMat

end WeightedQExpansionWithAlloc

end Papers.arxiv_1610_04711
