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

public import Papers.arxiv_1610_04711.Defs
public import Papers.arxiv_1610_04711.MaxMinAcyclicAlg
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Executable Unsplitting Allocation and Strict Expansion Rounding (Lemmas 2 & 7)

This module proves full correctness of the executable tree-rooting rounding algorithms
`unsplittingAlloc` (Lemma 2 `\label{stars}`, `main.tex:178-180`) and `roundWeightedQExpansion`
(repaired Lemma 7 `\label{qstrict}`, `main.tex:262-264`).
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib.Complexity

section UnsplittingCorrectness

/-- In an acyclic graph, deleting an edge `{x, y}` keeps `x` reachable from a root `ρ` in the same
component if and only if `x` is strictly closer to `ρ` than `y`. -/
private theorem acyclic_dist_lt_iff_reachable_deleteEdge {V : Type*} {H : SimpleGraph V}
    (hAcyc : H.IsAcyclic) {ρ x y : V} (hreach : H.Reachable ρ y) (hadj : H.Adj x y) :
    H.dist ρ x < H.dist ρ y ↔ (H.deleteEdges {s(x, y)}).Reachable ρ x := by
  classical
  have hrx : H.Reachable ρ x := hreach.trans hadj.symm.reachable
  constructor
  · intro hlt
    obtain ⟨p, hplen⟩ := hrx.exists_walk_length_eq_dist
    have hy_not : y ∉ p.support := by
      intro hym
      have := H.dist_le (p.takeUntil y hym)
      have := SimpleGraph.Walk.length_takeUntil_le_length p hym
      omega
    have he_not : s(x, y) ∉ p.edges := fun he =>
      hy_not (SimpleGraph.Walk.snd_mem_support_of_mem_edges p he)
    exact ⟨p.toDeleteEdges {s(x, y)} fun e he hmem => he_not (Set.mem_singleton_iff.mp hmem ▸ he)⟩
  · rintro ⟨w⟩
    let p := w.toPath
    let q : H.Walk ρ x := p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact p.2.support_nodup.map fun _ _ h => h
    have hq_not_e : s(x, y) ∉ q.edges := by
      intro he
      rw [SimpleGraph.Walk.edges_map] at he
      obtain ⟨e, hew, heq⟩ := List.mem_map.mp he
      have hew' := SimpleGraph.Walk.edges_toPath_subset_edges w hew
      rcases e with ⟨u, v⟩
      have huv : (H.deleteEdges {s(x, y)}).Adj u v := w.edges_subset_edgeSet hew'
      have hne : s(u, v) ≠ s(x, y) := fun h =>
        (SimpleGraph.deleteEdges_adj.mp huv).2 (Set.mem_singleton_iff.mpr h)
      exact hne (by simpa using heq)
    have hy_not : y ∉ q.support := by
      intro hym
      let tail := q.dropUntil y hym
      have htail_path : tail.IsPath := hq_path.dropUntil hym
      have htail_not_e : s(x, y) ∉ tail.edges := fun he =>
        hq_not_e (SimpleGraph.Walk.edges_dropUntil_subset_edges q hym he)
      exact hAcyc _ ((SimpleGraph.Walk.cons_isCycle_iff tail hadj).mpr ⟨htail_path, htail_not_e⟩)
    have hcat : (q.concat hadj).IsPath := by
      rw [SimpleGraph.Walk.isPath_concat]
      exact ⟨hq_path, hy_not⟩
    obtain ⟨p_opt, hp_len⟩ := hreach.exists_walk_length_eq_dist
    have hpeq : q.concat hadj = p_opt := by
      have : Subsingleton (H.Path ρ y) := hAcyc.subsingleton_path ρ y
      exact congrArg Subtype.val
        (Subsingleton.elim ⟨q.concat hadj, hcat⟩ ⟨p_opt, p_opt.isPath_of_length_eq_dist hp_len⟩)
    have hdx : H.dist ρ x ≤ q.length := H.dist_le q
    have hdy : H.dist ρ y = q.length + 1 := by
      rw [← hp_len, ← hpeq, SimpleGraph.Walk.length_concat]
    omega

/-- In an acyclic graph, a vertex has at most one parent with respect to a component root. -/
private theorem acyclic_parent_unique' {V : Type*} {H : SimpleGraph V} (hAcyc : H.IsAcyclic)
    {ρ x₁ x₂ y : V} (hreach : H.Reachable ρ y)
    (h1 : H.Adj x₁ y ∧ H.dist ρ x₁ < H.dist ρ y)
    (h2 : H.Adj x₂ y ∧ H.dist ρ x₂ < H.dist ρ y) : x₁ = x₂ := by
  classical
  have key : ∀ x, H.Adj x y → H.dist ρ x < H.dist ρ y →
      ∀ p : H.Walk ρ y, p.IsPath → x = p.penultimate := by
    intro x hadj hlt p hp
    obtain ⟨q, hqlen⟩ := (hreach.trans hadj.symm.reachable).exists_walk_length_eq_dist
    have hy_not : y ∉ q.support := fun hym => by
      have := H.dist_le (q.takeUntil y hym)
      have := SimpleGraph.Walk.length_takeUntil_le_length q hym
      omega
    have hcat : (q.concat hadj).IsPath := by
      rw [SimpleGraph.Walk.isPath_concat]
      exact ⟨q.isPath_of_length_eq_dist hqlen, hy_not⟩
    have hpeq : q.concat hadj = p := by
      have : Subsingleton (H.Path ρ y) := hAcyc.subsingleton_path ρ y
      exact congrArg Subtype.val (Subsingleton.elim ⟨q.concat hadj, hcat⟩ ⟨p, hp⟩)
    rw [← hpeq]; simp [SimpleGraph.Walk.penultimate_concat]
  obtain ⟨p, hplen⟩ := hreach.exists_walk_length_eq_dist
  exact (key x₁ h1.1 h1.2 p (p.isPath_of_length_eq_dist hplen)).trans
    (key x₂ h2.1 h2.2 p (p.isPath_of_length_eq_dist hplen)).symm

/-- Every vertex distinct from the root of its component has a strictly closer neighbor. -/
private theorem exists_parent_of_ne_root' {V : Type*} {H : SimpleGraph V}
    {ρ y : V} (hreach : H.Reachable ρ y) (hne : y ≠ ρ) :
    ∃ x : V, H.Adj x y ∧ H.dist ρ x < H.dist ρ y := by
  obtain ⟨p, hplen⟩ := hreach.exists_walk_length_eq_dist
  have hlen_rev : p.reverse.length = H.dist ρ y := by rw [SimpleGraph.Walk.length_reverse, hplen]
  generalize hq : p.reverse = q at hlen_rev
  cases q with
  | nil => exact absurd rfl hne
  | @cons _ x _ hadj q' =>
    refine ⟨x, hadj.symm, ?_⟩
    rw [SimpleGraph.Walk.length_cons] at hlen_rev
    have := H.dist_le q'.reverse
    rw [SimpleGraph.Walk.length_reverse] at this
    omega

/-- **Correctness of executable Lemma 2**: `unsplittingAlloc nA nB w_b f r`
outputs an `nA × nB` unsplitting allocation satisfying capacities `w_b`, demands `w_a - (W - 1)`,
and the exact demand `w_a r` of the distinguished customer `r`. -/
theorem unsplittingAlloc_spec {nA nB : ℕ} {G : SimpleGraph (Fin nA ⊕ Fin nB)}
    {w_a : Fin nA → ℕ} {w_b : List ℕ} {W : ℕ} (hW : ∀ b : Fin nB, w_b.getD b.1 0 ≤ W)
    {f : List (List ℕ)} (hf : IsEdgeWeight G (allocFn nA nB f))
    (hcap : SatisfiesCapacity (fun b : Fin nB => w_b.getD b.1 0) (allocFn nA nB f))
    (hdem : SatisfiesDemand w_a (allocFn nA nB f)) (r : Fin nA) :
    let h := unsplittingAlloc nA nB w_b f r.1
    h.length = nA ∧ (∀ row ∈ h, row.length = nB) ∧
    IsEdgeWeight G (allocFn nA nB h) ∧
    IsUnsplitting (allocFn nA nB h) ∧
    SatisfiesCapacity (fun b : Fin nB => w_b.getD b.1 0) (allocFn nA nB h) ∧
    SatisfiesDemand (fun a => w_a a - (W - 1)) (allocFn nA nB h) ∧
    w_a r ≤ ∑ b : Fin nB, allocFn nA nB h r b := by
  classical
  intro h
  set f' := acyclicAlloc nA nB f
  obtain ⟨_, _, hf', hcap', hdem', -, -, hAcyc⟩ := acyclicAlloc_spec hf hcap hdem
  set H := supportGraph (allocFn nA nB f')
  set Hc := supportGraphOfAlloc nA nB f'
  set V := List.range (nA + nB)
  let iso := supportGraphIso nA nB f'
  have hBip : IsBipartiteOn H := isBipartiteOn_supportGraph _
  have hcap'_sum : ∀ b : Fin nB, ∑ a : Fin nA, allocFn nA nB f' a b ≤ w_b.getD b.1 0 :=
    satisfiesCapacity_iff.mp hcap'
  have hdem'_sum : ∀ a : Fin nA, w_a a ≤ ∑ b : Fin nB, allocFn nA nB f' a b :=
    satisfiesDemand_iff.mp hdem'
  -- Component root function `ρNat` matching `unsplittingAlloc`.
  let ρNat : ℕ → ℕ := fun u =>
    let comp := reachIn Hc V u
    if comp.any fun x => decide (x = r.1) then r.1
    else (comp.find? fun x => decide (x < nA)).getD u
  have hreach_eq_comp : ∀ {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V),
      (Hc.toSimpleGraph.induce {x | x ∈ V}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ →
      reachIn Hc V u = reachIn Hc V v := by
    intro u v hu hv hr
    have hiff : ∀ x, x ∈ reachIn Hc V u ↔ x ∈ reachIn Hc V v := fun x => by
      rw [mem_reachIn_iff hu, mem_reachIn_iff hv]
      exact ⟨fun ⟨hx, hux⟩ => ⟨hx, hr.symm.trans hux⟩, fun ⟨hx, hvx⟩ => ⟨hx, hr.trans hvx⟩⟩
    rw [reachIn_eq_filter_mem Hc V u, reachIn_eq_filter_mem Hc V v]
    exact List.filter_congr fun x _ => decide_eq_decide.mpr (hiff x)
  have hρNat_in : ∀ u ∈ V, ρNat u ∈ reachIn Hc V u := fun u hu => by
    dsimp only [ρNat]
    by_cases hr : ((reachIn Hc V u).any fun x => decide (x = r.1)) = true
    · simp only [hr, ↓reduceIte]
      obtain ⟨x, hx, heq⟩ := List.any_eq_true.mp hr
      exact of_decide_eq_true heq ▸ hx
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      cases hf : (reachIn Hc V u).find? fun x => decide (x < nA) with
      | none =>
        exact (mem_reachIn_iff hu).mpr ⟨hu, SimpleGraph.Reachable.refl _⟩
      | some x =>
        exact List.mem_of_find?_eq_some hf
  let ρ : Fin nA ⊕ Fin nB → Fin nA ⊕ Fin nB := fun v =>
    iso.symm ⟨ρNat (iso v).1, reachIn_subset (hρNat_in (iso v).1 (iso v).2)⟩
  have hρ_reach : ∀ v, H.Reachable (ρ v) v := fun v => by
    obtain ⟨_, hr⟩ := (mem_reachIn_iff (iso v).2).mp (hρNat_in (iso v).1 (iso v).2)
    have hr' := hr.symm.map iso.symm.toHom
    simpa [ρ] using hr'
  have hρ_adj : ∀ {u v}, H.Adj u v → ρ u = ρ v := fun {u v} hadj => by
    have hcomp := hreach_eq_comp (iso u).2 (iso v).2 (iso.map_rel_iff.mpr hadj).reachable
    have hnat : ρNat (iso u).1 = ρNat (iso v).1 := by
      dsimp only [ρNat]; rw [hcomp]
      by_cases h1 : ((reachIn Hc V (iso v).1).any fun x => decide (x = r.1)) = true
      · simp [h1]
      · simp only [h1]
        cases hfind : (reachIn Hc V (iso v).1).find? fun x => decide (x < nA) with
        | some x => rfl
        | none =>
          -- Impossible: `u` or `v` is in `A`, hence `< nA` and in `reachIn Hc V (iso v).1`!
          exfalso
          have hexA : ∃ a : Fin nA, a.1 ∈ reachIn Hc V (iso v).1 := by
            cases u with
            | inl a =>
              refine ⟨a, (mem_reachIn_iff (iso v).2).mpr ⟨?_, ?_⟩⟩
              · rw [← supportGraphIso_inl nA nB f' a]; exact (iso (.inl a)).2
              · have hr1 := (iso.map_rel_iff.mpr hadj).symm.reachable
                have hpt : (⟨a.1, List.mem_range.mpr (by omega)⟩ : {x // x ∈ V}) = iso (.inl a) :=
                  Subtype.ext (supportGraphIso_inl nA nB f' a).symm
                simpa [hpt] using hr1
            | inr b => cases v with
              | inl a =>
                refine ⟨a, (mem_reachIn_iff (iso (.inl a)).2).mpr ⟨?_, ?_⟩⟩
                · rw [← supportGraphIso_inl nA nB f' a]; exact (iso (.inl a)).2
                · have hpt : (⟨a.1, List.mem_range.mpr (by omega)⟩ : {x // x ∈ V}) =
                      iso (.inl a) := Subtype.ext (supportGraphIso_inl nA nB f' a).symm
                  simp [hpt]
              | inr b' => exact absurd hadj (hBip.not_adj_inr b b')
          obtain ⟨a, ha⟩ := hexA
          have hfalse := List.find?_eq_none.mp hfind a.1 ha
          simp [a.isLt] at hfalse
    exact congrArg iso.symm (Subtype.ext hnat)
  have hρ_r : ρ (.inl r) = .inl r := by
    have hiso_r : (iso (.inl r)).1 = r.1 := supportGraphIso_inl nA nB f' r
    have hr_in : r.1 ∈ reachIn Hc V (iso (.inl r)).1 := by
      rw [hiso_r]
      exact (mem_reachIn_iff (List.mem_range.mpr (by omega))).mpr
        ⟨List.mem_range.mpr (by omega), SimpleGraph.Reachable.refl _⟩
    have hany : ((reachIn Hc V (iso (.inl r)).1).any fun x => decide (x = r.1)) = true :=
      List.any_eq_true.mpr ⟨r.1, hr_in, decide_eq_true rfl⟩
    have hnat : ρNat (iso (.inl r)).1 = r.1 := by dsimp only [ρNat]; simp [hany]
    have hpt : (⟨ρNat (iso (.inl r)).1,
        reachIn_subset (hρNat_in (iso (.inl r)).1 (iso (.inl r)).2)⟩ : {x // x ∈ V}) =
        iso (.inl r) := Subtype.ext (hnat.trans hiso_r.symm)
    simp only [ρ, hpt]
    exact iso.symm_apply_apply (.inl r)
  have hρ_isLeft_of_A : ∀ a : Fin nA, ∃ a₀ : Fin nA, ρ (.inl a) = .inl a₀ := fun a => by
    have hiso_a : (iso (.inl a)).1 = a.1 := supportGraphIso_inl nA nB f' a
    have hlt : ρNat (iso (.inl a)).1 < nA := by
      dsimp only [ρNat]
      by_cases hr : ((reachIn Hc V (iso (.inl a)).1).any fun x => decide (x = r.1)) = true
      · simp only [hr, ↓reduceIte]; exact r.isLt
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        cases hfind : (reachIn Hc V (iso (.inl a)).1).find? fun x => decide (x < nA) with
        | some x =>
          have hpred := List.find?_some hfind
          simp only [Option.getD_some]
          exact of_decide_eq_true hpred
        | none =>
          simp only [Option.getD_none]
          rw [hiso_a]; exact a.isLt
    exact ⟨⟨ρNat (iso (.inl a)).1, hlt⟩, supportGraphIso_symm_of_lt hlt⟩
  let isParent : Fin nA ⊕ Fin nB → Fin nA ⊕ Fin nB → Prop :=
    fun x y => H.Adj x y ∧ H.dist (ρ y) x < H.dist (ρ y) y
  have hParent_unique : ∀ {x₁ x₂ y}, isParent x₁ y → isParent x₂ y → x₁ = x₂ :=
    fun h1 h2 => acyclic_parent_unique' hAcyc (hρ_reach _) h1 h2
  have hEdge_orient : ∀ {x y}, H.Adj x y → isParent x y ∨ isParent y x := fun {x y} hadj => by
    have hρeq : ρ x = ρ y := hρ_adj hadj
    rcases hAcyc.dist_eq_dist_add_one_of_adj_of_reachable (ρ y) hadj (hρeq ▸ hρ_reach x) with h | h
    · right; exact ⟨hadj.symm, by rw [hρeq]; omega⟩
    · left; exact ⟨hadj, by omega⟩
  -- Bridge `allocFn nA nB h` to `if isParent (.inl a) (.inr b) then w_b.getD b.1 0 else 0`.
  have hh_eval : ∀ (a : Fin nA) (b : Fin nB),
      allocFn nA nB h a b = if isParent (.inl a) (.inr b) then w_b.getD b.1 0 else 0 := by
    intro a b
    have hrow : h.getD a.1 [] = (List.range nB).map fun b' =>
        let root := ρNat (nA + b')
        if decide (0 < (f'.getD a.1 []).getD b' 0) &&
           (reachIn (deleteBipEdge nA Hc a.1 b') V root).any fun u => decide (u = a.1) then
          w_b.getD b' 0
        else 0 := by
      dsimp only [h]
      rw [unsplittingAlloc_eq, List.getD_eq_getElem _ _ (by simp [a.isLt]), List.getElem_map,
        List.getElem_range]
    rw [allocFn_apply, hrow, List.getD_eq_getElem _ _ (by simp [b.isLt]), List.getElem_map,
      List.getElem_range]
    have hcond_iff :
        (decide (0 < (f'.getD a.1 []).getD b.1 0) &&
          (reachIn (deleteBipEdge nA Hc a.1 b.1) V (ρNat (nA + b.1))).any fun u =>
            decide (u = a.1)) = true ↔ isParent (.inl a) (.inr b) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
      have hρV : ρNat (nA + b.1) ∈ V :=
        reachIn_subset (hρNat_in (nA + b.1) (List.mem_range.mpr (by omega)))
      have hiso_a : (iso (.inl a)).1 = a.1 := supportGraphIso_inl nA nB f' a
      have hiso_b : (iso (.inr b)).1 = nA + b.1 := supportGraphIso_inr nA nB f' b
      have hρb_eq : ρ (.inr b) = iso.symm ⟨ρNat (nA + b.1), hρV⟩ := by
        simp only [ρ, hiso_b]
      constructor
      · rintro ⟨hpos, u, hu, rfl⟩
        have hadj : H.Adj (.inl a) (.inr b) := hpos
        refine ⟨hadj,
          (acyclic_dist_lt_iff_reachable_deleteEdge hAcyc (hρ_reach (.inr b)) hadj).mpr ?_⟩
        obtain ⟨_, hr⟩ := (mem_reachIn_iff hρV).mp hu
        let hom : ((deleteBipEdge nA Hc a.1 b.1).toSimpleGraph.induce {x | x ∈ V}) →g
            H.deleteEdges {s(.inl a, .inr b)} :=
          ⟨fun x => iso.symm x, fun hxy => by
            rw [SimpleGraph.deleteEdges_adj]
            have h1 := (deleteBipEdge_adj_iff nA Hc a.1 b.1 _ _).mp hxy
            refine ⟨iso.symm.map_rel_iff.mpr h1.1, ?_⟩
            intro hmem
            simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
            rcases hmem with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact h1.2 (Or.inl ⟨(congrArg Subtype.val ((iso.symm_apply_eq).mp hx)).trans hiso_a,
                (congrArg Subtype.val ((iso.symm_apply_eq).mp hy)).trans hiso_b⟩)
            · exact h1.2 (Or.inr ⟨(congrArg Subtype.val ((iso.symm_apply_eq).mp hx)).trans hiso_b,
                (congrArg Subtype.val ((iso.symm_apply_eq).mp hy)).trans hiso_a⟩)⟩
        have hr' := hr.map hom
        have ha_eq : iso.symm ⟨a.1, List.mem_range.mpr (by omega)⟩ = .inl a :=
          supportGraphIso_symm_of_lt a.isLt
        rw [hρb_eq]
        simpa [hom, ha_eq] using hr'
      · rintro ⟨hadj, hlt⟩
        have hpos : 0 < (f'.getD a.1 []).getD b.1 0 := hadj
        refine ⟨hpos, a.1, ?_, rfl⟩
        have hr := (acyclic_dist_lt_iff_reachable_deleteEdge hAcyc (hρ_reach (.inr b)) hadj).mp hlt
        let hom : H.deleteEdges {s(.inl a, .inr b)} →g
            (deleteBipEdge nA Hc a.1 b.1).toSimpleGraph.induce {x | x ∈ V} :=
          ⟨fun x => iso x, fun hxy => by
            rw [SimpleGraph.deleteEdges_adj] at hxy
            change (deleteBipEdge nA Hc a.1 b.1).toSimpleGraph.Adj (iso _).1 (iso _).1
            rw [deleteBipEdge_adj_iff]
            refine ⟨iso.map_rel_iff.mpr hxy.1, fun hbad => hxy.2 ?_⟩
            simp only [Set.mem_singleton_iff, Sym2.eq_iff]
            rcases hbad with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact Or.inl ⟨iso.injective (Subtype.ext (hx.trans hiso_a.symm)),
                iso.injective (Subtype.ext (hy.trans hiso_b.symm))⟩
            · exact Or.inr ⟨iso.injective (Subtype.ext (hx.trans hiso_b.symm)),
                iso.injective (Subtype.ext (hy.trans hiso_a.symm))⟩⟩
        rw [hρb_eq] at hr
        have hr' := hr.map hom
        have hpt_a : iso (.inl a) = ⟨a.1, List.mem_range.mpr (by omega)⟩ := Subtype.ext hiso_a
        have hpt_ρ : iso (iso.symm ⟨ρNat (nA + b.1), hρV⟩) = ⟨ρNat (nA + b.1), hρV⟩ :=
          iso.apply_symm_apply _
        exact (mem_reachIn_iff hρV).mpr ⟨List.mem_range.mpr (by omega),
          by simpa [hom, hpt_a, hpt_ρ] using hr'⟩
    by_cases hp : isParent (.inl a) (.inr b)
    · simp only [hcond_iff.mpr hp, hp, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr (mt hcond_iff.mp hp), hp, Bool.false_eq_true, ↓reduceIte]
  have hf'_le_wb : ∀ a b, allocFn nA nB f' a b ≤ w_b.getD b.1 0 := fun a b =>
    (Finset.single_le_sum (fun x _ => Nat.zero_le (allocFn nA nB f' x b))
      (Finset.mem_univ a)).trans (hcap'_sum b)
  have hroot_dem : ∀ a : Fin nA, ρ (.inl a) = .inl a →
      w_a a ≤ ∑ b : Fin nB, allocFn nA nB h a b := fun a hroot_a => by
    refine (hdem'_sum a).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [hh_eval]
    by_cases hpos : 0 < allocFn nA nB f' a b
    · have hadj : H.Adj (.inl a) (.inr b) := hpos
      have hpar : isParent (.inl a) (.inr b) := by
        rcases hEdge_orient hadj with hp | hp
        · exact hp
        · exfalso
          have h0 : H.dist (ρ (.inl a)) (.inl a) = 0 := by rw [hroot_a, SimpleGraph.dist_self]
          have := hp.2; omega
      simp only [hpar, ↓reduceIte]
      exact hf'_le_wb a b
    · have h0 : allocFn nA nB f' a b = 0 := by omega
      rw [h0]; exact Nat.zero_le _
  refine ⟨unsplittingAlloc_length nA nB w_b f r.1,
    fun row hrow => unsplittingAlloc_row_length hrow,
    ?_, ?_, ?_, ?_, hroot_dem r hρ_r⟩
  · rw [isEdgeWeight_iff]
    intro a b hna
    rw [hh_eval]
    have hnp : ¬ isParent (.inl a) (.inr b) := fun hp => by
      have h0 : allocFn nA nB f' a b = 0 := isEdgeWeight_iff.mp hf' a b hna
      have hpos : 0 < allocFn nA nB f' a b := hp.1
      omega
    simp [hnp]
  · rw [isUnsplitting_iff]
    intro b a₁ a₂ h1 h2
    rw [hh_eval] at h1 h2
    have hp1 : isParent (.inl a₁) (.inr b) := by by_contra hnp; simp [hnp] at h1
    have hp2 : isParent (.inl a₂) (.inr b) := by by_contra hnp; simp [hnp] at h2
    exact Sum.inl.inj (hParent_unique hp1 hp2)
  · rw [satisfiesCapacity_iff]
    intro b
    simp_rw [hh_eval]
    by_cases hex : ∃ a : Fin nA, isParent (.inl a) (.inr b)
    · obtain ⟨a₀, ha₀⟩ := hex
      have hsum : ∑ a : Fin nA, (if isParent (.inl a) (.inr b) then w_b.getD b.1 0 else 0) =
          w_b.getD b.1 0 := by
        rw [Finset.sum_eq_single a₀
          (fun a _ hne => by
            have hnp : ¬ isParent (.inl a) (.inr b) := fun hp =>
              hne (Sum.inl.inj (hParent_unique hp ha₀))
            simp only [hnp, ↓reduceIte])
          (fun hm => absurd (Finset.mem_univ _) hm)]
        simp only [ha₀, ↓reduceIte]
      exact hsum.le
    · push Not at hex
      rw [Finset.sum_eq_zero fun a _ => by simp only [hex a, ↓reduceIte]]
      exact Nat.zero_le _
  · rw [satisfiesDemand_iff]
    intro a
    by_cases hroot_a : ρ (.inl a) = .inl a
    · exact (Nat.sub_le _ _).trans (hroot_dem a hroot_a)
    · obtain ⟨vstar, hvstar_adj, hvstar_lt⟩ :=
        exists_parent_of_ne_root' (hρ_reach (.inl a)) (Ne.symm hroot_a)
      cases vstar with
      | inl a' => exact absurd hvstar_adj (hBip.not_adj_inl a' a)
      | inr bstar =>
        have hpar_a : isParent (.inr bstar) (.inl a) := ⟨hvstar_adj, hvstar_lt⟩
        have hρ_eq : ρ (.inr bstar) = ρ (.inl a) := hρ_adj hvstar_adj
        obtain ⟨a₀, ha₀⟩ := hρ_isLeft_of_A a
        have hbstar_ne : (.inr bstar : Fin nA ⊕ Fin nB) ≠ ρ (.inr bstar) := by
          rw [hρ_eq, ha₀]; exact Sum.inr_ne_inl
        obtain ⟨ustar, hustar_adj, hustar_lt⟩ :=
          exists_parent_of_ne_root' (hρ_reach (.inr bstar)) hbstar_ne
        cases ustar with
        | inr b' => exact absurd hustar_adj (hBip.not_adj_inr b' bstar)
        | inl astar =>
          have hne_aa : astar ≠ a := by
            intro heq; subst heq; rw [hρ_eq] at hustar_lt; omega
          have hpos_astar : 0 < allocFn nA nB f' astar bstar := hustar_adj
          have hpos_a : 0 < allocFn nA nB f' a bstar := hvstar_adj
          have hpair_le : allocFn nA nB f' astar bstar + allocFn nA nB f' a bstar ≤
              w_b.getD bstar.1 0 := by
            have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun x => allocFn nA nB f' x bstar) (Finset.subset_univ ({astar, a} : Finset _))
              (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair hne_aa] at hsum_le
            exact hsum_le.trans (hcap'_sum bstar)
          have hloss : allocFn nA nB f' a bstar ≤ W - 1 := by have := hW bstar; omega
          have hother : ∀ b : Fin nB, b ≠ bstar → allocFn nA nB f' a b ≤ allocFn nA nB h a b := by
            intro b hne
            rw [hh_eval]
            by_cases hpos : 0 < allocFn nA nB f' a b
            · have hpar : isParent (.inl a) (.inr b) := by
                rcases hEdge_orient (show H.Adj (.inl a) (.inr b) from hpos) with hp | hp
                · exact hp
                · exact absurd (Sum.inr.inj (hParent_unique hp hpar_a)) hne
              simp only [hpar, ↓reduceIte]
              exact hf'_le_wb a b
            · have h0 : allocFn nA nB f' a b = 0 := by omega
              rw [h0]; exact Nat.zero_le _
          have hsum_erase : ∑ b ∈ Finset.univ.erase bstar, allocFn nA nB f' a b ≤
              ∑ b : Fin nB, allocFn nA nB h a b :=
            (Finset.sum_le_sum fun b hb => hother b (Finset.ne_of_mem_erase hb)).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ => Nat.zero_le _))
          have hsplit := Finset.sum_erase_add Finset.univ (fun b => allocFn nA nB f' a b)
            (Finset.mem_univ bstar)
          have hda := hdem'_sum a
          omega

/-- **Correctness of executable Lemma 7 (`\label{qstrict}`, repaired `$W$-strict` case)**:
given a weighted `q`-expansion `f` with capacities `w_b ≤ W` (`1 ≤ W`, `W - 1 ≤ q`) and `1 ≤ nA`,
`roundWeightedQExpansion nA nB w_b f 0` returns an unsplitting `$W$-strict` weighted
`(q - (W - 1))`-expansion. -/
theorem roundWeightedQExpansion_wStrict_spec {nA nB q W : ℕ} (hnA : 1 ≤ nA) (hWq : W - 1 ≤ q)
    {G : SimpleGraph (Fin nA ⊕ Fin nB)} {w_b : List ℕ} (hW : ∀ b : Fin nB, w_b.getD b.1 0 ≤ W)
    {f : List (List ℕ)}
    (hf : IsWeightedQExpansion G (fun b : Fin nB => w_b.getD b.1 0) q (allocFn nA nB f)) :
    let h := roundWeightedQExpansion nA nB w_b f 0
    h.length = nA ∧ (∀ row ∈ h, row.length = nB) ∧
    IsUnsplitting (allocFn nA nB h) ∧
    IsWStrictWeightedQExpansion G (fun b : Fin nB => w_b.getD b.1 0) W (q - (W - 1))
      (allocFn nA nB h) := by
  obtain ⟨hE, hcap, hdem⟩ := isWeightedQExpansion_iff.mp hf
  let r₀ : Fin nA := ⟨0, by omega⟩
  obtain ⟨hlen, hrows, hEh, huns, hcaph, hdemh, hr₀⟩ := unsplittingAlloc_spec hW hE hcap hdem r₀
  refine ⟨hlen, hrows, huns, isWStrictWeightedQExpansion_iff.mpr
    ⟨isWeightedQExpansion_iff.mpr ⟨hEh, hcaph, hdemh⟩, r₀, ?_⟩⟩
  rw [finsum_eq_sum_of_fintype]
  dsimp only [r₀] at hr₀ ⊢
  rw [roundWeightedQExpansion_eq]
  omega

/-- **Correctness of executable Lemma 7 (`\label{qstrict}`, repaired strict case)**:
given a strict weighted `q`-expansion `f` strict at `r` with `w_b ≤ W` and `W - 1 ≤ q`,
`roundWeightedQExpansion nA nB w_b f r.1` returns an unsplitting weighted `(q - (W - 1))`-expansion
allocating at least `q + 1` to `r` (hence strict when `W ≥ 1`). -/
theorem roundWeightedQExpansion_strict_spec {nA nB q W : ℕ} (hWq : W - 1 ≤ q)
    {G : SimpleGraph (Fin nA ⊕ Fin nB)} {w_b : List ℕ} (hW : ∀ b : Fin nB, w_b.getD b.1 0 ≤ W)
    {f : List (List ℕ)} {r : Fin nA}
    (hf : IsWeightedQExpansion G (fun b : Fin nB => w_b.getD b.1 0) q (allocFn nA nB f))
    (hr : q < ∑ b : Fin nB, allocFn nA nB f r b) :
    let h := roundWeightedQExpansion nA nB w_b f r.1
    h.length = nA ∧ (∀ row ∈ h, row.length = nB) ∧
    IsUnsplitting (allocFn nA nB h) ∧
    IsWeightedQExpansion G (fun b : Fin nB => w_b.getD b.1 0) (q - (W - 1)) (allocFn nA nB h) ∧
    q + 1 ≤ ∑ b : Fin nB, allocFn nA nB h r b := by
  obtain ⟨hE, hcap, hdem⟩ := isWeightedQExpansion_iff.mp hf
  let w_a : Fin nA → ℕ := fun a => if a = r then q + 1 else q
  have hdem' : SatisfiesDemand w_a (allocFn nA nB f) := by
    rw [satisfiesDemand_iff]
    intro a
    by_cases har : a = r
    · subst har; simp [w_a]; omega
    · simp only [w_a, har, ↓reduceIte]
      exact (satisfiesDemand_iff.mp hdem) a
  obtain ⟨hlen, hrows, hEh, huns, hcaph, hdemh, hrr⟩ := unsplittingAlloc_spec hW hE hcap hdem' r
  refine ⟨hlen, hrows, huns, isWeightedQExpansion_iff.mpr ⟨hEh, hcaph, ?_⟩, ?_⟩
  · rw [satisfiesDemand_iff]
    intro a
    have h1 := (satisfiesDemand_iff.mp hdemh) a
    rw [roundWeightedQExpansion_eq]
    by_cases har : a = r
    · subst har; simp only [w_a, ↓reduceIte] at h1; omega
    · simpa [w_a, har] using h1
  · rw [roundWeightedQExpansion_eq]
    simpa [w_a] using hrr

end UnsplittingCorrectness

end Papers.arxiv_1610_04711
