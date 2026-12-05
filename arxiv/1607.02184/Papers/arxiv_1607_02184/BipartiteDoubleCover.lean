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

public import CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching
public import Papers.arxiv_1607_02184.DualCycleCover
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Bipartite Double Cover Matchings and Cycle Covers

Formalizes Section 4 of David Eppstein, *"Maximizing the Sum of Radii of Disjoint Balls or
Disks"* (`arXiv:1607.02184`, `main.tex:226-262`).

## Main definitions

* `bipartiteDoubleCoverAdj`: Boolean bipartite adjacency matrix of `2G`, bridging Mathlib's
  `SimpleGraph.bipartiteDoubleCover` with `Cslib.Algorithms.Lean.MaxFlow`.
* `matchingToCycleCover`: projection of a perfect matching of `2G` to a cycle cover of `G`.

## Main results

* `matchingToCycleCover_weight`: weight preservation for `matchingToCycleCover`.
* `lemma_cover2match_surjective`, `lemma_cover2match`: Lemma 8 (`lem:cover2match`,
  `main.tex:237-249`).
* `isMinCostPerfectMatching_iff_isMinCycleCover`: equivalence between minimum-weight perfect
  matchings of `2G` and minimum cycle covers of `G` (`main.tex:253`).
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib.Algorithms.Lean.MaxFlow

section AdjacencyBridge

variable {V : Type*}

/-- Boolean adjacency predicate of the bipartite double cover `2G` between its left and right
copies of `V`, matching Mathlib's `SimpleGraph.bipartiteDoubleCover` (Definition 7,
`main.tex:233-235`). -/
def bipartiteDoubleCoverAdj (G : SimpleGraph V) [DecidableRel G.Adj] : V × V → Bool :=
  fun e ↦ decide (G.Adj e.1 e.2)

theorem bipartiteDoubleCoverAdj_eq_true_iff (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    bipartiteDoubleCoverAdj G (u, v) = true ↔
      (bipartiteDoubleCover G).Adj (Sum.inl u) (Sum.inr v) := by
  rw [bipartiteDoubleCover_adj_inl_inr]
  simp [bipartiteDoubleCoverAdj]

theorem bipartiteDoubleCoverAdj_eq_true_iff_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : bipartiteDoubleCoverAdj G (u, v) = true ↔ G.Adj u v := by
  simp [bipartiteDoubleCoverAdj]

end AdjacencyBridge

section CoverToMatching

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Convert a perfect matching `M` of the bipartite double cover `2G` into a cycle cover of `G`
by projecting each matched edge `(u, v)` to the unordered edge `{u, v}` (`main.tex:239-244`). -/
def matchingToCycleCover {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (V × V)}
    (hM : IsPerfectMatching (bipartiteDoubleCoverAdj G) M) : CycleCover G where
  mult e := (M.filter fun q ↦ s(q.1, q.2) = e).card
  mem_edgeSet e he := by
    obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp he
    simp only [mem_filter] at huv
    rw [← huv.2, SimpleGraph.mem_edgeSet]
    exact (bipartiteDoubleCoverAdj_eq_true_iff_adj G u v).mp (hM.1.1 (u, v) huv.1)
  degree_two v := by
    obtain ⟨σ, hσ⟩ := exists_eq_permMatching hM
    have hadj : ∀ i, G.Adj i (σ i) := fun i ↦ by
      have hmem : (i, σ i) ∈ M := hσ ▸ (mem_permMatching (σ := σ)).mpr rfl
      exact (bipartiteDoubleCoverAdj_eq_true_iff_adj G i (σ i)).mp (hM.1.1 _ hmem)
    have hcard_eq : ∀ u, (M.filter fun q ↦ s(q.1, q.2) = s(v, u)).card =
        (permToCycleCover σ hadj).mult s(v, u) := fun u ↦ by
      rw [permToCycleCover_mult]
      refine Finset.card_bij (fun q _ ↦ q.1) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
        (fun i hi ↦ ?_)
      · simp only [mem_filter] at hq ⊢
        have hq2 : σ q.1 = q.2 := (mem_permMatching (σ := σ)).mp (hσ ▸ hq.1)
        exact ⟨mem_univ _, hq2 ▸ hq.2⟩
      · simp only [mem_filter] at hq₁ hq₂
        have h1 : σ q₁.1 = q₁.2 := (mem_permMatching (σ := σ)).mp (hσ ▸ hq₁.1)
        have h2 : σ q₂.1 = q₂.2 := (mem_permMatching (σ := σ)).mp (hσ ▸ hq₂.1)
        exact Prod.ext heq (h1.symm.trans ((congrArg σ heq).trans h2))
      · simp only [mem_filter, mem_univ, true_and] at hi
        refine ⟨(i, σ i), ?_, rfl⟩
        simp only [mem_filter, hσ, mem_permMatching, true_and, hi]
    calc
      ∑ u ∈ univ.erase v, (M.filter fun q ↦ s(q.1, q.2) = s(v, u)).card
          = ∑ u ∈ univ.erase v, (permToCycleCover σ hadj).mult s(v, u) :=
            Finset.sum_congr rfl fun u _ ↦ hcard_eq u
      _ = 2 := (permToCycleCover σ hadj).degree_two v

theorem matchingToCycleCover_permMatching {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : Equiv.Perm V) (hadj : ∀ i, G.Adj i (σ i))
    (hM : IsPerfectMatching (bipartiteDoubleCoverAdj G) (permMatching σ)) :
    matchingToCycleCover hM = permToCycleCover σ hadj := by
  ext e
  rw [permToCycleCover_mult]
  change ((permMatching σ).filter fun q ↦ s(q.1, q.2) = e).card =
    (univ.filter fun i : V ↦ s(i, σ i) = e).card
  refine Finset.card_bij (fun q _ ↦ q.1) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
    (fun i hi ↦ ?_)
  · simp only [mem_filter, mem_permMatching, mem_univ, true_and] at hq ⊢
    exact hq.1 ▸ hq.2
  · simp only [mem_filter, mem_permMatching] at hq₁ hq₂
    exact Prod.ext heq (hq₁.1.symm.trans ((congrArg σ heq).trans hq₂.1))
  · simp only [mem_filter, mem_univ, true_and] at hi
    exact ⟨(i, σ i), by simp [mem_permMatching, hi], rfl⟩

/-- `matchingToCycleCover` preserves total edge weight (`main.tex:239, 248`). -/
theorem matchingToCycleCover_weight {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (V × V)}
    (hM : IsPerfectMatching (bipartiteDoubleCoverAdj G) M) (w : Sym2 V → ℝ) :
    (matchingToCycleCover hM).weight w = matchingCost (fun q ↦ w s(q.1, q.2)) M := by
  obtain ⟨σ, hσ⟩ := exists_eq_permMatching hM
  have hadj : ∀ i, G.Adj i (σ i) := fun i ↦ by
    have hmem : (i, σ i) ∈ M := hσ ▸ (mem_permMatching (σ := σ)).mpr rfl
    exact (bipartiteDoubleCoverAdj_eq_true_iff_adj G i (σ i)).mp (hM.1.1 _ hmem)
  subst hσ
  rw [matchingToCycleCover_permMatching σ hadj hM, permToCycleCover_weight,
    matchingCost_permMatching]

theorem isPerfectMatching_permMatching_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : Equiv.Perm V) (hadj : ∀ i, G.Adj i (σ i)) :
    IsPerfectMatching (bipartiteDoubleCoverAdj G) (permMatching σ) := by
  have htop := isPerfectMatching_permMatching σ
  refine ⟨⟨fun e he ↦ ?_, htop.1.2.1, htop.1.2.2⟩, htop.2.1, htop.2.2⟩
  have hEq : σ e.1 = e.2 := (mem_permMatching (σ := σ)).mp he
  rw [bipartiteDoubleCoverAdj_eq_true_iff_adj, ← hEq]
  exact hadj e.1

private theorem no_rev_in_orbit {α : Type*} {step rev : α → α}
    (hinj : Function.Injective step)
    (hstep_rev : ∀ q, step (rev (step q)) = rev q)
    (hne0 : ∀ q, q ≠ rev q) (hne1 : ∀ q, step q ≠ rev q) :
    ∀ d : ℕ, ∀ q : α, (step^[d]) q ≠ rev q := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro q
    match d with
    | 0 => exact hne0 q
    | 1 => exact hne1 q
    | d' + 2 =>
      intro heq
      have h1 : step ((step^[d']) (step q)) = step (rev (step q)) := by
        calc
          step ((step^[d']) (step q)) = (step^[d' + 2]) q := by
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
          _ = rev q := heq
          _ = step (rev (step q)) := (hstep_rev q).symm
      exact ih d' (by omega) (step q) (hinj h1)

private theorem exists_perm_of_twoRegular_multigraph (S : Finset V) (m : Sym2 V → ℕ)
    (hdiag : ∀ e, e.IsDiag → m e = 0)
    (hdeg : ∀ v : V, ∑ u ∈ univ.erase v, m s(v, u) = if v ∈ S then 2 else 0) :
    ∃ σ : Equiv.Perm V,
      (∀ v ∉ S, σ v = v) ∧
      (∀ v ∈ S, σ v ≠ v) ∧
      ∀ e : Sym2 V, (S.filter fun i ↦ s(i, σ i) = e).card = m e := by
  suffices ∀ k : ℕ, ∀ S : Finset V, S.card ≤ k →
      ∀ m : Sym2 V → ℕ, (∀ e, e.IsDiag → m e = 0) →
      (∀ v : V, ∑ u ∈ univ.erase v, m s(v, u) = if v ∈ S then 2 else 0) →
      ∃ σ : Equiv.Perm V,
        (∀ v ∉ S, σ v = v) ∧
        (∀ v ∈ S, σ v ≠ v) ∧
        ∀ e : Sym2 V, (S.filter fun i ↦ s(i, σ i) = e).card = m e from
    this S.card S le_rfl m hdiag hdeg
  intro k
  induction k with
  | zero =>
    intro S hSk m hdiag hdeg
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSk)
    subst hS
    refine ⟨Equiv.refl V, fun _ _ ↦ rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun e ↦ ?_⟩
    simp only [Finset.filter_empty, Finset.card_empty]
    induction e using Sym2.ind with
    | _ u v =>
      by_cases huv : u = v
      · subst huv; exact (hdiag s(u, u) (Sym2.mk_isDiag_iff.mpr rfl)).symm
      · have h0 := hdeg u
        simp only [Finset.notMem_empty, ↓reduceIte] at h0
        have hv : v ∈ univ.erase u := mem_erase.mpr ⟨Ne.symm huv, mem_univ v⟩
        exact ((Finset.sum_eq_zero_iff.mp h0) v hv).symm
  | succ k ih =>
    intro S hSk m hdiag hdeg
    by_cases hSne : S.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hSne
      have hpos_mem : ∀ a b, 0 < m s(a, b) → a ∈ S ∧ b ∈ S ∧ a ≠ b := by
        intro a b hpos
        have hab : a ≠ b := by
          intro h; subst h; rw [hdiag s(a, a) (Sym2.mk_isDiag_iff.mpr rfl)] at hpos; omega
        have ha : a ∈ S := by
          by_contra hnot
          have h0 := hdeg a
          simp only [hnot, ↓reduceIte] at h0
          have hb : b ∈ univ.erase a := mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩
          have := (Finset.sum_eq_zero_iff.mp h0) b hb
          omega
        have hb : b ∈ S := by
          by_contra hnot
          have h0 := hdeg b
          simp only [hnot, ↓reduceIte] at h0
          have ha' : a ∈ univ.erase b := mem_erase.mpr ⟨hab, mem_univ a⟩
          have := (Finset.sum_eq_zero_iff.mp h0) a ha'
          rw [Sym2.eq_swap] at this
          omega
        exact ⟨ha, hb, hab⟩
      by_cases h2 : ∃ u ∈ univ.erase v₀, m s(v₀, u) = 2
      · -- Case A: `v₀` has an incident edge of multiplicity 2.
        obtain ⟨u, hu, hmu⟩ := h2
        have huv : u ≠ v₀ := (mem_erase.mp hu).1
        have huS : u ∈ S := (hpos_mem v₀ u (by omega)).2.1
        have hzero_v : ∀ w ∈ (univ.erase v₀).erase u, m s(v₀, w) = 0 := by
          have hsum := hdeg v₀
          simp only [hv₀, ↓reduceIte] at hsum
          rw [← Finset.add_sum_erase _ _ hu, hmu] at hsum
          have hrest : ∑ w ∈ (univ.erase v₀).erase u, m s(v₀, w) = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp hrest
        have hzero_u : ∀ w ∈ (univ.erase u).erase v₀, m s(u, w) = 0 := by
          have hsum := hdeg u
          simp only [huS, ↓reduceIte] at hsum
          have hv' : v₀ ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v₀⟩
          rw [← Finset.add_sum_erase _ _ hv', Sym2.eq_swap, hmu] at hsum
          have hrest : ∑ w ∈ (univ.erase u).erase v₀, m s(u, w) = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp hrest
        let S' := (S.erase v₀).erase u
        let m' : Sym2 V → ℕ := fun e ↦ if e = s(v₀, u) then 0 else m e
        have hS'_card : S'.card ≤ k := by
          have h1 : S'.card + 1 = (S.erase v₀).card :=
            Finset.card_erase_add_one (mem_erase.mpr ⟨huv, huS⟩)
          have h2' : (S.erase v₀).card + 1 = S.card := Finset.card_erase_add_one hv₀
          omega
        have hm'_diag : ∀ e, e.IsDiag → m' e = 0 := fun e he ↦ by
          dsimp only [m']
          split_ifs
          · rfl
          · exact hdiag e he
        have hm'_deg : ∀ v : V, ∑ w ∈ univ.erase v, m' s(v, w) = if v ∈ S' then 2 else 0 := by
          intro v
          by_cases hv1 : v = v₀
          · subst hv1
            have hnot : v ∉ S' := by simp [S']
            simp only [hnot, ↓reduceIte]
            refine Finset.sum_eq_zero fun w hw ↦ ?_
            dsimp only [m']
            by_cases hwu : w = u
            · subst hwu; simp
            · split_ifs
              · rfl
              · exact hzero_v w (mem_erase.mpr ⟨hwu, hw⟩)
          · by_cases hv2 : v = u
            · subst hv2
              have hnot : v ∉ S' := by simp [S']
              simp only [hnot, ↓reduceIte]
              refine Finset.sum_eq_zero fun w hw ↦ ?_
              dsimp only [m']
              by_cases hwv : w = v₀
              · subst hwv; simp [Sym2.eq_swap]
              · split_ifs
                · rfl
                · exact hzero_u w (mem_erase.mpr ⟨hwv, hw⟩)
            · have hmem : v ∈ S' ↔ v ∈ S := by simp [S', hv1, hv2]
              simp only [hmem]
              rw [← hdeg v]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              have hne : s(v, w) ≠ s(v₀, u) := by
                intro heq
                rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
                · exact hv1 h
                · exact hv2 h
              simp [m', hne]
        obtain ⟨σ', hσ'_fix, hσ'_mv, hσ'_mult⟩ := ih S' hS'_card m' hm'_diag hm'_deg
        let σ : Equiv.Perm V := Equiv.swap v₀ u * σ'
        have hσ_v₀ : σ v₀ = u := by simp [σ, hσ'_fix v₀ (by simp [S'])]
        have hσ_u : σ u = v₀ := by simp [σ, hσ'_fix u (by simp [S'])]
        have hσ_other : ∀ v, v ≠ v₀ → v ≠ u → σ v = σ' v := by
          intro v hv1 hv2
          have h1 : σ' v ≠ v₀ := by
            intro h
            have hinv : v = σ'.symm v₀ := (Equiv.eq_symm_apply σ').mpr h
            have hv0_fix : σ'.symm v₀ = v₀ :=
              (Equiv.symm_apply_eq σ').mpr (hσ'_fix v₀ (by simp [S'])).symm
            exact hv1 (hinv.trans hv0_fix)
          have h2' : σ' v ≠ u := by
            intro h
            have hinv : v = σ'.symm u := (Equiv.eq_symm_apply σ').mpr h
            have hu_fix : σ'.symm u = u :=
              (Equiv.symm_apply_eq σ').mpr (hσ'_fix u (by simp [S'])).symm
            exact hv2 (hinv.trans hu_fix)
          simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2']
        refine ⟨σ, fun v hv ↦ ?_, fun v hv ↦ ?_, fun e ↦ ?_⟩
        · have hv1 : v ≠ v₀ := fun h ↦ hv (h ▸ hv₀)
          have hv2 : v ≠ u := fun h ↦ hv (h ▸ huS)
          rw [hσ_other v hv1 hv2, hσ'_fix v (by simp [S', hv])]
        · by_cases hv1 : v = v₀
          · subst hv1; rw [hσ_v₀]; exact huv
          · by_cases hv2 : v = u
            · subst hv2; rw [hσ_u]; exact huv.symm
            · rw [hσ_other v hv1 hv2]; exact hσ'_mv v (by simp [S', hv1, hv2, hv])
        · have hfilt_eq : S.filter (fun i ↦ s(i, σ i) = e) =
              (if s(v₀, u) = e then ({v₀, u} : Finset V) else ∅) ∪
                S'.filter (fun i ↦ s(i, σ' i) = e) := by
            ext x
            simp only [mem_filter, mem_union]
            constructor
            · rintro ⟨hxS, hxe⟩
              by_cases h1 : x = v₀
              · subst h1; rw [hσ_v₀] at hxe; left; simp [hxe]
              · by_cases h2' : x = u
                · subst h2'; rw [hσ_u, Sym2.eq_swap] at hxe; left; simp [hxe]
                · right
                  rw [hσ_other x h1 h2'] at hxe
                  exact ⟨by simp [S', h1, h2', hxS], hxe⟩
            · rintro (hl | ⟨hxS', hxe⟩)
              · split_ifs at hl with heq
                · simp only [mem_insert, mem_singleton] at hl
                  rcases hl with rfl | rfl
                  · exact ⟨hv₀, by rw [hσ_v₀, heq]⟩
                  · exact ⟨huS, by rw [hσ_u, Sym2.eq_swap, heq]⟩
                · exact (Finset.notMem_empty _ hl).elim
              · have h1 : x ≠ v₀ := (mem_erase.mp (mem_erase.mp hxS').2).1
                have h2' : x ≠ u := (mem_erase.mp hxS').1
                have hxS : x ∈ S := (mem_erase.mp (mem_erase.mp hxS').2).2
                exact ⟨hxS, by rw [hσ_other x h1 h2', hxe]⟩
          have hdisj : Disjoint (if s(v₀, u) = e then ({v₀, u} : Finset V) else ∅)
              (S'.filter fun i ↦ s(i, σ' i) = e) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have hxS' := (mem_filter.mp hx2).1
            split_ifs at hx1
            · simp only [mem_insert, mem_singleton] at hx1
              rcases hx1 with rfl | rfl <;> simp [S'] at hxS'
            · exact (Finset.notMem_empty _ hx1).elim
          rw [hfilt_eq, Finset.card_union_of_disjoint hdisj, hσ'_mult e]
          by_cases he : e = s(v₀, u)
          · subst he
            simp only [↓reduceIte, m', Finset.card_pair huv.symm, add_zero, hmu]
          · simp only [Ne.symm he, ↓reduceIte, Finset.card_empty, zero_add, m', he]
      · -- Case B: all edges incident to `v₀` have multiplicity ≤ 1. Trace a simple cycle!
        push Not at h2
        have hstep0 : ∃ v₁ ∈ univ.erase v₀, m s(v₀, v₁) = 1 := by
          have hsum := hdeg v₀
          simp only [hv₀, ↓reduceIte] at hsum
          have hex : ∃ v₁ ∈ univ.erase v₀, 0 < m s(v₀, v₁) := by
            by_contra h; push Not at h
            have h0 : ∑ u ∈ univ.erase v₀, m s(v₀, u) = 0 :=
              Finset.sum_eq_zero fun u hu ↦ Nat.eq_zero_of_le_zero (h u hu)
            omega
          obtain ⟨v₁, hv₁, hpos⟩ := hex
          have hle2 : m s(v₀, v₁) ≤ 2 := by
            have := Finset.single_le_sum (f := fun u ↦ m s(v₀, u)) (fun _ _ ↦ Nat.zero_le _) hv₁
            omega
          have hne2 := h2 v₁ hv₁
          exact ⟨v₁, hv₁, by omega⟩
        obtain ⟨v₁, _, hmv01⟩ := hstep0
        have hnext_exists : ∀ x y : V, m s(x, y) = 1 →
            ∃ z : V, z ≠ x ∧ z ≠ y ∧ m s(y, z) = 1 ∧
              ∀ w : V, w ≠ x → w ≠ z → m s(y, w) = 0 := by
          intro x y hmxy
          have ⟨_, hyS, hxy⟩ := hpos_mem x y (by omega)
          have hsum := hdeg y
          simp only [hyS, ↓reduceIte] at hsum
          have hx_mem : x ∈ univ.erase y := mem_erase.mpr ⟨hxy, mem_univ x⟩
          rw [← Finset.add_sum_erase _ _ hx_mem, Sym2.eq_swap, hmxy] at hsum
          have hrest1 : ∑ u ∈ (univ.erase y).erase x, m s(y, u) = 1 := by omega
          have hex : ∃ z ∈ (univ.erase y).erase x, 0 < m s(y, z) := by
            by_contra h; push Not at h
            have h0 : ∑ u ∈ (univ.erase y).erase x, m s(y, u) = 0 :=
              Finset.sum_eq_zero fun u hu ↦ Nat.eq_zero_of_le_zero (h u hu)
            omega
          obtain ⟨z, hz, hzpos⟩ := hex
          have hzx : z ≠ x := (mem_erase.mp hz).1
          have hzy : z ≠ y := (mem_erase.mp (mem_erase.mp hz).2).1
          rw [← Finset.add_sum_erase _ _ hz] at hrest1
          have hmz1 : m s(y, z) = 1 := by omega
          have hrem0 : ∑ u ∈ ((univ.erase y).erase x).erase z, m s(y, u) = 0 := by omega
          refine ⟨z, hzx, hzy, hmz1, fun w hwx hwz ↦ ?_⟩
          by_cases hwy : w = y
          · subst hwy; exact hdiag s(w, w) (Sym2.mk_isDiag_iff.mpr rfl)
          · exact Finset.sum_eq_zero_iff.mp hrem0 w
              (mem_erase.mpr ⟨hwz, mem_erase.mpr ⟨hwx, mem_erase.mpr ⟨hwy, mem_univ w⟩⟩⟩)
        let DirEdge := {p : V × V // m s(p.1, p.2) = 1}
        let stepFn : DirEdge → DirEdge := fun ⟨⟨x, y⟩, h⟩ ↦
          ⟨(y, Classical.choose (hnext_exists x y h)),
            (Classical.choose_spec (hnext_exists x y h)).2.2.1⟩
        let revFn : DirEdge → DirEdge := fun ⟨⟨x, y⟩, h⟩ ↦
          ⟨(y, x), by rw [Sym2.eq_swap]; exact h⟩
        have hstepFn_inj : Function.Injective stepFn := by
          rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq
          dsimp only at h₁ h₂
          have hy : y₁ = y₂ := congrArg (fun q ↦ q.1.1) heq
          have hz : Classical.choose (hnext_exists x₁ y₁ h₁) =
              Classical.choose (hnext_exists x₂ y₂ h₂) := congrArg (fun q ↦ q.1.2) heq
          subst hy
          have hspec1 := Classical.choose_spec (hnext_exists x₁ y₁ h₁)
          have hspec2 := Classical.choose_spec (hnext_exists x₂ y₁ h₂)
          by_contra hne
          have hx12 : x₁ ≠ x₂ := fun hx ↦ hne (Subtype.ext (Prod.ext hx rfl))
          have h10 : m s(y₁, x₂) = 0 := by
            have hxz : x₂ ≠ Classical.choose (hnext_exists x₁ y₁ h₁) := by
              rw [hz]; exact hspec2.1.symm
            exact hspec1.2.2.2 x₂ hx12.symm hxz
          rw [Sym2.eq_swap] at h10
          omega
        have hstep_rev : ∀ q : DirEdge, stepFn (revFn (stepFn q)) = revFn q := by
          rintro ⟨⟨x, y⟩, h⟩
          dsimp only at h
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · set z := Classical.choose (hnext_exists x y h)
            have hspec := Classical.choose_spec (hnext_exists x y h)
            have hmz : m s(z, y) = 1 := by rw [Sym2.eq_swap]; exact hspec.2.2.1
            set w := Classical.choose (hnext_exists z y hmz)
            have hspec' := Classical.choose_spec (hnext_exists z y hmz)
            change w = x
            by_contra hwx
            have h0 : m s(y, w) = 0 := hspec.2.2.2 w hwx hspec'.1
            have h1 : m s(y, w) = 1 := hspec'.2.2.1
            omega
        have hne0 : ∀ q : DirEdge, q ≠ revFn q := by
          rintro ⟨⟨x, y⟩, h⟩ heq
          dsimp only at h
          have hxy : x = y := congrArg (fun q ↦ q.1.1) heq
          exact (hpos_mem x y (by omega)).2.2 hxy
        have hne1 : ∀ q : DirEdge, stepFn q ≠ revFn q := by
          rintro ⟨⟨x, y⟩, h⟩ heq
          have hzx : Classical.choose (hnext_exists x y h) = x := congrArg (fun q ↦ q.1.2) heq
          exact (Classical.choose_spec (hnext_exists x y h)).1 hzx
        let p₀ : DirEdge := ⟨(v₀, v₁), hmv01⟩
        set L := Function.minimalPeriod stepFn p₀ with hL_def
        have hL_pos : 0 < L :=
          Function.minimalPeriod_pos_of_mem_periodicPts (hstepFn_inj.mem_periodicPts p₀)
        let vert (t : ℕ) : V := ((stepFn^[t]) p₀).1.1
        have hvert_succ : ∀ t, ((stepFn^[t]) p₀).1.2 = vert (t + 1) := fun t ↦ by
          dsimp only [vert]
          rw [Function.iterate_succ_apply' stepFn]
        have hvert_edge : ∀ t, m s(vert t, vert (t + 1)) = 1 := fun t ↦ by
          rw [← hvert_succ t]; exact ((stepFn^[t]) p₀).2
        have hvert_per : ∀ t, vert (t + L) = vert t := fun t ↦ by
          dsimp only [vert]
          rw [Function.iterate_add_apply, (Function.isPeriodicPt_minimalPeriod stepFn p₀).eq]
        have hvert_mod : ∀ t, vert (t % L) = vert t := fun t ↦ by
          dsimp only [vert]
          rw [(Function.isPeriodicPt_minimalPeriod stepFn p₀).iterate_mod_apply t]
        have hvert_deg_only : ∀ t w, w ≠ vert t → w ≠ vert (t + 2) →
            m s(vert (t + 1), w) = 0 := fun t w hw1 hw2 ↦ by
          have hpair : (stepFn^[t]) p₀ = ⟨(vert t, vert (t + 1)), hvert_edge t⟩ :=
            Subtype.ext (Prod.ext rfl (hvert_succ t))
          have hnext : vert (t + 2) =
              Classical.choose (hnext_exists (vert t) (vert (t + 1)) (hvert_edge t)) := by
            have h2' : vert (t + 2) = (stepFn ((stepFn^[t]) p₀)).1.2 := by
              rw [← hvert_succ (t + 1), Function.iterate_succ_apply' stepFn]
            rw [h2', hpair]
          rw [hnext] at hw2
          exact (Classical.choose_spec (hnext_exists (vert t) (vert (t + 1)) (hvert_edge t))).2.2.2
            w hw1 hw2
        have hvert_inj : ∀ a b, a < L → b < L → vert a = vert b → a = b := by
          intro a b ha hb heq
          have ha_prev : vert (a + L - 1 + 1) = vert a := by
            rw [show a + L - 1 + 1 = a + L by omega, hvert_per]
          have ha_next : vert (a + L - 1 + 2) = vert (a + 1) := by
            rw [show a + L - 1 + 2 = (a + 1) + L by omega, hvert_per]
          have hnb : vert (b + 1) = vert (a + L - 1) ∨ vert (b + 1) = vert (a + 1) := by
            by_contra hneither
            push Not at hneither
            have h0 := hvert_deg_only (a + L - 1) (vert (b + 1)) hneither.1
              (by rw [ha_next]; exact hneither.2)
            rw [ha_prev, heq] at h0
            have h1 := hvert_edge b
            omega
          rcases hnb with hrev | hfwd
          · exfalso
            have hp_rev : (stepFn^[b]) p₀ = revFn ((stepFn^[a + L - 1]) p₀) := by
              apply Subtype.ext
              refine Prod.ext ?_ ?_
              · change vert b = ((stepFn^[a + L - 1]) p₀).1.2
                rw [hvert_succ, ha_prev, heq]
              · change ((stepFn^[b]) p₀).1.2 = vert (a + L - 1)
                rw [hvert_succ, hrev]
            set q := (stepFn^[a + L - 1]) p₀
            have hiter_eq : (stepFn^[b + L - (a + L - 1) % L]) q = revFn q := by
              rw [← hp_rev]
              have hmod : (stepFn^[a + L - 1]) p₀ = (stepFn^[(a + L - 1) % L]) p₀ :=
                ((Function.isPeriodicPt_minimalPeriod stepFn p₀).iterate_mod_apply _).symm
              dsimp only [q]
              rw [hmod, ← Function.iterate_add_apply]
              have hadd : b + L - (a + L - 1) % L + (a + L - 1) % L = b + L := by
                have := Nat.mod_lt (a + L - 1) hL_pos
                omega
              rw [hadd, Function.iterate_add_apply,
                (Function.isPeriodicPt_minimalPeriod stepFn p₀).eq]
            exact no_rev_in_orbit hstepFn_inj hstep_rev hne0 hne1 _ q hiter_eq
          · have hp_eq : (stepFn^[a]) p₀ = (stepFn^[b]) p₀ :=
              Subtype.ext (Prod.ext heq (by rw [hvert_succ, hvert_succ, hfwd]))
            exact Function.iterate_injOn_Iio_minimalPeriod ha hb hp_eq
        have hL_ge3 : 3 ≤ L := by
          have hne1' : L ≠ 1 := by
            intro h1
            have hper0 := hvert_per 0
            rw [Nat.zero_add, h1] at hper0
            have h01 := hvert_edge 0
            have hne := (hpos_mem (vert 0) (vert 1) (by rw [h01]; omega)).2.2
            exact hne hper0.symm
          have hne2' : L ≠ 2 := by
            intro h2'
            have hpair := (Function.isPeriodicPt_minimalPeriod stepFn p₀).eq
            rw [← hL_def, h2'] at hpair
            have hv2 : vert 2 = vert 0 := congrArg (fun q ↦ q.1.1) hpair
            have hspec := Classical.choose_spec (hnext_exists (vert 0) (vert 1) (hvert_edge 0))
            have hv2' : vert 2 =
                Classical.choose (hnext_exists (vert 0) (vert 1) (hvert_edge 0)) := by
              have h0p : p₀ = ⟨(vert 0, vert 1), hvert_edge 0⟩ :=
                Subtype.ext (Prod.ext rfl (hvert_succ 0))
              have h2'' : vert 2 = (stepFn p₀).1.2 := by rw [← hvert_succ 1]; rfl
              rw [h2'', h0p]
            exact hspec.1 (hv2'.symm.trans hv2)
          omega
        let C_orb : Finset V := (Finset.range L).image vert
        let C_edges : Finset (Sym2 V) := (Finset.range L).image fun t ↦ s(vert t, vert (t + 1))
        have hC_sub : C_orb ⊆ S := by
          intro x hx
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
          exact (hpos_mem (vert t) (vert (t + 1)) (by rw [hvert_edge t]; omega)).1
        have hC_ne : C_orb.Nonempty :=
          ⟨vert 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hL_pos)⟩
        let S' := S \ C_orb
        have hS'_card : S'.card ≤ k := by
          have h1 : S'.card + C_orb.card = S.card := Finset.card_sdiff_add_card_eq_card hC_sub
          have hpos : 0 < C_orb.card := Finset.card_pos.mpr hC_ne
          omega
        let m' : Sym2 V → ℕ := fun e ↦ if e ∈ C_edges then 0 else m e
        have hm'_diag : ∀ e, e.IsDiag → m' e = 0 := fun e he ↦ by
          dsimp only [m']
          split_ifs
          · rfl
          · exact hdiag e he
        have hC_edge_in : ∀ t, s(vert t, vert (t + 1)) ∈ C_edges := fun t ↦ by
          refine Finset.mem_image.mpr ⟨t % L, Finset.mem_range.mpr (Nat.mod_lt t hL_pos), ?_⟩
          have h1 : vert (t % L) = vert t := hvert_mod t
          have h2' : vert (t % L + 1) = vert (t + 1) := by
            rw [← hvert_mod (t % L + 1), Nat.mod_add_mod, hvert_mod]
          rw [h1, h2']
        have hC_edge_verts : ∀ e ∈ C_edges, ∀ u, u ∈ e → u ∈ C_orb := by
          intro e he u hu
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · exact Finset.mem_image.mpr
              ⟨t % L, Finset.mem_range.mpr (Nat.mod_lt _ hL_pos), hvert_mod t⟩
          · exact Finset.mem_image.mpr
              ⟨(t + 1) % L, Finset.mem_range.mpr (Nat.mod_lt _ hL_pos), hvert_mod (t + 1)⟩
        have hm'_deg : ∀ v : V, ∑ w ∈ univ.erase v, m' s(v, w) = if v ∈ S' then 2 else 0 := by
          intro v
          by_cases hvC : v ∈ C_orb
          · have hnot : v ∉ S' := by simp [S', hvC]
            simp only [hnot, ↓reduceIte]
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hvC
            have htL := Finset.mem_range.mp ht
            refine Finset.sum_eq_zero fun w _ ↦ ?_
            dsimp only [m']
            by_cases h1 : w = vert (t + L - 1)
            · subst h1
              have hmem : s(vert t, vert (t + L - 1)) ∈ C_edges := by
                rw [Sym2.eq_swap, show vert t = vert (t + L - 1 + 1) by
                  rw [show t + L - 1 + 1 = t + L by omega, hvert_per]]
                exact hC_edge_in (t + L - 1)
              simp [hmem]
            · by_cases h2' : w = vert (t + 1)
              · subst h2'
                simp [hC_edge_in t]
              · split_ifs
                · rfl
                · have hprev : vert (t + L - 1 + 1) = vert t := by
                    rw [show t + L - 1 + 1 = t + L by omega, hvert_per]
                  have hnext : vert (t + L - 1 + 2) = vert (t + 1) := by
                    rw [show t + L - 1 + 2 = (t + 1) + L by omega, hvert_per]
                  have h0 := hvert_deg_only (t + L - 1) w h1 (by rw [hnext]; exact h2')
                  rwa [hprev] at h0
          · have hmem : v ∈ S' ↔ v ∈ S := by simp [S', hvC]
            simp only [hmem]
            rw [← hdeg v]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            have hnot : s(v, w) ∉ C_edges := fun hmem ↦
              hvC (hC_edge_verts s(v, w) hmem v (Sym2.mem_mk_left v w))
            simp [m', hnot]
        obtain ⟨σ', hσ'_fix, hσ'_mv, hσ'_mult⟩ := ih S' hS'_card m' hm'_diag hm'_deg
        let idxOf (x : V) (hx : x ∈ C_orb) : ℕ := Classical.choose (Finset.mem_image.mp hx)
        have hidx_spec : ∀ x (hx : x ∈ C_orb), idxOf x hx < L ∧ vert (idxOf x hx) = x :=
          fun x hx ↦ ⟨Finset.mem_range.mp (Classical.choose_spec (Finset.mem_image.mp hx)).1,
            (Classical.choose_spec (Finset.mem_image.mp hx)).2⟩
        have hidx_vert : ∀ t (ht : t < L),
            idxOf (vert t) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht)) = t := fun t ht ↦
          let hmem : vert t ∈ C_orb := Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht)
          hvert_inj _ t (hidx_spec (vert t) hmem).1 ht (hidx_spec (vert t) hmem).2
        let f : V → V := fun x ↦ if hx : x ∈ C_orb then vert ((idxOf x hx + 1) % L) else σ' x
        have hf_bij : Function.Bijective f := by
          refine Finite.injective_iff_bijective.mp fun x₁ x₂ heq ↦ ?_
          dsimp only [f] at heq
          by_cases h1 : x₁ ∈ C_orb <;> by_cases h2' : x₂ ∈ C_orb
          · simp only [h1, h2', ↓reduceDIte] at heq
            have hmod_eq := hvert_inj _ _ (Nat.mod_lt _ hL_pos) (Nat.mod_lt _ hL_pos) heq
            have hi1 := (hidx_spec x₁ h1).1
            have hi2 := (hidx_spec x₂ h2').1
            have hidx_eq : idxOf x₁ h1 = idxOf x₂ h2' := by
              by_cases c1 : idxOf x₁ h1 + 1 < L <;> by_cases c2 : idxOf x₂ h2' + 1 < L
              · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod_eq; omega
              · have e2 : idxOf x₂ h2' + 1 = L := by omega
                rw [Nat.mod_eq_of_lt c1, e2, Nat.mod_self] at hmod_eq; omega
              · have e1 : idxOf x₁ h1 + 1 = L := by omega
                rw [e1, Nat.mod_self, Nat.mod_eq_of_lt c2] at hmod_eq; omega
              · omega
            rw [← (hidx_spec x₁ h1).2, ← (hidx_spec x₂ h2').2, hidx_eq]
          · simp only [h1, h2', ↓reduceDIte] at heq
            have hmem : σ' x₂ ∈ C_orb :=
              heq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt _ hL_pos))
            have hfix : σ' (σ' x₂) = σ' x₂ := hσ'_fix _ (by simp [S', hmem])
            exact (h2' (σ'.injective hfix ▸ hmem)).elim
          · simp only [h1, h2', ↓reduceDIte] at heq
            have hmem : σ' x₁ ∈ C_orb :=
              heq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt _ hL_pos))
            have hfix : σ' (σ' x₁) = σ' x₁ := hσ'_fix _ (by simp [S', hmem])
            exact (h1 (σ'.injective hfix ▸ hmem)).elim
          · simp only [h1, h2', ↓reduceDIte] at heq
            exact σ'.injective heq
        let σ : Equiv.Perm V := Equiv.ofBijective f hf_bij
        have hσ_C : ∀ t < L, σ (vert t) = vert (t + 1) := fun t ht ↦ by
          have hmem : vert t ∈ C_orb := Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht)
          change (if hx : vert t ∈ C_orb then _ else _) = _
          simp only [hmem, ↓reduceDIte, hidx_vert t ht, hvert_mod]
        have hσ_out : ∀ x ∉ C_orb, σ x = σ' x := fun x hx ↦ by
          change (if h : x ∈ C_orb then _ else _) = _
          simp only [hx, ↓reduceDIte]
        refine ⟨σ, fun v hv ↦ ?_, fun v hv ↦ ?_, fun e ↦ ?_⟩
        · have hvC : v ∉ C_orb := fun h ↦ hv (hC_sub h)
          rw [hσ_out v hvC, hσ'_fix v (by simp [S', hv])]
        · by_cases hvC : v ∈ C_orb
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hvC
            rw [hσ_C t (Finset.mem_range.mp ht)]
            exact (hpos_mem (vert t) (vert (t + 1)) (by rw [hvert_edge t]; omega)).2.2.symm
          · rw [hσ_out v hvC]; exact hσ'_mv v (by simp [S', hv, hvC])
        · have hS_split : S = C_orb ∪ S' := by
            ext x; simp only [S', mem_union, mem_sdiff]
            exact ⟨fun hx ↦ by by_cases h : x ∈ C_orb <;> [left; right] <;> simp_all,
              fun h ↦ h.elim (fun h1 ↦ hC_sub h1) (fun h2 ↦ h2.1)⟩
          have hdisj_CS : Disjoint C_orb S' := Finset.disjoint_sdiff
          have hfilt_split : S.filter (fun i ↦ s(i, σ i) = e) =
              C_orb.filter (fun i ↦ s(i, σ i) = e) ∪ S'.filter (fun i ↦ s(i, σ' i) = e) := by
            rw [hS_split, Finset.filter_union]
            congr 1
            refine Finset.filter_congr fun x hx ↦ ?_
            rw [hσ_out x (mem_sdiff.mp hx).2]
          have hdisj_f : Disjoint (C_orb.filter fun i ↦ s(i, σ i) = e)
              (S'.filter fun i ↦ s(i, σ' i) = e) :=
            hdisj_CS.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          rw [hfilt_split, Finset.card_union_of_disjoint hdisj_f, hσ'_mult e]
          by_cases he : e ∈ C_edges
          · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp he
            have ht₀L := Finset.mem_range.mp ht₀
            have hsingleton : C_orb.filter (fun i ↦ s(i, σ i) = s(vert t₀, vert (t₀ + 1))) =
                {vert t₀} := by
              ext x
              simp only [mem_filter, mem_singleton]
              constructor
              · rintro ⟨hxC, hxeq⟩
                obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxC
                have htL := Finset.mem_range.mp ht
                rw [hσ_C t htL] at hxeq
                rcases Sym2.eq_iff.mp hxeq with ⟨h1, _⟩ | ⟨h1, h2'⟩
                · exact h1
                · exfalso
                  have ht_eq : t = (t₀ + 1) % L :=
                    hvert_inj t ((t₀ + 1) % L) htL (Nat.mod_lt _ hL_pos)
                      (h1.trans (hvert_mod _).symm)
                  have ht1_eq : (t + 1) % L = t₀ :=
                    hvert_inj ((t + 1) % L) t₀ (Nat.mod_lt _ hL_pos) ht₀L
                      ((hvert_mod _).trans h2')
                  have h2mod : (t₀ + 2) % L = t₀ := by
                    calc
                      (t₀ + 2) % L = ((t₀ + 1) % L + 1) % L := by rw [Nat.mod_add_mod]
                      _ = (t + 1) % L := by rw [← ht_eq]
                      _ = t₀ := ht1_eq
                  have hlt : t₀ + 2 < L ∨ t₀ + 2 = L ∨ t₀ + 2 = L + 1 := by omega
                  rcases hlt with hc | hc | hc
                  · rw [Nat.mod_eq_of_lt hc] at h2mod; omega
                  · rw [hc, Nat.mod_self] at h2mod; omega
                  · rw [hc, show L + 1 = 1 + L by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)] at h2mod
                    omega
              · rintro rfl
                exact ⟨Finset.mem_image_of_mem _ ht₀, by rw [hσ_C t₀ ht₀L]⟩
            rw [hsingleton, Finset.card_singleton, show m' s(vert t₀, vert (t₀ + 1)) = 0 by
              simp [m', he], add_zero, hvert_edge t₀]
          · have hemp : C_orb.filter (fun i ↦ s(i, σ i) = e) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro x hx hxeq
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
              rw [hσ_C t (Finset.mem_range.mp ht)] at hxeq
              exact he (hxeq ▸ hC_edge_in t)
            rw [hemp, Finset.card_empty, zero_add]
            simp [m', he]
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      refine ⟨Equiv.refl V, fun _ _ ↦ rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun e ↦ ?_⟩
      simp only [Finset.filter_empty, Finset.card_empty]
      induction e using Sym2.ind with
      | _ u v =>
        by_cases huv : u = v
        · subst huv; exact (hdiag s(u, u) (Sym2.mk_isDiag_iff.mpr rfl)).symm
        · have h0 := hdeg u
          simp only [Finset.notMem_empty, ↓reduceIte] at h0
          have hv : v ∈ univ.erase u := mem_erase.mpr ⟨Ne.symm huv, mem_univ v⟩
          exact ((Finset.sum_eq_zero_iff.mp h0) v hv).symm

/-- **Lemma 8 (surjectivity, `lem:cover2match`, `main.tex:237-249`)**: every cycle cover `C` of `G`
arises as `matchingToCycleCover hM` for a perfect matching `M` of the bipartite double cover `2G`
with equal total weight. -/
theorem lemma_cover2match_surjective {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : CycleCover G) (w : Sym2 V → ℝ) :
    ∃ (M : Finset (V × V)) (hM : IsPerfectMatching (bipartiteDoubleCoverAdj G) M),
      matchingToCycleCover hM = C ∧
      matchingCost (fun q ↦ w s(q.1, q.2)) M = C.weight w := by
  obtain ⟨σ, _, _, hmult⟩ := exists_perm_of_twoRegular_multigraph (univ : Finset V) C.mult
    (fun e he ↦ C.mult_eq_zero_of_isDiag he) (fun v ↦ by simpa using C.degree_two v)
  have hadj : ∀ i, G.Adj i (σ i) := fun i ↦ by
    have hpos : 0 < C.mult s(i, σ i) := by
      rw [← hmult s(i, σ i)]
      exact Finset.card_pos.mpr ⟨i, by simp⟩
    have hmem := C.mem_edgeSet _ hpos
    rwa [SimpleGraph.mem_edgeSet] at hmem
  have hM := isPerfectMatching_permMatching_of_adj σ hadj
  have hCeq : matchingToCycleCover hM = C := by
    rw [matchingToCycleCover_permMatching σ hadj hM]
    ext e
    rw [permToCycleCover_mult]
    exact hmult e
  exact ⟨permMatching σ, hM, hCeq, by rw [← matchingToCycleCover_weight hM w, hCeq]⟩

/-- **Lemma 8 (`lem:cover2match`, `main.tex:237-249`)**: perfect matchings in `2G` correspond
surjectively to cycle covers in `G` with equal total edge weight. -/
theorem lemma_cover2match {G : SimpleGraph V} [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    (∀ (M : Finset (V × V)) (hM : IsPerfectMatching (bipartiteDoubleCoverAdj G) M),
      (matchingToCycleCover hM).weight w = matchingCost (fun q ↦ w s(q.1, q.2)) M) ∧
    (∀ C : CycleCover G,
      ∃ (M : Finset (V × V)) (hM : IsPerfectMatching (bipartiteDoubleCoverAdj G) M),
        matchingToCycleCover hM = C ∧
        matchingCost (fun q ↦ w s(q.1, q.2)) M = C.weight w) :=
  ⟨fun _ hM ↦ matchingToCycleCover_weight hM w, fun C ↦ lemma_cover2match_surjective C w⟩

/-- A perfect matching `M` of `2G` has minimum cost iff its projected cycle cover is a minimum
cycle cover of `G` (`main.tex:253`). -/
theorem isMinCostPerfectMatching_iff_isMinCycleCover {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {M : Finset (V × V)}
    (hM : IsPerfectMatching (bipartiteDoubleCoverAdj G) M) :
    IsMinCostPerfectMatching (bipartiteDoubleCoverAdj G) (fun q ↦ w s(q.1, q.2)) M ↔
      IsMinCycleCover G w (matchingToCycleCover hM) := by
  rw [isMinCycleCover_iff]
  constructor
  · intro hmin C'
    obtain ⟨M', hM', _, hwt'⟩ := lemma_cover2match_surjective C' w
    rw [matchingToCycleCover_weight hM w, ← hwt']
    exact hmin.2 M' hM'
  · intro hmin
    refine ⟨hM, fun M' hM' ↦ ?_⟩
    rw [← matchingToCycleCover_weight hM w, ← matchingToCycleCover_weight hM' w]
    exact hmin (matchingToCycleCover hM')

end CoverToMatching

end Papers.arxiv_1607_02184
