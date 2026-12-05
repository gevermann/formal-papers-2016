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

public import Papers.arxiv_1607_02184.LinearSSSP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Augmenting-Path Core for Separator-Based Matching

Provides the matching + dual-variable state, residual digraph reduction, Berge/König optimality
certificate, capped dual-variable update, alternating-path augmentation, and bounded-iteration
augmentation loop (`augmentLoopM`) built on top of `linearSSSPOnSepTreeM` (`main.tex:415-432`).

## Main definitions

* `BipartiteMatchState`: matching `mate : Vector (Option (Fin m)) m` and vertex duals `dual`.
* `IsValidMatching`, `MatchDualValid`, `matchCard`, `IsMaxCardMatching`,
  `IsPerfectBipartiteMatching`, `bipartiteMatchWeight`: matching and dual optimality predicates.
* `residualWeightM`, `updateDualsM`, `flipPathAuxM`, `augmentStepM`, `augmentLoopM`: linear-time
  shortest-augmenting-path step and bounded-iteration augmentation loop in `RealM`.

## Main results

* `isMaxCardMatching_of_no_augPath`: Berge/König optimality when no unmatched right vertex is
  reachable in the residual digraph.
* `isMinWeightPerfectMatching_of_matchDualValid`: every perfect matching with feasible tight
  duals is a minimum-weight perfect matching.
* `augmentLoopM_spec`, `augmentLoopM_cost`: exact invariant preservation, termination at either
  maximum cardinality or `+k` edges, and `O(k · m)` Real-RAM query cost.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Matching & Dual-Variable Predicates -/

section MatchingPredicates

/-- Matching + vertex dual-potential state on `Fin m`. -/
structure BipartiteMatchState (R : Type) (m : ℕ) where
  /-- Current mate pointer (`none` if unmatched) for each vertex. -/
  mate : Vector (Option (Fin m)) m
  /-- Current dual potential for each vertex. -/
  dual : Vector R m

/-- A matching vector `mate` is valid in `G` if pairing is symmetric and uses edges of `G`. -/
@[expose] def IsValidMatching {m : ℕ} (G : SimpleGraph (Fin m))
    (mate : Vector (Option (Fin m)) m) : Prop :=
  (∀ u v, vget mate u = some v → vget mate v = some u) ∧
  (∀ u v, vget mate u = some v → G.Adj u v)

/-- Joint matching validity, dual feasibility (`y u + y v ≤ w(u, v)`), and complementary slackness
(`y u + y v = w(u, v)` on matched edges) (`main.tex:416`). -/
@[expose] def MatchDualValid {m : ℕ} (G : SimpleGraph (Fin m))
    (w : Fin m → Fin m → Option ℝ) (st : BipartiteMatchState ℝ m) : Prop :=
  IsValidMatching G st.mate ∧
  (∀ u v d, w u v = some d → vget st.dual u + vget st.dual v ≤ d) ∧
  (∀ u v d, vget st.mate u = some v → w u v = some d → vget st.dual u + vget st.dual v = d)

/-- Number of matched edges in a bipartite matching, counted on the `side = false` side. -/
@[expose] def matchCard {m : ℕ} (side : Fin m → Bool) (mate : Vector (Option (Fin m)) m) : ℕ :=
  (Finset.univ.filter fun u : Fin m ↦ side u = false ∧ (vget mate u).isSome).card

theorem matchCard_eq {m : ℕ} (side : Fin m → Bool) (mate : Vector (Option (Fin m)) m) :
    matchCard side mate =
      (Finset.univ.filter fun u : Fin m ↦ side u = false ∧ (vget mate u).isSome).card := by rfl

/-- Maximum-cardinality matching predicate for a bipartite graph `(G, side)`. -/
@[expose] def IsMaxCardMatching {m : ℕ} (G : SimpleGraph (Fin m)) (side : Fin m → Bool)
    (mate : Vector (Option (Fin m)) m) : Prop :=
  IsValidMatching G mate ∧ ∀ mate', IsValidMatching G mate' →
    matchCard side mate' ≤ matchCard side mate

/-- Perfect matching predicate: valid matching covering every vertex of `Fin m`. -/
@[expose] def IsPerfectBipartiteMatching {m : ℕ} (G : SimpleGraph (Fin m))
    (mate : Vector (Option (Fin m)) m) : Prop :=
  IsValidMatching G mate ∧ ∀ u : Fin m, (vget mate u).isSome

/-- Total weight of a bipartite matching, summed over `side = false` endpoints. -/
noncomputable def bipartiteMatchWeight {m : ℕ} (side : Fin m → Bool)
    (w : Fin m → Fin m → Option ℝ) (mate : Vector (Option (Fin m)) m) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ side u = false),
    match vget mate u with
    | none => 0
    | some v => (w u v).getD 0

theorem matchCard_le_side_false {m : ℕ} (side : Fin m → Bool) (mate : Vector (Option (Fin m)) m) :
    matchCard side mate ≤ (Finset.univ.filter fun u : Fin m ↦ side u = false).card := by
  unfold matchCard
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hu.1

theorem matchCard_le_side_true {m : ℕ} {G : SimpleGraph (Fin m)} {side : Fin m → Bool}
    (hBip : ∀ u v, G.Adj u v → side u ≠ side v) {mate : Vector (Option (Fin m)) m}
    (hm : IsValidMatching G mate) :
    matchCard side mate ≤ (Finset.univ.filter fun v : Fin m ↦ side v = true).card := by
  classical
  unfold matchCard
  let S := Finset.univ.filter fun u : Fin m ↦ side u = false ∧ (vget mate u).isSome
  let T := Finset.univ.filter fun v : Fin m ↦ side v = true
  let f : Fin m → Fin m := fun u ↦ (vget mate u).getD u
  have hmaps : ∀ u ∈ S, f u ∈ T := by
    intro u hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hu.2
    have hf : f u = v := by simp [f, hv]
    rw [hf]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne := hBip u v (hm.2 u v hv)
    rw [hu.1] at hne
    cases hsv : side v
    · exact absurd hsv.symm hne
    · rfl
  have hinj : Set.InjOn f S := by
    intro u₁ hu₁ u₂ hu₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp hu₁.2
    obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp hu₂.2
    have h1 : f u₁ = v₁ := by simp [f, hv₁]
    have h2 : f u₂ = v₂ := by simp [f, hv₂]
    rw [h1, h2] at heq
    subst heq
    have hs1 := hm.1 u₁ v₁ hv₁
    have hs2 := hm.1 u₂ v₁ hv₂
    rw [hs1] at hs2
    exact Option.some.inj hs2
  exact Finset.card_le_card_of_injOn f hmaps hinj

theorem isPerfect_of_isMaxCard_of_exists_perfect {m : ℕ} {G : SimpleGraph (Fin m)}
    {side : Fin m → Bool} (hBip : ∀ u v, G.Adj u v → side u ≠ side v)
    {mate mateP : Vector (Option (Fin m)) m}
    (hmax : IsMaxCardMatching G side mate) (hP : IsPerfectBipartiteMatching G mateP) :
    IsPerfectBipartiteMatching G mate := by
  classical
  have hL_eq : matchCard side mateP = (Finset.univ.filter fun u : Fin m ↦ side u = false).card := by
    unfold matchCard
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hP.2 u⟩⟩
  have hR_le : (Finset.univ.filter fun v : Fin m ↦ side v = true).card ≤
      (Finset.univ.filter fun u : Fin m ↦ side u = false).card := by
    let S := Finset.univ.filter fun v : Fin m ↦ side v = true
    let T := Finset.univ.filter fun u : Fin m ↦ side u = false
    let f : Fin m → Fin m := fun v ↦ (vget mateP v).getD v
    refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) (fun v₁ _ v₂ _ heq ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hP.2 v)
      have hf : f v = u := by simp [f, hu]
      rw [hf]
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hne := hBip v u (hP.1.2 v u hu)
      rw [hv] at hne
      cases hsu : side u
      · rfl
      · exact absurd hsu.symm hne
    · obtain ⟨u₁, hu₁⟩ := Option.isSome_iff_exists.mp (hP.2 v₁)
      obtain ⟨u₂, hu₂⟩ := Option.isSome_iff_exists.mp (hP.2 v₂)
      have h1 : f v₁ = u₁ := by simp [f, hu₁]
      have h2 : f v₂ = u₂ := by simp [f, hu₂]
      rw [h1, h2] at heq; subst heq
      have hs1 := hP.1.1 v₁ u₁ hu₁
      have hs2 := hP.1.1 v₂ u₁ hu₂
      rw [hs1] at hs2; exact Option.some.inj hs2
  have hcard_ge : (Finset.univ.filter fun u : Fin m ↦ side u =
    false).card ≤ matchCard side mate := by
    rw [← hL_eq]; exact hmax.2 mateP hP.1
  have hcard_eq : matchCard side mate = (Finset.univ.filter fun u : Fin m ↦ side u = false).card :=
    le_antisymm (matchCard_le_side_false side mate) hcard_ge
  have hcardR_eq : (Finset.univ.filter fun v : Fin m ↦ side v = true).card =
      (Finset.univ.filter fun u : Fin m ↦ side u = false).card :=
    le_antisymm hR_le (hcard_eq ▸ matchCard_le_side_true hBip hmax.1)
  have hleft_all : ∀ u : Fin m, side u = false → (vget mate u).isSome := by
    intro u hsu
    have hsub : (Finset.univ.filter fun x : Fin m ↦ side x = false ∧ (vget mate x).isSome) ⊆
        Finset.univ.filter fun x : Fin m ↦ side x = false := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_ge
    have hu : u ∈ Finset.univ.filter fun x : Fin m ↦ side x = false :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsu⟩
    rw [← heq] at hu
    exact (Finset.mem_filter.mp hu).2.2
  refine ⟨hmax.1, fun x ↦ ?_⟩
  cases hsx : side x
  · exact hleft_all x hsx
  · let L := Finset.univ.filter fun u : Fin m ↦ side u = false
    let R := Finset.univ.filter fun v : Fin m ↦ side v = true
    let f : Fin m → Fin m := fun u ↦ (vget mate u).getD u
    have hmaps : Set.MapsTo f L R := by
      intro u hu
      simp only [L, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hleft_all u hu)
      have hf : f u = v := by simp [f, hv]
      rw [hf]
      simp only [R, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hne := hBip u v (hmax.1.2 u v hv)
      rw [hu] at hne
      cases hsv : side v
      · exact absurd hsv.symm hne
      · rfl
    have hinj : Set.InjOn f L := by
      intro u₁ hu₁ u₂ hu₂ heq
      simp only [L, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp (hleft_all u₁ hu₁)
      obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp (hleft_all u₂ hu₂)
      have h1 : f u₁ = v₁ := by simp [f, hv₁]
      have h2 : f u₂ = v₂ := by simp [f, hv₂]
      rw [h1, h2] at heq; subst heq
      have hs1 := hmax.1.1 u₁ v₁ hv₁
      have hs2 := hmax.1.1 u₂ v₁ hv₂
      rw [hs1] at hs2; exact Option.some.inj hs2
    have himg : L.image f = R := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        exact hmaps hu
      · rw [Finset.card_image_of_injOn hinj, hcardR_eq]
    have hxR : x ∈ L.image f := by rw [himg]; simp [R, hsx]
    obtain ⟨u, huL, hfu⟩ := Finset.mem_image.mp hxR
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at huL
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hleft_all u huL)
    have hf : f u = v := by simp [f, hv]
    rw [hf] at hfu; subst hfu
    rw [hmax.1.1 u v hv]
    rfl

/-- Every perfect matching with feasible tight duals has minimum weight among all perfect
matchings (`main.tex:431`, `main.tex:436`). -/
theorem isMinWeightPerfectMatching_of_matchDualValid {m : ℕ} {G : SimpleGraph (Fin m)}
    {side : Fin m → Bool} (hBip : ∀ u v, G.Adj u v → side u ≠ side v)
    {w : Fin m → Fin m → Option ℝ} (hw_adj : ∀ u v, G.Adj u v → (w u v).isSome)
    {st : BipartiteMatchState ℝ m} (hval : MatchDualValid G w st)
    (hperf : IsPerfectBipartiteMatching G st.mate) :
    ∀ mate', IsPerfectBipartiteMatching G mate' →
      bipartiteMatchWeight side w st.mate ≤ bipartiteMatchWeight side w mate' := by
  classical
  have hsum_dual : ∀ mate0, IsPerfectBipartiteMatching G mate0 →
      ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ side u = false),
        (vget st.dual u + vget st.dual ((vget mate0 u).getD u)) =
      ∑ x : Fin m, vget st.dual x := by
    intro mate0 hP0
    rw [Finset.sum_add_distrib]
    have hsplit : ∑ x : Fin m, vget st.dual x =
        (∑ u ∈ Finset.univ.filter (fun x : Fin m ↦ side x = false), vget st.dual u) +
        (∑ v ∈ Finset.univ.filter (fun x : Fin m ↦ side x = true), vget st.dual v) := by
      have hdisj : Disjoint (Finset.univ.filter fun x : Fin m ↦ side x = false)
          (Finset.univ.filter fun x : Fin m ↦ side x = true) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        rw [hx1] at hx2; cases hx2
      have hunion : (Finset.univ.filter fun x : Fin m ↦ side x = false) ∪
          (Finset.univ.filter fun x : Fin m ↦ side x = true) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases side x <;> simp
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit]
    congr 1
    refine Finset.sum_bij (fun u _ ↦ (vget mate0 u).getD u) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hP0.2 u)
      simp only [hv, Option.getD_some]
      have hne := hBip u v (hP0.1.2 u v hv)
      rw [hu] at hne
      cases hsv : side v
      · exact absurd hsv.symm hne
      · rfl
    · intro u₁ _ u₂ _ heq
      obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp (hP0.2 u₁)
      obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp (hP0.2 u₂)
      simp only [hv₁, hv₂, Option.getD_some] at heq
      subst heq
      have h1 := hP0.1.1 u₁ v₁ hv₁
      have h2 := hP0.1.1 u₂ v₁ hv₂
      rw [h1] at h2; exact Option.some.inj h2
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hP0.2 v)
      have hmu := hP0.1.1 v u hu
      have hsu : side u = false := by
        have hne := hBip v u (hP0.1.2 v u hu)
        rw [hv] at hne
        cases hsu' : side u
        · rfl
        · exact absurd hsu'.symm hne
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsu⟩, ?_⟩
      simp [hmu]
    · intro _ _; rfl
  intro mate' hperf'
  have hL_eq : bipartiteMatchWeight side w st.mate = ∑ x : Fin m, vget st.dual x := by
    rw [← hsum_dual st.mate hperf, bipartiteMatchWeight]
    apply Finset.sum_congr rfl
    intro u _
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hperf.2 u)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hw_adj u v (hperf.1.2 u v hv))
    simp only [hv, hd, Option.getD_some]
    exact (hval.2.2 u v d hv hd).symm
  have hR_ge : ∑ x : Fin m, vget st.dual x ≤ bipartiteMatchWeight side w mate' := by
    rw [← hsum_dual mate' hperf', bipartiteMatchWeight]
    apply Finset.sum_le_sum
    intro u _
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hperf'.2 u)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hw_adj u v (hperf'.1.2 u v hv))
    simp only [hv, hd, Option.getD_some]
    exact hval.2.1 u v d hd
  linarith

end MatchingPredicates

/-! ### Residual Digraph, Berge Optimality & Dual Update -/

section ResidualAndBerge

variable {R Q : Type}

/-- Reduced residual-digraph edge weight oracle (`main.tex:420-421`):
* unmatched edges oriented `side = false → side = true` with reduced cost `w(u, v) - y_u - y_v`;
* matched edges oriented `side = true → side = false` with weight `0`. -/
def residualWeightM {m : ℕ} (side : Fin m → Bool)
    (wM : Fin m → Fin m → RealM R Q (Option R)) (st : BipartiteMatchState R m)
    (u v : Fin m) : RealM R Q (Option R) :=
  if side u = false then
    if side v = true then
      if vget st.mate u = some v then pure none
      else do
        let ow ← wM u v
        match ow with
        | none => pure none
        | some d => do
          let s ← rAdd (vget st.dual u) (vget st.dual v)
          let rc ← rSub d s
          pure (some rc)
    else pure none
  else if side v = false then
    if vget st.mate u = some v then do
      let z ← rOfNat 0
      pure (some z)
    else pure none
  else pure none

/-- Pure mathematical specification of the residual digraph edge weight function. -/
noncomputable def residualWeight {m : ℕ} (side : Fin m → Bool) (w : Fin m → Fin m → Option ℝ)
    (st : BipartiteMatchState ℝ m) (u v : Fin m) : Option ℝ :=
  if side u = false then
    if side v = true then
      if vget st.mate u = some v then none
      else match w u v with
        | none => none
        | some d => some (d - (vget st.dual u + vget st.dual v))
    else none
  else if side v = false then
    if vget st.mate u = some v then some 0 else none
  else none

/-- Source mask: unmatched vertices on the `side = targetSide` side (`main.tex:421`). -/
def buildUnmatchedMaskM {m : ℕ} (side : Fin m → Bool) (targetSide : Bool)
    (mate : Vector (Option (Fin m)) m) : RealM R Q (Vector Bool m) :=
  forFinM m (Vector.replicate m false) fun u acc ↦
    if side u = targetSide then
      if (vget mate u).isNone then pure (vset acc u true) else pure acc
    else pure acc

/-- Helper updating one vertex's dual variable by `± dx` without `do`-join-point overhead. -/
def updateDualOneM {m : ℕ} (side : Fin m → Bool) (x : Fin m) (yOld dx : R)
    (acc : Vector R m) : RealM R Q (Vector R m) :=
  if side x = false then do let yNew ← rSub yOld dx; pure (vset acc x yNew)
  else do let yNew ← rAdd yOld dx; pure (vset acc x yNew)

/-- Capped dual-variable update (`main.tex:429`): `d'(x) = min(dist(x), D)`, decreasing duals on
`side = false` by `d'(x)` and increasing duals on `side = true` by `d'(x)`. -/
def updateDualsM {m : ℕ} (side : Fin m → Bool) (dist : Vector (Option R) m) (D : R)
    (dual : Vector R m) : RealM R Q (Vector R m) :=
  forFinM m dual fun x acc ↦
    match vget dist x with
    | none => updateDualOneM side x (vget dual x) D acc
    | some d => do let dx ← rMin d D; updateDualOneM side x (vget dual x) dx acc

/-- Flip matched and unmatched edges along an even-length simple alternating path
`[u_0, v_0, u_1, v_1, ..., u_k, v_k]` (`main.tex:424`). -/
def flipPathAuxM {m : ℕ} : List (Fin m) → Vector (Option (Fin m)) m →
    RealM R Q (Vector (Option (Fin m)) m)
  | [], mate => pure mate
  | [_], mate => pure mate
  | u :: v :: rest, mate => do
    let _ ← rStep
    let mate1 := vset (vset mate u (some v)) v (some u)
    flipPathAuxM rest mate1

/-- Helper applying the dual update and path flip when an augmenting target is found. -/
def augmentBranchM {m : ℕ} (side : Fin m → Bool) (st : BipartiteMatchState R m)
    (res : LinearSSSPResult R m) : RealM R Q (Bool × BipartiteMatchState R m) :=
  match res.bestTarget with
  | none => pure (false, st)
  | some (_, D) => do
    let dual' ← updateDualsM side res.dist D st.dual
    let mate' ← flipPathAuxM res.bestPath st.mate
    pure (true, { mate := mate', dual := dual' })

/-- Single shortest-augmenting-path iteration using `linearSSSPOnSepTreeM` (`main.tex:418-426`).
Returns `(true, st')` after augmenting, or `(false, st)` if no augmenting path exists. -/
noncomputable def augmentStepM {m : ℕ} (hm : 0 < m) (P : SepParams) (T : SepTree (Fin m))
    (hNpos : 0 < T.cloneCount) (side : Fin m → Bool)
    (wM : Fin m → Fin m → RealM R Q (Option R))
    (st : BipartiteMatchState R m) : RealM R Q (Bool × BipartiteMatchState R m) := do
  let isSrc ← buildUnmatchedMaskM side false st.mate
  let isTgt ← buildUnmatchedMaskM side true st.mate
  let res ← linearSSSPOnSepTreeM hm P T hNpos (residualWeightM side wM st) isSrc isTgt
  augmentBranchM side st res

/-- Bounded-iteration augmentation loop executing at most `k` calls to `augmentStepM`. -/
noncomputable def augmentLoopM {m : ℕ} (hm : 0 < m) (P : SepParams) (T : SepTree (Fin m))
    (hNpos : 0 < T.cloneCount) (side : Fin m → Bool)
    (wM : Fin m → Fin m → RealM R Q (Option R)) :
    ℕ → BipartiteMatchState R m → RealM R Q (BipartiteMatchState R m)
  | 0, st => pure st
  | k + 1, st => do
    let (cont, st1) ← augmentStepM hm P T hNpos side wM st
    if cont then augmentLoopM hm P T hNpos side wM k st1
    else pure st1

/-- Per-iteration linear cost factor for `augmentStepM`. -/
noncomputable def augmentStepConst (P : SepParams) (B : ℕ) : ℝ :=
  linearSSSPConst P (B + 2) + 8

end ResidualAndBerge

section ResidualProofs

variable {Q : Type} (inp : Q → ℝ)

private theorem eval_residualWeightM {m : ℕ} (side : Fin m → Bool)
    {w : Fin m → Fin m → Option ℝ} (wM : Fin m → Fin m → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v)
    (st : BipartiteMatchState ℝ m) (u v : Fin m) :
    (residualWeightM side wM st u v).eval (RealOp.honest inp) = residualWeight side w st u v := by
  unfold residualWeightM residualWeight
  cases hsu : side u <;> cases hsv : side v <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, FreeM.eval_pure]
  · by_cases hm : vget st.mate u = some v
    · rw [ite_eq_left hm, ite_eq_left hm, FreeM.eval_pure]
    · rw [ite_eq_right hm, ite_eq_right hm, FreeM.eval_bind, hw_eval u v]
      cases w u v with
      | none => exact FreeM.eval_pure _ _
      | some d => simp
  · by_cases hm : vget st.mate u = some v
    · rw [ite_eq_left hm, ite_eq_left hm]; simp
    · rw [ite_eq_right hm, ite_eq_right hm, FreeM.eval_pure]

private theorem cost_residualWeightM {m B : ℕ} (side : Fin m → Bool)
    (wM : Fin m → Fin m → RealM ℝ Q (Option ℝ))
    (hwB : ∀ u v, (wM u v).countQueries (RealOp.honest inp) ≤ B)
    (st : BipartiteMatchState ℝ m) (u v : Fin m) :
    (residualWeightM side wM st u v).countQueries (RealOp.honest inp) ≤ B + 2 := by
  unfold residualWeightM
  cases hsu : side u <;> cases hsv : side v <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
  · simp
  · split_ifs
    · simp
    · rw [FreeM.countQueries_bind]
      have h1 := hwB u v
      cases (wM u v).eval (RealOp.honest inp) with
      | none => simp; omega
      | some d => simp [cost_rAdd, cost_rSub]; omega
  · split_ifs
    · simp [cost_rOfNat]
    · simp
  · simp

private theorem residualWeight_nonneg {m : ℕ} {G : SimpleGraph (Fin m)} (side : Fin m → Bool)
    {w : Fin m → Fin m → Option ℝ} {st : BipartiteMatchState ℝ m}
    (hval : MatchDualValid G w st) :
    ∀ u v d, residualWeight side w st u v = some d → 0 ≤ d := by
  intro u v d h
  unfold residualWeight at h
  cases hsu : side u <;> cases hsv : side v <;>
    simp only [hsu, hsv, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at h
  · cases h
  · by_cases hm : vget st.mate u = some v
    · rw [ite_eq_left hm] at h; cases h
    · rw [ite_eq_right hm] at h
      cases hwu : w u v with
      | none => rw [hwu] at h; cases h
      | some d0 =>
        rw [hwu] at h; simp only [Option.some.injEq] at h; subst h
        linarith [hval.2.1 u v d0 hwu]
  · by_cases hm : vget st.mate u = some v
    · rw [ite_eq_left hm] at h; simp only [Option.some.injEq] at h; linarith
    · rw [ite_eq_right hm] at h; cases h
  · cases h

private theorem residualWeight_supp {m : ℕ} {G : SimpleGraph (Fin m)} (side : Fin m → Bool)
    {w : Fin m → Fin m → Option ℝ} (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    {st : BipartiteMatchState ℝ m} (hval : MatchDualValid G w st) :
    ∀ u v d, residualWeight side w st u v = some d → G.Adj u v := by
  intro u v d h
  unfold residualWeight at h
  cases hsu : side u <;> cases hsv : side v <;>
    simp only [hsu, hsv, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at h
  · cases h
  · by_cases hm : vget st.mate u = some v
    · rw [ite_eq_left hm] at h; cases h
    · rw [ite_eq_right hm] at h
      cases hwu : w u v with
      | none => rw [hwu] at h; cases h
      | some d0 => exact hw_supp u v d0 hwu
  · by_cases hm : vget st.mate u = some v
    · exact hval.1.2 u v hm
    · rw [ite_eq_right hm] at h; cases h
  · cases h

private theorem eval_buildUnmatchedMaskM {m : ℕ} (side : Fin m → Bool) (targetSide : Bool)
    (mate : Vector (Option (Fin m)) m) (x : Fin m) :
    vget ((buildUnmatchedMaskM (R := ℝ) (Q := Q) side targetSide mate).eval
        (RealOp.honest inp)) x = true ↔
      side x = targetSide ∧ vget mate x = none := by
  have hinv : ∀ y : Fin m,
      vget ((buildUnmatchedMaskM (R := ℝ) (Q := Q) side targetSide mate).eval
        (RealOp.honest inp)) y = true ↔
      y.val < m ∧ side y = targetSide ∧ vget mate y = none := by
    unfold buildUnmatchedMaskM
    refine eval_forFinM_inv (Q := Q) inp (P := fun k acc ↦ ∀ y : Fin m,
      vget acc y = true ↔ y.val < k ∧ side y = targetSide ∧ vget mate y = none)
      (fun y ↦ by simp) (fun i acc ih y ↦ ?_)
    by_cases hs : side i = targetSide
    · rw [ite_eq_left hs]
      by_cases hm : (vget mate i).isNone = true
      · rw [ite_eq_left hm, FreeM.eval_pure]
        have hmn : vget mate i = none := Option.isNone_iff_eq_none.mp hm
        by_cases hyi : y = i
        · subst hyi; rw [vget_vset_self]; simp [hs, hmn]
        · rw [vget_vset_ne _ _ (Ne.symm hyi), ih y]
          have hne : y.val ≠ i.val := fun h ↦ hyi (Fin.ext h)
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
      · rw [ite_eq_right hm, FreeM.eval_pure, ih y]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          have hne : y ≠ i := fun h ↦ by subst h; exact hm (Option.isNone_iff_eq_none.mpr h3)
          have hvne : y.val ≠ i.val := fun h ↦ hne (Fin.ext h)
          exact ⟨by omega, h2, h3⟩
    · rw [ite_eq_right hs, FreeM.eval_pure, ih y]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have hne : y ≠ i := fun h ↦ by subst h; exact hs h2
        have hvne : y.val ≠ i.val := fun h ↦ hne (Fin.ext h)
        exact ⟨by omega, h2, h3⟩
  simpa [x.isLt] using hinv x

private theorem cost_buildUnmatchedMaskM {m : ℕ} (side : Fin m → Bool) (targetSide : Bool)
    (mate : Vector (Option (Fin m)) m) :
    (buildUnmatchedMaskM (R := ℝ) (Q := Q) side targetSide mate).countQueries
      (RealOp.honest inp) ≤ m := by
  unfold buildUnmatchedMaskM
  refine (cost_forFinM_le (Q := Q) inp (B := 0) fun _ _ ↦ ?_).trans (by omega)
  split_ifs <;> simp

/-- Key structural property of the residual digraph: every matched `side = false` vertex `u`
has `v → u` (weight `0`) as its unique incoming residual edge, so `dist(u) = dist(v)`. -/
private theorem residual_dist_matched_eq {m : ℕ} {G : SimpleGraph (Fin m)} {side : Fin m → Bool}
    (hBip : ∀ u v, G.Adj u v → side u ≠ side v) {w : Fin m → Fin m → Option ℝ}
    {st : BipartiteMatchState ℝ m} (hval : MatchDualValid G w st)
    {u v : Fin m} (hsu : side u = false) (hm : vget st.mate u = some v) :
    let resW := residualWeight side w st
    let src : Fin m → Prop := fun x ↦ side x = false ∧ vget st.mate x = none
    digraphDist (origDigraph resW) src u = digraphDist (origDigraph resW) src v := by
  intro resW src
  have hsv : side v = true := by
    have hne := hBip u v (hval.1.2 u v hm)
    rw [hsu] at hne
    cases h : side v
    · exact absurd h.symm hne
    · rfl
  have hmv : vget st.mate v = some u := hval.1.1 u v hm
  have hvu : resW v u = some 0 := by
    simp [resW, residualWeight, hsv, hsu, hmv]
  apply le_antisymm
  · have h := digraphDist_le_add (g := origDigraph resW) (sources := src)
      ((hasEdge_origDigraph resW v u 0).mpr hvu)
    simpa using h
  · apply le_digraphDist
    intro s p hs
    cases hpeq : p with
    | nil =>
      have := hs.2; rw [hm] at this; cases this
    | @cons _ b _ d he rest =>
      -- Split off the last edge `x → u` of `p`.
      have hlast : ∀ {a c : Fin m} (q : DWalk (origDigraph resW) a c),
          q.length ≥ 1 → ∃ (x : Fin m) (dx : ℝ) (q' : DWalk (origDigraph resW) a x),
            (origDigraph resW).HasEdge x c dx ∧ q.weight = q'.weight + dx := by
        intro a c q
        induction q with
        | nil => intro h; simp only [DWalk.length_nil] at h; omega
        | @cons a1 b1 c1 d1 he1 rest1 ih =>
          intro _
          cases rest1 with
          | nil => exact ⟨a1, d1, .nil, he1, by simp [DWalk.weight_cons, DWalk.weight_nil]⟩
          | cons he2 rest2 =>
            obtain ⟨x, dx, q', hx, hwq⟩ := ih (by simp [DWalk.length_cons])
            exact ⟨x, dx, .cons he1 q', hx, by simp [DWalk.weight_cons, hwq, add_assoc]⟩
      obtain ⟨x, dx, q', hxu, hwq⟩ := hlast (.cons he rest) (by simp [DWalk.length_cons])
      have hres_xu : resW x u = some dx := (hasEdge_origDigraph resW x u dx).mp hxu
      unfold resW residualWeight at hres_xu
      cases hsx : side x <;>
        simp only [hsx, hsu, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at hres_xu
      · cases hres_xu
      · by_cases hmx : vget st.mate x = some u
        · rw [ite_eq_left hmx] at hres_xu
          simp only [Option.some.injEq] at hres_xu
          have hxv : x = v := by
            have := hval.1.1 x u hmx; rw [hm] at this; exact (Option.some.inj this).symm
          subst hxv; subst hres_xu
          have hle := digraphDist_le_weight hs q'
          simpa [hwq] using hle
        · rw [ite_eq_right hmx] at hres_xu; cases hres_xu

/-- **Berge / König optimality theorem**: if no unmatched vertex on the `side = true` side is
reachable from unmatched `side = false` vertices in the residual digraph, then `st.mate` is a
maximum-cardinality matching of `G` (`main.tex:431`). -/
theorem isMaxCardMatching_of_no_augPath {m : ℕ} {G : SimpleGraph (Fin m)} {side : Fin m → Bool}
    (hBip : ∀ u v, G.Adj u v → side u ≠ side v) {w : Fin m → Fin m → Option ℝ}
    (hw_adj : ∀ u v, G.Adj u v → (w u v).isSome) {st : BipartiteMatchState ℝ m}
    (hval : MatchDualValid G w st)
    (hno : ∀ t : Fin m, side t = true → vget st.mate t = none →
      digraphDist (origDigraph (residualWeight side w st))
        (fun x ↦ side x = false ∧ vget st.mate x = none) t = ⊤) :
    IsMaxCardMatching G side st.mate := by
  classical
  set resW := residualWeight side w st
  set src : Fin m → Prop := fun x ↦ side x = false ∧ vget st.mate x = none
  let reach (x : Fin m) : Prop := digraphDist (origDigraph resW) src x ≠ ⊤
  let K : Finset (Fin m) := Finset.univ.filter fun x : Fin m ↦
    (side x = false ∧ ¬ reach x) ∨ (side x = true ∧ reach x)
  have hcover : ∀ u v : Fin m, G.Adj u v → u ∈ K ∨ v ∈ K := by
    intro u v hadj
    have hne := hBip u v hadj
    cases hsu : side u <;> cases hsv : side v
    · rw [hsu, hsv] at hne; exact absurd rfl hne
    · by_cases hru : reach u
      · right
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
        right; refine ⟨hsv, ?_⟩
        by_cases hm : vget st.mate u = some v
        · have heq := residual_dist_matched_eq hBip hval hsu hm
          dsimp only [reach]; rwa [← heq]
        · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hw_adj u v hadj)
          have hres : resW u v = some (d - (vget st.dual u + vget st.dual v)) := by
            simp [resW, residualWeight, hsu, hsv, hm, hd]
          have hle := digraphDist_le_add (g := origDigraph resW) (sources := src)
            ((hasEdge_origDigraph resW u v _).mpr hres)
          intro htop
          rw [htop] at hle
          have hu_top : digraphDist (origDigraph resW) src u = ⊤ := by
            by_contra hne_top
            have hlt : digraphDist (origDigraph resW) src u +
                ((d - (vget st.dual u + vget st.dual v) : ℝ) : EReal) < ⊤ :=
              EReal.add_lt_top hne_top (EReal.coe_ne_top _)
            exact not_lt_of_ge hle hlt
          exact hru hu_top
      · left
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨hsu, hru⟩
    · by_cases hrv : reach v
      · left
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
        right; refine ⟨hsu, ?_⟩
        by_cases hm : vget st.mate v = some u
        · have heq := residual_dist_matched_eq hBip hval hsv hm
          dsimp only [reach]; rwa [← heq]
        · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hw_adj v u hadj.symm)
          have hres : resW v u = some (d - (vget st.dual v + vget st.dual u)) := by
            simp [resW, residualWeight, hsv, hsu, hm, hd]
          have hle := digraphDist_le_add (g := origDigraph resW) (sources := src)
            ((hasEdge_origDigraph resW v u _).mpr hres)
          intro htop
          rw [htop] at hle
          have hv_top : digraphDist (origDigraph resW) src v = ⊤ := by
            by_contra hne_top
            have hlt : digraphDist (origDigraph resW) src v +
                ((d - (vget st.dual v + vget st.dual u) : ℝ) : EReal) < ⊤ :=
              EReal.add_lt_top hne_top (EReal.coe_ne_top _)
            exact not_lt_of_ge hle hlt
          exact hrv hv_top
      · right
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨hsv, hrv⟩
    · rw [hsu, hsv] at hne; exact absurd rfl hne
  -- Show `K.card = matchCard side st.mate`.
  have hK_eq : K.card = matchCard side st.mate := by
    unfold matchCard
    let f : Fin m → Fin m := fun x ↦ if side x = false then x else (vget st.mate x).getD x
    refine Finset.card_bij (fun x _ ↦ f x) ?_ ?_ ?_
    · intro x hx
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨hsx, hnr⟩ | ⟨hsx, hr⟩
      · simp only [f, hsx, ite_true, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hm : vget st.mate x with
        | none =>
          exfalso; apply hnr
          have h0 : digraphDist (origDigraph resW) src x ≤ 0 := by
            simpa [DWalk.weight_nil] using
              digraphDist_le_weight (g := origDigraph resW) (show src x from ⟨hsx, hm⟩) DWalk.nil
          intro htop; rw [htop] at h0; exact absurd h0 (by decide)
        | some v => rfl
      · simp only [f, hsx, Bool.true_eq_false, ite_false]
        cases hm : vget st.mate x with
        | none => exact absurd (hno x hsx hm) hr
        | some u =>
          simp only [Option.getD_some, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmu := hval.1.1 x u hm
          have hsu : side u = false := by
            have hne := hBip x u (hval.1.2 x u hm)
            rw [hsx] at hne
            cases h : side u
            · rfl
            · exact absurd h.symm hne
          exact ⟨hsu, by rw [hmu]; rfl⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      rcases hx₁ with ⟨hs₁, hnr₁⟩ | ⟨hs₁, hr₁⟩ <;> rcases hx₂ with ⟨hs₂, hnr₂⟩ | ⟨hs₂, hr₂⟩
      · simpa [f, hs₁, hs₂] using heq
      · exfalso
        simp only [f, hs₁, hs₂, ite_true, Bool.true_eq_false, ite_false] at heq
        cases hm : vget st.mate x₂ with
        | none => exact hno x₂ hs₂ hm |> hr₂
        | some u =>
          simp only [hm, Option.getD_some] at heq
          have hmu : vget st.mate x₁ = some x₂ := heq ▸ hval.1.1 x₂ u hm
          have hdeq := residual_dist_matched_eq hBip hval hs₁ hmu
          exact hnr₁ (by dsimp only [reach]; rwa [hdeq])
      · exfalso
        simp only [f, hs₁, hs₂, ite_true, Bool.true_eq_false, ite_false] at heq
        cases hm : vget st.mate x₁ with
        | none => exact hno x₁ hs₁ hm |> hr₁
        | some u =>
          simp only [hm, Option.getD_some] at heq
          have hmu : vget st.mate x₂ = some x₁ := heq.symm ▸ hval.1.1 x₁ u hm
          have hdeq := residual_dist_matched_eq hBip hval hs₂ hmu
          exact hnr₂ (by dsimp only [reach]; rwa [hdeq])
      · simp only [f, hs₁, hs₂, Bool.true_eq_false, ite_false] at heq
        cases hm₁ : vget st.mate x₁ with
        | none => exact absurd (hno x₁ hs₁ hm₁) hr₁
        | some u₁ =>
          cases hm₂ : vget st.mate x₂ with
          | none => exact absurd (hno x₂ hs₂ hm₂) hr₂
          | some u₂ =>
            simp only [hm₁, hm₂, Option.getD_some] at heq
            have h1 := hval.1.1 x₁ u₁ hm₁
            have h2 := hval.1.1 x₂ u₂ hm₂
            rw [← heq, h1] at h2; exact Option.some.inj h2
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hu.2
      by_cases hru : reach u
      · have hdeq := residual_dist_matched_eq hBip hval hu.1 hv
        have hsv : side v = true := by
          have hne := hBip u v (hval.1.2 u v hv); rw [hu.1] at hne
          cases h : side v
          · exact absurd h.symm hne
          · rfl
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr ⟨hsv, ?_⟩⟩, ?_⟩
        · dsimp only [reach]; rwa [← hdeq]
        · simp [f, hsv, hval.1.1 u v hv]
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl ⟨hu.1, hru⟩⟩,
          by simp [f, hu.1]⟩
  -- For any valid matching `mate'`, every matched edge hits `K` injectively.
  refine ⟨hval.1, fun mate' hm' ↦ ?_⟩
  rw [← hK_eq]; unfold matchCard
  let g : Fin m → Fin m := fun u ↦ if u ∈ K then u else (vget mate' u).getD u
  refine Finset.card_le_card_of_injOn g (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    by_cases huK : u ∈ K
    · simp [g, huK]
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hu.2
      simp only [g, huK, ite_false, hv, Option.getD_some, Finset.mem_coe]
      exact (hcover u v (hm'.2 u v hv)).resolve_left huK
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    by_cases h1 : u₁ ∈ K <;> by_cases h2 : u₂ ∈ K
    · simpa [g, h1, h2] using heq
    · obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp hu₂.2
      simp only [g, h1, h2, ite_true, ite_false, hv₂, Option.getD_some] at heq
      have hne := hBip u₂ u₁ (hm'.2 u₂ u₁ (heq ▸ hv₂))
      rw [hu₁.1, hu₂.1] at hne; exact absurd rfl hne
    · obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp hu₁.2
      simp only [g, h1, h2, ite_true, ite_false, hv₁, Option.getD_some] at heq
      have hne := hBip u₁ u₂ (hm'.2 u₁ u₂ (heq.symm ▸ hv₁))
      rw [hu₁.1, hu₂.1] at hne; exact absurd rfl hne
    · obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp hu₁.2
      obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp hu₂.2
      simp only [g, h1, h2, ite_false, hv₁, hv₂, Option.getD_some] at heq
      have hs1 := hm'.1 u₁ v₁ hv₁
      have hs2 := hm'.1 u₂ v₂ hv₂
      rw [← heq, hs1] at hs2; exact Option.some.inj hs2

private theorem eval_updateDualsM {m : ℕ} (side : Fin m → Bool) (dist : Vector (Option ℝ) m)
    (D : ℝ) (dual : Vector ℝ m) (x : Fin m) :
    vget ((updateDualsM (Q := Q) side dist D dual).eval (RealOp.honest inp)) x =
      let dx := match vget dist x with | none => D | some d => min d D
      if side x = false then vget dual x - dx else vget dual x + dx := by
  have hinv : ∀ y : Fin m,
      vget ((updateDualsM (Q := Q) side dist D dual).eval (RealOp.honest inp)) y =
        if y.val < m then
          let dx := match vget dist y with | none => D | some d => min d D
          if side y = false then vget dual y - dx else vget dual y + dx
        else vget dual y := by
    unfold updateDualsM
    refine eval_forFinM_inv (Q := Q) inp (P := fun k acc ↦ ∀ y : Fin m,
      vget acc y = if y.val < k then
        let dx := match vget dist y with | none => D | some d => min d D
        if side y = false then vget dual y - dx else vget dual y + dx
      else vget dual y) (fun y ↦ by simp) (fun i acc ih y ↦ ?_)
    have hstep : ∀ dx : ℝ,
        vget ((updateDualOneM (Q := Q) side i (vget dual i) dx acc).eval (RealOp.honest inp)) y =
        if y = i then (if side i = false then vget dual i - dx else vget dual i + dx)
        else vget acc y := by
      intro dx; unfold updateDualOneM
      cases hsi : side i <;>
        (simp only [Bool.true_eq_false, ite_true, ite_false, FreeM.eval_bind, eval_rSub, eval_rAdd,
          FreeM.eval_pure]; by_cases hyi : y = i
         · subst hyi; simp [vget_vset_self]
         · rw [ite_eq_right hyi, vget_vset_ne _ _ (Ne.symm hyi)])
    have hfinish : ∀ dx : ℝ,
        dx = (match vget dist i with | none => D | some d => min d D) →
        (if y = i then (if side i = false then vget dual i - dx else vget dual i + dx)
         else vget acc y) =
        if y.val < i.val + 1 then
          let dy := match vget dist y with | none => D | some d => min d D
          if side y = false then vget dual y - dy else vget dual y + dy
        else vget dual y := by
      intro dx hdx
      by_cases hyi : y = i
      · subst hyi; simp [hdx]
      · rw [ite_eq_right hyi, ih y]
        have hne : y.val ≠ i.val := fun h ↦ hyi (Fin.ext h)
        by_cases hlt : y.val < i.val
        · rw [ite_eq_left hlt, ite_eq_left (show y.val < i.val + 1 by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (show ¬y.val < i.val + 1 by omega)]
    cases hdi : vget dist i with
    | none => dsimp only; rw [hstep D]; exact hfinish D (by simp [hdi])
    | some di =>
      dsimp only; rw [FreeM.eval_bind, eval_rMin, hstep (min di D)]
      exact hfinish (min di D) (by simp [hdi])
  simpa [x.isLt] using hinv x

private theorem cost_updateDualsM {m : ℕ} (side : Fin m → Bool) (dist : Vector (Option ℝ) m)
    (D : ℝ) (dual : Vector ℝ m) :
    (updateDualsM (Q := Q) side dist D dual).countQueries (RealOp.honest inp) ≤ 3 * m := by
  unfold updateDualsM
  refine (cost_forFinM_le (Q := Q) inp (B := 2) fun x _ ↦ ?_).trans (by omega)
  cases vget dist x with
  | none => dsimp only; unfold updateDualOneM; split_ifs <;> simp [cost_rSub, cost_rAdd]
  | some d =>
    dsimp only; rw [FreeM.countQueries_bind, cost_rMin]
    unfold updateDualOneM; split_ifs <;> simp [cost_rSub, cost_rAdd]

private theorem cost_flipPathAuxM {m : ℕ} :
    ∀ (L : List (Fin m)) (mate : Vector (Option (Fin m)) m),
      (flipPathAuxM (R := ℝ) (Q := Q) L mate).countQueries (RealOp.honest inp) ≤ L.length := by
  intro L
  match L with
  | [] => intro _; simp [flipPathAuxM]
  | [_] => intro _; simp [flipPathAuxM]
  | u :: v :: rest =>
    intro mate
    simp only [flipPathAuxM, FreeM.countQueries_bind, cost_rStep, List.length_cons]
    have h := cost_flipPathAuxM rest (vset (vset mate u (some v)) v (some u))
    omega

/-- Alternating-path structure lemma: a tight simple residual path from an unmatched `side = false`
vertex to an unmatched `side = true` vertex decomposes into pairs `(u_i, v_i)` of unmatched
forward edges connected by matched backward edges `(v_i, u_{i+1})`. -/
private inductive IsAugPath {m : ℕ} (side : Fin m → Bool) (w : Fin m → Fin m → Option ℝ)
    (st : BipartiteMatchState ℝ m) (dist : Vector (Option ℝ) m) : List (Fin m) → Prop
  | single (u v : Fin m) :
      side u = false → side v = true →
      (∃ du dv wt, vget dist u = some du ∧ vget dist v = some dv ∧
        residualWeight side w st u v = some wt ∧ du + wt = dv) →
      vget st.mate v = none →
      IsAugPath side w st dist [u, v]
  | step (u v u' : Fin m) (rest : List (Fin m)) :
      side u = false → side v = true →
      (∃ du dv wt, vget dist u = some du ∧ vget dist v = some dv ∧
        residualWeight side w st u v = some wt ∧ du + wt = dv) →
      vget st.mate v = some u' →
      IsAugPath side w st dist (u' :: rest) →
      IsAugPath side w st dist (u :: v :: u' :: rest)

private theorem isAugPath_of_tight {m : ℕ} {side : Fin m → Bool}
    {w : Fin m → Fin m → Option ℝ} {st : BipartiteMatchState ℝ m}
    {dist : Vector (Option ℝ) m} :
    ∀ (L : List (Fin m)) (s t : Fin m),
      L.head? = some s → side s = false →
      L.getLast? = some t → side t = true → vget st.mate t = none →
      IsTightPath (residualWeight side w st) dist L →
      IsAugPath side w st dist L := by
  intro L
  match L with
  | [] => intro _ _ h; cases h
  | [a] =>
    intro s t hhd hss hlast hst _ _
    simp only [List.head?_cons, Option.some.injEq] at hhd
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhd; subst hlast; rw [hss] at hst; cases hst
  | [a, b] =>
    intro s t hhd hss hlast hst hmt htight
    simp only [List.head?_cons, Option.some.injEq] at hhd
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhd; subst hlast
    exact .single a b hss hst htight.1 hmt
  | a :: b :: c :: rest =>
    intro s t hhd hss hlast hst hmt htight
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    obtain ⟨da, db, wt1, _, _, hres1, _⟩ := htight.1
    have hsb : side b = true := by
      unfold residualWeight at hres1
      cases h : side b <;> simp [hss, h] at hres1
      rfl
    obtain ⟨db', dc, wt2, _, _, hres2, _⟩ := htight.2.1
    have hsc_hm : side c = false ∧ vget st.mate b = some c := by
      unfold residualWeight at hres2
      cases h : side c
      · simp only [hsb, h, Bool.true_eq_false, ite_false, ite_true] at hres2
        by_cases hm : vget st.mate b = some c
        · exact ⟨rfl, hm⟩
        · rw [ite_eq_right hm] at hres2; cases hres2
      · simp [hsb, h] at hres2
    have hlast' : (c :: rest).getLast? = some t := by
      simpa [List.getLast?_cons_cons] using hlast
    exact .step a b c rest hss hsb htight.1 hsc_hm.2
      (isAugPath_of_tight (c :: rest) c t rfl hsc_hm.1 hlast' hst hmt htight.2.2)

private theorem isAugPath_dist_le_last {m : ℕ} {G : SimpleGraph (Fin m)} {side : Fin m → Bool}
    {w : Fin m → Fin m → Option ℝ} {st : BipartiteMatchState ℝ m}
    (hval : MatchDualValid G w st) {dist : Vector (Option ℝ) m}
    (hres_match : ∀ v u', side v = true → vget st.mate v = some u' → vget dist u' = vget dist v)
    {L : List (Fin m)} {t : Fin m} {D : ℝ} (haug : IsAugPath side w st dist L)
    (hlast : L.getLast? = some t) (hD : vget dist t = some D) :
    ∀ x ∈ L, ∃ dx, vget dist x = some dx ∧ dx ≤ D := by
  induction haug with
  | single u v _ _ hstep _ =>
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    obtain ⟨du, dv, wt, hdu, hdv, hres, heq⟩ := hstep
    rw [hD] at hdv; cases hdv
    have hwt_nn := residualWeight_nonneg side hval u v wt hres
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨du, hdu, by linarith⟩
    · exact ⟨D, hD, le_rfl⟩
  | step u v u' rest _ hsv hstep hmv hrest ih =>
    have hlast' : (u' :: rest).getLast? = some t := by
      simpa [List.getLast?_cons_cons] using hlast
    have ih' := ih hlast'
    obtain ⟨du', hdu', hdu'_le⟩ := ih' u' (List.mem_cons_self ..)
    obtain ⟨du, dv, wt, hdu, hdv, hres, heq⟩ := hstep
    have hdv_eq : dv = du' := by
      have h := hres_match v u' hsv hmv; rw [hdu', hdv] at h; exact Option.some.inj h.symm
    have hwt_nn := residualWeight_nonneg side hval u v wt hres
    intro x hx
    rw [List.mem_cons, List.mem_cons] at hx
    rcases hx with rfl | rfl | hmem
    · exact ⟨du, hdu, by linarith⟩
    · exact ⟨dv, hdv, by linarith⟩
    · exact ih' x hmem

private theorem flipPathAuxM_eval_spec {m : ℕ} {G : SimpleGraph (Fin m)} {side : Fin m → Bool}
    {w : Fin m → Fin m → Option ℝ}
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    {st : BipartiteMatchState ℝ m} (hval : MatchDualValid G w st)
    {dist : Vector (Option ℝ) m} {L : List (Fin m)}
    (haug : IsAugPath side w st dist L) (hnd : L.Nodup)
    (hhead_free : ∀ s, L.head? = some s → vget st.mate s = none) :
    let mate' := (flipPathAuxM (R := ℝ) (Q := Q) L st.mate).eval (RealOp.honest inp)
    (∀ x ∉ L, vget mate' x = vget st.mate x) ∧
    (∀ x ∈ L, ∃ y ∈ L, vget mate' x = some y ∧ vget mate' y = some x ∧ G.Adj x y ∧
      ((side x = false ∧ side y = true ∧ ∃ dx dy wt, vget dist x = some dx ∧
          vget dist y = some dy ∧ residualWeight side w st x y = some wt ∧ dx + wt = dy) ∨
       (side y = false ∧ side x = true ∧ ∃ dy dx wt, vget dist y = some dy ∧
          vget dist x = some dx ∧ residualWeight side w st y x = some wt ∧ dy + wt = dx))) ∧
    (∀ x ∉ L, ∀ y, vget st.mate x = some y → y ∉ L) ∧
    (∀ u : Fin m, side u = false →
      ((vget mate' u).isSome ↔ (L.head? = some u ∨ (vget st.mate u).isSome))) := by
  have hdisj_ext : ∀ x ∉ L, ∀ y, vget st.mate x = some y → y ∉ L := by
    intro x hx y hxy hy
    have hyx : vget st.mate y = some x := hval.1.1 x y hxy
    have hin_L : ∀ {L0 : List (Fin m)}, IsAugPath side w st dist L0 →
        (∀ s, L0.head? = some s → vget st.mate s = none) →
        ∀ z ∈ L0, ∀ w0, vget st.mate z = some w0 → w0 ∈ L0 := by
      intro L0 hA
      induction hA with
      | single u v _ _ _ hmv =>
        intro hhf z hz w0 hzw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · rw [hhf z rfl] at hzw; cases hzw
        · rw [hmv] at hzw; cases hzw
      | step u v u' rest _ _ _ hmv hrest ih =>
        intro hhf z hz w0 hzw
        have hmu' : vget st.mate u' = some v := hval.1.1 v u' hmv
        rw [List.mem_cons, List.mem_cons] at hz
        rcases hz with rfl | rfl | hmem
        · rw [hhf z rfl] at hzw; cases hzw
        · rw [hmv] at hzw; cases hzw; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_self ..))
        · rcases List.mem_cons.mp hmem with rfl | htail
          · rw [hmu'] at hzw; cases hzw; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · have hrest_in : ∀ {L1 : List (Fin m)}, IsAugPath side w st dist L1 →
                ∀ a b, L1 = a :: b → ∀ z' ∈ b, ∀ w', vget st.mate z' = some w' → w' ∈ L1 := by
              intro L1 hA1
              induction hA1 with
              | single u1 v1 _ _ _ hmv1 =>
                intro a1 b1 heq z' hz' w' hzw'
                cases heq
                simp only [List.mem_singleton] at hz'; subst hz'
                rw [hmv1] at hzw'; cases hzw'
              | step u1 v1 u1' rest1 _ _ _ hmv1 hrest1 ih1 =>
                intro a1 b1 heq z' hz' w' hzw'
                cases heq
                rw [List.mem_cons, List.mem_cons] at hz'
                rcases hz' with rfl | rfl | ht1
                · rw [hmv1] at hzw'; cases hzw'
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                · rw [hval.1.1 v1 z' hmv1] at hzw'; cases hzw'
                  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (ih1 u1' rest1 rfl z' ht1 w' hzw'))
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (hrest_in hrest u' rest rfl z htail w0 hzw))
    exact hx (hin_L haug hhead_free y hy x hyx)
  have hflip : ∀ {L0 : List (Fin m)} (hA : IsAugPath side w st dist L0) (hnd0 : L0.Nodup)
      (mate0 : Vector (Option (Fin m)) m),
      let mate' := (flipPathAuxM (R := ℝ) (Q := Q) L0 mate0).eval (RealOp.honest inp)
      (∀ x ∉ L0, vget mate' x = vget mate0 x) ∧
      (∀ x ∈ L0, ∃ y ∈ L0, vget mate' x = some y ∧ vget mate' y = some x ∧ G.Adj x y ∧
        ((side x = false ∧ side y = true ∧ ∃ dx dy wt, vget dist x = some dx ∧
            vget dist y = some dy ∧ residualWeight side w st x y = some wt ∧ dx + wt = dy) ∨
         (side y = false ∧ side x = true ∧ ∃ dy dx wt, vget dist y = some dy ∧
            vget dist x = some dx ∧ residualWeight side w st y x = some wt ∧ dy + wt = dx))) := by
    intro L0 hA
    induction hA with
    | single u v hsu hsv hstep _ =>
      intro _ mate0
      have huv : u ≠ v := by
        intro h; subst h; rw [hsu] at hsv; cases hsv
      obtain ⟨du, dv, wt, hdu, hdv, hres, heq⟩ := hstep
      have hadj : G.Adj u v := residualWeight_supp side hw_supp hval u v wt hres
      simp only [flipPathAuxM, FreeM.eval_bind, FreeM.eval_pure]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        push Not at hx
        rw [vget_vset_ne _ _ (Ne.symm hx.2), vget_vset_ne _ _ (Ne.symm hx.1)]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · refine ⟨v, by simp, ?_, ?_, hadj, Or.inl ⟨hsu, hsv, du, dv, wt, hdu, hdv, hres, heq⟩⟩
          · rw [vget_vset_ne _ _ huv.symm, vget_vset_self]
          · rw [vget_vset_self]
        · refine ⟨u, by simp, ?_, ?_, hadj.symm,
            Or.inr ⟨hsu, hsv, du, dv, wt, hdu, hdv, hres, heq⟩⟩
          · rw [vget_vset_self]
          · rw [vget_vset_ne _ _ huv.symm, vget_vset_self]
    | step u v u' rest hsu hsv hstep _ hrest ih =>
      intro hnd0 mate0
      rw [List.nodup_cons, List.nodup_cons] at hnd0
      rcases hnd0 with ⟨hu_not, hv_not, hnd_rest⟩
      rw [List.mem_cons] at hu_not; push Not at hu_not
      have huv : u ≠ v := hu_not.1
      have hu_nr : u ∉ u' :: rest := hu_not.2
      have hv_nr : v ∉ u' :: rest := hv_not
      obtain ⟨du, dv, wt, hdu, hdv, hres, heq⟩ := hstep
      have hadj : G.Adj u v := residualWeight_supp side hw_supp hval u v wt hres
      simp only [flipPathAuxM, FreeM.eval_bind]
      set mate1 := vset (vset mate0 u (some v)) v (some u)
      obtain ⟨hout, hin⟩ := ih hnd_rest mate1
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [List.mem_cons, List.mem_cons] at hx; push Not at hx
        rw [hout x hx.2.2, vget_vset_ne _ _ (Ne.symm hx.2.1), vget_vset_ne _ _ (Ne.symm hx.1)]
      · rw [List.mem_cons, List.mem_cons] at hx
        rcases hx with rfl | rfl | hmem
        · refine ⟨v, by simp, ?_, ?_, hadj, Or.inl ⟨hsu, hsv, du, dv, wt, hdu, hdv, hres, heq⟩⟩
          · rw [hout x hu_nr]; simp [mate1, vget_vset_ne _ _ huv.symm, vget_vset_self]
          · rw [hout v hv_nr]; simp [mate1, vget_vset_self]
        · refine ⟨u, by simp, ?_, ?_, hadj.symm,
            Or.inr ⟨hsu, hsv, du, dv, wt, hdu, hdv, hres, heq⟩⟩
          · rw [hout x hv_nr]; simp [mate1, vget_vset_self]
          · rw [hout u hu_nr]; simp [mate1, vget_vset_ne _ _ huv.symm, vget_vset_self]
        · obtain ⟨y, hy, hxy, hyx, hadj', hside⟩ := hin x hmem
          exact ⟨y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy), hxy, hyx, hadj', hside⟩
  obtain ⟨hout, hin⟩ := hflip haug hnd st.mate
  refine ⟨hout, hin, hdisj_ext, fun u hsu ↦ ?_⟩
  by_cases huL : u ∈ L
  · obtain ⟨y, _, huy, _, _, _⟩ := hin u huL
    have hLhs : (vget ((flipPathAuxM (R := ℝ) (Q :=
      Q) L st.mate).eval (RealOp.honest inp)) u).isSome
        = true := by rw [huy]; rfl
    rw [hLhs]; simp only [true_iff]
    -- Every `side = false` vertex in `L` is either `L.head?` or already matched in `st.mate`!
    have hleft_in : ∀ {L0 : List (Fin m)}, IsAugPath side w st dist L0 →
        ∀ z ∈ L0, side z = false → L0.head? = some z ∨ (vget st.mate z).isSome := by
      intro L0 hA
      induction hA with
      | single u0 v0 _ hsv0 _ _ =>
        intro z hz hsz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inl rfl
        · rw [hsz] at hsv0; cases hsv0
      | step u0 v0 u' rest _ hsv0 _ hmv0 hrest ih =>
        intro z hz hsz
        rw [List.mem_cons, List.mem_cons] at hz
        rcases hz with rfl | rfl | hmem
        · exact Or.inl rfl
        · rw [hsz] at hsv0; cases hsv0
        · rcases ih z hmem hsz with hhd | hm
          · simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
            right; rw [hval.1.1 v0 u' hmv0]; rfl
          · exact Or.inr hm
    exact hleft_in haug u huL hsu
  · rw [hout u huL]
    have hne : L.head? ≠ some u := by
      intro h; exact huL (List.mem_of_head? h)
    simp [hne]

/-- Exact specification of a single `augmentStepM` call (`main.tex:418-429`). -/
theorem augmentStepM_spec {m : ℕ} (hm : 0 < m) {G : SimpleGraph (Fin m)} {P : SepParams}
    {T : SepTree (Fin m)} (hT : IsSepHierarchy G P T) (hNpos : 0 < T.cloneCount)
    {side : Fin m → Bool} (hBip : ∀ u v, G.Adj u v → side u ≠ side v)
    {w : Fin m → Fin m → Option ℝ} (hw_symm : ∀ u v, w u v = w v u)
    (hw_adj : ∀ u v, G.Adj u v → (w u v).isSome)
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    (wM : Fin m → Fin m → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v)
    {st : BipartiteMatchState ℝ m} (hval : MatchDualValid G w st) :
    let out := (augmentStepM hm P T hNpos side wM st).eval (RealOp.honest inp)
    MatchDualValid G w out.2 ∧
    (out.1 = false → out.2 = st ∧ IsMaxCardMatching G side st.mate) ∧
    (out.1 = true → matchCard side out.2.mate = matchCard side st.mate + 1) := by
  classical
  set isSrc := (buildUnmatchedMaskM (R := ℝ) (Q := Q) side false st.mate).eval (RealOp.honest inp)
  set isTgt := (buildUnmatchedMaskM (R := ℝ) (Q := Q) side true st.mate).eval (RealOp.honest inp)
  have hsrc_iff : ∀ x : Fin m, maskSources isSrc x ↔ side x = false ∧ vget st.mate x = none :=
    fun x ↦ eval_buildUnmatchedMaskM inp side false st.mate x
  have htgt_iff : ∀ x : Fin m, vget isTgt x = true ↔ side x = true ∧ vget st.mate x = none :=
    fun x ↦ eval_buildUnmatchedMaskM inp side true st.mate x
  have hres_eval := eval_residualWeightM inp side wM hw_eval st
  have hres_nn := residualWeight_nonneg side hval
  have hres_supp := residualWeight_supp side hw_supp hval
  obtain ⟨hdist_eq, hnone_iff, hsome_spec⟩ :=
    linearSSSPOnSepTreeM_spec inp hm hT hNpos (residualWeightM side wM st) hres_eval hres_nn
      hres_supp isSrc isTgt
  set res := (linearSSSPOnSepTreeM hm P T hNpos (residualWeightM side wM st) isSrc isTgt).eval
    (RealOp.honest inp)
  have hsrc_fun : maskSources isSrc = fun x ↦ side x = false ∧ vget st.mate x = none :=
    funext fun x ↦ propext (hsrc_iff x)
  have hstep_eq : (augmentStepM hm P T hNpos side wM st).eval (RealOp.honest inp) =
      (augmentBranchM (Q := Q) side st res).eval (RealOp.honest inp) := by
    unfold augmentStepM
    rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind]
  dsimp only
  rw [hstep_eq]
  rcases Option.eq_none_or_eq_some res.bestTarget with hbt | ⟨⟨t, D⟩, hbt⟩
  · have hbr : (augmentBranchM (Q := Q) side st res).eval (RealOp.honest inp) = (false, st) := by
      unfold augmentBranchM; rw [hbt, FreeM.eval_pure]
    rw [hbr]
    refine ⟨hval, fun _ ↦ ⟨rfl, ?_⟩, fun h ↦ by cases h⟩
    apply isMaxCardMatching_of_no_augPath hBip hw_adj hval
    intro v hsv hmv
    have hnone_v := hnone_iff.mp hbt v ((htgt_iff v).mpr ⟨hsv, hmv⟩)
    have heq := hdist_eq v
    rw [hnone_v, optToEReal_none, hsrc_fun] at heq
    exact heq.symm
  · have hbr : (augmentBranchM (Q := Q) side st res).eval (RealOp.honest inp) =
        (true,
          { mate := (flipPathAuxM (R := ℝ) (Q := Q) res.bestPath st.mate).eval (RealOp.honest inp)
            dual := (updateDualsM (Q :=
              Q) side res.dist D st.dual).eval (RealOp.honest inp) }) := by
      unfold augmentBranchM; rw [hbt, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_pure]
    rw [hbr]
    obtain ⟨ht_tgt, ht_dist, _, hnd, ⟨s, hs_src, hhd⟩, hlast, htight⟩ := hsome_spec t D hbt
    obtain ⟨hss, hms⟩ := (hsrc_iff s).mp hs_src
    obtain ⟨hst, hmt⟩ := (htgt_iff t).mp ht_tgt
    have hD_nn : 0 ≤ D := by
      have hnn := digraphDist_nonneg
        ((AdjDigraph.nonnegWeights_iff _).mpr fun a b c he ↦
          hres_nn a b c ((hasEdge_origDigraph _ a b c).mp he)) (maskSources isSrc) t
      rw [← hdist_eq t, ht_dist, optToEReal_some] at hnn
      exact_mod_cast hnn
    set dual' := (updateDualsM (Q := Q) side res.dist D st.dual).eval (RealOp.honest inp)
    set mate' := (flipPathAuxM (R := ℝ) (Q := Q) res.bestPath st.mate).eval (RealOp.honest inp)
    let cap (x : Fin m) : ℝ := match vget res.dist x with | none => D | some d => min d D
    have hdual'_eq : ∀ x : Fin m, vget dual' x =
        if side x = false then vget st.dual x - cap x else vget st.dual x + cap x :=
      fun x ↦ eval_updateDualsM inp side res.dist D st.dual x
    have hdist_matched : ∀ u v, side u = false → vget st.mate u = some v →
        vget res.dist u = vget res.dist v := by
      intro u v hsu hmu
      have heq : optToEReal (vget res.dist u) = optToEReal (vget res.dist v) := by
        rw [hdist_eq u, hdist_eq v, hsrc_fun]
        exact residual_dist_matched_eq hBip hval hsu hmu
      cases h1 : vget res.dist u <;> cases h2 : vget res.dist v <;> rw [h1, h2] at heq
      · simp only [optToEReal_none, optToEReal_some] at heq
        exact absurd heq (EReal.coe_ne_top _).symm
      · simp only [optToEReal_none, optToEReal_some] at heq
        exact absurd heq (EReal.coe_ne_top _)
      · simp only [optToEReal_some, EReal.coe_eq_coe_iff] at heq; rw [heq]
    have hcap_tri : ∀ u v wt, residualWeight side w st u v = some wt →
        cap v ≤ cap u + wt := by
      intro u v wt hres
      have hwt_nn := hres_nn u v wt hres
      have htri := digraphDist_le_add (g := origDigraph (residualWeight side w st))
        (sources := maskSources isSrc) ((hasEdge_origDigraph _ u v wt).mpr hres)
      rw [← hdist_eq u, ← hdist_eq v] at htri
      cases hu : vget res.dist u with
      | none =>
        cases hv : vget res.dist v with
        | none => simp only [cap, hu, hv]; linarith
        | some dv => simp only [cap, hu, hv]; exact le_trans (min_le_right _ _) (by linarith)
      | some du =>
        cases hv : vget res.dist v with
        | none =>
          rw [hu, hv] at htri
          simp only [optToEReal_none, optToEReal_some, ← EReal.coe_add] at htri
          exact absurd (le_antisymm le_top htri) (EReal.coe_ne_top _)
        | some dv =>
          rw [hu, hv] at htri
          simp only [optToEReal_some, ← EReal.coe_add, EReal.coe_le_coe_iff] at htri
          simp only [cap, hu, hv]
          rcases le_total du D with hle | hle
          · rw [min_eq_left hle]; exact (min_le_left _ _).trans htri
          · rw [min_eq_right hle]; exact (min_le_right _ _).trans (by linarith)
    have haug : IsAugPath side w st res.dist res.bestPath :=
      isAugPath_of_tight res.bestPath s t hhd hss hlast hst hmt htight
    have hpath_le_D : ∀ x ∈ res.bestPath, ∃ dx, vget res.dist x = some dx ∧ dx ≤ D :=
      isAugPath_dist_le_last hval (fun v u' hsv hmv ↦ by
        have hmu' := hval.1.1 v u' hmv
        have hsu' : side u' = false := by
          have hne := hBip v u' (hval.1.2 v u' hmv)
          rw [hsv] at hne
          cases h2 : side u'
          · rfl
          · exact absurd h2.symm hne
        exact hdist_matched u' v hsu' hmu') haug hlast ht_dist
    have hhead_free : ∀ s0, res.bestPath.head? = some s0 → vget st.mate s0 = none := by
      intro s0 hs0; rw [hhd] at hs0; cases hs0; exact hms
    obtain ⟨hout, hin, hdisj_ext, hcard_iff⟩ :=
      flipPathAuxM_eval_spec inp hw_supp hval haug hnd hhead_free
    -- Prove `MatchDualValid G w ⟨mate', dual'⟩`!
    have hval' : MatchDualValid G w ⟨mate', dual'⟩ := by
      refine ⟨⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩, fun u v d hwd ↦ ?_, fun u v d huv hwd ↦ ?_⟩
      · by_cases huL : u ∈ res.bestPath
        · obtain ⟨y, _, huy, hyu, _, _⟩ := hin u huL
          rw [huy] at huv; cases huv; exact hyu
        · rw [hout u huL] at huv
          have hvL := hdisj_ext u huL v huv
          rw [hout v hvL]; exact hval.1.1 u v huv
      · by_cases huL : u ∈ res.bestPath
        · obtain ⟨y, _, huy, _, hadj, _⟩ := hin u huL
          rw [huy] at huv; cases huv; exact hadj
        · rw [hout u huL] at huv; exact hval.1.2 u v huv
      · -- Dual feasibility for every edge `w u v = some d`.
        have hadj := hw_supp u v d hwd
        have hne := hBip u v hadj
        have hfeas_dir : ∀ a b, side a = false → side b = true → w a b = some d →
            vget dual' a + vget dual' b ≤ d := by
          intro a b hsa hsb hwab
          rw [hdual'_eq a, hdual'_eq b, ite_eq_left hsa, ite_eq_right (by simp [hsb])]
          by_cases hmab : vget st.mate a = some b
          · have hdeq := hdist_matched a b hsa hmab
            have hceq : cap a = cap b := by simp [cap, hdeq]
            linarith [hval.2.1 a b d hwab]
          · have hres : residualWeight side w st a b =
                some (d - (vget st.dual a + vget st.dual b)) := by
              simp [residualWeight, hsa, hsb, hmab, hwab]
            linarith [hcap_tri a b _ hres]
        cases hsu : side u <;> cases hsv : side v
        · rw [hsu, hsv] at hne; exact absurd rfl hne
        · exact hfeas_dir u v hsu hsv hwd
        · rw [add_comm]; exact hfeas_dir v u hsv hsu (hw_symm u v ▸ hwd)
        · rw [hsu, hsv] at hne; exact absurd rfl hne
      · -- Complementary slackness for every matched edge `mate' u = some v`.
        by_cases huL : u ∈ res.bestPath
        · obtain ⟨y, hyL, huy, _, _, hside⟩ := hin u huL
          rw [huy] at huv; cases huv
          have htight_dir : ∀ a b, a ∈ res.bestPath → b ∈ res.bestPath →
              side a = false → side b = true → w a b = some d →
              (∃ da db wt, vget res.dist a = some da ∧ vget res.dist b = some db ∧
                residualWeight side w st a b = some wt ∧ da + wt = db) →
              vget dual' a + vget dual' b = d := by
            intro a b haL hbL hsa hsb hwab ⟨da, db, wt, hda, hdb, hres, heq⟩
            obtain ⟨da', hda', hda_le⟩ := hpath_le_D a haL
            obtain ⟨db', hdb', hdb_le⟩ := hpath_le_D b hbL
            rw [hda] at hda'; cases hda'
            rw [hdb] at hdb'; cases hdb'
            have hca : cap a = da := by simp [cap, hda, min_eq_left hda_le]
            have hcb : cap b = db := by simp [cap, hdb, min_eq_left hdb_le]
            unfold residualWeight at hres
            simp only [hsa, hsb, ite_true] at hres
            by_cases hmab : vget st.mate a = some b
            · rw [ite_eq_left hmab] at hres; cases hres
            · rw [ite_eq_right hmab, hwab] at hres
              simp only [Option.some.injEq] at hres
              rw [hdual'_eq a, hdual'_eq b, ite_eq_left hsa, ite_eq_right (by simp [hsb]),
                hca, hcb]
              linarith
          rcases hside with ⟨hsu, hsv, hstep⟩ | ⟨hsv, hsu, hstep⟩
          · exact htight_dir u v huL hyL hsu hsv hwd hstep
          · rw [add_comm]
            exact htight_dir v u hyL huL hsv hsu (hw_symm u v ▸ hwd) hstep
        · rw [hout u huL] at huv
          have hadj := hval.1.2 u v huv
          have hne := hBip u v hadj
          have htight_old : ∀ a b, side a = false → side b = true →
              vget st.mate a = some b → w a b = some d → vget dual' a + vget dual' b = d := by
            intro a b hsa hsb hmab hwab
            have hdeq := hdist_matched a b hsa hmab
            have hceq : cap a = cap b := by simp [cap, hdeq]
            rw [hdual'_eq a, hdual'_eq b, ite_eq_left hsa, ite_eq_right (by simp [hsb]), hceq]
            linarith [hval.2.2 a b d hmab hwab]
          cases hsu : side u <;> cases hsv : side v
          · rw [hsu, hsv] at hne; exact absurd rfl hne
          · exact htight_old u v hsu hsv huv hwd
          · rw [add_comm]
            exact htight_old v u hsv hsu (hval.1.1 u v huv) (hw_symm u v ▸ hwd)
          · rw [hsu, hsv] at hne; exact absurd rfl hne
    refine ⟨hval', fun h ↦ (by cases h), fun _ ↦ ?_⟩
    -- Prove `matchCard side mate' = matchCard side st.mate + 1`!
    unfold matchCard
    have hins : (Finset.univ.filter fun u : Fin m ↦ side u = false ∧ (vget mate' u).isSome) =
        insert s (Finset.univ.filter fun u : Fin m ↦ side u = false ∧ (vget st.mate u).isSome) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hsu, hsm⟩
        rcases (hcard_iff u hsu).mp hsm with hhd' | hold
        · left; rw [hhd] at hhd'; exact (Option.some.inj hhd').symm
        · exact Or.inr ⟨hsu, hold⟩
      · rintro (hEq | ⟨hsu, hold⟩)
        · rw [hEq]; exact ⟨hss, (hcard_iff s hss).mpr (Or.inl hhd)⟩
        · exact ⟨hsu, (hcard_iff u hsu).mpr (Or.inr hold)⟩
    have hs_not : s ∉ Finset.univ.filter fun u : Fin m ↦
        side u = false ∧ (vget st.mate u).isSome := by
      simp [hms]
    rw [hins, Finset.card_insert_of_notMem hs_not]

/-- Exact linear-time query cost bound for a single `augmentStepM` call (`O(m)`). -/
theorem augmentStepM_cost {m B : ℕ} (hm : 0 < m) {G : SimpleGraph (Fin m)} {P : SepParams}
    {T : SepTree (Fin m)} (hT : IsSepHierarchy G P T) (hNpos : 0 < T.cloneCount)
    (side : Fin m → Bool) {w : Fin m → Fin m → Option ℝ}
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    (wM : Fin m → Fin m → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v)
    (hwB : ∀ u v, (wM u v).countQueries (RealOp.honest inp) ≤ B)
    {st : BipartiteMatchState ℝ m} (hval : MatchDualValid G w st) :
    ((augmentStepM hm P T hNpos side wM st).countQueries (RealOp.honest inp) : ℝ) ≤
      augmentStepConst P B * (m : ℝ) := by
  classical
  have hres_eval := eval_residualWeightM inp side wM hw_eval st
  have hres_nn := residualWeight_nonneg side hval
  have hres_supp := residualWeight_supp side hw_supp hval
  have hres_cost := cost_residualWeightM inp side wM hwB st
  set isSrc := (buildUnmatchedMaskM (R := ℝ) (Q := Q) side false st.mate).eval (RealOp.honest inp)
  set isTgt := (buildUnmatchedMaskM (R := ℝ) (Q := Q) side true st.mate).eval (RealOp.honest inp)
  obtain ⟨_, _, hsome⟩ := linearSSSPOnSepTreeM_spec inp hm hT hNpos (residualWeightM side wM st)
    hres_eval hres_nn hres_supp isSrc isTgt
  set res := (linearSSSPOnSepTreeM hm P T hNpos (residualWeightM side wM st) isSrc isTgt).eval
    (RealOp.honest inp)
  have hcost_eq :
      (augmentStepM hm P T hNpos side wM st).countQueries (RealOp.honest inp) =
      (buildUnmatchedMaskM (R := ℝ) (Q := Q) side false st.mate).countQueries (RealOp.honest inp) +
      ((buildUnmatchedMaskM (R := ℝ) (Q := Q) side true st.mate).countQueries (RealOp.honest inp) +
      ((linearSSSPOnSepTreeM hm P T hNpos (residualWeightM side wM st) isSrc isTgt).countQueries
        (RealOp.honest inp) +
      (augmentBranchM (Q := Q) side st res).countQueries (RealOp.honest inp))) := by
    unfold augmentStepM
    rw [FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_bind]
  rw [hcost_eq]
  have hc1 : ((buildUnmatchedMaskM (R := ℝ) (Q := Q) side false st.mate).countQueries
      (RealOp.honest inp) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast cost_buildUnmatchedMaskM inp side false st.mate
  have hc2 : ((buildUnmatchedMaskM (R := ℝ) (Q := Q) side true st.mate).countQueries
      (RealOp.honest inp) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast cost_buildUnmatchedMaskM inp side true st.mate
  have hc3 := linearSSSPOnSepTreeM_cost inp hm hT hNpos (residualWeightM side wM st) hres_eval
    hres_nn hres_cost isSrc isTgt
  have hc4 : ((augmentBranchM (Q := Q) side st res).countQueries (RealOp.honest inp) : ℝ) ≤
      4 * (m : ℝ) := by
    unfold augmentBranchM
    rcases Option.eq_none_or_eq_some res.bestTarget with hbt | ⟨⟨t, D⟩, hbt⟩
    · rw [hbt, FreeM.countQueries_pure, Nat.cast_zero]; positivity
    · rw [hbt, FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
      have hlen : res.bestPath.length ≤ m := by
        simpa [Fintype.card_fin] using (hsome t D hbt).2.2.2.1.length_le_card
      have hu := cost_updateDualsM inp side res.dist D st.dual
      have hf := cost_flipPathAuxM inp res.bestPath st.mate
      exact_mod_cast (by omega :
        (updateDualsM (Q := Q) side res.dist D st.dual).countQueries (RealOp.honest inp) +
        (flipPathAuxM (R := ℝ) (Q := Q) res.bestPath st.mate).countQueries (RealOp.honest inp) ≤
        4 * m)
  unfold augmentStepConst; push_cast; linarith

/-- Specification of `augmentLoopM`: preserves `MatchDualValid` and either reaches a
maximum-cardinality matching early or increases matching cardinality by `k`. -/
theorem augmentLoopM_spec {m : ℕ} (hm : 0 < m) {G : SimpleGraph (Fin m)} {P : SepParams}
    {T : SepTree (Fin m)} (hT : IsSepHierarchy G P T) (hNpos : 0 < T.cloneCount)
    {side : Fin m → Bool} (hBip : ∀ u v, G.Adj u v → side u ≠ side v)
    {w : Fin m → Fin m → Option ℝ} (hw_symm : ∀ u v, w u v = w v u)
    (hw_adj : ∀ u v, G.Adj u v → (w u v).isSome)
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    (wM : Fin m → Fin m → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v) :
    ∀ (k : ℕ) (st : BipartiteMatchState ℝ m), MatchDualValid G w st →
      let stF := (augmentLoopM hm P T hNpos side wM k st).eval (RealOp.honest inp)
      MatchDualValid G w stF ∧
      (IsMaxCardMatching G side stF.mate ∨
        matchCard side stF.mate = matchCard side st.mate + k) := by
  intro k
  induction k with
  | zero =>
    intro st hval; simp only [augmentLoopM, FreeM.eval_pure]; exact ⟨hval, Or.inr (by omega)⟩
  | succ k ih =>
    intro st hval
    dsimp only [augmentLoopM]; rw [FreeM.eval_bind]
    obtain ⟨hval1, hfalse, htrue⟩ := augmentStepM_spec inp hm hT hNpos hBip hw_symm hw_adj hw_supp
      wM hw_eval hval
    set out := (augmentStepM hm P T hNpos side wM st).eval (RealOp.honest inp)
    cases hcont : out.1
    · simp only [Bool.false_eq_true, ite_false, FreeM.eval_pure]
      obtain ⟨heq, hmax⟩ := hfalse hcont; rw [heq]; exact ⟨hval, Or.inl hmax⟩
    · simp only [ite_true]
      obtain ⟨hvalF, hres⟩ := ih out.2 hval1
      refine ⟨hvalF, ?_⟩
      rcases hres with hmax | hcard
      · exact Or.inl hmax
      · right; have h1 := htrue hcont; omega

/-- Exact `O(k · m)` query-cost bound for `augmentLoopM` executing at most `k` iterations. -/
theorem augmentLoopM_cost {m B : ℕ} (hm : 0 < m) {G : SimpleGraph (Fin m)} {P : SepParams}
    {T : SepTree (Fin m)} (hT : IsSepHierarchy G P T) (hNpos : 0 < T.cloneCount)
    {side : Fin m → Bool} (hBip : ∀ u v, G.Adj u v → side u ≠ side v)
    {w : Fin m → Fin m → Option ℝ} (hw_symm : ∀ u v, w u v = w v u)
    (hw_adj : ∀ u v, G.Adj u v → (w u v).isSome)
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    (wM : Fin m → Fin m → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v)
    (hwB : ∀ u v, (wM u v).countQueries (RealOp.honest inp) ≤ B) :
    ∀ (k : ℕ) (st : BipartiteMatchState ℝ m), MatchDualValid G w st →
      ((augmentLoopM hm P T hNpos side wM k st).countQueries (RealOp.honest inp) : ℝ) ≤
        (k : ℝ) * (augmentStepConst P B * (m : ℝ)) := by
  intro k
  induction k with
  | zero => intro st _; simp [augmentLoopM]
  | succ k ih =>
    intro st hval
    dsimp only [augmentLoopM]; rw [FreeM.countQueries_bind, Nat.cast_add]
    have hc1 := augmentStepM_cost inp hm hT hNpos side hw_supp wM hw_eval hwB hval
    obtain ⟨hval1, _, _⟩ := augmentStepM_spec inp hm hT hNpos hBip hw_symm hw_adj hw_supp
      wM hw_eval hval
    set out := (augmentStepM hm P T hNpos side wM st).eval (RealOp.honest inp)
    have hc2 : ((if out.1 = true then augmentLoopM hm P T hNpos side wM k out.2
        else pure out.2).countQueries (RealOp.honest inp) : ℝ) ≤
        (k : ℝ) * (augmentStepConst P B * (m : ℝ)) := by
      cases hcont : out.1
      · simp only [Bool.false_eq_true, ite_false, FreeM.countQueries_pure, Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hc1)
      · simp only [ite_true]; exact ih out.2 hval1
    push_cast; linarith

end ResidualProofs

end Papers.arxiv_1607_02184
