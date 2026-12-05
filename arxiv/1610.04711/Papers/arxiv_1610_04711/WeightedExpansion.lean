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

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import Papers.arxiv_1610_04711.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Papers.arxiv_1610_04711.MaxMinAllocation

/-!
# The Weighted Expansion Lemma (Section 4)

This module formalizes Section 4 of Kumar and Lokshtanov (`arXiv:1610.04711`):

- **Lemma 3**: `hasQExpansion_iff_hall` — Hall's theorem for $q$-expansions.
- **Lemma 4**: `expansion_lemma` — the unweighted $q$-Expansion Lemma.
- **Lemma 5**: `maxMatching_saturates_qExpansion_pair` and
  `qset_sound_of_closed` — Kőnig-duality invariant and soundness for the recursive maximum-matching
  $q$-expansion pair extraction algorithm.
- **Lemma 6**: `exists_weightedQExpansion_pair_iff_twinGraph` — equivalence
  between weighted $q$-expansion pairs in $G$ and unweighted $q$-expansion pairs in the twin graph
  $T_{AB}$.
- **Lemma 7**: `qstrict_literal_counterexample` (showing that the literal
  hypothesis $W = \max_{e \in E(G)} f(e)$ in `main.tex:263` is insufficient) together with the
  repaired theorem `exists_wStrict_unsplitting_of_weightedQExpansion` (under $\forall b, w_b(b) \le
  W$) and its strict companion `exists_strict_unsplitting_of_strictWeightedQExpansion`.
- **Lemma 8**: `weighted_expansion_lemma` — the Weighted Expansion Lemma.
-/

public section

namespace Papers.arxiv_1610_04711

section HallAndExpansion

/-- Disjointness is preserved by mapping through an embedding. -/
private theorem disjoint_map_emb {α β : Type*} {s t : Finset α} (f : α ↪ β) (h : Disjoint s t) :
    Disjoint (s.map f) (t.map f) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hy1
  obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_map.mp hy2
  exact Finset.disjoint_left.mp h hx₁ (f.injective heq ▸ hx₂)

/-- **Lemma 3 (`\label{q}`, `main.tex:225-227`)**: Hall's theorem for $q$-expansions: a bipartite
graph on `A ⊕ B` has a $q$-expansion from `A` into `B` iff `q * |X| ≤ |N(X)|` for every
`X : Finset A`. -/
theorem hasQExpansion_iff_hall {A B : Type*} [Finite A] [Fintype B]
    (G : SimpleGraph (A ⊕ B)) (q : ℕ) :
    HasQExpansion G q ↔ ∀ X : Finset A, q * X.card ≤ (rightNeighbors G X).card := by
  classical
  constructor
  · intro hq X
    obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hq
    have hsub : X.biUnion V ⊆ rightNeighbors G X := by
      intro b hb
      obtain ⟨a, ha, hbV⟩ := Finset.mem_biUnion.mp hb
      exact mem_rightNeighbors.mpr ⟨a, ha, hVadj a b hbV⟩
    have hcard_union : (X.biUnion V).card = ∑ a ∈ X, (V a).card :=
      Finset.card_biUnion fun a₁ _ a₂ _ hne => hVdisj hne
    calc q * X.card = ∑ _a ∈ X, q := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ X, (V a).card := Finset.sum_le_sum fun a _ => hVcard a
      _ = (X.biUnion V).card := hcard_union.symm
      _ ≤ (rightNeighbors G X).card := Finset.card_le_card hsub
  · intro hhall
    let t : A × Fin q → Finset B := fun p => rightNeighbors G {p.1}
    have hcond : ∀ s : Finset (A × Fin q), s.card ≤ (s.biUnion t).card := by
      intro s
      let X : Finset A := s.image Prod.fst
      have hs_sub : s ⊆ X ×ˢ (Finset.univ : Finset (Fin q)) := by
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_univ _⟩
      have hcard_s : s.card ≤ q * X.card := by
        calc s.card ≤ (X ×ˢ (Finset.univ : Finset (Fin q))).card := Finset.card_le_card hs_sub
          _ = X.card * q := by simp
          _ = q * X.card := mul_comm _ _
      have hnbr_sub : rightNeighbors G X ⊆ s.biUnion t := by
        intro b hb
        obtain ⟨a, haX, hadj⟩ := mem_rightNeighbors.mp hb
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp haX
        exact Finset.mem_biUnion.mpr ⟨p, hp, mem_rightNeighbors.mpr ⟨p.1, by simp, hadj⟩⟩
      exact hcard_s.trans ((hhall X).trans (Finset.card_le_card hnbr_sub))
    obtain ⟨φ, hφinj, hφmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hcond
    rw [hasQExpansion_iff]
    refine ⟨fun a => Finset.univ.image (fun i : Fin q => φ (a, i)), ?_, ?_, ?_⟩
    · intro a b hb
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨a', ha', hadj⟩ := mem_rightNeighbors.mp (hφmem (a, i))
      simp only [Finset.mem_singleton] at ha'
      exact ha' ▸ hadj
    · intro a
      rw [Finset.card_image_of_injective _ fun i₁ i₂ h => (Prod.mk.inj (hφinj h)).2]
      simp
    · intro a₁ a₂ hne
      rw [Finset.disjoint_left]
      intro b h1 h2
      obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i₂, -, heq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj (hφinj heq.symm)).1

/-- Inductive core of the unweighted Expansion Lemma (fixed universes `u, v`). -/
private theorem expansion_lemma_aux {q : ℕ} (hq : 1 ≤ q) :
    ∀ n : ℕ, ∀ {A B : Type*} [Fintype A] [Fintype B]
      (G : SimpleGraph (A ⊕ B)),
      Fintype.card A ≤ n → Nonempty A → q * Fintype.card A ≤ Fintype.card B →
      NoRightIsolated G →
      ∃ (X : Finset A) (Y : Finset B),
        X.Nonempty ∧ Y.Nonempty ∧
        leftNeighbors G Y ⊆ X ∧
        HasQExpansion (bipartiteRestrict G X Y) q := by
  classical
  intro n
  induction n with
  | zero =>
    intro A B _ _ G hle hne _ _
    have := Fintype.card_pos_iff.mpr hne
    omega
  | succ n ih =>
    intro A B _ _ G hle hne hcard hnoiso
    by_cases hexp : HasQExpansion G q
    · have hBne : Nonempty B := by
        have hApos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr hne
        have hBpos : 0 < Fintype.card B := by nlinarith
        exact Fintype.card_pos_iff.mp hBpos
      refine ⟨Finset.univ, Finset.univ, Finset.univ_nonempty, Finset.univ_nonempty,
        Finset.subset_univ _, ?_⟩
      obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hexp
      rw [hasQExpansion_iff]
      let embB : (a : A) → (V a) ↪ (Finset.univ : Finset B) := fun _ =>
        ⟨fun b => ⟨b.1, Finset.mem_univ _⟩,
          fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      refine ⟨fun a => (V a.1).attach.map (embB a.1), ?_, ?_, ?_⟩
      · intro a b hb
        simp only [Finset.mem_map, Finset.mem_attach, true_and, embB] at hb
        obtain ⟨b', hb'⟩ := hb
        have hb_eq : b.1 = b'.1 := (congrArg Subtype.val hb').symm
        rw [bipartiteRestrict_adj_inl_inr, hb_eq]
        exact hVadj a.1 b'.1 b'.2
      · intro a
        rw [Finset.card_map, Finset.card_attach]
        exact hVcard a.1
      · intro a₁ a₂ hne'
        rw [Finset.disjoint_left]
        intro b h1 h2
        simp only [Finset.mem_map, Finset.mem_attach, true_and, embB] at h1 h2
        obtain ⟨b₁, hb₁⟩ := h1
        obtain ⟨b₂, hb₂⟩ := h2
        have hmem1 : b.1 ∈ V a₁.1 := (congrArg Subtype.val hb₁) ▸ b₁.2
        have hmem2 : b.1 ∈ V a₂.1 := (congrArg Subtype.val hb₂) ▸ b₂.2
        exact Finset.disjoint_left.mp (hVdisj (fun h => hne' (Subtype.ext h))) hmem1 hmem2
    · rw [hasQExpansion_iff_hall] at hexp
      push Not at hexp
      obtain ⟨S, hSlt⟩ := hexp
      have hSne : S.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        subst h
        simp at hSlt
      let NS := rightNeighbors G S
      let A'' := {a : A // a ∉ S}
      let B'' := {b : B // b ∉ NS}
      let G'' : SimpleGraph (A'' ⊕ B'') :=
        bipartiteOfRel fun a b => G.Adj (.inl a.1) (.inr b.1)
      have hcardA'' : Fintype.card A'' + S.card = Fintype.card A := by
        have h1 : Fintype.card A'' = Fintype.card A - Fintype.card {a : A // a ∈ S} :=
          Fintype.card_subtype_compl (fun a : A => a ∈ S)
        have h2 : Fintype.card {a : A // a ∈ S} = S.card := Fintype.card_coe S
        have hleS : S.card ≤ Fintype.card A := Finset.card_le_univ S
        omega
      have hcardB'' : Fintype.card B'' + NS.card = Fintype.card B := by
        have h1 : Fintype.card B'' = Fintype.card B - Fintype.card {b : B // b ∈ NS} :=
          Fintype.card_subtype_compl (fun b : B => b ∈ NS)
        have h2 : Fintype.card {b : B // b ∈ NS} = NS.card := Fintype.card_coe NS
        have hleNS : NS.card ≤ Fintype.card B := Finset.card_le_univ NS
        omega
      have hcard_le_n : Fintype.card A'' ≤ n := by
        have := hSne.card_pos
        omega
      have hNS_lt : NS.card < q * S.card := hSlt
      have hmul_split : q * Fintype.card A'' + q * S.card = q * Fintype.card A := by
        rw [← mul_add, hcardA'']
      have hcard'' : q * Fintype.card A'' ≤ Fintype.card B'' := by omega
      have hB''_pos : 0 < Fintype.card B'' := by omega
      have hnoiso'' : NoRightIsolated G'' := by
        rw [noRightIsolated_iff]
        intro b
        obtain ⟨a, hadj⟩ := noRightIsolated_iff.mp hnoiso b.1
        have ha_not : a ∉ S := fun haS =>
          b.2 (mem_rightNeighbors.mpr ⟨a, haS, hadj⟩)
        exact ⟨⟨a, ha_not⟩, hadj⟩
      have hA''_ne : Nonempty A'' := by
        obtain ⟨b⟩ := Fintype.card_pos_iff.mp hB''_pos
        obtain ⟨a, _⟩ := noRightIsolated_iff.mp hnoiso'' b
        exact ⟨a⟩
      obtain ⟨X'', Y'', hX''ne, hY''ne, hNbr'', hExp''⟩ :=
        ih G'' hcard_le_n hA''_ne hcard'' hnoiso''
      let embA : A'' ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
      let embB : B'' ↪ B := ⟨Subtype.val, Subtype.val_injective⟩
      let X : Finset A := X''.map embA
      let Y : Finset B := Y''.map embB
      refine ⟨X, Y, Finset.Nonempty.map (f := embA) hX''ne,
        Finset.Nonempty.map (f := embB) hY''ne, ?_, ?_⟩
      · intro a ha
        obtain ⟨b, hbY, hadj⟩ := mem_leftNeighbors.mp ha
        obtain ⟨b'', hb''Y, rfl⟩ := Finset.mem_map.mp hbY
        have ha_not : a ∉ S := fun haS =>
          b''.2 (mem_rightNeighbors.mpr ⟨a, haS, hadj⟩)
        have ha'' : (⟨a, ha_not⟩ : A'') ∈ leftNeighbors G'' Y'' :=
          mem_leftNeighbors.mpr ⟨b'', hb''Y, hadj⟩
        exact Finset.mem_map.mpr ⟨⟨a, ha_not⟩, hNbr'' ha'', rfl⟩
      · obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hExp''
        rw [hasQExpansion_iff]
        have hmemX : ∀ x : X, ∃ x'' : X'', x''.1.1 = x.1 := fun x => by
          obtain ⟨a'', ha'', hval⟩ := Finset.mem_map.mp x.2
          exact ⟨⟨a'', ha''⟩, hval⟩
        let toX'' : X → X'' := fun x => Classical.choose (hmemX x)
        have htoX'' : ∀ x : X, (toX'' x).1.1 = x.1 := fun x => Classical.choose_spec (hmemX x)
        have htoX''_inj : Function.Injective toX'' := fun x₁ x₂ h => by
          apply Subtype.ext
          rw [← htoX'' x₁, ← htoX'' x₂, h]
        let liftY : Y'' ↪ Y :=
          ⟨fun y'' => ⟨y''.1.1, Finset.mem_map.mpr ⟨y''.1, y''.2, rfl⟩⟩,
            fun y₁ y₂ h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))⟩
        refine ⟨fun x => (V (toX'' x)).map liftY, ?_, ?_, ?_⟩
        · intro x y hy
          obtain ⟨y'', hy''V, rfl⟩ := Finset.mem_map.mp hy
          have hadj := hVadj (toX'' x) y'' hy''V
          rw [bipartiteRestrict_adj_inl_inr] at hadj ⊢
          change G.Adj (.inl (toX'' x).1.1) (.inr y''.1.1) at hadj
          rwa [htoX'' x] at hadj
        · intro x
          rw [Finset.card_map]
          exact hVcard (toX'' x)
        · intro x₁ x₂ hne'
          exact disjoint_map_emb liftY (hVdisj (fun h => hne' (htoX''_inj h)))

/-- **Lemma 4 (Expansion Lemma, `main.tex:229-232`)**: For `q ≥ 1` and a
bipartite graph `G` on `A ⊕ B` with `A` nonempty, `q * |A| ≤ |B|`, and no isolated vertices in
`B`, there exist nonempty `X ⊆ A` and `Y ⊆ B` such that `N(Y) ⊆ X` and `X` has a $q$-expansion
into `Y`. -/
theorem expansion_lemma {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph (A ⊕ B)) {q : ℕ} (hq : 1 ≤ q)
    (hA : Nonempty A) (hcard : q * Fintype.card A ≤ Fintype.card B)
    (hnoiso : NoRightIsolated G) :
    ∃ (X : Finset A) (Y : Finset B),
      X.Nonempty ∧ Y.Nonempty ∧
      leftNeighbors G Y ⊆ X ∧
      HasQExpansion (bipartiteRestrict G X Y) q :=
  expansion_lemma_aux hq (Fintype.card A) G le_rfl hA hcard hnoiso

end HallAndExpansion

section QSetInvariant

open Cslib.Algorithms.Lean.MaxFlow

/-- Left-twin adjacency matrix for `G` with multiplicity `q` on `A` (as used in Lemma 5). -/
@[expose] def leftTwinBool {A B : Type*} (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (q : ℕ) : (A × Fin q) × B → Bool :=
  fun p => decide (G.Adj (.inl p.1.1) (.inr p.2))

theorem leftTwinBool_apply {A B : Type*} (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (q : ℕ) (p : (A × Fin q) × B) :
    leftTwinBool G q p = decide (G.Adj (.inl p.1.1) (.inr p.2)) := rfl

theorem leftTwinBool_eq_true_iff {A B : Type*} (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (q : ℕ) (p : (A × Fin q) × B) :
    leftTwinBool G q p = true ↔ G.Adj (.inl p.1.1) (.inr p.2) :=
  decide_eq_true_iff

/-- **Lemma 5 (`\label{qset}`, soundness step, `main.tex:234-243`)**: Given any matching `M` in the
left-twin graph `T_{BA}` (with multiplicity `q` on `A`), let `A₁` be the vertices of `A` with all
`q` copies matched in `M`, and `B₁` be the vertices of `B` matched to `A₁`. Then `A₁` has a
$q$-expansion into `B₁`. -/
theorem qset_sound_of_closed {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] {q : ℕ}
    {M : Finset ((A × Fin q) × B)} (hM : IsMatching (leftTwinBool G q) M) :
    let A₁ : Finset A := Finset.univ.filter fun a => ∀ i : Fin q, ∃ b : B, ((a, i), b) ∈ M
    let B₁ : Finset B := Finset.univ.filter fun b => ∃ a ∈ A₁, ∃ i : Fin q, ((a, i), b) ∈ M
    HasQExpansion (bipartiteRestrict G A₁ B₁) q := by
  classical
  intro A₁ B₁
  rw [hasQExpansion_iff]
  have hmemA : ∀ x : A₁, ∀ i : Fin q, ∃ b : B, ((x.1, i), b) ∈ M :=
    fun x => (Finset.mem_filter.mp x.2).2
  let partner : A₁ → Fin q → B₁ := fun x i =>
    ⟨Classical.choose (hmemA x i),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, x.2, i, Classical.choose_spec (hmemA x i)⟩⟩
  have hpartner_mem : ∀ (x : A₁) (i : Fin q), ((x.1, i), (partner x i).1) ∈ M :=
    fun x i => Classical.choose_spec (hmemA x i)
  refine ⟨fun x => Finset.univ.image (partner x), ?_, ?_, ?_⟩
  · intro x y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    have hedg := hM.1 ((x.1, i), (partner x i).1) (hpartner_mem x i)
    simp only [leftTwinBool, decide_eq_true_eq] at hedg
    exact hedg
  · intro x
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ heq
      have h1 := hpartner_mem x i₁
      have h2 := hpartner_mem x i₂
      rw [heq] at h1
      exact (Prod.mk.inj (hM.2.2 (x.1, i₁) (x.1, i₂) (partner x i₂).1 h1 h2)).2
  · intro x₁ x₂ hne
    rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨i₁, -, hy1⟩ := Finset.mem_image.mp h1
    obtain ⟨i₂, -, hy2⟩ := Finset.mem_image.mp h2
    have hm1 := hpartner_mem x₁ i₁
    have hm2 := hpartner_mem x₂ i₂
    rw [hy1] at hm1
    rw [hy2] at hm2
    exact hne (Subtype.ext (Prod.mk.inj (hM.2.2 (x₁.1, i₁) (x₂.1, i₂) y.1 hm1 hm2)).1)

/-- **Lemma 5 (`\label{qset}`, completeness invariant, `main.tex:234-243`)**: For any maximum
matching `M` in the left-twin graph `T_{BA}` (with multiplicity `q` on `A`), and any pair
`(A*, B*)` with `N_G(B*) ⊆ A*` and a $q$-expansion of `A*` into `B*`, every vertex `a ∈ A*` has
all `q` of its copies saturated by `M` (so `A* ⊆ A₁`), and hence `B* ⊆ B \ N_G(A \ A₁)`. -/
theorem maxMatching_saturates_qExpansion_pair {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] {q : ℕ}
    {M : Finset ((A × Fin q) × B)} (hM : IsMaxMatching (leftTwinBool G q) M)
    {As : Finset A} {Bs : Finset B}
    (hclosed : leftNeighbors G Bs ⊆ As)
    (hexp : HasQExpansion (bipartiteRestrict G As Bs) q) :
    (∀ a ∈ As, ∀ i : Fin q, ∃ b : B, ((a, i), b) ∈ M) ∧
    Bs ⊆ Finset.univ \ rightNeighbors G
      (Finset.univ \ (Finset.univ.filter fun a => ∀ i : Fin q, ∃ b : B, ((a, i), b) ∈ M)) := by
  classical
  obtain ⟨M₀, C, hM₀, hCmin, hM₀C⟩ := exists_maxMatching_eq_minVertexCover (leftTwinBool G q)
  have hMC : M.card = C.size := by
    have hle1 : M.card ≤ M₀.card := hM₀.2 M hM.1
    have hle2 : M₀.card ≤ M.card := hM.2 M₀ hM₀.1
    omega
  have hC : IsVertexCover (leftTwinBool G q) C := hCmin.1
  let ML : Finset ((A × Fin q) × B) := M.filter fun e => e.1 ∈ C.left
  let MR : Finset ((A × Fin q) × B) := M.filter fun e => e.1 ∉ C.left
  have hML_disj : Disjoint ML MR :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hML_union : ML ∪ MR = M := Finset.filter_union_filter_not_eq _ M
  have hM_split : ML.card + MR.card = M.card := by
    rw [← Finset.card_union_of_disjoint hML_disj, hML_union]
  have hML_sub : ML.image Prod.fst ⊆ C.left := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp he).2
  have hMR_sub : MR.image Prod.snd ⊆ C.right := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
    have hmem := Finset.mem_filter.mp he
    rcases hC e.1 e.2 (hM.1.1 e hmem.1) with hL | hR
    · exact absurd hL hmem.2
    · exact hR
  have hML_card : (ML.image Prod.fst).card = ML.card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => by
      have h1 := (Finset.mem_filter.mp he₁).1
      have h2 := (Finset.mem_filter.mp he₂).1
      exact Prod.ext heq (hM.1.2.1 e₁.1 e₁.2 e₂.2 h1 (heq ▸ h2))
  have hMR_card : (MR.image Prod.snd).card = MR.card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => by
      have h1 := (Finset.mem_filter.mp he₁).1
      have h2 := (Finset.mem_filter.mp he₂).1
      exact Prod.ext (hM.1.2.2 e₁.1 e₂.1 e₁.2 h1 (heq ▸ h2)) heq
  have hCleft_eq : ML.image Prod.fst = C.left := by
    refine Finset.eq_of_subset_of_card_le hML_sub ?_
    have hle1 : (ML.image Prod.fst).card ≤ C.left.card := Finset.card_le_card hML_sub
    have hle2 : (MR.image Prod.snd).card ≤ C.right.card := Finset.card_le_card hMR_sub
    rw [VertexCover.size] at hMC
    omega
  have hCright_eq : MR.image Prod.snd = C.right := by
    refine Finset.eq_of_subset_of_card_le hMR_sub ?_
    have hle1 : (ML.image Prod.fst).card ≤ C.left.card := Finset.card_le_card hML_sub
    have hle2 : (MR.image Prod.snd).card ≤ C.right.card := Finset.card_le_card hMR_sub
    rw [VertexCover.size] at hMC
    omega
  obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hexp
  have hMstar_exists : ∃ Mstar : Finset ((A × Fin q) × B),
      IsMatching (leftTwinBool G q) Mstar ∧
      Mstar.card = q * As.card ∧
      ∀ e ∈ Mstar, e.1.1 ∈ As ∧ e.2 ∈ Bs := by
    have hpick : ∀ x : As, ∃ f : Fin q ↪ Bs, ∀ i, f i ∈ V x := fun x => by
      obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq (hVcard x)
      let e : Fin q ≃ s := (Fintype.equivOfCardEq (by simp [hscard])).symm
      exact ⟨e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩,
        fun i => hs (e i).2⟩
    let φ : As → Fin q ↪ Bs := fun x => Classical.choose (hpick x)
    have hφ : ∀ x i, φ x i ∈ V x := fun x => Classical.choose_spec (hpick x)
    let Mstar : Finset ((A × Fin q) × B) :=
      (As.attach ×ˢ (Finset.univ : Finset (Fin q))).image fun p => ((p.1.1, p.2), (φ p.1 p.2).1)
    have hinj : Set.InjOn (fun p : As × Fin q => ((p.1.1, p.2), (φ p.1 p.2).1))
        (As.attach ×ˢ (Finset.univ : Finset (Fin q)) : Finset (As × Fin q)) := by
      rintro ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ heq
      have h1 : x₁.1 = x₂.1 := by simpa using congrArg (fun e => e.1.1) heq
      have h2 : i₁ = i₂ := by simpa using congrArg (fun e => e.1.2) heq
      exact Prod.ext (Subtype.ext h1) h2
    refine ⟨Mstar, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro e he
      obtain ⟨⟨x, i⟩, -, rfl⟩ := Finset.mem_image.mp he
      have hadj := hVadj x (φ x i) (hφ x i)
      simp only [leftTwinBool, decide_eq_true_eq]
      exact hadj
    · intro u b₁ b₂ h1 h2
      obtain ⟨⟨x₁, i₁⟩, -, he1⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨x₂, i₂⟩, -, he2⟩ := Finset.mem_image.mp h2
      have hu1 : (x₁.1, i₁) = u := congrArg Prod.fst he1
      have hu2 : (x₂.1, i₂) = u := congrArg Prod.fst he2
      have hx : x₁ = x₂ := Subtype.ext (congrArg Prod.fst (hu1.trans hu2.symm))
      have hi : i₁ = i₂ := congrArg Prod.snd (hu1.trans hu2.symm)
      subst hx hi
      exact (congrArg Prod.snd he1).symm.trans (congrArg Prod.snd he2)
    · intro u₁ u₂ b h1 h2
      obtain ⟨⟨x₁, i₁⟩, -, he1⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨x₂, i₂⟩, -, he2⟩ := Finset.mem_image.mp h2
      have hb1 : (φ x₁ i₁).1 = b := congrArg Prod.snd he1
      have hb2 : (φ x₂ i₂).1 = b := congrArg Prod.snd he2
      have hφeq : φ x₁ i₁ = φ x₂ i₂ := Subtype.ext (hb1.trans hb2.symm)
      have hx : x₁ = x₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hVdisj hne) (hφ x₁ i₁) (hφeq ▸ hφ x₂ i₂)
      subst hx
      have hi : i₁ = i₂ := (φ x₁).injective hφeq
      subst hi
      exact (congrArg Prod.fst he1).symm.trans (congrArg Prod.fst he2)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_attach,
        Finset.card_univ, Fintype.card_fin, mul_comm]
    · intro e he
      obtain ⟨⟨x, i⟩, -, rfl⟩ := Finset.mem_image.mp he
      exact ⟨x.2, (φ x i).2⟩
  obtain ⟨Mstar, hMstar, hMstar_card, hMstar_mem⟩ := hMstar_exists
  let Ls : Finset (A × Fin q) := As ×ˢ (Finset.univ : Finset (Fin q))
  let CLs : Finset (A × Fin q) := C.left ∩ Ls
  let CRs : Finset B := C.right ∩ Bs
  have hLs_card : Ls.card = q * As.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hcover_ge : Mstar.card ≤ CLs.card + CRs.card := by
    let M1 := Mstar.filter fun e => e.1 ∈ CLs
    let M2 := Mstar.filter fun e => e.1 ∉ CLs
    have hsplit : M1.card + M2.card = Mstar.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
        Finset.filter_union_filter_not_eq]
    have h1 : M1.card ≤ CLs.card := by
      have himg : M1.image Prod.fst ⊆ CLs := fun x hx => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp he).2
      have hcard : (M1.image Prod.fst).card = M1.card :=
        Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq =>
          Prod.ext heq (hMstar.2.1 e₁.1 e₁.2 e₂.2 (Finset.mem_filter.mp he₁).1
            (heq ▸ (Finset.mem_filter.mp he₂).1))
      rw [← hcard]
      exact Finset.card_le_card himg
    have h2 : M2.card ≤ CRs.card := by
      have himg : M2.image Prod.snd ⊆ CRs := fun b hb => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
        have hmem := Finset.mem_filter.mp he
        have he_in := hMstar_mem e hmem.1
        rcases hC e.1 e.2 (hMstar.1 e hmem.1) with hL | hR
        · exfalso
          exact hmem.2 (Finset.mem_inter.mpr
            ⟨hL, Finset.mem_product.mpr ⟨he_in.1, Finset.mem_univ _⟩⟩)
        · exact Finset.mem_inter.mpr ⟨hR, he_in.2⟩
      have hcard : (M2.image Prod.snd).card = M2.card :=
        Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq =>
          Prod.ext (hMstar.2.2 e₁.1 e₂.1 e₁.2 (Finset.mem_filter.mp he₁).1
            (heq ▸ (Finset.mem_filter.mp he₂).1)) heq
      rw [← hcard]
      exact Finset.card_le_card himg
    omega
  let MR_Bs : Finset ((A × Fin q) × B) := MR.filter fun e => e.2 ∈ Bs
  have hMR_Bs_snd : MR_Bs.image Prod.snd = CRs := by
    ext b
    simp only [MR_Bs, CRs, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨e, ⟨heMR, hbBs⟩, rfl⟩
      exact ⟨hCright_eq ▸ Finset.mem_image.mpr ⟨e, heMR, rfl⟩, hbBs⟩
    · rintro ⟨hbCR, hbBs⟩
      rw [← hCright_eq] at hbCR
      obtain ⟨e, heMR, rfl⟩ := Finset.mem_image.mp hbCR
      exact ⟨e, ⟨heMR, hbBs⟩, rfl⟩
  have hMR_Bs_fst_sub : MR_Bs.image Prod.fst ⊆ Ls \ CLs := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have hmem := Finset.mem_filter.mp he
    have heM := (Finset.mem_filter.mp hmem.1).1
    have hnotL := (Finset.mem_filter.mp hmem.1).2
    have hadj := hM.1.1 e heM
    simp only [leftTwinBool, decide_eq_true_eq] at hadj
    have haAs : e.1.1 ∈ As := hclosed (mem_leftNeighbors.mpr ⟨e.2, hmem.2, hadj⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨haAs, Finset.mem_univ _⟩,
      fun h => hnotL (Finset.mem_inter.mp h).1⟩
  have hMR_Bs_card_snd : (MR_Bs.image Prod.snd).card = MR_Bs.card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq =>
      Prod.ext (hM.1.2.2 e₁.1 e₂.1 e₁.2 (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
        (heq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).1)) heq
  have hMR_Bs_card_fst : (MR_Bs.image Prod.fst).card = MR_Bs.card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq =>
      Prod.ext heq (hM.1.2.1 e₁.1 e₁.2 e₂.2 (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
        (heq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).1))
  have hMR_Bs_fst_eq : MR_Bs.image Prod.fst = Ls \ CLs := by
    refine Finset.eq_of_subset_of_card_le hMR_Bs_fst_sub ?_
    have hCLs_sub : CLs ⊆ Ls := Finset.inter_subset_right
    have hsdiff : (Ls \ CLs).card + CLs.card = Ls.card :=
      Finset.card_sdiff_add_card_eq_card hCLs_sub
    have hCRs_eq : CRs.card = MR_Bs.card := by rw [← hMR_Bs_snd, hMR_Bs_card_snd]
    rw [hMR_Bs_card_fst]
    omega
  have hsat : ∀ a ∈ As, ∀ i : Fin q, ∃ b : B, ((a, i), b) ∈ M := by
    intro a ha i
    have hxLs : (a, i) ∈ Ls := Finset.mem_product.mpr ⟨ha, Finset.mem_univ i⟩
    by_cases hxCL : (a, i) ∈ C.left
    · rw [← hCleft_eq] at hxCL
      obtain ⟨e, heML, heq⟩ := Finset.mem_image.mp hxCL
      exact ⟨e.2, heq ▸ (Finset.mem_filter.mp heML).1⟩
    · have hxsdiff : (a, i) ∈ Ls \ CLs :=
        Finset.mem_sdiff.mpr ⟨hxLs, fun h => hxCL (Finset.mem_inter.mp h).1⟩
      rw [← hMR_Bs_fst_eq] at hxsdiff
      obtain ⟨e, heMRBs, heq⟩ := Finset.mem_image.mp hxsdiff
      exact ⟨e.2, heq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp heMRBs).1).1⟩
  refine ⟨hsat, ?_⟩
  intro b hb
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun hnbr => ?_⟩
  obtain ⟨a, haOut, hadj⟩ := mem_rightNeighbors.mp hnbr
  have haAs : a ∈ As := hclosed (mem_leftNeighbors.mpr ⟨b, hb, hadj⟩)
  have haIn : a ∈ Finset.univ.filter (fun a => ∀ i : Fin q, ∃ b : B, ((a, i), b) ∈ M) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsat a haAs⟩
  exact (Finset.mem_sdiff.mp haOut).2 haIn

end QSetInvariant

section WeightedExpansion

/-- Bridge between weighted $q$-expansions in `G` and unweighted $q$-expansions in the twin graph
`twinGraph G w_b` (used in Lemmas 6 and 8). -/
theorem exists_weightedQExpansion_iff_twinGraph_hasQExpansion {A B : Type*}
    [Finite A] [Finite B] (G : SimpleGraph (A ⊕ B)) (w_b : B → ℕ) (q : ℕ) :
    (∃ f, IsWeightedQExpansion G w_b q f) ↔ HasQExpansion (twinGraph G w_b) q := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  constructor
  · rintro ⟨f, hwe⟩
    obtain ⟨hf, hcap, hdem⟩ := isWeightedQExpansion_iff.mp hwe
    have hcap_sum : ∀ b : B, ∑ a : A, f a b ≤ w_b b := satisfiesCapacity_iff.mp hcap
    have hdem_sum : ∀ a : A, q ≤ ∑ b : B, f a b := satisfiesDemand_iff.mp hdem
    let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    let prefixSum : A → B → ℕ := fun a b =>
      ∑ a' ∈ Finset.univ.filter (fun a' : A => eA a' < eA a), f a' b
    have hprefix_lt : ∀ a b, prefixSum a b + f a b ≤ w_b b := fun a b => by
      have hsub : insert a (Finset.univ.filter fun a' : A => eA a' < eA a) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hnotmem : a ∉ Finset.univ.filter (fun a' : A => eA a' < eA a) := by simp
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a' => f a' b) hsub
        (fun x _ _ => Nat.zero_le (f x b))
      rw [Finset.sum_insert hnotmem] at hsum
      exact (add_comm (prefixSum a b) (f a b) ▸ hsum).trans (hcap_sum b)
    have hprefix_mono : ∀ {a₁ a₂ : A} (b : B), eA a₁ < eA a₂ →
        prefixSum a₁ b + f a₁ b ≤ prefixSum a₂ b := by
      intro a₁ a₂ b hlt
      have hsub : insert a₁ (Finset.univ.filter fun a' : A => eA a' < eA a₁) ⊆
          Finset.univ.filter fun a' : A => eA a' < eA a₂ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_trans (Finset.mem_filter.mp hx').2 hlt⟩
      have hnotmem : a₁ ∉ Finset.univ.filter (fun a' : A => eA a' < eA a₁) := by simp
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a' => f a' b) hsub
        (fun x _ _ => Nat.zero_le (f x b))
      rw [Finset.sum_insert hnotmem, add_comm] at hsum
      exact hsum
    let slice : A → B → Finset (Σ b : B, Fin (w_b b)) := fun a b =>
      (Finset.univ : Finset (Fin (w_b b))).filter
        (fun i => prefixSum a b ≤ i.1 ∧ i.1 < prefixSum a b + f a b)
        |>.map ⟨fun i => ⟨b, i⟩, fun i₁ i₂ h => by cases h; rfl⟩
    have hslice_card : ∀ a b, (slice a b).card = f a b := by
      intro a b
      rw [Finset.card_map]
      refine (Finset.card_bij (t := Finset.range (f a b))
        (fun (i : Fin (w_b b)) _ => i.1 - prefixSum a b)
        (fun i hi => by
          have h := (Finset.mem_filter.mp hi).2
          exact Finset.mem_range.mpr (by omega))
        (fun i₁ hi₁ i₂ hi₂ heq => by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          exact Fin.ext (by omega))
        (fun k hk => by
          have hklt : k < f a b := Finset.mem_range.mp hk
          have hlt : prefixSum a b + k < w_b b := lt_of_lt_of_le (by omega) (hprefix_lt a b)
          refine ⟨⟨prefixSum a b + k, hlt⟩, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega)).trans (Finset.card_range (f a b))
    rw [hasQExpansion_iff]
    refine ⟨fun a => Finset.univ.biUnion (slice a), ?_, ?_, ?_⟩
    · intro a p hp
      obtain ⟨b, -, hps⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hps
      have hrange := (Finset.mem_filter.mp hi).2
      have hpos : 0 < f a b := by omega
      exact hf.adj_of_pos hpos
    · intro a
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset B) (slice a) := by
        intro b₁ _ b₂ _ hne
        change Disjoint (slice a b₁) (slice a b₂)
        rw [Finset.disjoint_left]
        intro p h1 h2
        obtain ⟨i₁, -, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨i₂, -, heq⟩ := Finset.mem_map.mp h2
        exact hne (congrArg Sigma.fst heq.symm)
      rw [Finset.card_biUnion hdisj]
      simp_rw [hslice_card]
      exact hdem_sum a
    · intro a₁ a₂ hne
      rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨b₁, -, hp1⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨b₂, -, hp2⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp hp1
      obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_map.mp hp2
      have hb : b₁ = b₂ := congrArg Sigma.fst heq.symm
      subst hb
      have hi : i₁ = i₂ := by cases heq; rfl
      subst hi
      have hr1 := (Finset.mem_filter.mp hi₁).2
      have hr2 := (Finset.mem_filter.mp hi₂).2
      rcases lt_or_gt_of_ne (eA.injective.ne hne) with hlt | hlt
      · have := hprefix_mono b₁ hlt; omega
      · have := hprefix_mono b₁ hlt; omega
  · intro hexp
    obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hexp
    let f : A → B → ℕ := fun a b => ((V a).filter fun p => p.1 = b).card
    refine ⟨f, isWeightedQExpansion_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [isEdgeWeight_iff]
      intro a b hna
      simp only [f, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hb
      have hadj := hVadj a p hp
      rw [twinGraph_adj_inl_inr, hb] at hadj
      exact hna hadj
    · rw [satisfiesCapacity_iff]
      intro b
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset A)
          (fun a => (V a).filter fun p => p.1 = b) := fun a₁ _ a₂ _ hne =>
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hVdisj hne)
      rw [← Finset.card_biUnion hdisj]
      have hsub : (Finset.univ.biUnion fun a => (V a).filter fun p => p.1 = b) ⊆
          (Finset.univ : Finset (Fin (w_b b))).map
            ⟨fun i => ⟨b, i⟩, fun i₁ i₂ h => by cases h; rfl⟩ := by
        intro p hp
        obtain ⟨a, -, hpf⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨b', i⟩ := p
        have hb : b' = b := (Finset.mem_filter.mp hpf).2
        subst hb
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    · rw [satisfiesDemand_iff]
      intro a
      have hcard_eq : ∑ b : B, f a b = (V a).card := by
        simpa [f] using (Finset.card_eq_sum_card_fiberwise
          (f := fun p : Σ b : B, Fin (w_b b) => p.1) (s := V a) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)).symm
      rw [hcard_eq]
      exact hVcard a

/-- Embedding from a subset `Y'` of the twin right part into the subtype twin part over
`Y = Y'.image Sigma.fst`. -/
private def twinSubtypeEmb {B : Type*} [DecidableEq B] {w_b : B → ℕ}
    (Y' : Finset (Σ b : B, Fin (w_b b))) :
    Y' ↪ (Σ y : (Y'.image Sigma.fst : Finset B), Fin (w_b y.1)) where
  toFun p := ⟨⟨p.1.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩, p.1.2⟩
  inj' := by
    rintro ⟨⟨b₁, i₁⟩, hp₁⟩ ⟨⟨b₂, i₂⟩, hp₂⟩ h
    have hb : b₁ = b₂ := by simpa using congrArg (fun q => q.1.1) h
    subst hb
    cases h
    rfl

/-- **Lemma 6 (`\label{qexp}`, `main.tex:253-260`)**: A bipartite graph `G` with capacity `w_b`
admits nonempty `X ⊆ A`, `Y ⊆ B` with `N(Y) ⊆ X` and a weighted $q$-expansion in `G[X ∪ Y]` iff
its twin graph `twinGraph G w_b` admits nonempty `X ⊆ A`, `Y' ⊆ B'` with `N(Y') ⊆ X` and an
unweighted $q$-expansion in `T_{AB}[X ∪ Y']` (for `q ≥ 1`). -/
theorem exists_weightedQExpansion_pair_iff_twinGraph {A B : Type*} [Fintype A] [Finite B]
    (G : SimpleGraph (A ⊕ B)) (w_b : B → ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (∃ (X : Finset A) (Y : Finset B), X.Nonempty ∧ Y.Nonempty ∧
      leftNeighbors G Y ⊆ X ∧
      ∃ f, IsWeightedQExpansion (bipartiteRestrict G X Y) (fun y => w_b y.1) q f) ↔
    (∃ (X : Finset A) (Y' : Finset (Σ b : B, Fin (w_b b))), X.Nonempty ∧ Y'.Nonempty ∧
      leftNeighbors (twinGraph G w_b) Y' ⊆ X ∧
      HasQExpansion (bipartiteRestrict (twinGraph G w_b) X Y') q) := by
  classical
  have := Fintype.ofFinite B
  constructor
  · rintro ⟨X, Y, hXne, hYne, hclosed, f, hf⟩
    have htwin := (exists_weightedQExpansion_iff_twinGraph_hasQExpansion
      (bipartiteRestrict G X Y) (fun y => w_b y.1) q).mp ⟨f, hf⟩
    obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp htwin
    let liftP : (Σ y : Y, Fin (w_b y.1)) ↪ (Σ b : B, Fin (w_b b)) :=
      ⟨fun p => ⟨p.1.1, p.2⟩, by
        rintro ⟨⟨y₁, hy₁⟩, i₁⟩ ⟨⟨y₂, hy₂⟩, i₂⟩ h
        have hy : y₁ = y₂ := by simpa using congrArg Sigma.fst h
        subst hy
        cases h
        rfl⟩
    let Y' : Finset (Σ b : B, Fin (w_b b)) := Finset.univ.map liftP
    have hY'ne : Y'.Nonempty := by
      obtain ⟨x, hx⟩ := hXne
      have hpos : 0 < (V ⟨x, hx⟩).card := lt_of_lt_of_le hq (hVcard ⟨x, hx⟩)
      obtain ⟨p, _⟩ := Finset.card_pos.mp hpos
      exact ⟨liftP p, Finset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩
    refine ⟨X, Y', hXne, hY'ne, ?_, ?_⟩
    · intro a ha
      obtain ⟨p, hpY', hadj⟩ := mem_leftNeighbors.mp ha
      obtain ⟨p₀, -, rfl⟩ := Finset.mem_map.mp hpY'
      exact hclosed (mem_leftNeighbors.mpr ⟨p₀.1.1, p₀.1.2, hadj⟩)
    · rw [hasQExpansion_iff]
      let embY' : (Σ y : Y, Fin (w_b y.1)) ↪ Y' :=
        ⟨fun p => ⟨liftP p, Finset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩,
          fun p₁ p₂ h => liftP.injective (congrArg Subtype.val h)⟩
      refine ⟨fun x => (V x).map embY', ?_, ?_, ?_⟩
      · intro x p hp
        obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.mp hp
        exact hVadj x p₀ hp₀
      · intro x
        rw [Finset.card_map]
        exact hVcard x
      · intro x₁ x₂ hne
        exact disjoint_map_emb embY' (hVdisj hne)
  · rintro ⟨X, Y', hXne, hY'ne, hclosed', hexp⟩
    let Y : Finset B := Y'.image Sigma.fst
    have hYne : Y.Nonempty := hY'ne.image Sigma.fst
    have hclosed : leftNeighbors G Y ⊆ X := by
      intro a ha
      obtain ⟨b, hbY, hadj⟩ := mem_leftNeighbors.mp ha
      obtain ⟨p, hpY', rfl⟩ := Finset.mem_image.mp hbY
      exact hclosed' (mem_leftNeighbors.mpr ⟨p, hpY', hadj⟩)
    refine ⟨X, Y, hXne, hYne, hclosed, ?_⟩
    rw [exists_weightedQExpansion_iff_twinGraph_hasQExpansion]
    obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hexp
    rw [hasQExpansion_iff]
    refine ⟨fun x => (V x).map (twinSubtypeEmb Y'), ?_, ?_, ?_⟩
    · intro x q hqmem
      obtain ⟨p, hpV, rfl⟩ := Finset.mem_map.mp hqmem
      exact hVadj x p hpV
    · intro x
      rw [Finset.card_map]
      exact hVcard x
    · intro x₁ x₂ hne
      exact disjoint_map_emb (twinSubtypeEmb Y') (hVdisj hne)

/-- **Counterexample to the literal hypothesis $W = \max_{e \in E(G)} f(e)$ in Lemma 7
(`\label{qstrict}`, `main.tex:262-264`)**: On the 5-vertex bipartite graph with
$A = \mathrm{Fin}\,2$, $B = \mathrm{Fin}\,3$, edges $(0,0),(1,0),(0,1),(1,2)$, capacities
$w_b = (2, 1, 1)$, and $q = 2$, the unit allocation $f \equiv 1$ on edges is a weighted
$2$-expansion with $W = \max_{e} f(e) = 1$, yet no unsplitting weighted
$(q - W + 1) = 2$-expansion exists. -/
theorem qstrict_literal_counterexample :
    ∃ (G : SimpleGraph (Fin 2 ⊕ Fin 3)) (w_b : Fin 3 → ℕ) (f : Fin 2 → Fin 3 → ℕ),
      IsWeightedQExpansion G w_b 2 f ∧
      (∀ a b, f a b ≤ 1) ∧
      (∃ a b, f a b = 1) ∧
      ¬ ∃ h : Fin 2 → Fin 3 → ℕ,
        IsUnsplitting h ∧ IsWeightedQExpansion G w_b (2 - 1 + 1) h := by
  let E : Fin 2 → Fin 3 → Prop := fun a b =>
    b = 0 ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
  let G : SimpleGraph (Fin 2 ⊕ Fin 3) := bipartiteOfRel E
  let w_b : Fin 3 → ℕ := ![2, 1, 1]
  let f : Fin 2 → Fin 3 → ℕ := fun a b =>
    if b = 0 ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then 1 else 0
  refine ⟨G, w_b, f, ?_, ?_, ⟨0, 0, by decide⟩, ?_⟩
  · rw [isWeightedQExpansion_iff, isEdgeWeight_iff, satisfiesCapacity_iff, satisfiesDemand_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro a b hna
      fin_cases a <;> fin_cases b <;> simp [G, E, f] at hna ⊢
    · intro b
      fin_cases b <;> decide
    · intro a
      fin_cases a <;> decide
  · intro a b
    fin_cases a <;> fin_cases b <;> decide
  · rintro ⟨h, hunspl, hf⟩
    obtain ⟨hedge, hcap, hdem⟩ := isWeightedQExpansion_iff.mp hf
    have hcap' := satisfiesCapacity_iff.mp hcap
    have hdem' := satisfiesDemand_iff.mp hdem
    have h02 : h 0 2 = 0 := isEdgeWeight_iff.mp hedge 0 2 (by simp [G, E])
    have h11 : h 1 1 = 0 := isEdgeWeight_iff.mp hedge 1 1 (by simp [G, E])
    have hc1 : h 0 1 ≤ 1 := by
      have := hcap' 1
      rw [Fin.sum_univ_two] at this
      simp [w_b] at this
      omega
    have hc2 : h 1 2 ≤ 1 := by
      have := hcap' 2
      rw [Fin.sum_univ_two] at this
      simp [w_b] at this
      omega
    have hd0 : 2 ≤ h 0 0 + h 0 1 + h 0 2 := by
      simpa [Fin.sum_univ_three] using hdem' 0
    have hd1 : 2 ≤ h 1 0 + h 1 1 + h 1 2 := by
      simpa [Fin.sum_univ_three] using hdem' 1
    have h00_pos : 0 < h 0 0 := by omega
    have h10_pos : 0 < h 1 0 := by omega
    have heq : (0 : Fin 2) = 1 := isUnsplitting_iff.mp hunspl 0 0 1 h00_pos h10_pos
    exact Fin.zero_ne_one heq

/-- **Lemma 7 (repaired, `main.tex:262-267`)**: Given a weighted $q$-expansion
`f` on a bipartite graph `G` with nonempty `A` and capacities bounded by `W`
($\forall b, w_b(b) \le W$), there exists an unsplitting $W$-strict weighted $(q - W + 1)$-expansion
in `G` (for `W ≤ q + 1`). -/
theorem exists_wStrict_unsplitting_of_weightedQExpansion {A B : Type*} [Finite A] [Finite B]
    {G : SimpleGraph (A ⊕ B)} {w_b : B → ℕ} {W q : ℕ}
    (hA : Nonempty A) (hW : ∀ b : B, w_b b ≤ W) (hWq : W ≤ q + 1)
    {f : A → B → ℕ} (hf : IsWeightedQExpansion G w_b q f) :
    ∃ h : A → B → ℕ,
      IsUnsplitting h ∧
      IsWStrictWeightedQExpansion G w_b W (q - (W - 1)) h := by
  obtain ⟨r⟩ := hA
  obtain ⟨hedge, hcap, hdem⟩ := isWeightedQExpansion_iff.mp hf
  obtain ⟨h, hh_edge, hh_unspl, hh_cap, hh_dem, hh_r⟩ :=
    exists_unsplitting_allocation hW hedge hcap hdem r
  refine ⟨h, hh_unspl, ?_⟩
  rw [isWStrictWeightedQExpansion_iff, isWeightedQExpansion_iff]
  refine ⟨⟨hh_edge, hh_cap, hh_dem⟩, r, ?_⟩
  have h1 : q - (W - 1) + W - 1 ≤ q := by omega
  exact h1.trans hh_r

/-- **Lemma 7 (strict companion, used in Lemma 11 `\label{pack}`)**: Given a *strict* weighted
$q$-expansion `f` (allocating at least `q + 1` to some `r : A`) with capacities bounded by `W`,
there exists an unsplitting weighted `(q - (W - 1))`-expansion `h` allocating at least `q + 1` to
`r`. -/
theorem exists_strict_unsplitting_of_strictWeightedQExpansion {A B : Type*} [Finite A] [Finite B]
    {G : SimpleGraph (A ⊕ B)} {w_b : B → ℕ} {W q : ℕ}
    (hW : ∀ b : B, w_b b ≤ W)
    {f : A → B → ℕ} (hf : IsStrictWeightedQExpansion G w_b q f) :
    ∃ (h : A → B → ℕ) (r : A),
      IsUnsplitting h ∧
      IsWeightedQExpansion G w_b (q - (W - 1)) h ∧
      q + 1 ≤ ∑ᶠ b : B, h r b := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨hwe, r, hr_gt⟩ := isStrictWeightedQExpansion_iff.mp hf
  obtain ⟨hedge, hcap, hdem⟩ := isWeightedQExpansion_iff.mp hwe
  let w_a : A → ℕ := fun a => if a = r then q + 1 else q
  have hdem_wa : SatisfiesDemand w_a f := by
    rw [satisfiesDemand_iff]
    intro a
    by_cases har : a = r
    · subst har
      simp only [w_a, ↓reduceIte]
      rw [finsum_eq_sum_of_fintype] at hr_gt
      omega
    · simp only [w_a, har, ↓reduceIte]
      exact satisfiesDemand_iff.mp hdem a
  obtain ⟨h, hh_edge, hh_unspl, hh_cap, hh_dem, hh_r⟩ :=
    exists_unsplitting_allocation hW hedge hcap hdem_wa r
  refine ⟨h, r, hh_unspl, ?_, ?_⟩
  · rw [isWeightedQExpansion_iff]
    refine ⟨hh_edge, hh_cap, ?_⟩
    rw [satisfiesDemand_iff]
    intro a
    have hda := satisfiesDemand_iff.mp hh_dem a
    have hle : q - (W - 1) ≤ w_a a - (W - 1) := by
      simp only [w_a]
      split_ifs <;> omega
    exact hle.trans hda
  · simpa [w_a] using hh_r

/-- **Lemma 8 (Weighted Expansion Lemma, `main.tex:269-277`)**: Let
`q, W ≥ 1`, let `G` be a bipartite graph on `A ⊕ B` with `A` nonempty, no isolated vertices in `B`,
and capacities `w_b : B → {1, ..., W}` satisfying `(q + W - 1) * |A| ≤ ∑ b, w_b b`. Then there
exist nonempty `X ⊆ A` and `Y ⊆ B` with `N(Y) ⊆ X` and an unsplitting $W$-strict weighted
$q$-expansion of `X` into `Y`. -/
theorem weighted_expansion_lemma {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph (A ⊕ B)) {q W : ℕ} (hq : 1 ≤ q) (hWpos : 1 ≤ W)
    (hA : Nonempty A) (w_b : B → ℕ)
    (hw_range : ∀ b : B, 1 ≤ w_b b ∧ w_b b ≤ W)
    (hsum : (q + W - 1) * Fintype.card A ≤ ∑ b : B, w_b b)
    (hnoiso : NoRightIsolated G) :
    ∃ (X : Finset A) (Y : Finset B),
      X.Nonempty ∧ Y.Nonempty ∧
      leftNeighbors G Y ⊆ X ∧
      ∃ h : X → Y → ℕ,
        IsUnsplitting h ∧
        IsWStrictWeightedQExpansion (bipartiteRestrict G X Y) (fun y => w_b y.1) W q h := by
  classical
  let q' := q + W - 1
  have hq' : 1 ≤ q' := by omega
  have hcardB' : q' * Fintype.card A ≤ Fintype.card (Σ b : B, Fin (w_b b)) := by
    simpa [q', Fintype.card_sigma] using hsum
  have hnoiso' : NoRightIsolated (twinGraph G w_b) := by
    rw [noRightIsolated_iff]
    rintro ⟨b, i⟩
    obtain ⟨a, hadj⟩ := noRightIsolated_iff.mp hnoiso b
    exact ⟨a, hadj⟩
  obtain ⟨X, Y', hXne, hY'ne, hclosed', hexp'⟩ :=
    expansion_lemma (twinGraph G w_b) hq' hA hcardB' hnoiso'
  let Y : Finset B := Y'.image Sigma.fst
  have hYne : Y.Nonempty := hY'ne.image Sigma.fst
  have hclosed : leftNeighbors G Y ⊆ X := by
    intro a ha
    obtain ⟨b, hbY, hadj⟩ := mem_leftNeighbors.mp ha
    obtain ⟨p, hpY', rfl⟩ := Finset.mem_image.mp hbY
    exact hclosed' (mem_leftNeighbors.mpr ⟨p, hpY', hadj⟩)
  have hf_ex : ∃ f, IsWeightedQExpansion (bipartiteRestrict G X Y) (fun y => w_b y.1) q' f := by
    rw [exists_weightedQExpansion_iff_twinGraph_hasQExpansion]
    obtain ⟨V, hVadj, hVcard, hVdisj⟩ := hasQExpansion_iff.mp hexp'
    rw [hasQExpansion_iff]
    refine ⟨fun x => (V x).map (twinSubtypeEmb Y'), ?_, ?_, ?_⟩
    · intro x r hr
      obtain ⟨p, hpV, rfl⟩ := Finset.mem_map.mp hr
      exact hVadj x p hpV
    · intro x
      rw [Finset.card_map]
      exact hVcard x
    · intro x₁ x₂ hne
      exact disjoint_map_emb (twinSubtypeEmb Y') (hVdisj hne)
  obtain ⟨f, hf⟩ := hf_ex
  have hXnonempty : Nonempty X := hXne.coe_sort
  obtain ⟨h, hunspl, hstrict⟩ := exists_wStrict_unsplitting_of_weightedQExpansion
    (W := W) (q := q') hXnonempty (fun (y : Y) => (hw_range y.1).2) (by omega) hf
  have hqeq : q' - (W - 1) = q := by omega
  rw [hqeq] at hstrict
  exact ⟨X, Y, hXne, hYne, hclosed, h, hunspl, hstrict⟩

end WeightedExpansion

end Papers.arxiv_1610_04711
