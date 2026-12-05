module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr topology and
   difference sets for some abelian groups", arXiv:1608.01014v5
   (Bohr_and_recurrence_revision2_Nov17.tex), https://arxiv.org/abs/1608.01014. Original paper
   copyright (c) 2016–2017 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.CentralSet.PiecewiseSyndetic
public import PaperLib.Dynamics.Amenable.FolnerDensity
public import Papers.arxiv_1608_01014.BohrCriteria

import PaperLib.Algebra.Group.Pointwise.Set.PiecewiseSyndeticSet
import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Chromatic Intersectivity, Lovász's Kneser Theorem, and Hamming Balls in $\mathbb{F}_2^\omega$

Formalization of chromatic intersectivity (Sections 1.3, 2.2, and 5.5), its equivalence with
piecewise syndetic difference-set intersectivity, partition regularity of piecewise syndeticity,
Bohr density of sets whose translates are all chromatically intersective, Lovász's Kneser graph
theorem (Theorem 4.1), and Lemmas 4.2–4.5 of `Bohr_and_recurrence_revision2_Nov17.tex`.

## Main declarations

- **Chromatic intersectivity and chromatic number (Sections 1.3, 2.2, 5.5)**:
  `Papers.arxiv_1608_01014.IsRChromaticallyIntersective`,
  `Papers.arxiv_1608_01014.IsChromaticallyIntersective`,
  `Papers.arxiv_1608_01014.chromaticNumberSet`,
  `Papers.arxiv_1608_01014.isPiecewiseSyndetic_iff_isAddPiecewiseSyndeticSet`,
  `Papers.arxiv_1608_01014.isPiecewiseSyndetic_of_union`,
  `Papers.arxiv_1608_01014.isChromaticallyIntersective_iff_forall_isPiecewiseSyndetic`,
  `Papers.arxiv_1608_01014.dense_toBohr_of_forall_vadd_isChromaticallyIntersective`.
- **Lovász's Kneser graph theorem and Section 4.1 lemmas**:
  `Papers.arxiv_1608_01014.thm_lovasz`,
  `Papers.arxiv_1608_01014.finCoHammingBall`,
  `Papers.arxiv_1608_01014.lem_poincare`,
  `Papers.arxiv_1608_01014.lem_chromaticBase`,
  `Papers.arxiv_1608_01014.lem_chromaticTranslate`,
  `Papers.arxiv_1608_01014.lem_chromatic_iUnion_hammingBall`,
  `Papers.arxiv_1608_01014.lem_chromatic_vadd_iUnion_shiftedHammingBall`.

## Source correspondence

- Section 1.3, Section 2.2, and Section 5.5: `IsRChromaticallyIntersective`,
  `IsChromaticallyIntersective`, `chromaticNumberSet`,
  `isChromaticallyIntersective_iff_forall_isPiecewiseSyndetic`,
  `dense_toBohr_of_forall_vadd_isChromaticallyIntersective`.
- Theorem 4.1: `thm_lovasz`.
- Lemma 4.2: `lem_poincare`.
- Lemma 4.3: `finCoHammingBall`, `lem_chromaticBase`.
- Lemma 4.4: `lem_chromaticTranslate`.
- Lemma 4.5: `lem_chromatic_iUnion_hammingBall`, `lem_chromatic_vadd_iUnion_shiftedHammingBall`.
-/

@[expose] public section

namespace Papers.arxiv_1608_01014

open Filter Set
open scoped Pointwise Topology

/-! ### Chromatic intersectivity and piecewise syndeticity bridge -/

/-- A subset `S ⊆ G` is **`r`-chromatically intersective** if every covering of `G` by `r` sets
`A 0, ..., A (r - 1)` has a cell `A i` whose difference set `A i - A i` contains a nonzero element
of `S` (Section 2.2). -/
def IsRChromaticallyIntersective {G : Type*} [AddGroup G] (r : ℕ) (S : Set G) : Prop :=
  ∀ A : Fin r → Set G, (⋃ i : Fin r, A i) = Set.univ →
    ∃ i : Fin r, ((A i - A i) ∩ (S \ {0})).Nonempty

lemma isRChromaticallyIntersective_def {G : Type*} [AddGroup G] (r : ℕ) (S : Set G) :
    IsRChromaticallyIntersective r S =
      (∀ A : Fin r → Set G, (⋃ i : Fin r, A i) = Set.univ →
        ∃ i : Fin r, ((A i - A i) ∩ (S \ {0})).Nonempty) := rfl

/-- A subset `S ⊆ G` is **chromatically intersective** if it is `r`-chromatically intersective for
every `r : ℕ` (Section 1.3). -/
def IsChromaticallyIntersective {G : Type*} [AddGroup G] (S : Set G) : Prop :=
  ∀ r : ℕ, IsRChromaticallyIntersective r S

lemma isChromaticallyIntersective_def {G : Type*} [AddGroup G] (S : Set G) :
    IsChromaticallyIntersective S = ∀ r : ℕ, IsRChromaticallyIntersective r S := rfl

/-- Chromatic number $\chi(S)$ of a subset $S \subseteq G$: the greatest $m \in \mathbb{N}$ such
that $S$ is $(m - 1)$-chromatically intersective, or $\infty$ if unbounded (Section 5.5). -/
noncomputable def chromaticNumberSet {G : Type*} [AddGroup G] (S : Set G) : ℕ∞ :=
  ⨆ (r : ℕ) (_ : IsRChromaticallyIntersective r S), ((r + 1 : ℕ) : ℕ∞)

lemma isRChromaticallyIntersective_mono {G : Type*} [AddGroup G] {r : ℕ} {S₁ S₂ : Set G}
    (hsub : S₁ ⊆ S₂) (h : IsRChromaticallyIntersective r S₁) :
    IsRChromaticallyIntersective r S₂ := by
  intro A hcov
  obtain ⟨i, x, hxA, hxS, hx0⟩ := h A hcov
  exact ⟨i, x, hxA, hsub hxS, hx0⟩

lemma isChromaticallyIntersective_mono {G : Type*} [AddGroup G] {S₁ S₂ : Set G}
    (hsub : S₁ ⊆ S₂) (h : IsChromaticallyIntersective S₁) : IsChromaticallyIntersective S₂ :=
  fun r ↦ isRChromaticallyIntersective_mono hsub (h r)

lemma isRChromaticallyIntersective_anti_colors {G : Type*} [AddGroup G] {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) {S : Set G} (h : IsRChromaticallyIntersective r₂ S) :
    IsRChromaticallyIntersective r₁ S := by
  intro A hcov
  let B : Fin r₂ → Set G := fun j ↦ if hj : j.1 < r₁ then A ⟨j.1, hj⟩ else ∅
  have hBcov : (⋃ j : Fin r₂, B j) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
    exact ⟨⟨i.1, lt_of_lt_of_le i.isLt hr⟩, by simp [B, i.isLt, hi]⟩
  obtain ⟨j, x, hxB, hxS⟩ := h B hBcov
  by_cases hj : j.1 < r₁
  · refine ⟨⟨j.1, hj⟩, x, ?_, hxS⟩
    simpa [B, hj] using hxB
  · have hBj : B j = ∅ := by simp [B, hj]
    rw [hBj] at hxB
    simp at hxB

/-- Coloring characterization of `IsRChromaticallyIntersective`. -/
theorem isRChromaticallyIntersective_iff_coloring {G : Type*} [AddGroup G] {r : ℕ} {S : Set G} :
    IsRChromaticallyIntersective r S ↔
      ∀ c : G → Fin r, ∃ x y : G, c x = c y ∧ x - y ∈ S \ {0} := by
  constructor
  · intro h c
    have hcov : (⋃ i : Fin r, c ⁻¹' {i}) = Set.univ := by
      ext g; simp
    obtain ⟨i, d, hd_sub, hd_S⟩ := h (fun i ↦ c ⁻¹' {i}) hcov
    rcases Set.mem_sub.mp hd_sub with ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, y, hx.trans hy.symm, hd_S⟩
  · intro h A hcov
    have hex : ∀ g : G, ∃ i : Fin r, g ∈ A i := fun g ↦
      Set.mem_iUnion.mp (hcov ▸ Set.mem_univ g)
    choose c hc using hex
    obtain ⟨x, y, hxy, hS⟩ := h c
    refine ⟨c x, x - y, Set.mem_sub.mpr ⟨x, hc x, y, hxy ▸ hc y, rfl⟩, hS⟩

/-- Pushing forward `IsRChromaticallyIntersective` along an injective additive homomorphism. -/
theorem isRChromaticallyIntersective_of_injective_hom {H G : Type*} [AddGroup H] [AddGroup G]
    (f : H →+ G) (hf : Function.Injective f) {r : ℕ} {S : Set H}
    (hS : IsRChromaticallyIntersective r S) :
    IsRChromaticallyIntersective r (f '' S) := by
  intro A hcov
  have hcovH : (⋃ i : Fin r, f ⁻¹' A i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (f x))
  obtain ⟨i, d, hd_sub, hdS, hd0⟩ := hS (fun i ↦ f ⁻¹' A i) hcovH
  rcases Set.mem_sub.mp hd_sub with ⟨x, hx, y, hy, rfl⟩
  refine ⟨i, f (x - y), Set.mem_sub.mpr ⟨f x, hx, f y, hy, (map_sub f x y).symm⟩,
    ⟨x - y, hdS, rfl⟩, ?_⟩
  intro h0
  exact hd0 (hf (h0.trans (map_zero f).symm))

/-- Transfer of `IsChromaticallyIntersective` along `AddEquiv` images. -/
theorem isChromaticallyIntersective_image_addEquiv {G H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (S : Set G) :
    IsChromaticallyIntersective (e '' S) ↔ IsChromaticallyIntersective S := by
  constructor
  · intro h r
    have h' := isRChromaticallyIntersective_of_injective_hom e.symm.toAddMonoidHom
      e.symm.injective (h r)
    simpa [Set.image_image] using h'
  · intro h r
    exact isRChromaticallyIntersective_of_injective_hom e.toAddMonoidHom e.injective (h r)

/-- Transfer of `IsChromaticallyIntersective` along `AddEquiv` preimages. -/
theorem isChromaticallyIntersective_preimage_addEquiv {G H : Type*} [AddGroup G]
    [AddGroup H] (e : G ≃+ H) (S : Set H) :
    IsChromaticallyIntersective (e ⁻¹' S) ↔ IsChromaticallyIntersective S := by
  rw [← isChromaticallyIntersective_image_addEquiv e (e ⁻¹' S), e.surjective.image_preimage S]

/-- Bridge equating `AddCommGroup.IsPiecewiseSyndetic` with `Set.IsAddPiecewiseSyndeticSet` in any
abelian group. -/
theorem isPiecewiseSyndetic_iff_isAddPiecewiseSyndeticSet {G : Type*} [AddCommGroup G]
    {S : Set G} :
    AddCommGroup.IsPiecewiseSyndetic S ↔ Set.IsAddPiecewiseSyndeticSet S := by
  rw [AddCommGroup.isPiecewiseSyndetic_iff,
    Set.isAddPiecewiseSyndeticSet_iff_exists_nonempty_finset_add_isAddThickSet]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ ?_
  rw [Set.isAddThickSet_iff_forall_nonempty_finset_add_singleton_subset]
  constructor
  · intro h K _
    obtain ⟨g, hg⟩ := h K
    refine ⟨g, fun x hx ↦ hg ?_⟩
    rcases Set.mem_add.mp hx with ⟨k, hk, z, hz, rfl⟩
    rw [Set.mem_singleton_iff.mp hz]
    exact Set.mem_vadd_set.mpr ⟨k, hk, by simp [vadd_eq_add, add_comm]⟩
  · intro h K
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, by simp⟩
    · obtain ⟨g, hg⟩ := h K hKne
      refine ⟨g, fun x hx ↦ hg ?_⟩
      rcases Set.mem_vadd_set.mp hx with ⟨k, hk, rfl⟩
      exact Set.mem_add.mpr ⟨k, hk, g, Set.mem_singleton g, by simp [vadd_eq_add, add_comm]⟩

/-- Partition regularity of `AddCommGroup.IsPiecewiseSyndetic` for binary unions. -/
theorem isPiecewiseSyndetic_of_union {G : Type*} [AddCommGroup G] {A B : Set G}
    (h : AddCommGroup.IsPiecewiseSyndetic (A ∪ B)) :
    AddCommGroup.IsPiecewiseSyndetic A ∨ AddCommGroup.IsPiecewiseSyndetic B := by
  simp_rw [isPiecewiseSyndetic_iff_isAddPiecewiseSyndeticSet] at h ⊢
  exact h.of_union

/-- Every finite covering of an abelian group has a piecewise syndetic cell. -/
theorem exists_isPiecewiseSyndetic_of_iUnion {G : Type*} [AddCommGroup G] {r : ℕ}
    (A : Fin r → Set G) (hcov : (⋃ i : Fin r, A i) = Set.univ) :
    ∃ i : Fin r, AddCommGroup.IsPiecewiseSyndetic (A i) := by
  have huniv : Set.IsAddPiecewiseSyndeticSet (⋃ i ∈ (Finset.univ : Finset (Fin r)), A i) := by
    simpa [hcov] using (Set.isAddPiecewiseSyndeticSet_univ (S := G))
  obtain ⟨i, _, hi⟩ := huniv.biUnion_finset
  exact ⟨i, isPiecewiseSyndetic_iff_isAddPiecewiseSyndeticSet.mpr hi⟩

/-- **Chromatic intersectivity equivalence (Section 1.3)**: in any abelian group `G`, a subset `S`
is chromatically intersective if and only if `(B - B) ∩ (S \ {0})` is nonempty for every piecewise
syndetic set `B ⊆ G`. -/
theorem isChromaticallyIntersective_iff_forall_isPiecewiseSyndetic {G : Type*} [AddCommGroup G]
    {S : Set G} :
    IsChromaticallyIntersective S ↔
      ∀ B : Set G, AddCommGroup.IsPiecewiseSyndetic B → ((B - B) ∩ (S \ {0})).Nonempty := by
  classical
  constructor
  · intro hS B hB
    by_contra hnone
    rw [Set.not_nonempty_iff_eq_empty] at hnone
    obtain ⟨F, hFne, hthick⟩ := hB
    let _ : TopologicalSpace F := ⊥
    have _ : DiscreteTopology F := ⟨rfl⟩
    have _ : Nonempty F := ⟨⟨hFne.choose, hFne.choose_spec⟩⟩
    have hT_choose : ∀ t : G, t ∈ (F : Set G) + B → ∃ f : F, t - f.1 ∈ B := by
      intro t ht
      rcases Set.mem_add.mp ht with ⟨f, hf, b, hb, rfl⟩
      exact ⟨⟨f, hf⟩, by simpa using hb⟩
    choose cT hcT using hT_choose
    let X : Finset G → Set (G → F) := fun K ↦
      {c : G → F | ∀ x ∈ K, ∀ y ∈ K, c x = c y → x - y ∉ S \ {0}}
    have hX_closed : ∀ K : Finset G, IsClosed (X K) := by
      intro K
      have heq : X K = ⋂ x ∈ K, ⋂ y ∈ K,
          {c : G → F | c x = c y → x - y ∉ S \ {0}} := by
        ext c; simp [X]
      rw [heq]
      refine isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦ ?_
      by_cases hxy : x - y ∈ S \ {0}
      · have hset : {c : G → F | c x = c y → x - y ∉ S \ {0}} =
            (fun c : G → F ↦ (c x, c y)) ⁻¹' {p : F × F | p.1 ≠ p.2} := by
          ext c; simp [hxy]
        rw [hset]
        exact (isClosed_discrete _).preimage ((continuous_apply x).prodMk (continuous_apply y))
      · have hset : {c : G → F | c x = c y → x - y ∉ S \ {0}} = Set.univ := by
          ext c; simp [hxy]
        rw [hset]; exact isClosed_univ
    have hX_ne : ∀ K : Finset G, (X K).Nonempty := by
      intro K
      obtain ⟨g, hg⟩ := hthick K
      let f₀ : F := ⟨hFne.choose, hFne.choose_spec⟩
      refine ⟨fun x ↦ if hx : x ∈ K then cT (g + x) (hg ⟨x, hx, rfl⟩) else f₀, ?_⟩
      intro x hx y hy hceq hmem
      simp only [hx, hy, ↓reduceDIte] at hceq
      let f : F := cT (g + x) (hg ⟨x, hx, rfl⟩)
      have hbx : g + x - f.1 ∈ B := hcT (g + x) (hg ⟨x, hx, rfl⟩)
      have hby : g + y - f.1 ∈ B := by
        simpa [f, hceq] using hcT (g + y) (hg ⟨y, hy, rfl⟩)
      have hdiff : x - y ∈ B - B :=
        Set.mem_sub.mpr ⟨g + x - f.1, hbx, g + y - f.1, hby, by abel⟩
      have hcontra : x - y ∈ (B - B) ∩ (S \ {0}) := ⟨hdiff, hmem⟩
      rw [hnone] at hcontra
      exact hcontra
    have hX_dir : Directed (· ⊇ ·) X := by
      intro K₁ K₂
      refine ⟨K₁ ∪ K₂, ?_, ?_⟩
      · intro c hc x hx y hy
        exact hc x (Finset.mem_union_left K₂ hx) y (Finset.mem_union_left K₂ hy)
      · intro c hc x hx y hy
        exact hc x (Finset.mem_union_right K₁ hx) y (Finset.mem_union_right K₁ hy)
    obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      X hX_dir hX_ne (fun K ↦ (hX_closed K).isCompact) hX_closed
    let e : F ≃ Fin F.card := F.equivFin
    obtain ⟨x, y, hxy, hmem⟩ :=
      isRChromaticallyIntersective_iff_coloring.mp (hS F.card) (fun g ↦ e (c g))
    have hc_xy : c x = c y := e.injective hxy
    have hmem_pair : c ∈ X {x, y} := Set.mem_iInter.mp hc {x, y}
    exact hmem_pair x (by simp) y (by simp) hc_xy hmem
  · intro hall r A hcov
    obtain ⟨i, hi⟩ := exists_isPiecewiseSyndetic_of_iUnion A hcov
    exact ⟨i, hall (A i) hi⟩

/-- **Remark after Theorem 1.7**: if every translate of `S ⊆ G` is chromatically intersective, then
`S` is dense in the Bohr topology of `G`. -/
theorem dense_toBohr_of_forall_vadd_isChromaticallyIntersective {G : Type*} [AddCommGroup G]
    {S : Set G} (hS : ∀ g : G, IsChromaticallyIntersective (g +ᵥ S)) :
    Dense (Bohr.toBohr '' S) := by
  rw [AddCommGroup.dense_toBohr_image_iff]
  intro B hB
  obtain ⟨g, hg⟩ := hB
  have h0 : AddCommGroup.IsBohrNbhdAt (0 : G) ((-g) +ᵥ B) := by
    simpa using hg.vadd_set (-g)
  rw [AddCommGroup.isBohrNbhdAt_iff, map_zero] at h0
  have hsub_mem :
      (fun p : Bohr G × Bohr G ↦ p.1 - p.2) ⁻¹' (Bohr.toBohr '' ((-g) +ᵥ B)) ∈
        𝓝 ((0 : Bohr G), (0 : Bohr G)) := by
    have hcont : ContinuousAt (fun p : Bohr G × Bohr G ↦ p.1 - p.2) (0, 0) :=
      continuous_sub.continuousAt
    exact hcont.preimage_mem_nhds (by simpa using h0)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hsub_mem
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := hsub_mem
  let U : Set G := Bohr.toBohr ⁻¹' (U₁ ∩ U₂)
  have hU_nbhd : AddCommGroup.IsBohrNbhd U := by
    refine ⟨0, ?_⟩
    rw [AddCommGroup.isBohrNbhdAt_iff, map_zero]
    have himg : Bohr.toBohr '' U = U₁ ∩ U₂ := by
      ext x
      simp only [U, Set.mem_image, Set.mem_preimage]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
        fun hx ↦ ⟨Bohr.ofBohr x, by simpa using hx, by simp⟩⟩
    rw [himg]
    exact Filter.inter_mem hU₁ hU₂
  have hUU_sub : U - U ⊆ (-g) +ᵥ B := by
    rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have hpair : (Bohr.toBohr u₁, Bohr.toBohr u₂) ∈ U₁ ×ˢ U₂ := ⟨hu₁.1, hu₂.2⟩
    have hmem : Bohr.toBohr (u₁ - u₂) ∈ Bohr.toBohr '' ((-g) +ᵥ B) := by
      have h' := hUsub hpair
      simpa [map_sub] using h'
    rcases hmem with ⟨z, hz, hz_eq⟩
    have hz_eq' : z = u₁ - u₂ := Bohr.toBohr.injective hz_eq
    change u₁ - u₂ ∈ (-g) +ᵥ B
    rwa [← hz_eq']
  have hU_ps : AddCommGroup.IsPiecewiseSyndetic U := hU_nbhd.isPiecewiseBohr.isPiecewiseSyndetic
  obtain ⟨d, hd_diff, hd_S, _⟩ :=
    (isChromaticallyIntersective_iff_forall_isPiecewiseSyndetic.mp (hS (-g))) U hU_ps
  rcases Set.mem_vadd_set.mp hd_S with ⟨s, hsS, hsd⟩
  have hgs : g + d = s := by
    rw [← hsd, vadd_eq_add]
    abel
  have hd_gB : d ∈ (-g) +ᵥ B := hUU_sub hd_diff
  rcases Set.mem_vadd_set.mp hd_gB with ⟨b, hbB, hbd⟩
  have hsb : s = b := by
    rw [← hgs, ← hbd, vadd_eq_add]
    abel
  exact ⟨s, hsS, hsb ▸ hbB⟩

/-! ### Theorem 4.1: Lovász's Kneser graph theorem -/

/-- **Theorem 4.1 (Lovász)**: let $k, r \in \mathbb{N}$ ($r \ge 1$) and let $E$ be the set of
$r$-element subsets of $\{1, \dots, 2r + k\}$. If $E = \bigcup_{j=1}^k E_j$, then some $E_j$
contains a disjoint pair $e_1, e_2$. -/
theorem thm_lovasz {k r : ℕ} (hr : 1 ≤ r)
    (E : Fin k → Set {s : Finset (Fin (2 * r + k)) // s.card = r})
    (hcov : (⋃ j : Fin k, E j) = Set.univ) :
    ∃ (j : Fin k) (e₁ e₂ : {s : Finset (Fin (2 * r + k)) // s.card = r}),
      e₁ ∈ E j ∧ e₂ ∈ E j ∧ Disjoint e₁.1 e₂.1 := by
  have hex : ∀ e : {s : Finset (Fin (2 * r + k)) // s.card = r}, ∃ j : Fin k, e ∈ E j := fun e ↦
    Set.mem_iUnion.mp (hcov ▸ Set.mem_univ e)
  choose c hc using hex
  have hV : 2 * r ≤ Fintype.card (Fin (2 * r + k)) := by
    rw [Fintype.card_fin]; omega
  have hα : Fintype.card (Fin k) ≤ Fintype.card (Fin (2 * r + k)) - 2 * r + 1 := by
    rw [Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨e₁, e₂, hadj, hceq⟩ :=
    SimpleGraph.exists_monochromatic_edge_kneserGraph (V := Fin (2 * r + k)) hr hV hα c
  exact ⟨c e₁, e₁, e₂, hc e₁, hceq ▸ hc e₂, hadj.2⟩

/-! ### Lemmas 4.2–4.5: Chromatic intersectivity of Hamming balls in $\mathbb{F}_2^n$ and $G_2$ -/

/-- The co-Hamming ball $S_{n, k} = \{x \in \mathbb{F}_2^n : |x| \ge n - k\}$ (Section 2.2 /
Lemma 4.3). -/
def finCoHammingBall (n k : ℕ) : Set (Fin n → ZMod 2) :=
  {x : Fin n → ZMod 2 | n - k ≤ finWeight x}

lemma finCoHammingBall_def (n k : ℕ) :
    finCoHammingBall n k = {x : Fin n → ZMod 2 | n - k ≤ finWeight x} := rfl

@[simp, grind =]
lemma mem_finCoHammingBall_iff {n k : ℕ} {x : Fin n → ZMod 2} :
    x ∈ finCoHammingBall n k ↔ n - k ≤ finWeight x := Iff.rfl

/-- **Lemma 4.2**: for every $n \in \mathbb{N}$, $H_{n, 2} \subseteq \mathbb{F}_2^n$ is
$n$-chromatically intersective. -/
theorem lem_poincare (n : ℕ) :
    IsRChromaticallyIntersective n (finHammingBall 2 n 2) := by
  rw [isRChromaticallyIntersective_iff_coloring]
  intro c
  let E : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x ↦ finWeight x ≤ 1
  have hE_card : n + 1 ≤ E.card := by
    let f : Option (Fin n) → (Fin n → ZMod 2) := fun o ↦
      match o with
      | none => 0
      | some i => Pi.single i (1 : ZMod 2)
    have hf_inj : Function.Injective f := by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j =>
          have h0 := congrFun hab j
          simp [f] at h0
      | some i =>
        cases b with
        | none =>
          have h0 := congrFun hab i
          simp [f] at h0
        | some j =>
          by_contra hne
          have hij : i ≠ j := fun h ↦ hne (congrArg some h)
          have h0 := congrFun hab i
          simp [f, Pi.single_eq_of_ne hij] at h0
    have hsub : (Finset.univ : Finset (Option (Fin n))).image f ⊆ E := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨o, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases o with
      | none => simp [f]
      | some i => exact finWeight_single_le_one i 1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin] at hcard
    exact hcard
  have hlt : (Finset.univ : Finset (Fin n)).card < E.card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨x, hxE, y, hyE, hne, hceq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun _ _ ↦ Finset.mem_univ _)
  have hx1 : finWeight x ≤ 1 := (Finset.mem_filter.mp hxE).2
  have hy1 : finWeight y ≤ 1 := (Finset.mem_filter.mp hyE).2
  refine ⟨x, y, hceq, ?_, sub_ne_zero.mpr hne⟩
  rw [mem_finHammingBall_iff]
  exact (finWeight_sub_le x y).trans (by omega)

/-- Indicator vector in $\mathbb{F}_2^n$ of a subset `s : Finset (Fin n)`. -/
private def finIndicatorTwo {n : ℕ} (s : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i ↦ if i ∈ s then 1 else 0

private lemma finSupport_finIndicatorTwo_sub {n : ℕ} {s t : Finset (Fin n)} (hdisj : Disjoint s t) :
    finSupport (finIndicatorTwo s - finIndicatorTwo t) = s ∪ t := by
  ext i
  simp only [mem_finSupport_iff, Pi.sub_apply, finIndicatorTwo, Finset.mem_union]
  by_cases hs : i ∈ s
  · have ht : i ∉ t := Finset.disjoint_left.mp hdisj hs
    simp [hs, ht]
  · by_cases ht : i ∈ t
    · simp [hs, ht]
    · simp [hs, ht]

/-- **Lemma 4.3**: for $n, k \in \mathbb{N}$ with $1 \le k \le n$, the set
$S_{n, k} = \{x \in \mathbb{F}_2^n : |x| \ge n - k\}$ is $k$-chromatically intersective. -/
theorem lem_chromaticBase {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsRChromaticallyIntersective k (finCoHammingBall n k) := by
  rw [isRChromaticallyIntersective_iff_coloring]
  intro c
  rcases eq_or_lt_of_le hkn with rfl | hlt_kn
  · have hlt : (Finset.univ : Finset (Fin k)).card <
        (Finset.univ : Finset (Fin k → ZMod 2)).card := by
      rw [Finset.card_univ, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact Nat.lt_two_pow_self
    obtain ⟨x, _, y, _, hne, hceq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun _ _ ↦ Finset.mem_univ _)
    exact ⟨x, y, hceq, by simp [mem_finCoHammingBall_iff], sub_ne_zero.mpr hne⟩
  · let r : ℕ := (n - k + 1) / 2
    have hr : 1 ≤ r := by omega
    have h2r_ge : n - k ≤ 2 * r := by omega
    have h2r_le : 2 * r ≤ n := by omega
    have hcard_le : Fintype.card (Fin k) ≤ Fintype.card (Fin n) - 2 * r + 1 := by
      rw [Fintype.card_fin, Fintype.card_fin]; omega
    have hV : 2 * r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact h2r_le
    obtain ⟨s, t, hadj, hceq⟩ := SimpleGraph.exists_monochromatic_edge_kneserGraph (V := Fin n)
      hr hV hcard_le (fun s ↦ c (finIndicatorTwo s.1))
    have hdisj : Disjoint s.1 t.1 := hadj.2
    have hw : finWeight (finIndicatorTwo s.1 - finIndicatorTwo t.1) = 2 * r := by
      rw [finWeight_def, finSupport_finIndicatorTwo_sub hdisj,
        Finset.card_union_of_disjoint hdisj, s.2, t.2, two_mul]
    refine ⟨finIndicatorTwo s.1, finIndicatorTwo t.1, hceq, ?_, ?_⟩
    · rw [mem_finCoHammingBall_iff, hw]; exact h2r_ge
    · intro h0
      rw [h0, finWeight_zero] at hw
      omega

private lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a; decide

private lemma zmod2_eq_zero_of_sub_one_ne_zero (a : ZMod 2) : a - 1 ≠ 0 → a = 0 := by
  revert a; decide

/-- **Lemma 4.4**: for $n, k \in \mathbb{N}$ with $1 \le k \le n$ and any $y \in \mathbb{F}_2^n$,
the translate $y + H_{n, k}$ is $k$-chromatically intersective. -/
theorem lem_chromaticTranslate {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (y : Fin n → ZMod 2) :
    IsRChromaticallyIntersective k (y +ᵥ finHammingBall 2 n k) := by
  let R : Finset (Fin n) := finSupport y
  let m : ℕ := finWeight y
  have hm_card : R.card = m := rfl
  have hm_le_n : m ≤ n := finWeight_le 2 n y
  have hmem_vadd : ∀ x : Fin n → ZMod 2,
      x ∈ y +ᵥ finHammingBall 2 n k ↔ finWeight (x - y) ≤ k := by
    intro x
    constructor
    · rintro ⟨h, hh, rfl⟩
      simpa [vadd_eq_add] using hh
    · intro hle
      exact ⟨x - y, hle, by simp [vadd_eq_add]⟩
  by_cases h1 : k ≤ m
  · let e : Fin m ≃ R := (Fintype.equivFinOfCardEq (by simp [hm_card])).symm
    let ι : (Fin m → ZMod 2) →+ (Fin n → ZMod 2) :=
      { toFun := fun v i ↦ if hi : i ∈ R then v (e.symm ⟨i, hi⟩) else 0
        map_zero' := by ext i; by_cases hi : i ∈ R <;> simp [hi]
        map_add' := fun v w ↦ by ext i; by_cases hi : i ∈ R <;> simp [hi] }
    have hι_inj : Function.Injective ι := by
      intro v w hvw
      funext j
      have hj := congrFun hvw (e j).1
      simpa [ι, (e j).2] using hj
    have hι_sub : ι '' finCoHammingBall m k ⊆ y +ᵥ finHammingBall 2 n k := by
      rintro _ ⟨v, hv, rfl⟩
      rw [hmem_vadd]
      have hsupp : finSupport (ι v - y) =
          (Finset.univ.filter fun j : Fin m ↦ v j = 0).map
            ⟨fun j ↦ (e j).1, fun a b hab ↦ e.injective (Subtype.ext hab)⟩ := by
        ext i
        simp only [mem_finSupport_iff, Pi.sub_apply, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases hi : i ∈ R
        · have hyi : y i = 1 := (zmod2_ne_zero_iff (y i)).mp (mem_finSupport_iff.mp hi)
          have hιi : ι v i = v (e.symm ⟨i, hi⟩) := by simp [ι, hi]
          rw [hιi, hyi]
          constructor
          · intro hne
            have hv0 : v (e.symm ⟨i, hi⟩) = 0 := zmod2_eq_zero_of_sub_one_ne_zero _ hne
            refine ⟨e.symm ⟨i, hi⟩, hv0, ?_⟩
            change (e (e.symm ⟨i, hi⟩)).1 = i
            simp
          · rintro ⟨j, hj0, hje⟩
            have hje' : (e j).1 = i := hje
            have hj_eq : j = e.symm ⟨i, hi⟩ := by
              apply e.injective
              apply Subtype.ext
              simpa using hje'
            rw [← hj_eq, hj0]
            decide
        · have hyi : y i = 0 := by
            by_contra hne
            exact hi (mem_finSupport_iff.mpr hne)
          have hιi : ι v i = 0 := by simp [ι, hi]
          rw [hιi, hyi, sub_self]
          simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
          intro j _ hje
          exact hi (hje ▸ (e j).2)
      have hcard_zero : (Finset.univ.filter fun j : Fin m ↦ v j = 0).card + finWeight v = m := by
        rw [finWeight_def, finSupport_def]
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin m ↦ v j = 0)
            (Finset.univ.filter fun j : Fin m ↦ v j ≠ 0) :=
          Finset.disjoint_filter.mpr fun _ _ h0 hne ↦ hne h0
        have hunion : (Finset.univ.filter fun j : Fin m ↦ v j = 0) ∪
            (Finset.univ.filter fun j : Fin m ↦ v j ≠ 0) = Finset.univ := by
          ext j; simp [em]
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hwt : finWeight (ι v - y) = m - finWeight v := by
        rw [finWeight_def, hsupp, Finset.card_map]
        omega
      rw [mem_finCoHammingBall_iff] at hv
      omega
    exact isRChromaticallyIntersective_mono hι_sub
      (isRChromaticallyIntersective_of_injective_hom ι hι_inj (lem_chromaticBase hk h1))
  · by_cases h2 : m + 1 = k
    · have hex_t : ∃ t : Fin n, t ∉ R := by
        by_contra hnone
        push Not at hnone
        have hR_univ : R = Finset.univ := Finset.eq_univ_iff_forall.mpr hnone
        have hcard : R.card = n := by rw [hR_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨t, htR⟩ := hex_t
      let R' : Finset (Fin n) := insert t R
      have hR'_card : R'.card = k := by
        rw [Finset.card_insert_of_notMem htR, hm_card, h2]
      let FR' : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x ↦ ∀ i ∉ R', x i = 0
      have hFR'_card : FR'.card = 2 ^ k := by
        let e : {x : Fin n → ZMod 2 // x ∈ FR'} ≃ (R' → ZMod 2) :=
          { toFun := fun x i ↦ x.1 i.1
            invFun := fun f ↦ ⟨fun i ↦ if hi : i ∈ R' then f ⟨i, hi⟩ else 0, by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [hi]⟩⟩
            left_inv := fun ⟨x, hx⟩ ↦ by
              apply Subtype.ext; funext i
              by_cases hi : i ∈ R'
              · simp [hi]
              · simp [hi, (Finset.mem_filter.mp hx).2 i hi]
            right_inv := fun f ↦ by
              funext ⟨i, hi⟩; simp [hi] }
        rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
          Fintype.card_coe, hR'_card]
      rw [isRChromaticallyIntersective_iff_coloring]
      intro c
      have hlt : (Finset.univ : Finset (Fin k)).card < FR'.card := by
        rw [Finset.card_univ, Fintype.card_fin, hFR'_card]
        exact Nat.lt_two_pow_self
      obtain ⟨x₁, hx₁, x₂, hx₂, hne, hceq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun _ _ ↦ Finset.mem_univ _)
      refine ⟨x₁, x₂, hceq, ?_, sub_ne_zero.mpr hne⟩
      rw [hmem_vadd, finWeight_def]
      have hsub : finSupport (x₁ - x₂ - y) ⊆ R' := by
        intro i hi
        rw [mem_finSupport_iff] at hi
        by_contra hiR'
        have hx₁0 : x₁ i = 0 := (Finset.mem_filter.mp hx₁).2 i hiR'
        have hx₂0 : x₂ i = 0 := (Finset.mem_filter.mp hx₂).2 i hiR'
        have hiR : i ∉ R := fun h ↦ hiR' (Finset.mem_insert_of_mem h)
        have hy0 : y i = 0 := by
          by_contra hyne; exact hiR (mem_finSupport_iff.mpr hyne)
        exact hi (by simp [hx₁0, hx₂0, hy0])
      exact (Finset.card_le_card hsub).trans_eq hR'_card
    · have hm2 : m + 2 ≤ k := by omega
      have hsub : finHammingBall 2 n 2 ⊆ y +ᵥ finHammingBall 2 n k := by
        intro x hx
        rw [hmem_vadd]
        exact (finWeight_sub_le x y).trans (by rw [mem_finHammingBall_iff] at hx; omega)
      exact isRChromaticallyIntersective_mono hsub
        (isRChromaticallyIntersective_anti_colors hkn (lem_poincare n))

/-- Additive equivalence identifying `gpLevel 2 n` with `Fin (2 ^ n) → ZMod 2` and mapping
`hammingBall 2 n k` onto `finHammingBall 2 (2 ^ n) k`. -/
private def gpLevelTwoEquivFin (n : ℕ) : gpLevel 2 n ≃+ (Fin (2 ^ n) → ZMod 2) where
  toFun g i := gpLevelFinEquiv 2 n g ((cantorPrefixEquivFin n).symm i)
  invFun f := (gpLevelFinEquiv 2 n).symm (fun τ ↦ f (cantorPrefixEquivFin n τ))
  left_inv g := by
    apply (gpLevelFinEquiv 2 n).injective
    funext τ
    simp
  right_inv f := by
    funext i
    simp
  map_add' g₁ g₂ := by
    funext i
    simp

private lemma gpLevelTwoEquivFin_apply (n : ℕ) (g : gpLevel 2 n) (i : Fin (2 ^ n)) :
    gpLevelTwoEquivFin n g i = gpLevelFinEquiv 2 n g ((cantorPrefixEquivFin n).symm i) := rfl

private lemma gpLevelTwoEquivFin_mem_hammingBall_iff {n k : ℕ} (g : gpLevel 2 n) :
    g.1 ∈ hammingBall 2 n k ↔ gpLevelTwoEquivFin n g ∈ finHammingBall 2 (2 ^ n) k := by
  rw [mem_hammingBall_iff, mem_finHammingBall_iff, finWeight_def, cylContent_preimage_ne_eq g.2 0]
  have heq : (finSupport (gpLevelTwoEquivFin n g)).card =
      (Finset.univ.filter fun τ : CantorPrefix n ↦ gpLevelFinEquiv 2 n g τ ≠ 0).card := by
    refine Finset.card_bij (fun i _ ↦ (cantorPrefixEquivFin n).symm i) ?_ ?_ ?_
    · intro i hi
      rw [mem_finSupport_iff, gpLevelTwoEquivFin_apply] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · intro i₁ _ i₂ _ h12; exact (cantorPrefixEquivFin n).symm.injective h12
    · intro τ hτ
      have hτ' : gpLevelFinEquiv 2 n g τ ≠ 0 := (Finset.mem_filter.mp hτ).2
      refine ⟨cantorPrefixEquivFin n τ, ?_, by simp⟩
      rw [mem_finSupport_iff, gpLevelTwoEquivFin_apply, Equiv.symm_apply_apply]
      exact hτ'
  constructor
  · rintro ⟨_, hcnt⟩
    rw [heq]
    convert hcnt using 2
  · intro hwt
    refine ⟨g.2, ?_⟩
    rw [heq] at hwt
    convert hwt using 2

/-- Every translate `g + U(n, k)` (with `g ∈ G_2^{(n)}`, `1 ≤ k ≤ 2^n`) is `k`-chromatically
intersective in `Gp 2`. -/
theorem isRChromaticallyIntersective_vadd_hammingBall {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ 2 ^ n)
    {g : Gp 2} (hg : g ∈ gpLevel 2 n) :
    IsRChromaticallyIntersective k (g +ᵥ hammingBall 2 n k) := by
  let f : (Fin (2 ^ n) → ZMod 2) →+ Gp 2 :=
    (gpLevel 2 n).toAddSubgroup.subtype.comp (gpLevelTwoEquivFin n).symm.toAddMonoidHom
  have hf_inj : Function.Injective f :=
    Subtype.val_injective.comp (gpLevelTwoEquivFin n).symm.injective
  let y : Fin (2 ^ n) → ZMod 2 := gpLevelTwoEquivFin n ⟨g, hg⟩
  have hsub : f '' (y +ᵥ finHammingBall 2 (2 ^ n) k) ⊆ g +ᵥ hammingBall 2 n k := by
    rintro _ ⟨x, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨f u, ?_, ?_⟩
    · exact (gpLevelTwoEquivFin_mem_hammingBall_iff ((gpLevelTwoEquivFin n).symm u)).mpr
        (by simpa using hu)
    · change g + f u = f (y + u)
      rw [map_add]
      congr 1
      change g = ((gpLevelTwoEquivFin n).symm (gpLevelTwoEquivFin n ⟨g, hg⟩)).1
      simp
  exact isRChromaticallyIntersective_mono hsub
    (isRChromaticallyIntersective_of_injective_hom f hf_inj (lem_chromaticTranslate hk hkn y))

/-- **Lemma 4.5 (Part 1)**: if $n_i, k_i \to \infty$ with $k_i \le 2^{n_i}$ (in particular if
$k_i \le n_i$) and $g_i \in G_2^{(n_i)}$ for each $i$, then $\bigcup_i (g_i + U(n_i, k_i))$ is
chromatically intersective in `Gp 2`. -/
theorem lem_chromatic_iUnion_hammingBall {n k : ℕ → ℕ} {g : ℕ → Gp 2}
    (hk : Tendsto k atTop atTop) (hkn : ∀ i, k i ≤ 2 ^ n i) (hg : ∀ i, g i ∈ gpLevel 2 (n i)) :
    IsChromaticallyIntersective (⋃ i : ℕ, g i +ᵥ hammingBall 2 (n i) (k i)) := by
  intro r
  obtain ⟨i, hi⟩ := (hk.eventually (eventually_ge_atTop (max r 1))).exists
  have hri : r ≤ k i := (le_max_left r 1).trans hi
  have h1i : 1 ≤ k i := (le_max_right r 1).trans hi
  exact isRChromaticallyIntersective_mono (Set.subset_iUnion _ i)
    (isRChromaticallyIntersective_anti_colors hri
      (isRChromaticallyIntersective_vadd_hammingBall h1i (hkn i) (hg i)))

/-- **Lemma 4.5 (Part 2)**: if $n_i, k_i \to \infty$ with $k_i \le 2^{n_i}$ (in particular if
$k_i \le n_i$), then every translate of $S = \bigcup_i V(n_i, k_i)$ is chromatically intersective
in `Gp 2`. -/
theorem lem_chromatic_vadd_iUnion_shiftedHammingBall {n k : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop) (hkn : ∀ i, k i ≤ 2 ^ n i)
    (g : Gp 2) :
    IsChromaticallyIntersective (g +ᵥ ⋃ i : ℕ, shiftedHammingBall 2 (n i) (k i)) := by
  obtain ⟨N, hN⟩ := exists_mem_gpLevel g
  intro r
  have hev : ∀ᶠ i in atTop, N ≤ n i ∧ max r 1 ≤ k i :=
    (hn.eventually (eventually_ge_atTop N)).and (hk.eventually (eventually_ge_atTop (max r 1)))
  obtain ⟨i, hni, hki⟩ := hev.exists
  have hri : r ≤ k i := (le_max_left r 1).trans hki
  have h1i : 1 ≤ k i := (le_max_right r 1).trans hki
  have hg1 : g + constOne 2 ∈ gpLevel 2 (n i) :=
    (gpLevel 2 (n i)).add_mem (gpLevel_mono hni hN) (constOne_mem_gpLevel 2 (n i))
  have hsub : (g + constOne 2) +ᵥ hammingBall 2 (n i) (k i) ⊆
      g +ᵥ ⋃ j : ℕ, shiftedHammingBall 2 (n j) (k j) := by
    rintro _ ⟨u, hu, rfl⟩
    refine Set.mem_vadd_set.mpr ⟨u + constOne 2, Set.mem_iUnion.mpr ⟨i, ⟨u, hu, rfl⟩⟩, ?_⟩
    simp only [vadd_eq_add]
    abel
  exact isRChromaticallyIntersective_mono hsub
    (isRChromaticallyIntersective_anti_colors hri
      (isRChromaticallyIntersective_vadd_hammingBall h1i (hkn i) hg1))

end Papers.arxiv_1608_01014
