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

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import PaperLib.Dynamics.Amenable.FolnerDensity
public import Papers.arxiv_1608_01014.ChromaticIntersectivity

import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.MetricSpace.Basic
import PaperLib.Dynamics.Ergodic.FurstenbergCorrespondence

/-!
# Disjoint-Translate Additivity and Dynamical Recurrence Bridges

Formalization of Lemma 1.9 (`lem_additivity`) and the topological and measurable recurrence
definitions and Bergelson–McCutcheon bridges supporting Corollary 1.10 of
`Bohr_and_recurrence_revision2_Nov17.tex`.

## Main declarations

- **Disjoint-translate additivity (Lemma 1.9)**:
  `Papers.arxiv_1608_01014.lem_additivity`.
- **Følner upper Banach density bridge**:
  `Papers.arxiv_1608_01014.addGroup_isFolnerSeq_iff_addCommGroup`,
  `Papers.arxiv_1608_01014.folnerUpperBanachDensity_eq_abelianUpperBanachDensity`.
- **Topological recurrence (Section 1.5, Bergelson–McCutcheon Theorem 2.2)**:
  `Papers.arxiv_1608_01014.IsTopologicalRecurrenceSet`,
  `Papers.arxiv_1608_01014.isTopologicalRecurrenceSet_of_isChromaticallyIntersective`,
  `Papers.arxiv_1608_01014.isChromaticallyIntersective_of_isTopologicalRecurrenceSet`,
  `Papers.arxiv_1608_01014.isTopologicalRecurrenceSet_iff_isChromaticallyIntersective`,
  `Papers.arxiv_1608_01014.metric_recurrence_of_isChromaticallyIntersective`,
  `Papers.arxiv_1608_01014.isTopologicalRecurrenceSet_preimage_addEquiv`.
- **Measurable recurrence (Section 1.5, Bergelson–McCutcheon Theorem 2.6)**:
  `Papers.arxiv_1608_01014.IsMeasurableRecurrenceSet`,
  `Papers.arxiv_1608_01014.not_isMeasurableRecurrenceSet_of_disjoint_sub`,
  `Papers.arxiv_1608_01014.isMeasurableRecurrenceSet_preimage_addEquiv`.

## Source correspondence

- Lemma 1.9 (`\label{lemAdditivity}`): `lem_additivity`.
- Section 1.5 (`\label{sec:Dynamic}`): `IsTopologicalRecurrenceSet`,
  `IsMeasurableRecurrenceSet`, `isTopologicalRecurrenceSet_iff_isChromaticallyIntersective`,
  `not_isMeasurableRecurrenceSet_of_disjoint_sub`.
-/

@[expose] public section

namespace Papers.arxiv_1608_01014

open Filter MeasureTheory Set TopologicalSpace
open scoped Pointwise Topology symmDiff

universe u

/-! ### Lemma 1.9: Upper Banach density of a disjoint translate union -/

private lemma densityTerm_le_one' {G : Type*} (Φ : ℕ → Finset G) (A : Set G) (n : ℕ) :
    ((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ) ≤ 1 := by
  by_cases hcard : (Φ n).card = 0
  · simp [hcard]
  · rw [div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hcard))]
    exact_mod_cast (Set.ncard_coe_finset (Φ n)) ▸
      Set.ncard_le_ncard Set.inter_subset_right (Φ n).finite_toSet

/-- **Lemma 1.9**: if `G` is an abelian group, `g ∈ G`, and `A ⊆ G` is disjoint from `g + A`,
then `d*(A ∪ (g + A)) = 2 * d*(A)`. -/
theorem lem_additivity {G : Type*} [AddCommGroup G] {g : G} {A : Set G}
    (hdisj : Disjoint A (g +ᵥ A)) :
    AddGroup.folnerUpperBanachDensity G (A ∪ (g +ᵥ A)) =
      2 * AddGroup.folnerUpperBanachDensity G A := by
  refine le_antisymm ?_ ?_
  · rw [AddGroup.folnerUpperBanachDensity_def]
    refine Real.sSup_le ?_ (by linarith [AddGroup.folnerUpperBanachDensity_nonneg (G := G) A])
    rintro _ ⟨Φ, hΦ, rfl⟩
    have hle := AddGroup.seqUpperDensity_union_le Φ A (g +ᵥ A)
    have h1 := AddGroup.seqUpperDensity_le_folnerUpperBanachDensity hΦ A
    have h2 := AddGroup.seqUpperDensity_le_folnerUpperBanachDensity hΦ (g +ᵥ A)
    rw [AddGroup.folnerUpperBanachDensity_vadd_set] at h2
    linarith
  · have hhalf : AddGroup.folnerUpperBanachDensity G A ≤
        AddGroup.folnerUpperBanachDensity G (A ∪ (g +ᵥ A)) / 2 := by
      rw [AddGroup.folnerUpperBanachDensity_def]
      refine Real.sSup_le ?_
        (by linarith [AddGroup.folnerUpperBanachDensity_nonneg (G := G) (A ∪ (g +ᵥ A))])
      rintro _ ⟨Φ, hΦ, rfl⟩
      have hseq : 2 * AddGroup.seqUpperDensity Φ A ≤
          AddGroup.seqUpperDensity Φ (A ∪ (g +ᵥ A)) := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have h1 : ∀ᶠ n in atTop,
            (((A ∪ (g +ᵥ A)) ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ) <
              AddGroup.seqUpperDensity Φ (A ∪ (g +ᵥ A)) + ε / 2 :=
          Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε))
            (Filter.isBoundedUnder_of ⟨1, fun n ↦ densityTerm_le_one' Φ (A ∪ (g +ᵥ A)) n⟩)
        have h2 : ∀ᶠ n in atTop,
            ((((-g) +ᵥ (Φ n : Set G)) ∆ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ) < ε / 2 :=
          (hΦ.tendsto_ncard (-g)).eventually (gt_mem_nhds (half_pos hε))
        have hbound_n : ∀ n : ℕ,
            2 * (((A ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ)) ≤
              (((A ∪ (g +ᵥ A)) ∩ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ) +
                ((((-g) +ᵥ (Φ n : Set G)) ∆ (Φ n : Set G)).ncard : ℝ) / ((Φ n).card : ℝ) := by
          intro n
          have hfinΦ : (Φ n : Set G).Finite := (Φ n).finite_toSet
          have hunion_eq :
              ((A ∪ (g +ᵥ A)) ∩ (Φ n : Set G)).ncard =
                (A ∩ (Φ n : Set G)).ncard + ((g +ᵥ A) ∩ (Φ n : Set G)).ncard := by
            rw [Set.union_inter_distrib_right]
            exact Set.ncard_union_eq
              (hdisj.mono Set.inter_subset_left Set.inter_subset_left)
              (hfinΦ.inter_of_right A) (hfinΦ.inter_of_right (g +ᵥ A))
          have hshift_eq :
              ((g +ᵥ A) ∩ (Φ n : Set G)).ncard =
                (A ∩ ((-g) +ᵥ (Φ n : Set G))).ncard := by
            have himg : (fun x : G ↦ (-g) + x) '' ((g +ᵥ A) ∩ (Φ n : Set G)) =
                A ∩ ((-g) +ᵥ (Φ n : Set G)) := by
              ext x
              simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_vadd_set, vadd_eq_add]
              constructor
              · rintro ⟨_, ⟨⟨a, ha, rfl⟩, hyΦ⟩, rfl⟩
                exact ⟨by simpa using ha, ⟨g + a, hyΦ, rfl⟩⟩
              · rintro ⟨hxA, y, hyΦ, rfl⟩
                refine ⟨y, ⟨⟨-g + y, hxA, by abel⟩, hyΦ⟩, rfl⟩
            rw [← himg, Set.ncard_image_of_injective _ (add_right_injective (-g))]
          have hsub : A ∩ (Φ n : Set G) ⊆
              (A ∩ ((-g) +ᵥ (Φ n : Set G))) ∪ (((-g) +ᵥ (Φ n : Set G)) ∆ (Φ n : Set G)) := by
            intro x ⟨hxA, hxΦ⟩
            by_cases hx' : x ∈ (-g) +ᵥ (Φ n : Set G)
            · exact Or.inl ⟨hxA, hx'⟩
            · exact Or.inr (Or.inr ⟨hxΦ, hx'⟩)
          have hfin_sh : ((-g) +ᵥ (Φ n : Set G)).Finite := hfinΦ.image ((-g) +ᵥ ·)
          have hfin_rhs :
              ((A ∩ ((-g) +ᵥ (Φ n : Set G))) ∪ (((-g) +ᵥ (Φ n : Set G)) ∆ (Φ n : Set G))).Finite :=
            (hfin_sh.inter_of_right A).union
              (by rw [symmDiff_def]; exact hfin_sh.sdiff.union hfinΦ.sdiff)
          have hnc_le :
              (A ∩ (Φ n : Set G)).ncard ≤
                ((g +ᵥ A) ∩ (Φ n : Set G)).ncard +
                  (((-g) +ᵥ (Φ n : Set G)) ∆ (Φ n : Set G)).ncard := by
            rw [hshift_eq]
            exact (Set.ncard_le_ncard hsub hfin_rhs).trans (Set.ncard_union_le _ _)
          have h2_nat :
              2 * (A ∩ (Φ n : Set G)).ncard ≤
                ((A ∪ (g +ᵥ A)) ∩ (Φ n : Set G)).ncard +
                  (((-g) +ᵥ (Φ n : Set G)) ∆ (Φ n : Set G)).ncard := by
            omega
          have h2_real :
              2 * ((A ∩ (Φ n : Set G)).ncard : ℝ) ≤
                (((A ∪ (g +ᵥ A)) ∩ (Φ n : Set G)).ncard : ℝ) +
                  ((((-g) +ᵥ (Φ n : Set G)) ∆ (Φ n : Set G)).ncard : ℝ) := by
            exact_mod_cast h2_nat
          have hcard_nn : (0 : ℝ) ≤ ((Φ n).card : ℝ) := Nat.cast_nonneg _
          rw [← mul_div_assoc, ← add_div]
          exact div_le_div_of_nonneg_right h2_real hcard_nn
        have hle_half : AddGroup.seqUpperDensity Φ A ≤
            (AddGroup.seqUpperDensity Φ (A ∪ (g +ᵥ A)) + ε) / 2 := by
          rw [AddGroup.seqUpperDensity_def]
          refine Filter.limsup_le_of_le
            (Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun n ↦ by positivity) ?_
          filter_upwards [h1, h2] with n hn1 hn2
          linarith [hbound_n n]
        linarith
      have hle_ubd := AddGroup.seqUpperDensity_le_folnerUpperBanachDensity hΦ (A ∪ (g +ᵥ A))
      linarith
    linarith

/-! ### Bridge between `AddGroup.folnerUpperBanachDensity` and `AddCommGroup.upperBanachDensity` -/

/-- Equivalence between the symmetric-difference and intersection definitions of Følner sequences
in an additive commutative group. -/
theorem addGroup_isFolnerSeq_iff_addCommGroup {G : Type*} [AddCommGroup G] {Φ : ℕ → Finset G} :
    AddGroup.IsFolnerSeq Φ ↔ AddCommGroup.IsFolnerSeq Φ := by
  classical
  rw [AddGroup.isFolnerSeq_iff, AddCommGroup.isFolnerSeq_iff_card_inter_image]
  refine and_congr_right fun hne ↦ forall_congr' fun g ↦ ?_
  have hrel : ∀ n : ℕ,
      (((g +ᵥ Φ n) ∆ Φ n).card : ℝ) / ((Φ n).card : ℝ) =
        2 * (1 - ((Φ n ∩ (Φ n).image (g + ·)).card : ℝ) / ((Φ n).card : ℝ)) := by
    intro n
    have hvadd_eq : g +ᵥ Φ n = (Φ n).image (g + ·) := by
      ext x
      simp only [Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
    have hcard_eq : (g +ᵥ Φ n).card = (Φ n).card := Finset.card_vadd_finset g (Φ n)
    have hsd : ((g +ᵥ Φ n) ∆ Φ n).card =
        ((g +ᵥ Φ n) \ Φ n).card + (Φ n \ (g +ᵥ Φ n)).card := by
      rw [symmDiff_def]
      exact Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun x h1 h2 ↦
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
    have h1 := Finset.card_sdiff_add_card_inter (g +ᵥ Φ n) (Φ n)
    have h2 := Finset.card_sdiff_add_card_inter (Φ n) (g +ᵥ Φ n)
    have hint_comm : ((g +ᵥ Φ n) ∩ Φ n).card = (Φ n ∩ (g +ᵥ Φ n)).card := by
      rw [Finset.inter_comm]
    have hnat : ((g +ᵥ Φ n) ∆ Φ n).card + 2 * (Φ n ∩ (Φ n).image (g + ·)).card =
        2 * (Φ n).card := by
      rw [← hvadd_eq]
      omega
    have hreal : (((g +ᵥ Φ n) ∆ Φ n).card : ℝ) +
        2 * ((Φ n ∩ (Φ n).image (g + ·)).card : ℝ) = 2 * ((Φ n).card : ℝ) := by
      exact_mod_cast hnat
    have hpos : ((Φ n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne n).card_ne_zero
    field_simp [hpos]
    linarith
  simp_rw [hrel]
  constructor
  · intro h
    have hsub : Tendsto (fun n ↦ 1 - ((Φ n ∩ (Φ n).image (g + ·)).card : ℝ) / ((Φ n).card : ℝ))
        atTop (𝓝 0) := by
      have h' := h.const_mul (1 / 2 : ℝ)
      simpa using h'
    have hfin := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hsub
    simpa using hfin
  · intro h
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simpa using hsub.const_mul (2 : ℝ)

/-- Equality between `AddGroup.folnerUpperBanachDensity` and `AddCommGroup.upperBanachDensity` on
every countable abelian group. -/
theorem folnerUpperBanachDensity_eq_abelianUpperBanachDensity {G : Type*} [AddCommGroup G]
    [Countable G] (A : Set G) :
    AddGroup.folnerUpperBanachDensity G A = AddCommGroup.upperBanachDensity A := by
  refine le_antisymm ?_ ?_
  · rw [AddGroup.folnerUpperBanachDensity_def]
    refine Real.sSup_le ?_ (AddCommGroup.upperBanachDensity_nonneg A)
    rintro _ ⟨Φ, hΦ, rfl⟩
    exact AddCommGroup.folnerUpperDensity_le_upperBanachDensity
      (addGroup_isFolnerSeq_iff_addCommGroup.mp hΦ) A
  · obtain ⟨Φ₀, hΦ₀⟩ := AddCommGroup.exists_isFolnerSeq G
    have : Nonempty {Φ : ℕ → Finset G // AddCommGroup.IsFolnerSeq Φ} := ⟨⟨Φ₀, hΦ₀⟩⟩
    rw [AddCommGroup.upperBanachDensity_def]
    refine ciSup_le fun ⟨Φ, hΦ⟩ ↦ ?_
    exact AddGroup.seqUpperDensity_le_folnerUpperBanachDensity
      (addGroup_isFolnerSeq_iff_addCommGroup.mpr hΦ) A

/-! ### Topological recurrence and Bergelson–McCutcheon Theorem 2.2 -/

/-- A subset `S ⊆ G` of an abelian group is a **set of topological recurrence** if for every minimal
compact Hausdorff continuous `G`-system `(X, G)` and every nonempty open set `U ⊆ X`, there exists
`s ∈ S \ {0}` such that `U ∩ (s +ᵥ ·)⁻¹(U) ≠ ∅`. -/
def IsTopologicalRecurrenceSet {G : Type u} [AddCommGroup G] (S : Set G) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [AddAction G X] [ContinuousConstVAdd G X],
    (∀ x : X, Dense (Set.range (· +ᵥ x : G → X))) →
    ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ s ∈ S, s ≠ 0 ∧ (U ∩ ((s +ᵥ ·) ⁻¹' U)).Nonempty

lemma isTopologicalRecurrenceSet_def {G : Type u} [AddCommGroup G] (S : Set G) :
    IsTopologicalRecurrenceSet S =
      ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
        [AddAction G X] [ContinuousConstVAdd G X],
        (∀ x : X, Dense (Set.range (· +ᵥ x : G → X))) →
        ∀ U : Set X, IsOpen U → U.Nonempty →
          ∃ s ∈ S, s ≠ 0 ∧ (U ∩ ((s +ᵥ ·) ⁻¹' U)).Nonempty := rfl

lemma isTopologicalRecurrenceSet_mono {G : Type u} [AddCommGroup G] {S T : Set G}
    (hST : S ⊆ T) (hS : IsTopologicalRecurrenceSet S) : IsTopologicalRecurrenceSet T := by
  intro X _ _ _ _ _ hmin U hU hUne
  obtain ⟨s, hs, hs0, hne⟩ := hS X hmin U hU hUne
  exact ⟨s, hST hs, hs0, hne⟩

/-- **Bergelson–McCutcheon Theorem 2.2 (`→`)**: every chromatically intersective set is a set of
topological recurrence. -/
theorem isTopologicalRecurrenceSet_of_isChromaticallyIntersective {G : Type u} [AddCommGroup G]
    {S : Set G} (hS : IsChromaticallyIntersective S) :
    IsTopologicalRecurrenceSet S := by
  classical
  intro X _ _ _ _ _ hmin U hU hUne
  have ⟨x₀, _⟩ := hUne
  have hcov : (Set.univ : Set X) ⊆ ⋃ g : G, (g +ᵥ ·) ⁻¹' U := by
    intro x _
    obtain ⟨y, hyU, g, hgx⟩ := (hmin x).inter_open_nonempty U hU hUne
    change g +ᵥ x = y at hgx
    exact Set.mem_iUnion.mpr ⟨g, by rwa [Set.mem_preimage, hgx]⟩
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G ↦ (g +ᵥ ·) ⁻¹' U) (fun g ↦ hU.preimage (continuous_const_vadd g)) hcov
  let e : F ≃ Fin F.card := F.equivFin
  have hchoose : ∀ h : G, ∃ g : F, (g.1 + h) +ᵥ x₀ ∈ U := by
    intro h
    have hmem : h +ᵥ x₀ ∈ ⋃ g ∈ F, (g +ᵥ ·) ⁻¹' U := hFcov (Set.mem_univ _)
    rcases Set.mem_iUnion₂.mp hmem with ⟨g, hgF, hgU⟩
    exact ⟨⟨g, hgF⟩, by rwa [add_vadd]⟩
  choose f hf using hchoose
  obtain ⟨h₁, h₂, hfeq, hsS, hs0⟩ :=
    isRChromaticallyIntersective_iff_coloring.mp (hS F.card) (fun h ↦ e (f h))
  have hf_eq : f h₁ = f h₂ := e.injective hfeq
  refine ⟨h₁ - h₂, hsS, hs0, ((f h₂).1 + h₂) +ᵥ x₀, hf h₂, ?_⟩
  rw [Set.mem_preimage, ← add_vadd]
  have hsum : h₁ - h₂ + ((f h₂).1 + h₂) = (f h₁).1 + h₁ := by rw [hf_eq]; abel
  rw [hsum]
  exact hf h₁

/-- **Bergelson–McCutcheon Theorem 2.2 (`←`)**: every set of topological recurrence is chromatically
intersective. -/
theorem isChromaticallyIntersective_of_isTopologicalRecurrenceSet {G : Type u} [AddCommGroup G]
    {S : Set G} (hS : IsTopologicalRecurrenceSet S) :
    IsChromaticallyIntersective S := by
  classical
  intro r
  rw [isRChromaticallyIntersective_iff_coloring]
  intro c
  let _ : TopologicalSpace (Fin r) := ⊥
  have _ : DiscreteTopology (Fin r) := ⟨rfl⟩
  let _ : AddAction G (G → Fin r) :=
    { vadd := fun g f h ↦ f (h + g)
      zero_vadd := fun f ↦ funext fun h ↦ congrArg f (add_zero h)
      add_vadd := fun g₁ g₂ f ↦ funext fun h ↦ congrArg f (add_assoc h g₁ g₂).symm }
  have _ : ContinuousConstVAdd G (G → Fin r) :=
    ⟨fun g ↦ continuous_pi fun h ↦ continuous_apply (h + g)⟩
  let O : Set (G → Fin r) := closure (Set.range (· +ᵥ c : G → G → Fin r))
  have hO_ne : O.Nonempty := ⟨c, subset_closure ⟨0, zero_vadd G c⟩⟩
  have hO_closed : IsClosed O := isClosed_closure
  have hO_inv : ∀ g : G, MapsTo (g +ᵥ ·) O O := fun g ↦ by
    refine MapsTo.closure ?_ (continuous_const_vadd g)
    rintro _ ⟨h, rfl⟩
    exact ⟨g + h, add_vadd g h c⟩
  let ℱ : Set (Set (G → Fin r)) :=
    {K | K ⊆ O ∧ K.Nonempty ∧ IsClosed K ∧ ∀ g : G, MapsTo (g +ᵥ ·) K K}
  have hO_mem : O ∈ ℱ := ⟨Subset.rfl, hO_ne, hO_closed, hO_inv⟩
  have hzorn : ∀ C ⊆ ℱ, IsChain (· ⊆ ·) C → C.Nonempty → ∃ lb ∈ ℱ, ∀ K ∈ C, lb ⊆ K := by
    intro C hC hchain hCne
    refine ⟨⋂₀ C, ⟨?_, ?_, ?_, ?_⟩, fun K hK ↦ sInter_subset_of_mem hK⟩
    · obtain ⟨K₀, hK₀⟩ := hCne
      exact (sInter_subset_of_mem hK₀).trans (hC hK₀).1
    · have _ : Nonempty C := hCne.to_subtype
      have hdir : DirectedOn (· ⊇ ·) C := by
        intro K₁ hK₁ K₂ hK₂
        rcases hchain.total hK₁ hK₂ with h12 | h21
        · exact ⟨K₁, hK₁, Subset.rfl, h12⟩
        · exact ⟨K₂, hK₂, h21, Subset.rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
        (fun K hK ↦ (hC hK).2.1) (fun K hK ↦ (hC hK).2.2.1.isCompact)
        (fun K hK ↦ (hC hK).2.2.1)
    · exact isClosed_sInter fun K hK ↦ (hC hK).2.2.1
    · intro g x hx K hK
      exact (hC hK).2.2.2 g (hx K hK)
  obtain ⟨M, hMO_sub, hM_min⟩ := zorn_superset_nonempty ℱ hzorn O hO_mem
  have hM_mem : M ∈ ℱ := hM_min.prop
  have _ : CompactSpace M := isCompact_iff_compactSpace.mp hM_mem.2.2.1.isCompact
  let _ : AddAction G M :=
    { vadd := fun g y ↦ ⟨g +ᵥ y.1, hM_mem.2.2.2 g y.2⟩
      zero_vadd := fun y ↦ Subtype.ext (zero_vadd G y.1)
      add_vadd := fun g₁ g₂ y ↦ Subtype.ext (add_vadd g₁ g₂ y.1) }
  have _ : ContinuousConstVAdd G M :=
    ⟨fun g ↦ ((continuous_const_vadd g).comp continuous_subtype_val).subtype_mk fun y ↦
      hM_mem.2.2.2 g y.2⟩
  have hM_minimal : ∀ y : M, Dense (Set.range (· +ᵥ y : G → M)) := by
    intro y
    let K : Set (G → Fin r) := closure (Set.range (· +ᵥ y.1 : G → G → Fin r))
    have hK_sub_M : K ⊆ M := hM_mem.2.2.1.closure_subset_iff.mpr <| by
      rintro _ ⟨g, rfl⟩; exact hM_mem.2.2.2 g y.2
    have hK_mem : K ∈ ℱ := ⟨hK_sub_M.trans hM_mem.1,
      ⟨y.1, subset_closure ⟨0, zero_vadd G y.1⟩⟩, isClosed_closure,
      fun g ↦ MapsTo.closure
        (by rintro _ ⟨h, rfl⟩; exact ⟨g + h, add_vadd g h y.1⟩)
        (continuous_const_vadd g)⟩
    have hK_eq_M : K = M := le_antisymm hK_sub_M (hM_min.eq_of_le hK_mem hK_sub_M ▸ Subset.rfl)
    rw [dense_iff_closure_eq]
    ext z
    simp only [Set.mem_univ, iff_true]
    have hzK : z.1 ∈ K := hK_eq_M.symm ▸ z.2
    rw [mem_closure_iff] at hzK ⊢
    intro U hU hzU
    rw [isOpen_induced_iff] at hU
    rcases hU with ⟨V, hV, rfl⟩
    obtain ⟨w, hwV, g, hgw⟩ := hzK V hV hzU
    change g +ᵥ y.1 = w at hgw
    exact ⟨g +ᵥ y, by change g +ᵥ y.1 ∈ V; rwa [hgw], g, rfl⟩
  obtain ⟨y₀, hy₀M⟩ := hM_mem.2.1
  let U : Set M := ((fun f : G → Fin r ↦ f 0) ∘ Subtype.val) ⁻¹' {y₀ 0}
  have hU_open : IsOpen U :=
    (isOpen_discrete ({y₀ 0} : Set (Fin r))).preimage
      ((continuous_apply (0 : G)).comp continuous_subtype_val)
  have hU_ne : U.Nonempty := ⟨⟨y₀, hy₀M⟩, rfl⟩
  obtain ⟨s, hsS, hs0, ⟨z, hzU, hszU⟩⟩ := hS M hM_minimal U hU_open hU_ne
  have hzs : z.1 s = z.1 0 := by
    have h1 : z.1 0 = y₀ 0 := hzU
    have h2 : (s +ᵥ z.1) 0 = y₀ 0 := hszU
    change z.1 (0 + s) = y₀ 0 at h2
    rw [zero_add] at h2
    rw [h1, h2]
  have hzO : z.1 ∈ O := hM_mem.1 z.2
  let V : Set (G → Fin r) :=
    ((fun f : G → Fin r ↦ f 0) ⁻¹' {z.1 0}) ∩ ((fun f : G → Fin r ↦ f s) ⁻¹' {z.1 s})
  have hV_open : IsOpen V :=
    ((isOpen_discrete ({z.1 0} : Set (Fin r))).preimage (continuous_apply 0)).inter
      ((isOpen_discrete ({z.1 s} : Set (Fin r))).preimage (continuous_apply s))
  obtain ⟨_, ⟨hV0, hVs⟩, g, rfl⟩ := mem_closure_iff.mp hzO V hV_open ⟨rfl, rfl⟩
  have hcg : c g = c (s + g) := by
    have h0 : c (0 + g) = z.1 0 := hV0
    have hs' : c (s + g) = z.1 s := hVs
    rw [zero_add] at h0
    rw [h0, ← hzs, ← hs']
  exact ⟨s + g, g, hcg.symm, by simpa using hsS, by simpa using hs0⟩

/-- **Bergelson–McCutcheon Theorem 2.2**: in any abelian group `G`, a subset `S ⊆ G` is a set of
topological recurrence if and only if it is chromatically intersective. -/
theorem isTopologicalRecurrenceSet_iff_isChromaticallyIntersective {G : Type u} [AddCommGroup G]
    {S : Set G} :
    IsTopologicalRecurrenceSet S ↔ IsChromaticallyIntersective S :=
  ⟨isChromaticallyIntersective_of_isTopologicalRecurrenceSet,
    isTopologicalRecurrenceSet_of_isChromaticallyIntersective⟩

/-- Compact-metric $\varepsilon$-recurrence formulation: if `S ⊆ G` is chromatically intersective,
then for every compact nonempty metric continuous `G`-system `(X, G)` and `ε > 0`, there exist
`x ∈ X` and `s ∈ S \ {0}` with `dist (s +ᵥ x) x < ε`. -/
theorem metric_recurrence_of_isChromaticallyIntersective {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : IsChromaticallyIntersective S) (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [AddAction G X] [ContinuousConstVAdd G X] {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X, ∃ s ∈ S, s ≠ 0 ∧ dist (s +ᵥ x) x < ε := by
  classical
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (ε / 2) := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (ε / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
  let e : F ≃ Fin F.card := F.equivFin
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hchoose : ∀ h : G, ∃ y : F, h +ᵥ x₀ ∈ Metric.ball y.1 (ε / 2) := by
    intro h
    rcases Set.mem_iUnion₂.mp (hFcov (Set.mem_univ (h +ᵥ x₀))) with ⟨y, hyF, hyb⟩
    exact ⟨⟨y, hyF⟩, hyb⟩
  choose f hf using hchoose
  obtain ⟨h₁, h₂, hfeq, hsS, hs0⟩ :=
    isRChromaticallyIntersective_iff_coloring.mp (hS F.card) (fun h ↦ e (f h))
  have hf_eq : f h₁ = f h₂ := e.injective hfeq
  refine ⟨h₂ +ᵥ x₀, h₁ - h₂, hsS, hs0, ?_⟩
  have h1 : (h₁ - h₂) +ᵥ (h₂ +ᵥ x₀) = h₁ +ᵥ x₀ := by rw [← add_vadd, sub_add_cancel]
  rw [h1]
  have hd1 : dist (h₁ +ᵥ x₀) (f h₂).1 < ε / 2 := hf_eq ▸ Metric.mem_ball.mp (hf h₁)
  have hd2 : dist (f h₂).1 (h₂ +ᵥ x₀) < ε / 2 := by
    rw [dist_comm]; exact Metric.mem_ball.mp (hf h₂)
  linarith [dist_triangle (h₁ +ᵥ x₀) (f h₂).1 (h₂ +ᵥ x₀)]

/-- Additive group isomorphisms preserve sets of topological recurrence. -/
theorem isTopologicalRecurrenceSet_preimage_addEquiv {G H : Type u} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) (S : Set H) :
    IsTopologicalRecurrenceSet (e ⁻¹' S) ↔ IsTopologicalRecurrenceSet S := by
  simp_rw [isTopologicalRecurrenceSet_iff_isChromaticallyIntersective]
  exact isChromaticallyIntersective_preimage_addEquiv e S

/-! ### Measurable recurrence and Furstenberg correspondence bridge -/

/-- A subset `S ⊆ G` of an abelian group is a **set of measurable recurrence** if for every
measure-preserving `G`-action on a probability space `(X, μ)` and every measurable set `E ⊆ X`
with `0 < μ E`, there exists `s ∈ S \ {0}` such that `0 < μ (E ∩ (s +ᵥ ·)⁻¹(E))`. -/
def IsMeasurableRecurrenceSet {G : Type u} [AddCommGroup G] (S : Set G) : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X], (∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ) →
    ∀ E : Set X, MeasurableSet E → 0 < μ E →
      ∃ s ∈ S, s ≠ 0 ∧ 0 < μ (E ∩ ((s +ᵥ ·) ⁻¹' E))

lemma isMeasurableRecurrenceSet_def {G : Type u} [AddCommGroup G] (S : Set G) :
    IsMeasurableRecurrenceSet S =
      ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        [AddAction G X], (∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ) →
        ∀ E : Set X, MeasurableSet E → 0 < μ E →
          ∃ s ∈ S, s ≠ 0 ∧ 0 < μ (E ∩ ((s +ᵥ ·) ⁻¹' E)) := rfl

lemma isMeasurableRecurrenceSet_mono {G : Type u} [AddCommGroup G] {S T : Set G}
    (hST : S ⊆ T) (hS : IsMeasurableRecurrenceSet S) : IsMeasurableRecurrenceSet T := by
  intro X _ μ _ _ hmp E hEm hEpos
  obtain ⟨s, hs, hs0, hpos⟩ := hS X μ hmp E hEm hEpos
  exact ⟨s, hST hs, hs0, hpos⟩

/-- **Furstenberg correspondence / Bergelson–McCutcheon Theorem 2.6 bridge**: if `A ⊆ G` has
positive upper Banach density in a countable abelian group `G` and `(A - A) ∩ (S \ {0}) = ∅`, then
`S` is not a set of measurable recurrence. -/
theorem not_isMeasurableRecurrenceSet_of_disjoint_sub {G : Type u} [AddCommGroup G] [Countable G]
    {A S : Set G} (hA : 0 < AddGroup.folnerUpperBanachDensity G A)
    (hdisj : Disjoint (A - A) (S \ {0})) :
    ¬ IsMeasurableRecurrenceSet S := by
  intro hrec
  rw [folnerUpperBanachDensity_eq_abelianUpperBanachDensity] at hA
  obtain ⟨X, mX, cX, msX, bX, aX, cvX, μ, E, Ψ, a, hprob, herg, hE, hμE, _, hgen, hA_eq⟩ :=
    MeasureTheory.exists_ergodic_clopen_generic_correspondence_of_upperBanachDensity_pos G hA
  have _ : MeasurableConstVAdd G X := ⟨fun g ↦ (continuous_const_vadd g).measurable⟩
  have hmp : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ :=
    (MeasureTheory.isFamilyErgodic_vadd_iff.mpr herg).1
  obtain ⟨s, hsS, hs0, hpos⟩ := hrec X μ hmp E hE.isOpen.measurableSet hμE
  let K : Set X := E ∩ ((s +ᵥ ·) ⁻¹' E)
  have hK_clopen : IsClopen K := hE.inter (hE.preimage (continuous_const_vadd s))
  have hret_empty : {γ : G | γ +ᵥ a ∈ K} = ∅ := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hγE, hsγE⟩
    have hγA : γ ∈ A := by rw [hA_eq]; exact hγE
    have hsγA : s + γ ∈ A := by
      rw [hA_eq]
      change (s + γ) +ᵥ a ∈ E
      rwa [add_vadd]
    have hs_diff : s ∈ A - A := Set.mem_sub.mpr ⟨s + γ, hsγA, γ, hγA, add_sub_cancel_right s γ⟩
    exact Set.disjoint_left.mp hdisj hs_diff ⟨hsS, hs0⟩
  have hlim_zero :
      Tendsto (fun N ↦ AddCommGroup.folnerRelDensity (Ψ N) {γ : G | γ +ᵥ a ∈ K})
        atTop (𝓝 (0 : ℝ)) := by
    simp_rw [hret_empty, AddCommGroup.folnerRelDensity_empty]
    exact tendsto_const_nhds
  have hlim_μ :
      Tendsto (fun N ↦ AddCommGroup.folnerRelDensity (Ψ N) {γ : G | γ +ᵥ a ∈ K})
        atTop (𝓝 (μ.real K)) :=
    hgen.tendsto_folnerRelDensity_isClopen hK_clopen
  have hreal_zero : μ.real K = 0 := tendsto_nhds_unique hlim_μ hlim_zero
  have hμK_zero : μ K = 0 := by
    have hne : μ K ≠ ⊤ := measure_ne_top μ K
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal_zero
    exact hreal_zero.resolve_right hne
  exact hpos.ne' hμK_zero

/-- Additive group isomorphisms preserve sets of measurable recurrence. -/
theorem isMeasurableRecurrenceSet_preimage_addEquiv {G H : Type u} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) (S : Set H) :
    IsMeasurableRecurrenceSet (e ⁻¹' S) ↔ IsMeasurableRecurrenceSet S := by
  constructor
  · intro hG X _ μ _ actH hmp E hEm hEpos
    let actG : AddAction G X :=
      { vadd := fun g x ↦ e g +ᵥ x
        zero_vadd := fun x ↦ by change e 0 +ᵥ x = x; rw [map_zero, zero_vadd]
        add_vadd := fun g₁ g₂ x ↦ by
          change e (g₁ + g₂) +ᵥ x = e g₁ +ᵥ (e g₂ +ᵥ x); rw [map_add, add_vadd] }
    have hmpG : ∀ g : G, MeasurePreserving (actG.vadd g) μ μ := fun g ↦ hmp (e g)
    obtain ⟨g, hgS, hg0, hpos⟩ := @hG X _ μ _ actG hmpG E hEm hEpos
    exact ⟨e g, hgS, fun h ↦ hg0 (e.injective (by simpa using h)), hpos⟩
  · intro hH X _ μ _ actG hmp E hEm hEpos
    let actH : AddAction H X :=
      { vadd := fun h x ↦ e.symm h +ᵥ x
        zero_vadd := fun x ↦ by change e.symm 0 +ᵥ x = x; rw [map_zero, zero_vadd]
        add_vadd := fun h₁ h₂ x ↦ by
          change e.symm (h₁ + h₂) +ᵥ x = e.symm h₁ +ᵥ (e.symm h₂ +ᵥ x); rw [map_add, add_vadd] }
    have hmpH : ∀ h : H, MeasurePreserving (actH.vadd h) μ μ := fun h ↦ hmp (e.symm h)
    obtain ⟨h, hhS, hh0, hpos⟩ := @hH X _ μ _ actH hmpH E hEm hEpos
    refine ⟨e.symm h, ?_, fun h0 ↦ hh0 (e.symm.injective (by simpa using h0)), hpos⟩
    simpa [Set.mem_preimage] using hhS

end Papers.arxiv_1608_01014
