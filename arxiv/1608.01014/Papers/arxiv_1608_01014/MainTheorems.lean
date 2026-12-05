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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import PaperLib.Dynamics.Amenable.FolnerDensity
public import Papers.arxiv_1608_01014.BiasDensity
public import Papers.arxiv_1608_01014.DynamicalRecurrence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperLib.Dynamics.Amenable.BogoliubovFolner
import Papers.arxiv_1608_01014.BohrCriteria

/-!
# Main Theorems, Counterexamples, and Open Questions on Difference Sets and Sumsets

Formalization of Section 1 (Question 1.1, Theorem 1.2, Theorem 1.4, Lemma 1.5, Question 1.6 and
negative answers to all three parts, Theorem 1.7, Theorem 1.8, Corollary 1.10), Section 4.3,
Section 5.4, and Section 5.5 (Questions 5.16 and 5.17) of
`Bohr_and_recurrence_revision2_Nov17.tex`.

## Main declarations

- **Density threshold $\delta_p$ and open questions (Questions 1.1, 1.6, 5.16, 5.17)**:
  `Papers.arxiv_1608_01014.deltaP`, `Papers.arxiv_1608_01014.QuestionRuzsa`,
  `Papers.arxiv_1608_01014.QuestionIsrPart1`, `Papers.arxiv_1608_01014.QuestionIsrPart2`,
  `Papers.arxiv_1608_01014.QuestionIsrPart3`,
  `Papers.arxiv_1608_01014.QuestionChromaticNumber`,
  `Papers.arxiv_1608_01014.QuestionHereditaryPart1`,
  `Papers.arxiv_1608_01014.QuestionHereditaryPart2`,
  `Papers.arxiv_1608_01014.QuestionHereditaryPart3`.
- **Context results (Section 1.2 and Bergelson–Glasscock finite-window hitting)**:
  `Papers.arxiv_1608_01014.bogoliubov_folner`,
  `Papers.arxiv_1608_01014.density_in_finite_sets`.
- **Headline $p = 2$ theorems (Theorems 1.2 and 1.7, Section 4.3)**:
  `Papers.arxiv_1608_01014.thm_main`, `Papers.arxiv_1608_01014.thm_main_directSum`,
  `Papers.arxiv_1608_01014.thm_pwSynd`, `Papers.arxiv_1608_01014.thm_pwSynd_directSum`,
  `Papers.arxiv_1608_01014.not_questionIsrPart1_of_equiv_gp2`,
  `Papers.arxiv_1608_01014.not_questionIsrPart1`.
- **Headline general-prime theorems (Theorem 1.4, Lemma 1.5, Theorem 1.8, Section 5.4)**:
  `Papers.arxiv_1608_01014.oddResidues`,
  `Papers.arxiv_1608_01014.thm_oddp`, `Papers.arxiv_1608_01014.thm_oddp_directSum`,
  `Papers.arxiv_1608_01014.lem_overCritical`,
  `Papers.arxiv_1608_01014.lem_overCritical_directSum`,
  `Papers.arxiv_1608_01014.thm_anyPrime_part1`, `Papers.arxiv_1608_01014.thm_anyPrime_part2`,
  `Papers.arxiv_1608_01014.thm_anyPrime`, `Papers.arxiv_1608_01014.thm_anyPrime_directSum`,
  `Papers.arxiv_1608_01014.thm_pwBohr`, `Papers.arxiv_1608_01014.thm_pwBohr_odd`,
  `Papers.arxiv_1608_01014.thm_pwBohr_directSum`,
  `Papers.arxiv_1608_01014.thm_pwBohr_odd_directSum`,
  `Papers.arxiv_1608_01014.not_questionIsrPart2_at_gp`,
  `Papers.arxiv_1608_01014.not_questionIsrPart2`,
  `Papers.arxiv_1608_01014.not_questionIsrPart3_at_gp`,
  `Papers.arxiv_1608_01014.not_questionIsrPart3`.
- **Dynamical recurrence corollary (Corollary 1.10)**:
  `Papers.arxiv_1608_01014.cor_dynamical_part1`,
  `Papers.arxiv_1608_01014.cor_dynamical_part2`,
  `Papers.arxiv_1608_01014.cor_dynamical`,
  `Papers.arxiv_1608_01014.cor_dynamical_directSum`.
- **Concrete specializations on `p = 2` and `p = 3`**:
  `Papers.arxiv_1608_01014.thm_main_witness`, `Papers.arxiv_1608_01014.thm_pwSynd_witness`,
  `Papers.arxiv_1608_01014.thm_anyPrime_two_witness`,
  `Papers.arxiv_1608_01014.thm_anyPrime_three_witness`,
  `Papers.arxiv_1608_01014.thm_pwBohr_two_witness`,
  `Papers.arxiv_1608_01014.thm_pwBohr_three_witness`,
  `Papers.arxiv_1608_01014.cor_dynamical_witness`.

## Source correspondence

- Question 1.1: `QuestionRuzsa`.
- Theorem 1.2 & Section 4.3: `thm_main`, `thm_main_directSum`.
- Theorem 1.4 & Section 5.4: `thm_oddp`, `thm_oddp_directSum`, `thm_anyPrime`,
  `thm_anyPrime_directSum`.
- Lemma 1.5: `lem_overCritical`, `lem_overCritical_directSum`, `thm_anyPrime_part2`.
- Question 1.6: `QuestionIsrPart1`–`Part3`, `not_questionIsrPart1`–`Part3`.
- Theorem 1.7 & Section 4.3: `thm_pwSynd`, `thm_pwSynd_directSum`.
- Theorem 1.8 & Section 5.4: `thm_pwBohr`, `thm_pwBohr_odd`, `thm_pwBohr_directSum`,
  `thm_pwBohr_odd_directSum`.
- Corollary 1.10: `cor_dynamical`, `cor_dynamical_directSum`.
- Questions 5.16 and 5.17: `QuestionChromaticNumber`, `QuestionHereditaryPart1`–`Part3`.
-/

@[expose] public section

namespace Papers.arxiv_1608_01014

open Filter MeasureTheory Set TopologicalSpace
open scoped Pointwise Topology

/-! ### Density threshold $\delta_p$, open questions, and background results -/

/-- Critical upper Banach density threshold $\delta_p$: $\frac{1}{2}$ when $p = 2$, and
$\frac{1}{2} - \frac{1}{2p}$ when $p \neq 2$. -/
noncomputable def deltaP (p : ℕ) : ℝ :=
  if p = 2 then 1 / 2 else 1 / 2 - 1 / (2 * (p : ℝ))

lemma deltaP_def (p : ℕ) :
    deltaP p = if p = 2 then 1 / 2 else 1 / 2 - 1 / (2 * (p : ℝ)) := rfl

@[simp]
lemma deltaP_two : deltaP 2 = 1 / 2 := ite_eq_left rfl

lemma deltaP_of_ne_two {p : ℕ} (hp : p ≠ 2) : deltaP p = 1 / 2 - 1 / (2 * (p : ℝ)) :=
  ite_eq_right hp

lemma deltaP_three : deltaP 3 = 1 / 3 := by
  rw [deltaP_of_ne_two (by decide)]
  norm_num

private lemma deltaP_lt_one (p : ℕ) [Fact p.Prime] : deltaP p < 1 := by
  by_cases hp : p = 2
  · subst hp; rw [deltaP_two]; norm_num
  · rw [deltaP_of_ne_two hp]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hpos : (0 : ℝ) < 1 / (2 * (p : ℝ)) := by positivity
    linarith

private lemma deltaP_ge_one_third (p : ℕ) [Fact p.Prime] : (1 / 3 : ℝ) ≤ deltaP p := by
  have hp_prime : p.Prime := Fact.out
  rcases hp_prime.eq_two_or_odd with rfl | hodd
  · rw [deltaP_two]; norm_num
  · have hp_ne2 : p ≠ 2 := by intro h2; subst h2; norm_num at hodd
    have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by
      have hp_ge2 : 2 ≤ p := hp_prime.two_le
      exact_mod_cast (by omega : 3 ≤ p)
    rw [deltaP_of_ne_two hp_ne2]
    have hinv : 1 / (2 * (p : ℝ)) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

private lemma half_sub_inv_le_deltaP (p : ℕ) [Fact p.Prime] :
    (1 / 2 : ℝ) - 1 / (2 * (p : ℝ)) ≤ deltaP p := by
  by_cases hp : p = 2
  · subst hp; rw [deltaP_two]; norm_num
  · rw [deltaP_of_ne_two hp]

/-- **Question 1.1**: for every subset `A ⊆ ℤ` with positive sequential upper Banach density,
must `A - A` contain a Bohr neighborhood in `ℤ`? -/
def QuestionRuzsa : Prop :=
  ∀ A : Set ℤ, 0 < AddGroup.folnerUpperBanachDensity ℤ A → AddCommGroup.IsBohrNbhd (A - A)

lemma QuestionRuzsa_def :
    QuestionRuzsa ↔
      ∀ A : Set ℤ, 0 < AddGroup.folnerUpperBanachDensity ℤ A → AddCommGroup.IsBohrNbhd (A - A) :=
  Iff.rfl

/-- **Question 1.6 Part (1)**: for every countable abelian group `G` and subsets `A, S ⊆ G`,
if the closure of `S` in `BohrCompactification G` has positive normalized Haar measure and `A`
has positive sequential upper Banach density, must `S + A` be piecewise syndetic? -/
def QuestionIsrPart1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Countable G]
    [MeasurableSpace (AddCommGroup.BohrCompactification G)]
    [BorelSpace (AddCommGroup.BohrCompactification G)]
    (A S : Set G),
    0 < Measure.addHaarMeasure (⊤ : PositiveCompacts (AddCommGroup.BohrCompactification G))
      (closure (AddCommGroup.bohrCompactificationHom G '' S)) →
    0 < AddGroup.folnerUpperBanachDensity G A →
    AddCommGroup.IsPiecewiseSyndetic (A + S)

lemma QuestionIsrPart1_def :
    QuestionIsrPart1 ↔
      ∀ (G : Type) [AddCommGroup G] [Countable G]
        [MeasurableSpace (AddCommGroup.BohrCompactification G)]
        [BorelSpace (AddCommGroup.BohrCompactification G)]
        (A S : Set G),
        0 < Measure.addHaarMeasure (⊤ : PositiveCompacts (AddCommGroup.BohrCompactification G))
          (closure (AddCommGroup.bohrCompactificationHom G '' S)) →
        0 < AddGroup.folnerUpperBanachDensity G A →
        AddCommGroup.IsPiecewiseSyndetic (A + S) :=
  Iff.rfl

/-- **Question 1.6 Part (2)**: for every countable abelian group `G` and subsets `A, S ⊆ G`,
if the closure of `S` in `BohrCompactification G` has positive normalized Haar measure and `A`
has positive sequential upper Banach density, must `S + A` be piecewise Bohr? -/
def QuestionIsrPart2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Countable G]
    [MeasurableSpace (AddCommGroup.BohrCompactification G)]
    [BorelSpace (AddCommGroup.BohrCompactification G)]
    (A S : Set G),
    0 < Measure.addHaarMeasure (⊤ : PositiveCompacts (AddCommGroup.BohrCompactification G))
      (closure (AddCommGroup.bohrCompactificationHom G '' S)) →
    0 < AddGroup.folnerUpperBanachDensity G A →
    AddCommGroup.IsPiecewiseBohr (A + S)

lemma QuestionIsrPart2_def :
    QuestionIsrPart2 ↔
      ∀ (G : Type) [AddCommGroup G] [Countable G]
        [MeasurableSpace (AddCommGroup.BohrCompactification G)]
        [BorelSpace (AddCommGroup.BohrCompactification G)]
        (A S : Set G),
        0 < Measure.addHaarMeasure (⊤ : PositiveCompacts (AddCommGroup.BohrCompactification G))
          (closure (AddCommGroup.bohrCompactificationHom G '' S)) →
        0 < AddGroup.folnerUpperBanachDensity G A →
        AddCommGroup.IsPiecewiseBohr (A + S) :=
  Iff.rfl

/-- **Question 1.6 Part (3)**: for every countable abelian group `G` and subsets `A, S ⊆ G`,
if `S` is dense in `Bohr G` and `A` has positive sequential upper Banach density, must `S + A`
have sequential upper Banach density `1`? -/
def QuestionIsrPart3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Countable G] (A S : Set G),
    Dense (Bohr.toBohr '' S) →
    0 < AddGroup.folnerUpperBanachDensity G A →
    AddGroup.folnerUpperBanachDensity G (A + S) = 1

lemma QuestionIsrPart3_def :
    QuestionIsrPart3 ↔
      ∀ (G : Type) [AddCommGroup G] [Countable G] (A S : Set G),
        Dense (Bohr.toBohr '' S) →
        0 < AddGroup.folnerUpperBanachDensity G A →
        AddGroup.folnerUpperBanachDensity G (A + S) = 1 :=
  Iff.rfl

/-- Bogoliouboff–Følner difference-set theorem (Section 1.2 background): for any countable
abelian group `G` and `A ⊆ G` with `0 < folnerUpperBanachDensity G A`, `(1)` `A - A` contains
`B \ Z` for some Bohr neighborhood `B` of `0` and density-`0` set `Z`, and `(2)`
`(A - A) - (A - A)` is a Bohr neighborhood of `0`. -/
theorem bogoliubov_folner {G : Type*} [AddCommGroup G] [Countable G] {A : Set G}
    (hA : 0 < AddGroup.folnerUpperBanachDensity G A) :
    (∃ B Z : Set G, AddCommGroup.IsBohrNbhdAt 0 B ∧
      AddGroup.folnerUpperBanachDensity G Z = 0 ∧ B \ Z ⊆ A - A) ∧
    AddCommGroup.IsBohrNbhdAt 0 ((A - A) - (A - A)) :=
  ⟨PaperLib.AddCommGroup.bogoliubov_folner_part1 hA,
   PaperLib.AddCommGroup.bogoliubov_folner_part2 hA⟩

/-- Finite-window hitting lemma (Bergelson–Glasscock, used in Lemma 1.5): for every countable
abelian group `G`, finite window `F : Finset G`, and subset `A ⊆ G`, there exists `g : G` such
that `folnerUpperBanachDensity G A * F.card ≤ ((A - {g}) ∩ F).ncard`. -/
theorem density_in_finite_sets {G : Type*} [AddCommGroup G] [Countable G] (F : Finset G)
    (A : Set G) :
    ∃ g : G, AddGroup.folnerUpperBanachDensity G A * (F.card : ℝ) ≤
      (((A - ({g} : Set G)) ∩ (F : Set G)).ncard : ℝ) :=
  AddCommGroup.exists_sub_inter_finset_card_ge_mul_folnerUpperBanachDensity F A

/-! ### Helper lemmas for transferring sets across additive equivalences -/

private lemma addEquiv_preimage_add {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (A B : Set H) :
    e ⁻¹' A + e ⁻¹' B = e ⁻¹' (A + B) := by
  ext z
  simp only [Set.mem_add, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨e x, hx, e y, hy, (map_add e x y).symm⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨e.symm a, ?_, e.symm b, ?_, ?_⟩
    · rw [e.apply_symm_apply]; exact ha
    · rw [e.apply_symm_apply]; exact hb
    · apply e.injective
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply, hab]

private lemma addEquiv_preimage_sub {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (A B : Set H) :
    e ⁻¹' A - e ⁻¹' B = e ⁻¹' (A - B) := by
  ext z
  simp only [Set.mem_sub, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨e x, hx, e y, hy, (map_sub e x y).symm⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨e.symm a, ?_, e.symm b, ?_, ?_⟩
    · rw [e.apply_symm_apply]; exact ha
    · rw [e.apply_symm_apply]; exact hb
    · apply e.injective
      rw [map_sub, e.apply_symm_apply, e.apply_symm_apply, hab]

private lemma addEquiv_isPiecewiseSyndetic_preimage {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) (S : Set H) :
    AddCommGroup.IsPiecewiseSyndetic (e ⁻¹' S) ↔ AddCommGroup.IsPiecewiseSyndetic S := by
  classical
  constructor
  · rintro ⟨F, hFne, hthick⟩
    refine ⟨F.image e, hFne.image e, fun K ↦ ?_⟩
    obtain ⟨g, hg⟩ := hthick (K.image e.symm)
    refine ⟨e g, fun y hy ↦ ?_⟩
    rcases Set.mem_vadd_set.mp hy with ⟨k, hk, rfl⟩
    have hmem : g +ᵥ e.symm k ∈ (F : Set G) + e ⁻¹' S :=
      hg (Set.mem_vadd_set.mpr ⟨e.symm k, Finset.mem_image.mpr ⟨k, hk, rfl⟩, rfl⟩)
    rcases Set.mem_add.mp hmem with ⟨f, hf, s, hs, hfs⟩
    refine Set.mem_add.mpr ⟨e f, Finset.mem_image.mpr ⟨f, hf, rfl⟩, e s, hs, ?_⟩
    rw [← map_add, hfs, vadd_eq_add, map_add, e.apply_symm_apply, vadd_eq_add]
  · rintro ⟨F, hFne, hthick⟩
    refine ⟨F.image e.symm, hFne.image e.symm, fun K ↦ ?_⟩
    obtain ⟨h, hh⟩ := hthick (K.image e)
    refine ⟨e.symm h, fun x hx ↦ ?_⟩
    rcases Set.mem_vadd_set.mp hx with ⟨k, hk, rfl⟩
    have hmem : h +ᵥ e k ∈ (F : Set H) + S :=
      hh (Set.mem_vadd_set.mpr ⟨e k, Finset.mem_image.mpr ⟨k, hk, rfl⟩, rfl⟩)
    rcases Set.mem_add.mp hmem with ⟨f, hf, s, hs, hfs⟩
    refine Set.mem_add.mpr ⟨e.symm f, Finset.mem_image.mpr ⟨f, hf, rfl⟩, e.symm s, ?_, ?_⟩
    · simpa [Set.mem_preimage] using hs
    · rw [← map_add, hfs, vadd_eq_add, map_add, e.symm_apply_apply, vadd_eq_add]

private lemma addEquiv_dense_toBohr_preimage {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {S : Set H} (hS : Dense (Bohr.toBohr '' S)) :
    Dense (Bohr.toBohr '' (e ⁻¹' S)) := by
  rw [AddCommGroup.dense_toBohr_image_iff]
  intro B hB
  obtain ⟨s, hsS, hsB⟩ :=
    (AddCommGroup.dense_toBohr_image_iff S).mp hS (e '' B) ((e.isBohrNbhd_image B).mpr hB)
  rcases hsB with ⟨b, hbB, hbe⟩
  exact ⟨b, by rw [Set.mem_preimage, hbe]; exact hsS, hbB⟩

/-! ### Section 4.3: $p = 2$ $(C, F)$ construction (Theorems 1.2 and 1.7) -/

private lemma limsup_ge_of_subseq_gt {p : ℕ} [Fact p.Prime] {A : Set (Gp p)} {n : ℕ → ℕ}
    (hn : StrictMono n) {c : ℝ}
    (hge : ∀ l, 1 ≤ l →
      c < ((A ∩ (gpLevel p (n l) : Set (Gp p))).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n l))) :
    c ≤ AddGroup.folnerUpperBanachDensity (Gp p) A := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hbdd : Filter.atTop.IsBoundedUnder (· ≤ ·)
      (fun t ↦ (((A ∩ (gpLevel p t : Set (Gp p))).ncard : ℝ) / ((p : ℝ) ^ (2 ^ t)))) := by
    refine Filter.isBoundedUnder_of ⟨1, fun t ↦ ?_⟩
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (2 ^ t) := pow_pos hp_pos _
    rw [div_le_one hpow_pos]
    have hfin_t : (gpLevel p t : Set (Gp p)).Finite := finite_gpLevel p t
    have hc := Set.ncard_le_ncard (Set.inter_subset_right : A ∩ _ ⊆ _) hfin_t
    have hgp : (gpLevel p t : Set (Gp p)).ncard = p ^ (2 ^ t) := by
      rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, natCard_gpLevel]
    rw [hgp] at hc
    exact_mod_cast hc
  have hlim_ge : c ≤ Filter.limsup
      (fun t ↦ (((A ∩ (gpLevel p t : Set (Gp p))).ncard : ℝ) / ((p : ℝ) ^ (2 ^ t))))
      Filter.atTop := by
    refine Filter.le_limsup_of_le hbdd fun b hb ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    have hN1 : N ≤ n (N + 1) := (hn.id_le (N + 1)).trans' (Nat.le_succ N)
    exact (hge (N + 1) (Nat.succ_pos N)).le.trans (hN (n (N + 1)) hN1)
  exact hlim_ge.trans (limsup_inter_gpLevel_le_folnerUpperBanachDensity p A)

/-- Core Section 4.3 construction in `Gp 2`: for every `ε > 0`, produces sets `A, T ⊆ Gp 2` and
`S = constOne 2 +ᵥ T` such that `1 / 2 - ε < d*(A)`, every translate `g +ᵥ S` is chromatically
intersective, `A` is disjoint from `constOne 2 +ᵥ A`, `(A - A) ∩ S = ∅`, and
`((A + T) - (A + T)) ∩ S = ∅`. -/
private lemma exists_sets_p2_obstruction {ε : ℝ} (hε : 0 < ε) :
    ∃ A T S : Set (Gp 2),
      S = constOne 2 +ᵥ T ∧
      (1 / 2 : ℝ) - ε < AddGroup.folnerUpperBanachDensity (Gp 2) A ∧
      (∀ g : Gp 2, IsChromaticallyIntersective (g +ᵥ S)) ∧
      Disjoint A (constOne 2 +ᵥ A) ∧
      Disjoint (A - A) S ∧
      Disjoint ((A + T) - (A + T)) S := by
  obtain ⟨n, hn0, hn_strict, hmargin, hge_n, hdens⟩ :=
    exists_scaleSeq_C2 (ε := ε / 2) (half_pos hε)
  let Aseq : ℕ → Set (Gp 2) := fun l ↦ sumIterC2 n (fun i ↦ 3 * i) l
  let A'seq : ℕ → Set (Gp 2) := fun l ↦ sumIterC2 n (fun i ↦ 2 * i) l
  let A''seq : ℕ → Set (Gp 2) := fun l ↦ sumIterC2 n (fun i ↦ i) l
  let A : Set (Gp 2) := ⋃ l : ℕ, Aseq (l + 1)
  let A' : Set (Gp 2) := ⋃ l : ℕ, A'seq (l + 1)
  let A'' : Set (Gp 2) := ⋃ l : ℕ, A''seq (l + 1)
  let T : Set (Gp 2) := ⋃ j : ℕ, hammingBall 2 (n (j + 1)) (j + 1)
  let S : Set (Gp 2) := constOne 2 +ᵥ T
  have hmono_A : ∀ {l₁ l₂}, l₁ ≤ l₂ → Aseq l₁ ⊆ Aseq l₂ := fun h ↦
    sumIterC2_mono_level hmargin h
  have hmono_A' : ∀ {l₁ l₂}, l₁ ≤ l₂ → A'seq l₁ ⊆ A'seq l₂ := fun h ↦
    sumIterC2_mono_level (fun l ↦ le_trans (by omega) (hmargin l)) h
  have hmono_A'' : ∀ {l₁ l₂}, l₁ ≤ l₂ → A''seq l₁ ⊆ A''seq l₂ := fun h ↦
    sumIterC2_mono_level (fun l ↦ le_trans (by omega) (hmargin l)) h
  have hA_sub_A' : A ⊆ A' := Set.iUnion_mono fun l ↦
    sumIterC2_anti_radius (fun i _ ↦ by omega) (l + 1)
  have hAT_sub : A + T ⊆ A' := by
    rintro _ ⟨a, ha, u, hu, rfl⟩
    rcases Set.mem_iUnion.mp ha with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hu with ⟨j, hj⟩
    let r : ℕ := max l j + 1
    have ha_r : a ∈ Aseq r := hmono_A (Nat.succ_le_succ (le_max_left l j)) hl
    have hadd_sub := sumIterC2_add_hammingBall_subset hn_strict.monotone
      (k := fun i ↦ 3 * i) (k' := fun i ↦ i) (fun i _ ↦ by omega)
      (l := r) (j := j + 1) (Nat.succ_pos j) (Nat.succ_le_succ (le_max_right l j))
    have hmem : a + u ∈ A'seq r := by
      have hsub := hadd_sub (Set.mem_add.mpr ⟨a, ha_r, u, hj, rfl⟩)
      have hfn : (fun i ↦ 3 * i - i) = fun i ↦ 2 * i := funext fun i ↦ by omega
      rwa [hfn] at hsub
    exact Set.mem_iUnion.mpr ⟨max l j, hmem⟩
  have hA'T_sub : A' + T ⊆ A'' := by
    rintro _ ⟨a, ha, u, hu, rfl⟩
    rcases Set.mem_iUnion.mp ha with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hu with ⟨j, hj⟩
    let r : ℕ := max l j + 1
    have ha_r : a ∈ A'seq r := hmono_A' (Nat.succ_le_succ (le_max_left l j)) hl
    have hadd_sub := sumIterC2_add_hammingBall_subset hn_strict.monotone
      (k := fun i ↦ 2 * i) (k' := fun i ↦ i) (fun i _ ↦ by omega)
      (l := r) (j := j + 1) (Nat.succ_pos j) (Nat.succ_le_succ (le_max_right l j))
    have hmem : a + u ∈ A''seq r := by
      have hsub := hadd_sub (Set.mem_add.mpr ⟨a, ha_r, u, hj, rfl⟩)
      have hfn : (fun i ↦ 2 * i - i) = fun i ↦ i := funext fun i ↦ by omega
      rwa [hfn] at hsub
    exact Set.mem_iUnion.mpr ⟨max l j, hmem⟩
  have hdisj_1A'_A : Disjoint (constOne 2 +ᵥ A') A := by
    rw [Set.disjoint_left]
    rintro _ ⟨a', ha', rfl⟩ ha
    rcases Set.mem_iUnion.mp ha' with ⟨l₁, hl₁⟩
    rcases Set.mem_iUnion.mp ha with ⟨l₂, hl₂⟩
    let r : ℕ := max l₁ l₂ + 1
    have h1 : a' ∈ A'seq r := hmono_A' (Nat.succ_le_succ (le_max_left l₁ l₂)) hl₁
    have h2 : constOne 2 +ᵥ a' ∈ Aseq r := hmono_A (Nat.succ_le_succ (le_max_right l₁ l₂)) hl₂
    exact Set.disjoint_left.mp
      (lem_cShift hn0 hn_strict.monotone (l := r) (Nat.succ_pos _)
        (fun i hi _ ↦ ⟨by omega, by omega⟩))
      (Set.mem_vadd_set.mpr ⟨a', h1, rfl⟩) h2
  have hdisj_1A''_A' : Disjoint (constOne 2 +ᵥ A'') A' := by
    rw [Set.disjoint_left]
    rintro _ ⟨a'', ha'', rfl⟩ ha'
    rcases Set.mem_iUnion.mp ha'' with ⟨l₁, hl₁⟩
    rcases Set.mem_iUnion.mp ha' with ⟨l₂, hl₂⟩
    let r : ℕ := max l₁ l₂ + 1
    have h1 : a'' ∈ A''seq r := hmono_A'' (Nat.succ_le_succ (le_max_left l₁ l₂)) hl₁
    have h2 : constOne 2 +ᵥ a'' ∈ A'seq r :=
      hmono_A' (Nat.succ_le_succ (le_max_right l₁ l₂)) hl₂
    exact Set.disjoint_left.mp
      (lem_cShift hn0 hn_strict.monotone (l := r) (Nat.succ_pos _)
        (fun i hi _ ↦ ⟨by omega, by omega⟩))
      (Set.mem_vadd_set.mpr ⟨a'', h1, rfl⟩) h2
  have hAS_disj : Disjoint (A + S) A := by
    refine hdisj_1A'_A.mono_left ?_
    rintro _ ⟨a, ha, _, ⟨u, hu, rfl⟩, rfl⟩
    refine Set.mem_vadd_set.mpr ⟨a + u, hAT_sub (Set.mem_add.mpr ⟨a, ha, u, hu, rfl⟩), ?_⟩
    simp only [vadd_eq_add]; abel
  have hdiff_disj : Disjoint (A - A) S := by
    rw [Set.disjoint_left]
    intro s hs_diff hs_S
    rcases Set.mem_sub.mp hs_diff with ⟨a₁, ha₁, a₂, ha₂, ha_eq⟩
    exact Set.disjoint_left.mp hAS_disj
      (Set.mem_add.mpr ⟨a₂, ha₂, s, hs_S, by rw [← ha_eq]; abel⟩) ha₁
  have hAT_S_disj : Disjoint ((A + T) + S) (A + T) := by
    refine hdisj_1A''_A'.mono ?_ hAT_sub
    rintro _ ⟨x, hx, _, ⟨u, hu, rfl⟩, rfl⟩
    refine Set.mem_vadd_set.mpr ⟨x + u, hA'T_sub (Set.mem_add.mpr ⟨x, hAT_sub hx, u, hu, rfl⟩), ?_⟩
    simp only [vadd_eq_add]; abel
  have hAT_diff_disj : Disjoint ((A + T) - (A + T)) S := by
    rw [Set.disjoint_left]
    intro s hs_diff hs_S
    rcases Set.mem_sub.mp hs_diff with ⟨x₁, hx₁, x₂, hx₂, hx_eq⟩
    exact Set.disjoint_left.mp hAT_S_disj
      (Set.mem_add.mpr ⟨x₂, hx₂, s, hs_S, by rw [← hx_eq]; abel⟩) hx₁
  have hA_1A_disj : Disjoint A (constOne 2 +ᵥ A) :=
    (hdisj_1A'_A.mono_left fun _ h ↦ by
      rcases h with ⟨a, ha, rfl⟩; exact ⟨a, hA_sub_A' ha, rfl⟩).symm
  have hS_eq : S = ⋃ j : ℕ, shiftedHammingBall 2 (n (j + 1)) (j + 1) := by
    ext x
    simp only [S, T, Set.mem_vadd_set, Set.mem_iUnion, shiftedHammingBall_def, vadd_eq_add]
    exact ⟨by rintro ⟨u, ⟨j, hj⟩, rfl⟩; exact ⟨j, u, hj, add_comm _ _⟩,
      by rintro ⟨j, u, hj, rfl⟩; exact ⟨u, ⟨j, hj⟩, add_comm _ _⟩⟩
  have hS_chrom : ∀ g : Gp 2, IsChromaticallyIntersective (g +ᵥ S) := by
    intro g
    rw [hS_eq]
    exact lem_chromatic_vadd_iUnion_shiftedHammingBall
      (n := fun j ↦ n (j + 1)) (k := fun j ↦ j + 1)
      (hn_strict.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
      (tendsto_add_atTop_nat 1)
      (fun j ↦ (hge_n j).trans (Nat.lt_two_pow_self.le)) g
  have hA_dens : (1 / 2 : ℝ) - ε < AddGroup.folnerUpperBanachDensity (Gp 2) A := by
    have hge : (1 / 2 : ℝ) - ε / 2 ≤ AddGroup.folnerUpperBanachDensity (Gp 2) A := by
      refine limsup_ge_of_subseq_gt hn_strict fun l hl ↦ ?_
      have hsub : Aseq l ⊆ A ∩ (gpLevel 2 (n l) : Set (Gp 2)) := by
        refine Set.subset_inter ?_ (sumIterC2_subset_gpLevel hn_strict.monotone l)
        intro x hx
        cases l with
        | zero => omega
        | succ l => exact Set.mem_iUnion.mpr ⟨l, hx⟩
      have hle := Set.ncard_le_ncard hsub ((finite_gpLevel 2 (n l)).subset Set.inter_subset_right)
      have hdiv : ((Aseq l).ncard : ℝ) / ((2 : ℝ) ^ (2 ^ n l)) ≤
          ((A ∩ (gpLevel 2 (n l) : Set (Gp 2))).ncard : ℝ) / ((2 : ℝ) ^ (2 ^ n l)) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
      exact (hdens l hl).trans_le hdiv
    linarith
  exact ⟨A, T, S, rfl, hA_dens, hS_chrom, hA_1A_disj, hdiff_disj, hAT_diff_disj⟩

/-- **Theorem 1.2 (in `Gp 2`)**: for every `c < 1 / 2`, there exists `A ⊆ Gp 2` with
`c < d*(A)` such that `A - A` contains no translate `g + (B - B)` with `B` piecewise syndetic,
and consequently `A - A` does not contain a Bohr neighborhood. -/
theorem thm_main {c : ℝ} (hc : c < 1 / 2) :
    ∃ A : Set (Gp 2),
      c < AddGroup.folnerUpperBanachDensity (Gp 2) A ∧
      (∀ B : Set (Gp 2), ∀ g : Gp 2,
        AddCommGroup.IsPiecewiseSyndetic B → ¬ g +ᵥ (B - B) ⊆ A - A) ∧
      ¬ AddCommGroup.IsBohrNbhd (A - A) := by
  obtain ⟨A, _, S, _, hdens, hS_chrom, _, hdiff_disj, _⟩ :=
    exists_sets_p2_obstruction (ε := 1 / 2 - c) (by linarith)
  refine ⟨A, by linarith, ?_, ?_⟩
  · intro B g hB hsub
    obtain ⟨d, hd_diff, hd_S, _⟩ :=
      (isChromaticallyIntersective_iff_forall_isPiecewiseSyndetic.mp (hS_chrom (-g))) B hB
    rcases Set.mem_vadd_set.mp hd_S with ⟨s, hsS, hsd⟩
    have hgs : g +ᵥ d = s := by rw [← hsd, vadd_eq_add, vadd_eq_add]; abel
    have hs_mem : s ∈ A - A := hsub (hgs ▸ Set.mem_vadd_set.mpr ⟨d, hd_diff, rfl⟩)
    exact Set.disjoint_left.mp hdiff_disj hs_mem hsS
  · exact not_isBohrNbhd_of_disjoint_bohrDense
      (dense_toBohr_of_forall_vadd_isChromaticallyIntersective hS_chrom) hdiff_disj

/-- **Theorem 1.2 (on `GpDirectSum 2`)**: for every `c < 1 / 2`, there exists `A ⊆ F_2^ω` with
`c < d*(A)` such that `A - A` contains no translate `g + (B - B)` with `B` piecewise syndetic,
and consequently `A - A` does not contain a Bohr neighborhood. -/
theorem thm_main_directSum {c : ℝ} (hc : c < 1 / 2) :
    ∃ A : Set (GpDirectSum 2),
      c < AddGroup.folnerUpperBanachDensity (GpDirectSum 2) A ∧
      (∀ B : Set (GpDirectSum 2), ∀ g : GpDirectSum 2,
        AddCommGroup.IsPiecewiseSyndetic B → ¬ g +ᵥ (B - B) ⊆ A - A) ∧
      ¬ AddCommGroup.IsBohrNbhd (A - A) := by
  let e : GpDirectSum 2 ≃+ Gp 2 := gpDirectSumAddEquivGp 2
  obtain ⟨A, hdens, hno_ps, hno_bohr⟩ := thm_main hc
  refine ⟨e ⁻¹' A, ?_, ?_, ?_⟩
  · rwa [e.folnerUpperBanachDensity_preimage A]
  · intro B g hB hsub
    have hBe : AddCommGroup.IsPiecewiseSyndetic (e '' B) := by
      have hpre : e ⁻¹' (e '' B) = B := e.injective.preimage_image B
      exact (addEquiv_isPiecewiseSyndetic_preimage e (e '' B)).mp (hpre.symm ▸ hB)
    refine hno_ps (e '' B) (e g) hBe ?_
    rintro _ ⟨_, ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, rfl⟩, rfl⟩
    have hmem : g +ᵥ (b₁ - b₂) ∈ e ⁻¹' A - e ⁻¹' A :=
      hsub (Set.mem_vadd_set.mpr ⟨b₁ - b₂, Set.mem_sub.mpr ⟨b₁, hb₁, b₂, hb₂, rfl⟩, rfl⟩)
    rw [addEquiv_preimage_sub] at hmem
    simpa [Set.mem_preimage, vadd_eq_add, map_add, map_sub] using hmem
  · rw [addEquiv_preimage_sub, e.isBohrNbhd_preimage]
    exact hno_bohr

/-- **Theorem 1.7 (in `Gp 2`)**: for every `ε > 0`, there exist `S, A ⊆ Gp 2` such that
`1 - ε < d*(A)`, every translate of `S` is chromatically intersective, and `S + A` is not
piecewise syndetic. -/
theorem thm_pwSynd {ε : ℝ} (hε : 0 < ε) :
    ∃ S A : Set (Gp 2),
      1 - ε < AddGroup.folnerUpperBanachDensity (Gp 2) A ∧
      (∀ g : Gp 2, IsChromaticallyIntersective (g +ᵥ S)) ∧
      ¬ AddCommGroup.IsPiecewiseSyndetic (S + A) := by
  obtain ⟨A, T, S, hS_def, hdens, hS_chrom, hA_disj, _, hAT_diff_disj⟩ :=
    exists_sets_p2_obstruction (ε := ε / 2) (half_pos hε)
  let E : Set (Gp 2) := A ∪ (constOne 2 +ᵥ A)
  have hE_dens : 1 - ε < AddGroup.folnerUpperBanachDensity (Gp 2) E := by
    rw [lem_additivity hA_disj]
    linarith
  have hnot_ps_AT : ¬ AddCommGroup.IsPiecewiseSyndetic (A + T) := by
    intro hps
    have hS0 : IsChromaticallyIntersective S := by simpa using hS_chrom 0
    obtain ⟨d, hd_diff, hd_S, _⟩ :=
      (isChromaticallyIntersective_iff_forall_isPiecewiseSyndetic.mp hS0) (A + T) hps
    exact Set.disjoint_left.mp hAT_diff_disj hd_diff hd_S
  have hnot_ps_1AT : ¬ AddCommGroup.IsPiecewiseSyndetic (constOne 2 +ᵥ (A + T)) := by
    intro hps
    have hS0 : IsChromaticallyIntersective S := by simpa using hS_chrom 0
    obtain ⟨d, hd_diff, hd_S, _⟩ :=
      (isChromaticallyIntersective_iff_forall_isPiecewiseSyndetic.mp hS0)
        (constOne 2 +ᵥ (A + T)) hps
    have hdiff_eq : (constOne 2 +ᵥ (A + T)) - (constOne 2 +ᵥ (A + T)) = (A + T) - (A + T) := by
      ext z
      simp only [Set.mem_sub, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x, hx, y, hy, by abel⟩
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact ⟨constOne 2 + x, ⟨x, hx, rfl⟩, constOne 2 + y, ⟨y, hy, rfl⟩, by abel⟩
    rw [hdiff_eq] at hd_diff
    exact Set.disjoint_left.mp hAT_diff_disj hd_diff hd_S
  have hSE_eq : S + E = (constOne 2 +ᵥ (A + T)) ∪ (A + T) := by
    have h11 : constOne 2 + constOne 2 = (0 : Gp 2) := by
      ext ω; change (1 : ZMod 2) + 1 = 0; decide
    ext z
    simp only [E, hS_def, Set.mem_add, Set.mem_union, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, e, ha | ⟨a, ha, rfl⟩, rfl⟩
      · left; exact ⟨e + t, ⟨e, ha, t, ht, rfl⟩, by abel⟩
      · right; refine ⟨a, ha, t, ht, ?_⟩
        calc a + t = (constOne 2 + constOne 2) + (a + t) := by rw [h11, zero_add]
          _ = constOne 2 + t + (constOne 2 + a) := by abel
    · rintro (⟨_, ⟨a, ha, t, ht, rfl⟩, rfl⟩ | ⟨a, ha, t, ht, rfl⟩)
      · exact ⟨constOne 2 + t, ⟨t, ht, rfl⟩, a, Or.inl ha, by abel⟩
      · refine ⟨constOne 2 + t, ⟨t, ht, rfl⟩, constOne 2 + a, Or.inr ⟨a, ha, rfl⟩, ?_⟩
        calc constOne 2 + t + (constOne 2 + a) = (constOne 2 + constOne 2) + (a + t) := by abel
          _ = a + t := by rw [h11, zero_add]
  have hnot_ps_SE : ¬ AddCommGroup.IsPiecewiseSyndetic (S + E) := by
    rw [hSE_eq]
    intro hps
    rcases isPiecewiseSyndetic_of_union hps with h1 | h2
    · exact hnot_ps_1AT h1
    · exact hnot_ps_AT h2
  exact ⟨S, E, hE_dens, hS_chrom, hnot_ps_SE⟩

/-- **Theorem 1.7 (on `GpDirectSum 2`)**: for every `ε > 0`, there exist `S, A ⊆ F_2^ω` such that
`1 - ε < d*(A)`, every translate of `S` is chromatically intersective, and `S + A` is not
piecewise syndetic. -/
theorem thm_pwSynd_directSum {ε : ℝ} (hε : 0 < ε) :
    ∃ S A : Set (GpDirectSum 2),
      1 - ε < AddGroup.folnerUpperBanachDensity (GpDirectSum 2) A ∧
      (∀ g : GpDirectSum 2, IsChromaticallyIntersective (g +ᵥ S)) ∧
      ¬ AddCommGroup.IsPiecewiseSyndetic (S + A) := by
  let e : GpDirectSum 2 ≃+ Gp 2 := gpDirectSumAddEquivGp 2
  obtain ⟨S, A, hdens, hS_chrom, hnot_ps⟩ := thm_pwSynd hε
  refine ⟨e ⁻¹' S, e ⁻¹' A, ?_, ?_, ?_⟩
  · rwa [e.folnerUpperBanachDensity_preimage A]
  · intro g
    have hvadd : g +ᵥ (e ⁻¹' S) = e ⁻¹' (e g +ᵥ S) := by
      ext x
      simp only [Set.mem_vadd_set, Set.mem_preimage, vadd_eq_add]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨e y, hy, (map_add e g y).symm⟩
      · rintro ⟨s, hs, hgs⟩
        refine ⟨e.symm s, by simpa using hs, e.injective ?_⟩
        rw [map_add, e.apply_symm_apply, hgs]
    rw [hvadd, isChromaticallyIntersective_preimage_addEquiv e]
    exact hS_chrom (e g)
  · rw [addEquiv_preimage_add, addEquiv_isPiecewiseSyndetic_preimage]
    exact hnot_ps

/-- Negation of **Question 1.6 Part (1)** instantiated on any group isomorphic to `Gp 2`
(in particular `Gp 2` and `GpDirectSum 2`). -/
theorem not_questionIsrPart1_of_equiv_gp2 (G : Type) [AddCommGroup G] [Countable G]
    [MeasurableSpace (AddCommGroup.BohrCompactification G)]
    [BorelSpace (AddCommGroup.BohrCompactification G)]
    (e : G ≃+ Gp 2) :
    ¬ (∀ A S : Set G,
      0 < Measure.addHaarMeasure (⊤ : PositiveCompacts (AddCommGroup.BohrCompactification G))
        (closure (AddCommGroup.bohrCompactificationHom G '' S)) →
      0 < AddGroup.folnerUpperBanachDensity G A →
      AddCommGroup.IsPiecewiseSyndetic (A + S)) := by
  intro h
  obtain ⟨S, A, hdens, hS_chrom, hnot_ps⟩ := thm_pwSynd (show (0 : ℝ) < 1 / 2 by norm_num)
  have hS_dense : Dense (Bohr.toBohr '' (e ⁻¹' S)) :=
    addEquiv_dense_toBohr_preimage e
      (dense_toBohr_of_forall_vadd_isChromaticallyIntersective hS_chrom)
  have hS_pos : 0 < Measure.addHaarMeasure
      (⊤ : PositiveCompacts (AddCommGroup.BohrCompactification G))
      (closure (AddCommGroup.bohrCompactificationHom G '' (e ⁻¹' S))) := by
    rw [AddCommGroup.addHaarMeasure_closure_bohrCompactificationHom_eq_one_of_dense_bohr hS_dense]
    exact zero_lt_one
  have hA_pos : 0 < AddGroup.folnerUpperBanachDensity G (e ⁻¹' A) := by
    rw [e.folnerUpperBanachDensity_preimage]; linarith
  have hps_G := h (e ⁻¹' A) (e ⁻¹' S) hS_pos hA_pos
  rw [addEquiv_preimage_add, addEquiv_isPiecewiseSyndetic_preimage, add_comm] at hps_G
  exact hnot_ps hps_G

/-- **Question 1.6 Part (1)** is false in general (disproved on `Gp 2` by Theorem 1.7). -/
theorem not_questionIsrPart1 : ¬ QuestionIsrPart1 := by
  intro h
  let _ : MeasurableSpace (AddCommGroup.BohrCompactification (Gp 2)) := borel _
  have _ : BorelSpace (AddCommGroup.BohrCompactification (Gp 2)) := ⟨rfl⟩
  exact not_questionIsrPart1_of_equiv_gp2 (Gp 2) (AddEquiv.refl _) (h (Gp 2))

/-! ### Section 5.4: General prime $p$ construction (Theorems 1.4, 1.8, and Lemma 1.5) -/

/-- The subset $E = \{1, 3, \dots, p - 1\} \subseteq \mathbb{Z}/p\mathbb{Z}$ represented as odd
naturals strictly less than `p` cast into `ZMod p` (cardinality $\lfloor p / 2 \rfloor$, matching
density $\delta_p = 1/2$ for $p = 2$ and $\frac{1}{2} - \frac{1}{2p}$ for odd prime $p$). -/
def oddResidues (p : ℕ) : Finset (ZMod p) :=
  ((Finset.range p).filter Odd).image (Nat.cast : ℕ → ZMod p)

lemma oddResidues_def (p : ℕ) :
    oddResidues p = ((Finset.range p).filter Odd).image (Nat.cast : ℕ → ZMod p) := rfl

lemma mem_oddResidues_iff {p : ℕ} (x : ZMod p) :
    x ∈ oddResidues p ↔ ∃ a < p, Odd a ∧ (a : ZMod p) = x := by
  simp [oddResidues_def, and_assoc]

/-- In $\mathbb{Z}/p\mathbb{Z}$ for prime `p`, translating `oddResidues p` by `1` is disjoint from
`oddResidues p`: $(E + 1) \cap E = \varnothing$. -/
theorem disjoint_one_vadd_oddResidues (p : ℕ) [Fact p.Prime] :
    Disjoint ((1 : ZMod p) +ᵥ (oddResidues p : Set (ZMod p))) (oddResidues p : Set (ZMod p)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [Set.mem_vadd_set] at hz1
  rcases hz1 with ⟨x, hx, rfl⟩
  rw [Finset.mem_coe, mem_oddResidues_iff] at hx hz2
  rcases hx with ⟨a, ha_lt, ha_odd, rfl⟩
  rcases hz2 with ⟨b, hb_lt, hb_odd, hba⟩
  have hvadd : (1 : ZMod p) +ᵥ (a : ZMod p) = ((a + 1 : ℕ) : ZMod p) := by
    simp [vadd_eq_add, add_comm]
  rw [hvadd] at hba
  have ha1_le : a + 1 ≤ p := ha_lt
  rcases Nat.eq_or_lt_of_le ha1_le with ha1_eq | ha1_lt
  · have hzero : (b : ZMod p) = 0 := hba.trans (by rw [ha1_eq, ZMod.natCast_self])
    have hb0 : b = 0 := by
      have hval := congrArg ZMod.val hzero
      rwa [ZMod.val_natCast_of_lt hb_lt, ZMod.val_zero] at hval
    subst hb0
    exact Nat.not_odd_zero hb_odd
  · have hab : b = a + 1 := by
      have hval := congrArg ZMod.val hba
      rwa [ZMod.val_natCast_of_lt hb_lt, ZMod.val_natCast_of_lt ha1_lt] at hval
    have heven : Even (a + 1) := ha_odd.add_one
    rw [← hab] at heven
    exact (Nat.not_odd_iff_even.mpr heven) hb_odd

private lemma nat_cast_injOn_range (p : ℕ) :
    Set.InjOn (Nat.cast : ℕ → ZMod p) ((Finset.range p).filter Odd : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
  have hval := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hval

private lemma card_filter_odd_range (n : ℕ) :
    ((Finset.range n).filter Odd).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hn : Odd n
    · rw [ite_eq_left hn, Finset.card_insert_of_notMem (by simp [Finset.mem_filter]), ih]
      rcases hn with ⟨k, rfl⟩; omega
    · rw [ite_eq_right hn, ih]
      rcases Nat.not_odd_iff_even.mp hn with ⟨k, rfl⟩; omega

/-- Exact density of `oddResidues p` in $\mathbb{Z}/p\mathbb{Z}$: $|E| / p = \delta_p$ for every
prime `p`. -/
theorem card_oddResidues_div_eq_deltaP (p : ℕ) [Fact p.Prime] :
    ((oddResidues p).card : ℝ) / (p : ℝ) = deltaP p := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hcard : (oddResidues p).card = p / 2 := by
    rw [oddResidues_def, Finset.card_image_of_injOn (nat_cast_injOn_range p), card_filter_odd_range]
  rw [hcard]
  rcases hp_prime.eq_two_or_odd with rfl | hodd
  · rw [deltaP_two]; norm_num
  · have hp_ne2 : p ≠ 2 := by intro h2; subst h2; norm_num at hodd
    rw [deltaP_of_ne_two hp_ne2]
    have hp_div : 2 * (p / 2) = p - 1 := by omega
    have hp_ge1 : 1 ≤ p := hp_prime.one_lt.le
    have hR : (2 : ℝ) * ((p / 2 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      have hnat : (2 : ℝ) * ((p / 2 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hp_div
      rw [Nat.cast_sub hp_ge1, Nat.cast_one] at hnat
      exact hnat
    have hdiv_eq : ((p / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by linarith
    rw [hdiv_eq]
    field_simp [hp_pos.ne']

/-- Core Section 5.4 construction in `Gp p` for any prime `p`: produces `A, S ⊆ Gp p` with
`deltaP p - ε < d*(A)`, `S` dense in `Bohr (Gp p)`, `(A - A) ∩ S = ∅`, and
`((A + S) - (A + S)) ∩ S = ∅`. -/
private lemma exists_sets_bohr_obstruction (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    ∃ A S : Set (Gp p),
      deltaP p - ε < AddGroup.folnerUpperBanachDensity (Gp p) A ∧
      Dense (Bohr.toBohr '' S) ∧
      Disjoint (A - A) S ∧
      Disjoint ((A + S) - (A + S)) S := by
  classical
  let E : Finset (ZMod p) := oddResidues p
  obtain ⟨n, hn0, hn_strict, hmargin, _, hdens⟩ :=
    exists_scaleSeq_Cp p (ε := ε) hε
  let Bseq : ℕ → Set (Gp p) := fun l ↦ sumIterCp p n (fun i ↦ 3 * i) l
  let B'seq : ℕ → Set (Gp p) := fun l ↦ sumIterCp p n (fun i ↦ 2 * i) l
  let B''seq : ℕ → Set (Gp p) := fun l ↦ sumIterCp p n (fun i ↦ i) l
  let T : Set (Gp p) := ⋃ j : ℕ, hammingBall p (n (j + 1)) (j + 1)
  let S : Set (Gp p) := ⋃ j : ℕ, shiftedHammingBall p (n (j + 1)) (j + 1)
  let A : Set (Gp p) := ⋃ x ∈ E, ⋃ l : ℕ, constFn p x +ᵥ Bseq (l + 1)
  let A' : Set (Gp p) := ⋃ x ∈ E, ⋃ l : ℕ, constFn p (x + 1) +ᵥ B'seq (l + 1)
  let A'' : Set (Gp p) := ⋃ x ∈ E, ⋃ l : ℕ, constFn p (x + 2) +ᵥ B''seq (l + 1)
  have hmono_B : ∀ {l₁ l₂}, l₁ ≤ l₂ → Bseq l₁ ⊆ Bseq l₂ := fun h ↦
    sumIterCp_mono_level p hmargin h
  have hmono_B' : ∀ {l₁ l₂}, l₁ ≤ l₂ → B'seq l₁ ⊆ B'seq l₂ := fun h ↦
    sumIterCp_mono_level p (fun l ↦ le_trans (Nat.mul_le_mul_left p (by omega)) (hmargin l)) h
  have hmono_B'' : ∀ {l₁ l₂}, l₁ ≤ l₂ → B''seq l₁ ⊆ B''seq l₂ := fun h ↦
    sumIterCp_mono_level p (fun l ↦ le_trans (Nat.mul_le_mul_left p (by omega)) (hmargin l)) h
  have hS_dense : Dense (Bohr.toBohr '' S) :=
    dense_toBohr_iUnion_shiftedHammingBall
      (hn_strict.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
      (tendsto_add_atTop_nat 1)
  have hS_eq : S = constOne p +ᵥ T := by
    ext x
    simp only [S, T, Set.mem_vadd_set, Set.mem_iUnion, shiftedHammingBall_def, vadd_eq_add]
    exact ⟨by rintro ⟨j, u, hu, rfl⟩; exact ⟨u, ⟨j, hu⟩, add_comm _ _⟩,
      by rintro ⟨u, ⟨j, hu⟩, rfl⟩; exact ⟨j, u, hu, add_comm _ _⟩⟩
  have hBT_sub : ∀ {l j : ℕ}, Bseq (l + 1) + hammingBall p (n (j + 1)) (j + 1) ⊆
      B'seq (max l j + 1) := by
    intro l j
    let r : ℕ := max l j + 1
    have h1 := Set.add_subset_add_right (t := hammingBall p (n (j + 1)) (j + 1))
      (hmono_B (Nat.succ_le_succ (le_max_left l j)))
    have h2 := sumIterCp_add_hammingBall_subset p hn_strict.monotone
      (k := fun i ↦ 3 * i) (k' := fun i ↦ i) (fun i _ ↦ by omega)
      (l := r) (j := j + 1) (Nat.succ_pos j) (Nat.succ_le_succ (le_max_right l j))
    have hfn : (fun i ↦ 3 * i - i) = fun i ↦ 2 * i := funext fun i ↦ by omega
    rw [hfn] at h2
    exact h1.trans h2
  have hB'T_sub : ∀ {l j : ℕ}, B'seq (l + 1) + hammingBall p (n (j + 1)) (j + 1) ⊆
      B''seq (max l j + 1) := by
    intro l j
    let r : ℕ := max l j + 1
    have h1 := Set.add_subset_add_right (t := hammingBall p (n (j + 1)) (j + 1))
      (hmono_B' (Nat.succ_le_succ (le_max_left l j)))
    have h2 := sumIterCp_add_hammingBall_subset p hn_strict.monotone
      (k := fun i ↦ 2 * i) (k' := fun i ↦ i) (fun i _ ↦ by omega)
      (l := r) (j := j + 1) (Nat.succ_pos j) (Nat.succ_le_succ (le_max_right l j))
    have hfn : (fun i ↦ 2 * i - i) = fun i ↦ i := funext fun i ↦ by omega
    rw [hfn] at h2
    exact h1.trans h2
  have hAS_sub : A + S ⊆ A' := by
    rintro _ ⟨a, ha, s, hs, rfl⟩
    rcases Set.mem_iUnion₂.mp ha with ⟨x, hxE, ha'⟩
    rcases Set.mem_iUnion.mp ha' with ⟨l, b, hb, rfl⟩
    rw [hS_eq] at hs
    rcases Set.mem_vadd_set.mp hs with ⟨u, hu, rfl⟩
    rcases Set.mem_iUnion.mp hu with ⟨j, huj⟩
    refine Set.mem_iUnion₂.mpr ⟨x, hxE, Set.mem_iUnion.mpr ⟨max l j, ?_⟩⟩
    refine Set.mem_vadd_set.mpr ⟨b + u, hBT_sub (Set.mem_add.mpr ⟨b, hb, u, huj, rfl⟩), ?_⟩
    simp only [vadd_eq_add, constFn_add, constOne_def]; abel
  have hA'S_sub : A' + S ⊆ A'' := by
    rintro _ ⟨a, ha, s, hs, rfl⟩
    rcases Set.mem_iUnion₂.mp ha with ⟨x, hxE, ha'⟩
    rcases Set.mem_iUnion.mp ha' with ⟨l, b, hb, rfl⟩
    rw [hS_eq] at hs
    rcases Set.mem_vadd_set.mp hs with ⟨u, hu, rfl⟩
    rcases Set.mem_iUnion.mp hu with ⟨j, huj⟩
    refine Set.mem_iUnion₂.mpr ⟨x, hxE, Set.mem_iUnion.mpr ⟨max l j, ?_⟩⟩
    refine Set.mem_vadd_set.mpr ⟨b + u, hB'T_sub (Set.mem_add.mpr ⟨b, hb, u, huj, rfl⟩), ?_⟩
    have hadd2 : x + 2 = (x + 1) + 1 := by ring
    simp only [vadd_eq_add, hadd2, constFn_add, constOne_def]; abel
  have hxy_disj : ∀ {x y : ZMod p}, x ∈ E → y ∈ E → x + 1 ≠ y := by
    intro x y hxE hyE heq
    have hx_vadd : x + 1 ∈ (1 : ZMod p) +ᵥ (E : Set (ZMod p)) :=
      Set.mem_vadd_set.mpr ⟨x, hxE, by simp [vadd_eq_add, add_comm]⟩
    exact Set.disjoint_left.mp (disjoint_one_vadd_oddResidues p) hx_vadd (heq ▸ hyE)
  have hA'_disj_A : Disjoint A' A := by
    rw [Set.disjoint_left]
    intro z hz' hz
    rcases Set.mem_iUnion₂.mp hz' with ⟨x, hxE, hzx⟩
    rcases Set.mem_iUnion.mp hzx with ⟨l₁, b₁, hb₁, rfl⟩
    rcases Set.mem_iUnion₂.mp hz with ⟨y, hyE, hzy⟩
    rcases Set.mem_iUnion.mp hzy with ⟨l₂, b₂, hb₂, heq⟩
    let r : ℕ := max l₁ l₂ + 1
    have hb₁' : b₁ ∈ B'seq r := hmono_B' (Nat.succ_le_succ (le_max_left l₁ l₂)) hb₁
    have hb₂' : b₂ ∈ Bseq r := hmono_B (Nat.succ_le_succ (le_max_right l₁ l₂)) hb₂
    have hne : (x + 1) - y ≠ 0 := sub_ne_zero.mpr (hxy_disj hxE hyE)
    have hshift : constFn p ((x + 1) - y) +ᵥ b₁ = b₂ := by
      have h1 : constFn p y + b₂ = constFn p (x + 1) + b₁ := heq
      have h2 : constFn p (x + 1) - constFn p y = constFn p ((x + 1) - y) := by ext ω; simp
      rw [vadd_eq_add, ← h2]
      apply eq_of_sub_eq_zero
      calc constFn p (x + 1) - constFn p y + b₁ - b₂
          = (constFn p (x + 1) + b₁) - (constFn p y + b₂) := by abel
        _ = 0 := by rw [← h1, sub_self]
    exact Set.disjoint_left.mp
      (lem_pCshift p hn0 hn_strict.monotone hne (l := r) (Nat.succ_pos _)
        (fun i hi _ ↦ ⟨by omega, by omega⟩))
      (Set.mem_vadd_set.mpr ⟨b₁, hb₁', hshift⟩) hb₂'
  have hA''_disj_A' : Disjoint A'' A' := by
    rw [Set.disjoint_left]
    intro z hz'' hz'
    rcases Set.mem_iUnion₂.mp hz'' with ⟨x, hxE, hzx⟩
    rcases Set.mem_iUnion.mp hzx with ⟨l₁, b₁, hb₁, rfl⟩
    rcases Set.mem_iUnion₂.mp hz' with ⟨y, hyE, hzy⟩
    rcases Set.mem_iUnion.mp hzy with ⟨l₂, b₂, hb₂, heq⟩
    let r : ℕ := max l₁ l₂ + 1
    have hb₁' : b₁ ∈ B''seq r := hmono_B'' (Nat.succ_le_succ (le_max_left l₁ l₂)) hb₁
    have hb₂' : b₂ ∈ B'seq r := hmono_B' (Nat.succ_le_succ (le_max_right l₁ l₂)) hb₂
    have hne : (x + 2) - (y + 1) ≠ 0 := by
      intro h0
      have h1 : x + 1 = y := by linear_combination h0
      exact hxy_disj hxE hyE h1
    have hshift : constFn p ((x + 2) - (y + 1)) +ᵥ b₁ = b₂ := by
      have h1 : constFn p (y + 1) + b₂ = constFn p (x + 2) + b₁ := heq
      have h2 : constFn p (x + 2) - constFn p (y + 1) = constFn p ((x + 2) - (y + 1)) := by
        ext ω; simp
      rw [vadd_eq_add, ← h2]
      apply eq_of_sub_eq_zero
      calc constFn p (x + 2) - constFn p (y + 1) + b₁ - b₂
          = (constFn p (x + 2) + b₁) - (constFn p (y + 1) + b₂) := by abel
        _ = 0 := by rw [← h1, sub_self]
    exact Set.disjoint_left.mp
      (lem_pCshift p hn0 hn_strict.monotone hne (l := r) (Nat.succ_pos _)
        (fun i hi _ ↦ ⟨by omega, by omega⟩))
      (Set.mem_vadd_set.mpr ⟨b₁, hb₁', hshift⟩) hb₂'
  have hdiff_disj : Disjoint (A - A) S := by
    rw [Set.disjoint_left]
    intro s hs_diff hs_S
    rcases Set.mem_sub.mp hs_diff with ⟨a₁, ha₁, a₂, ha₂, ha_eq⟩
    exact Set.disjoint_left.mp hA'_disj_A
      (hAS_sub (Set.mem_add.mpr ⟨a₂, ha₂, s, hs_S, by rw [← ha_eq]; abel⟩)) ha₁
  have hAS_diff_disj : Disjoint ((A + S) - (A + S)) S := by
    rw [Set.disjoint_left]
    intro s hs_diff hs_S
    rcases Set.mem_sub.mp hs_diff with ⟨a₁, ha₁, a₂, ha₂, ha_eq⟩
    exact Set.disjoint_left.mp hA''_disj_A'
      (hA'S_sub (Set.mem_add.mpr ⟨a₂, hAS_sub ha₂, s, hs_S, by rw [← ha_eq]; abel⟩))
      (hAS_sub ha₁)
  have hE_div : (E.card : ℝ) / (p : ℝ) = deltaP p := card_oddResidues_div_eq_deltaP p
  have hE_lower : deltaP p - ε < (E.card : ℝ) * ((1 - ε) / (p : ℝ)) := by
    have hEp_lt1 : (E.card : ℝ) / (p : ℝ) < 1 := hE_div.symm ▸ deltaP_lt_one p
    have hEq : (E.card : ℝ) * ((1 - ε) / (p : ℝ)) =
        deltaP p - ε * ((E.card : ℝ) / (p : ℝ)) := by
      rw [← hE_div]; ring
    have hε_mul : ε * ((E.card : ℝ) / (p : ℝ)) < ε := mul_lt_of_lt_one_right hε hEp_lt1
    linarith
  have hE_ne : E.Nonempty := by
    refine ⟨(1 : ZMod p), ?_⟩
    rw [mem_oddResidues_iff]
    exact ⟨1, (Fact.out : p.Prime).one_lt, odd_one, Nat.cast_one⟩
  have hA_dens_ge : (E.card : ℝ) * ((1 - ε) / (p : ℝ)) ≤
      AddGroup.folnerUpperBanachDensity (Gp p) A := by
    refine limsup_ge_of_subseq_gt hn_strict fun l hl ↦ ?_
    have hfin_tr : ∀ x ∈ E, (constFn p x +ᵥ Bseq l).Finite := fun x _ ↦
      (finite_gpLevel p (n l)).subset fun _ h ↦ by
        rcases h with ⟨b, hb, rfl⟩
        exact (gpLevel p (n l)).add_mem (constFn_mem_gpLevel p (n l) x)
          (sumIterCp_subset_gpLevel p hn_strict.monotone l hb)
    have hU_sub : (⋃ x ∈ E, constFn p x +ᵥ Bseq l) ⊆ A ∩ (gpLevel p (n l) : Set (Gp p)) := by
      refine Set.iUnion₂_subset fun x hxE ↦ Set.subset_inter ?_ ?_
      · intro g hg
        cases l with
        | zero => omega
        | succ l => exact Set.mem_iUnion₂.mpr ⟨x, hxE, Set.mem_iUnion.mpr ⟨l, hg⟩⟩
      · intro _ h
        rcases h with ⟨b, hb, rfl⟩
        exact (gpLevel p (n l)).add_mem (constFn_mem_gpLevel p (n l) x)
          (sumIterCp_subset_gpLevel p hn_strict.monotone l hb)
    have hU_ncard : (⋃ x ∈ E, constFn p x +ᵥ Bseq l).ncard = E.card * (Bseq l).ncard := by
      let fCell : {x // x ∈ E} → Finset (Gp p) := fun x ↦ (hfin_tr x.1 x.2).toFinset
      let Gset : Finset (Gp p) := E.attach.biUnion fCell
      have hG_coe : (Gset : Set (Gp p)) = ⋃ x ∈ E, constFn p x +ᵥ Bseq l := by
        ext g
        simp only [Gset, fCell, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach,
          true_and, Set.mem_iUnion, Set.Finite.mem_toFinset, Subtype.exists, exists_prop]
      rw [← hG_coe, Set.ncard_coe_finset, Finset.card_biUnion]
      · have hterm : ∀ x : {x // x ∈ E}, (fCell x).card = (Bseq l).ncard := fun x ↦ by
          dsimp [fCell]
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
          exact Set.ncard_image_of_injective _ (add_right_injective (constFn p x.1))
        simp [hterm, Finset.card_attach]
      · intro x₁ _ x₂ _ hne
        change Disjoint (fCell x₁) (fCell x₂)
        rw [← Finset.disjoint_coe]
        dsimp [fCell]
        rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset, Set.disjoint_left]
        rintro _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, heq⟩
        have hxne : x₁.1 - x₂.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h)
        have hshift : constFn p (x₁.1 - x₂.1) +ᵥ b₁ = b₂ := by
          have h1 : constFn p x₂.1 + b₂ = constFn p x₁.1 + b₁ := heq
          have h2 : constFn p x₁.1 - constFn p x₂.1 = constFn p (x₁.1 - x₂.1) := by ext ω; simp
          rw [vadd_eq_add, ← h2]
          apply eq_of_sub_eq_zero
          calc constFn p x₁.1 - constFn p x₂.1 + b₁ - b₂
              = (constFn p x₁.1 + b₁) - (constFn p x₂.1 + b₂) := by abel
            _ = 0 := by rw [← h1, sub_self]
        exact Set.disjoint_left.mp
          (lem_pCshift p hn0 hn_strict.monotone hxne hl (fun i hi _ ↦ ⟨by omega, by omega⟩))
          (Set.mem_vadd_set.mpr ⟨b₁, hb₁, hshift⟩) hb₂
    have hnc_le : E.card * (Bseq l).ncard ≤ (A ∩ (gpLevel p (n l) : Set (Gp p))).ncard := by
      rw [← hU_ncard]
      exact Set.ncard_le_ncard hU_sub ((finite_gpLevel p (n l)).subset Set.inter_subset_right)
    have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_ne.card_pos
    have hmul_lt : (E.card : ℝ) * ((1 - ε) / (p : ℝ)) <
        (E.card : ℝ) * (((Bseq l).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n l))) :=
      mul_lt_mul_of_pos_left (hdens l hl) hE_pos
    have hmul_le : (E.card : ℝ) * (((Bseq l).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n l))) ≤
        ((A ∩ (gpLevel p (n l) : Set (Gp p))).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n l)) := by
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hnc_le
    exact hmul_lt.trans_le hmul_le
  exact ⟨A, S, hE_lower.trans_le hA_dens_ge, hS_dense, hdiff_disj, hAS_diff_disj⟩

/-- Sharper prime-$p$ difference-set theorem (`Gp p`): for every prime `p` and `ε > 0`, there is
`A ⊆ Gp p` with `deltaP p - ε < d*(A)` such that `A - A` contains no Bohr neighborhood. -/
theorem thm_anyPrime_part1 (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set (Gp p),
      deltaP p - ε < AddGroup.folnerUpperBanachDensity (Gp p) A ∧
      ¬ AddCommGroup.IsBohrNbhd (A - A) := by
  obtain ⟨A, S, hdens, hS_dense, hdiff_disj, _⟩ := exists_sets_bohr_obstruction p hε
  exact ⟨A, hdens, not_isBohrNbhd_of_disjoint_bohrDense hS_dense hdiff_disj⟩

/-- **Theorem 1.4 (in `Gp p`)**: for every prime `p` and every `c < 1 / 2 - 1 / (2 * p)`, there
exists `A ⊆ Gp p` with `c < d*(A)` such that `A - A` does not contain a Bohr neighborhood. -/
theorem thm_oddp (p : ℕ) [Fact p.Prime] {c : ℝ} (hc : c < 1 / 2 - 1 / (2 * (p : ℝ))) :
    ∃ A : Set (Gp p),
      c < AddGroup.folnerUpperBanachDensity (Gp p) A ∧
      ¬ AddCommGroup.IsBohrNbhd (A - A) := by
  have hε : 0 < deltaP p - c := by linarith [half_sub_inv_le_deltaP p]
  obtain ⟨A, hdens, hnot⟩ := thm_anyPrime_part1 p hε
  exact ⟨A, by linarith, hnot⟩

/-- **Theorem 1.8 (generalized to all primes `p` in `Gp p`)**: for every prime `p` and `ε > 0`,
there exist `A, S ⊆ Gp p` such that `deltaP p - ε < d*(A)`, `S` is dense in `Bohr (Gp p)`, and
`A + S` is not piecewise Bohr. -/
theorem thm_pwBohr (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    ∃ A S : Set (Gp p),
      deltaP p - ε < AddGroup.folnerUpperBanachDensity (Gp p) A ∧
      Dense (Bohr.toBohr '' S) ∧
      ¬ AddCommGroup.IsPiecewiseBohr (A + S) := by
  obtain ⟨A, S, hdens, hS_dense, _, hAS_diff_disj⟩ := exists_sets_bohr_obstruction p hε
  exact ⟨A, S, hdens, hS_dense, not_isPiecewiseBohr_of_disjoint_bohrDense hS_dense hAS_diff_disj⟩

/-- **Theorem 1.8 (exact odd-prime statement in `Gp p`)**: for every odd prime `p` and `ε > 0`,
there exist `S, A ⊆ Gp p` with `1 / 2 - 1 / (2 * p) - ε < d*(A)`, `S` dense in `Bohr (Gp p)`,
and `S + A` not piecewise Bohr. -/
theorem thm_pwBohr_odd (p : ℕ) [Fact p.Prime] (_hodd : Odd p) {ε : ℝ} (hε : 0 < ε) :
    ∃ S A : Set (Gp p),
      (1 / 2 : ℝ) - 1 / (2 * (p : ℝ)) - ε < AddGroup.folnerUpperBanachDensity (Gp p) A ∧
      Dense (Bohr.toBohr '' S) ∧
      ¬ AddCommGroup.IsPiecewiseBohr (S + A) := by
  obtain ⟨A, S, hdens, hS_dense, hnot_pw⟩ := thm_pwBohr p hε
  exact ⟨S, A, lt_of_le_of_lt (by linarith [half_sub_inv_le_deltaP p]) hdens,
    hS_dense, by rwa [add_comm]⟩

/-- Negation of **Question 1.6 Part (2)** instantiated on `Gp p` for any prime `p`. -/
theorem not_questionIsrPart2_at_gp (p : ℕ) [Fact p.Prime]
    [MeasurableSpace (AddCommGroup.BohrCompactification (Gp p))]
    [BorelSpace (AddCommGroup.BohrCompactification (Gp p))] :
    ¬ (∀ A S : Set (Gp p),
      0 < Measure.addHaarMeasure (⊤ : PositiveCompacts (AddCommGroup.BohrCompactification (Gp p)))
        (closure (AddCommGroup.bohrCompactificationHom (Gp p) '' S)) →
      0 < AddGroup.folnerUpperBanachDensity (Gp p) A →
      AddCommGroup.IsPiecewiseBohr (A + S)) := by
  intro h
  obtain ⟨A, S, hdens, hS_dense, hnot_pw⟩ := thm_pwBohr p (show (0 : ℝ) < 1 / 6 by norm_num)
  have hA_pos : 0 < AddGroup.folnerUpperBanachDensity (Gp p) A := by
    linarith [deltaP_ge_one_third p]
  have hS_pos : 0 < Measure.addHaarMeasure
      (⊤ : PositiveCompacts (AddCommGroup.BohrCompactification (Gp p)))
      (closure (AddCommGroup.bohrCompactificationHom (Gp p) '' S)) := by
    rw [AddCommGroup.addHaarMeasure_closure_bohrCompactificationHom_eq_one_of_dense_bohr hS_dense]
    exact zero_lt_one
  exact hnot_pw (h A S hS_pos hA_pos)

/-- Negation of **Question 1.6 Part (3)** instantiated on `Gp p` for any prime `p`. -/
theorem not_questionIsrPart3_at_gp (p : ℕ) [Fact p.Prime] :
    ¬ (∀ A S : Set (Gp p),
      Dense (Bohr.toBohr '' S) →
      0 < AddGroup.folnerUpperBanachDensity (Gp p) A →
      AddGroup.folnerUpperBanachDensity (Gp p) (A + S) = 1) := by
  intro h
  obtain ⟨A, S, hdens, hS_dense, hnot_pw⟩ := thm_pwBohr p (show (0 : ℝ) < 1 / 6 by norm_num)
  have hA_pos : 0 < AddGroup.folnerUpperBanachDensity (Gp p) A := by
    linarith [deltaP_ge_one_third p]
  exact hnot_pw
    (AddCommGroup.isPiecewiseBohr_of_folnerUpperBanachDensity_eq_one (h A S hS_dense hA_pos))

/-- **Question 1.6 Part (2)** is false in general (disproved on `Gp 2`). -/
theorem not_questionIsrPart2 : ¬ QuestionIsrPart2 := by
  intro h
  let _ : MeasurableSpace (AddCommGroup.BohrCompactification (Gp 2)) := borel _
  have _ : BorelSpace (AddCommGroup.BohrCompactification (Gp 2)) := ⟨rfl⟩
  exact not_questionIsrPart2_at_gp 2 (h (Gp 2))

/-- **Question 1.6 Part (3)** is false in general (disproved on `Gp 2`). -/
theorem not_questionIsrPart3 : ¬ QuestionIsrPart3 := fun h ↦
  not_questionIsrPart3_at_gp 2 (h (Gp 2))

/-- **Lemma 1.5 (all primes `p` in `Gp p`)**: if `A ⊆ Gp p` satisfies `deltaP p < d*(A)`, then
`A - A = Set.univ`. -/
theorem thm_anyPrime_part2 (p : ℕ) [Fact p.Prime] {A : Set (Gp p)}
    (hA : deltaP p < AddGroup.folnerUpperBanachDensity (Gp p) A) :
    A - A = Set.univ := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos_nat : 0 < p := hp_prime.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos_nat
  have hA_pos : 0 < AddGroup.folnerUpperBanachDensity (Gp p) A :=
    lt_of_le_of_lt (by linarith [deltaP_ge_one_third p]) hA
  refine Set.eq_univ_iff_forall.mpr fun h ↦ ?_
  by_cases hh : h = 0
  · subst hh
    have hAne : A.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, AddGroup.folnerUpperBanachDensity_empty] at hA_pos
      exact lt_irrefl 0 hA_pos
    obtain ⟨a, ha⟩ := hAne
    exact Set.mem_sub.mpr ⟨a, ha, a, ha, sub_self a⟩
  · let cyc : Finset (Gp p) := (Finset.range p).image (fun k : ℕ ↦ k • h)
    have hcyc_inj : Set.InjOn (fun k : ℕ ↦ k • h) (Finset.range p : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      have hsmul : ((k₁ : ZMod p) - (k₂ : ZMod p)) • h = 0 := by
        dsimp only at heq
        rw [sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, heq, sub_self]
      rcases smul_eq_zero.mp hsmul with hzero | h0
      · have hcast : (k₁ : ZMod p) = (k₂ : ZMod p) := sub_eq_zero.mp hzero
        have hval := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hval
      · exact absurd h0 hh
    have hcyc_card : cyc.card = p := by
      rw [Finset.card_image_of_injOn hcyc_inj, Finset.card_range]
    obtain ⟨g, hg⟩ := density_in_finite_sets cyc A
    let B : Finset (Gp p) := cyc.filter (· ∈ A - ({g} : Set (Gp p)))
    have hB_coe : (B : Set (Gp p)) = (A - ({g} : Set (Gp p))) ∩ (cyc : Set (Gp p)) := by
      ext x; simp [B, and_comm]
    have hB_ncard : B.card = ((A - ({g} : Set (Gp p))) ∩ (cyc : Set (Gp p))).ncard := by
      rw [← hB_coe, Set.ncard_coe_finset]
    have hmul_lt : deltaP p * (p : ℝ) < (B.card : ℝ) := by
      have h1 : deltaP p * (cyc.card : ℝ) <
          AddGroup.folnerUpperBanachDensity (Gp p) A * (cyc.card : ℝ) := by
        rw [hcyc_card]; exact mul_lt_mul_of_pos_right hA hp_pos
      rw [hcyc_card] at h1
      rw [hcyc_card, ← hB_ncard] at hg
      exact h1.trans_le hg
    have hp_lt_two_B : p < 2 * B.card := by
      rcases hp_prime.eq_two_or_odd with rfl | hodd
      · rw [deltaP_two] at hmul_lt
        have h1 : (1 : ℝ) < (B.card : ℝ) := by linarith
        have h1_nat : 1 < B.card := by exact_mod_cast h1
        omega
      · have hp_ne2 : p ≠ 2 := by intro h2; subst h2; norm_num at hodd
        rw [deltaP_of_ne_two hp_ne2] at hmul_lt
        have hmul_eq : (1 / 2 - 1 / (2 * (p : ℝ))) * (p : ℝ) = ((p : ℝ) - 1) / 2 := by
          field_simp [hp_pos.ne']
        rw [hmul_eq] at hmul_lt
        have hp_ge1 : 1 ≤ p := hp_pos_nat
        have hp1_lt : (p - 1 : ℕ) < 2 * B.card := by
          have hR : ((p - 1 : ℕ) : ℝ) < ((2 * B.card : ℕ) : ℝ) := by
            push_cast [hp_ge1]; linarith
          exact_mod_cast hR
        omega
    let B_shift : Finset (Gp p) := B.image (· + h)
    have hshift_sub : B_shift ⊆ cyc := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨b, hbB, rfl⟩
      have hb_cyc : b ∈ cyc := (Finset.mem_filter.mp hbB).1
      rcases Finset.mem_image.mp hb_cyc with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      rw [Finset.mem_image]
      by_cases hk1 : k + 1 = p
      · refine ⟨0, Finset.mem_range.mpr hp_pos_nat, ?_⟩
        rw [zero_smul, ← succ_nsmul, hk1, ZModModule.char_nsmul_eq_zero p h]
      · refine ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [succ_nsmul]
    have hnot_disj : ¬ Disjoint B B_shift := by
      intro hdisj
      have hcard_union : (B ∪ B_shift).card = B.card + B_shift.card :=
        Finset.card_union_of_disjoint hdisj
      have hshift_card : B_shift.card = B.card :=
        Finset.card_image_of_injective B (add_left_injective h)
      have hunion_sub : B ∪ B_shift ⊆ cyc :=
        Finset.union_subset (Finset.filter_subset _ _) hshift_sub
      have hle_p : B.card + B.card ≤ p := by
        calc B.card + B.card = B.card + B_shift.card := by rw [hshift_card]
          _ = (B ∪ B_shift).card := hcard_union.symm
          _ ≤ cyc.card := Finset.card_le_card hunion_sub
          _ = p := hcyc_card
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    rcases hnot_disj with ⟨y, hyB, hy_shift⟩
    rcases Finset.mem_image.mp hy_shift with ⟨b, hbB, hby⟩
    have hy_mem : y ∈ A - ({g} : Set (Gp p)) := (Finset.mem_filter.mp hyB).2
    have hb_mem : b ∈ A - ({g} : Set (Gp p)) := (Finset.mem_filter.mp hbB).2
    rcases Set.mem_sub.mp hy_mem with ⟨a₁, ha₁, g₁, hg₁, rfl⟩
    rcases Set.mem_sub.mp hb_mem with ⟨a₂, ha₂, g₂, hg₂, hbg⟩
    rw [Set.mem_singleton_iff] at hg₁ hg₂
    rw [hg₁] at hby
    rw [hg₂] at hbg
    have hEq : a₁ - g = a₂ - g + h := by rw [← hby, hbg]
    refine Set.mem_sub.mpr ⟨a₁, ha₁, a₂, ha₂, ?_⟩
    have hsub : a₁ - a₂ = (a₁ - g) - (a₂ - g) := by abel
    rw [hsub, hEq, add_sub_cancel_left]

/-- **Lemma 1.5 (exact odd-prime statement in `Gp p`)**: if `p` is an odd prime and `A ⊆ Gp p`
has `d*(A) > 1 / 2 - 1 / (2 * p)`, then `A - A = Set.univ`. -/
theorem lem_overCritical (p : ℕ) [Fact p.Prime] (hodd : Odd p) {A : Set (Gp p)}
    (hA : 1 / 2 - 1 / (2 * (p : ℝ)) < AddGroup.folnerUpperBanachDensity (Gp p) A) :
    A - A = Set.univ := by
  have hp_ne2 : p ≠ 2 := by rintro rfl; rcases hodd with ⟨k, hk⟩; omega
  exact thm_anyPrime_part2 p (by rwa [deltaP_of_ne_two hp_ne2])

/-- Combined prime-$p$ difference-set theorem on `Gp p` (Theorem 1.4 + Lemma 1.5). -/
theorem thm_anyPrime (p : ℕ) [Fact p.Prime] :
    (∀ {ε : ℝ}, 0 < ε → ∃ A : Set (Gp p),
      deltaP p - ε < AddGroup.folnerUpperBanachDensity (Gp p) A ∧
      ¬ AddCommGroup.IsBohrNbhd (A - A)) ∧
    (∀ {A : Set (Gp p)},
      deltaP p < AddGroup.folnerUpperBanachDensity (Gp p) A → A - A = Set.univ) :=
  ⟨fun hε ↦ thm_anyPrime_part1 p hε, fun hA ↦ thm_anyPrime_part2 p hA⟩

/-- Combined prime-$p$ difference-set theorem on `GpDirectSum p` (Theorem 1.4 + Lemma 1.5). -/
theorem thm_anyPrime_directSum (p : ℕ) [Fact p.Prime] :
    (∀ {ε : ℝ}, 0 < ε → ∃ A : Set (GpDirectSum p),
      deltaP p - ε < AddGroup.folnerUpperBanachDensity (GpDirectSum p) A ∧
      ¬ AddCommGroup.IsBohrNbhd (A - A)) ∧
    (∀ {A : Set (GpDirectSum p)},
      deltaP p < AddGroup.folnerUpperBanachDensity (GpDirectSum p) A → A - A = Set.univ) := by
  let e : GpDirectSum p ≃+ Gp p := gpDirectSumAddEquivGp p
  constructor
  · intro ε hε
    obtain ⟨A, hdens, hnot⟩ := thm_anyPrime_part1 p hε
    refine ⟨e ⁻¹' A, ?_, ?_⟩
    · rwa [e.folnerUpperBanachDensity_preimage A]
    · rw [addEquiv_preimage_sub, e.isBohrNbhd_preimage]
      exact hnot
  · intro B hB
    have hdens : deltaP p < AddGroup.folnerUpperBanachDensity (Gp p) (e '' B) := by
      rwa [e.folnerUpperBanachDensity_image B]
    have huniv := thm_anyPrime_part2 p hdens
    refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    have hz : e z ∈ e '' B - e '' B := huniv ▸ Set.mem_univ (e z)
    rcases Set.mem_sub.mp hz with ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, hsub⟩
    refine Set.mem_sub.mpr ⟨b₁, hb₁, b₂, hb₂, e.injective ?_⟩
    rw [map_sub, hsub]

/-- **Theorem 1.4 (on `GpDirectSum p`)**: for every prime `p` and every
`c < 1 / 2 - 1 / (2 * p)`, there exists `A ⊆ F_p^ω` with `c < d*(A)` such that `A - A` does
not contain a Bohr neighborhood. -/
theorem thm_oddp_directSum (p : ℕ) [Fact p.Prime] {c : ℝ}
    (hc : c < 1 / 2 - 1 / (2 * (p : ℝ))) :
    ∃ A : Set (GpDirectSum p),
      c < AddGroup.folnerUpperBanachDensity (GpDirectSum p) A ∧
      ¬ AddCommGroup.IsBohrNbhd (A - A) := by
  have hε : 0 < deltaP p - c := by linarith [half_sub_inv_le_deltaP p]
  obtain ⟨A, hdens, hnot⟩ := (thm_anyPrime_directSum p).1 hε
  exact ⟨A, by linarith, hnot⟩

/-- **Lemma 1.5 (on `GpDirectSum p`)**: if `p` is an odd prime and `A ⊆ F_p^ω` has
`d*(A) > 1 / 2 - 1 / (2 * p)`, then `A - A = Set.univ`. -/
theorem lem_overCritical_directSum (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    {A : Set (GpDirectSum p)}
    (hA : 1 / 2 - 1 / (2 * (p : ℝ)) < AddGroup.folnerUpperBanachDensity (GpDirectSum p) A) :
    A - A = Set.univ := by
  have hp_ne2 : p ≠ 2 := by rintro rfl; rcases hodd with ⟨k, hk⟩; omega
  exact (thm_anyPrime_directSum p).2 (by rwa [deltaP_of_ne_two hp_ne2])

/-- **Theorem 1.8 (generalized to all primes `p` on `GpDirectSum p`)**: for every prime `p` and
`ε > 0`, there exist `A, S ⊆ F_p^ω` with `deltaP p - ε < d*(A)`, `S` dense in `Bohr (F_p^ω)`,
and `A + S` not piecewise Bohr. -/
theorem thm_pwBohr_directSum (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    ∃ A S : Set (GpDirectSum p),
      deltaP p - ε < AddGroup.folnerUpperBanachDensity (GpDirectSum p) A ∧
      Dense (Bohr.toBohr '' S) ∧
      ¬ AddCommGroup.IsPiecewiseBohr (A + S) := by
  let e : GpDirectSum p ≃+ Gp p := gpDirectSumAddEquivGp p
  obtain ⟨A, S, hdens, hS_dense, hnot_pw⟩ := thm_pwBohr p hε
  refine ⟨e ⁻¹' A, e ⁻¹' S, ?_, addEquiv_dense_toBohr_preimage e hS_dense, ?_⟩
  · rwa [e.folnerUpperBanachDensity_preimage A]
  · rw [addEquiv_preimage_add, e.isPiecewiseBohr_preimage]
    exact hnot_pw

/-- **Theorem 1.8 (exact odd-prime statement on `GpDirectSum p`)**: for every odd prime `p` and
`ε > 0`, there exist `S, A ⊆ F_p^ω` with `1 / 2 - 1 / (2 * p) - ε < d*(A)`, `S` dense in
`Bohr (F_p^ω)`, and `S + A` not piecewise Bohr. -/
theorem thm_pwBohr_odd_directSum (p : ℕ) [Fact p.Prime] (_hodd : Odd p) {ε : ℝ} (hε : 0 < ε) :
    ∃ S A : Set (GpDirectSum p),
      (1 / 2 : ℝ) - 1 / (2 * (p : ℝ)) - ε < AddGroup.folnerUpperBanachDensity (GpDirectSum p) A ∧
      Dense (Bohr.toBohr '' S) ∧
      ¬ AddCommGroup.IsPiecewiseBohr (S + A) := by
  obtain ⟨A, S, hdens, hS_dense, hnot_pw⟩ := thm_pwBohr_directSum p hε
  exact ⟨S, A, lt_of_le_of_lt (by linarith [half_sub_inv_le_deltaP p]) hdens,
    hS_dense, by rwa [add_comm]⟩

/-! ### Corollary 1.10: Dynamical recurrence separation -/

/-- **Corollary 1.10 (Part 1, in `Gp 2`)**: there exists `S ⊆ Gp 2` such that every translate
`g +ᵥ S` is a set of topological recurrence, while `S` is not a set of measurable recurrence. -/
theorem cor_dynamical_part1 :
    ∃ S : Set (Gp 2),
      (∀ g : Gp 2, IsTopologicalRecurrenceSet (g +ᵥ S)) ∧
      ¬ IsMeasurableRecurrenceSet S := by
  obtain ⟨A, _, S, _, hdens, hS_chrom, _, hdiff_disj, _⟩ :=
    exists_sets_p2_obstruction (ε := 1 / 4) (by norm_num)
  refine ⟨S, fun g ↦ isTopologicalRecurrenceSet_of_isChromaticallyIntersective (hS_chrom g), ?_⟩
  exact not_isMeasurableRecurrenceSet_of_disjoint_sub (by linarith)
    (hdiff_disj.mono_right Set.sdiff_subset)

/-- **Corollary 1.10 (Part 2, in `Gp p`)**: for every prime `p`, there exists `S ⊆ Gp p` dense
in the Bohr topology of `Gp p` that is not a set of measurable recurrence. -/
theorem cor_dynamical_part2 (p : ℕ) [Fact p.Prime] :
    ∃ S : Set (Gp p),
      Dense (Bohr.toBohr '' S) ∧
      ¬ IsMeasurableRecurrenceSet S := by
  obtain ⟨A, S, hdens, hS_dense, hdiff_disj, _⟩ :=
    exists_sets_bohr_obstruction p (ε := 1 / 6) (by norm_num)
  refine ⟨S, hS_dense, ?_⟩
  have hA_pos : 0 < AddGroup.folnerUpperBanachDensity (Gp p) A := by
    linarith [deltaP_ge_one_third p]
  exact not_isMeasurableRecurrenceSet_of_disjoint_sub hA_pos
    (hdiff_disj.mono_right Set.sdiff_subset)

/-- **Corollary 1.10 (combined, in `Gp`)**: (1) some `S ⊆ Gp 2` has every translate a set of
topological recurrence while `S` is not a set of measurable recurrence; and (2) for every prime
`p`, some Bohr-dense `S ⊆ Gp p` is not a set of measurable recurrence. -/
theorem cor_dynamical :
    (∃ S : Set (Gp 2),
      (∀ g : Gp 2, IsTopologicalRecurrenceSet (g +ᵥ S)) ∧
      ¬ IsMeasurableRecurrenceSet S) ∧
    (∀ p : ℕ, [Fact p.Prime] →
      ∃ S : Set (Gp p), Dense (Bohr.toBohr '' S) ∧ ¬ IsMeasurableRecurrenceSet S) :=
  ⟨cor_dynamical_part1, fun p _ ↦ cor_dynamical_part2 p⟩

/-- **Corollary 1.10 (combined, on `GpDirectSum`)**: (1) some `S ⊆ F_2^ω` has every translate a
set of topological recurrence while `S` is not a set of measurable recurrence; and (2) for every
prime `p`, some Bohr-dense `S ⊆ F_p^ω` is not a set of measurable recurrence. -/
theorem cor_dynamical_directSum :
    (∃ S : Set (GpDirectSum 2),
      (∀ g : GpDirectSum 2, IsTopologicalRecurrenceSet (g +ᵥ S)) ∧
      ¬ IsMeasurableRecurrenceSet S) ∧
    (∀ p : ℕ, [Fact p.Prime] →
      ∃ S : Set (GpDirectSum p),
        Dense (Bohr.toBohr '' S) ∧ ¬ IsMeasurableRecurrenceSet S) := by
  constructor
  · let e : GpDirectSum 2 ≃+ Gp 2 := gpDirectSumAddEquivGp 2
    obtain ⟨S, htop, hnot_meas⟩ := cor_dynamical_part1
    refine ⟨e ⁻¹' S, fun g ↦ ?_, ?_⟩
    · have hvadd : g +ᵥ (e ⁻¹' S) = e ⁻¹' (e g +ᵥ S) := by
        ext x
        simp only [Set.mem_vadd_set, Set.mem_preimage, vadd_eq_add]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨e y, hy, (map_add e g y).symm⟩
        · rintro ⟨s, hs, hgs⟩
          refine ⟨e.symm s, by simpa using hs, e.injective ?_⟩
          rw [map_add, e.apply_symm_apply, hgs]
      rw [hvadd, isTopologicalRecurrenceSet_preimage_addEquiv e]
      exact htop (e g)
    · rw [isMeasurableRecurrenceSet_preimage_addEquiv e]
      exact hnot_meas
  · intro p _
    let e : GpDirectSum p ≃+ Gp p := gpDirectSumAddEquivGp p
    obtain ⟨S, hdense, hnot_meas⟩ := cor_dynamical_part2 p
    exact ⟨e ⁻¹' S, addEquiv_dense_toBohr_preimage e hdense,
      (isMeasurableRecurrenceSet_preimage_addEquiv e S).not.mpr hnot_meas⟩

/-! ### Section 5.5: Open questions (Questions 5.16 and 5.17) -/

/-- **Question 5.16**: for a fixed odd prime `p`, does `χ(g + H_{n, k}) → ∞` as `k → ∞`,
independently of `n` (with `k ≤ n`) and `g ∈ F_p^n`? -/
def QuestionChromaticNumber (p : ℕ) : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ n k : ℕ, K ≤ k → k ≤ n → ∀ g : Fin n → ZMod p,
    (M : ENat) ≤ chromaticNumberSet (g +ᵥ finHammingBall p n k)

/-- **Question 5.17 Part (I)**: for a countable abelian group `G`, if every translate of `S` is a
set of topological recurrence, must there exist `S' ⊆ S` whose every translate is a set of
topological recurrence while `(S' - g) \ {0}` fails to be a set of measurable recurrence for all
`g ∈ G`? -/
def QuestionHereditaryPart1 (G : Type) [AddCommGroup G] [Countable G] : Prop :=
  ∀ S : Set G, (∀ g : G, IsTopologicalRecurrenceSet (g +ᵥ S)) →
    ∃ S' : Set G, S' ⊆ S ∧ (∀ g : G, IsTopologicalRecurrenceSet (g +ᵥ S')) ∧
      ∀ g : G, ¬ IsMeasurableRecurrenceSet (((-g) +ᵥ S') \ {0})

/-- **Question 5.17 Part (II)**: for a countable abelian group `G`, if `S ⊆ G` is a set of
topological recurrence, must there exist `S' ⊆ S` that is a set of topological recurrence but not
a set of measurable recurrence? -/
def QuestionHereditaryPart2 (G : Type) [AddCommGroup G] [Countable G] : Prop :=
  ∀ S : Set G, IsTopologicalRecurrenceSet S →
    ∃ S' : Set G, S' ⊆ S ∧ IsTopologicalRecurrenceSet S' ∧ ¬ IsMeasurableRecurrenceSet S'

/-- **Question 5.17 Part (III)**: for a countable abelian group `G`, if `S` is dense in `Bohr G`,
must there exist `S' ⊆ S` dense in `Bohr G` while `(S' - g) \ {0}` fails to be a set of
measurable recurrence for all `g ∈ G`? -/
def QuestionHereditaryPart3 (G : Type) [AddCommGroup G] [Countable G] : Prop :=
  ∀ S : Set G, Dense (Bohr.toBohr '' S) →
    ∃ S' : Set G, S' ⊆ S ∧ Dense (Bohr.toBohr '' S') ∧
      ∀ g : G, ¬ IsMeasurableRecurrenceSet (((-g) +ᵥ S') \ {0})

/-! ### Concrete `[Nontrivial]` specializations on `p = 2` and `p = 3` -/

/-- Concrete specialization of Theorem 1.2 for `c = 1 / 4`. -/
theorem thm_main_witness :
    ∃ A : Set (GpDirectSum 2),
      1 / 4 < AddGroup.folnerUpperBanachDensity (GpDirectSum 2) A ∧
      (∀ B : Set (GpDirectSum 2), ∀ g : GpDirectSum 2,
        AddCommGroup.IsPiecewiseSyndetic B → ¬ g +ᵥ (B - B) ⊆ A - A) ∧
      ¬ AddCommGroup.IsBohrNbhd (A - A) :=
  thm_main_directSum (by norm_num)

/-- Concrete specialization of Theorem 1.7 for `ε = 1 / 4`. -/
theorem thm_pwSynd_witness :
    ∃ S A : Set (GpDirectSum 2),
      3 / 4 < AddGroup.folnerUpperBanachDensity (GpDirectSum 2) A ∧
      (∀ g : GpDirectSum 2, IsChromaticallyIntersective (g +ᵥ S)) ∧
      ¬ AddCommGroup.IsPiecewiseSyndetic (S + A) := by
  obtain ⟨S, A, h1, h2, h3⟩ := thm_pwSynd_directSum (show (0 : ℝ) < 1 / 4 by norm_num)
  exact ⟨S, A, by linarith, h2, h3⟩

/-- Concrete specialization of Theorem 1.4 and Lemma 1.5 for `p = 2` and `ε = 1 / 4`. -/
theorem thm_anyPrime_two_witness :
    (∃ A : Set (Gp 2),
      1 / 4 < AddGroup.folnerUpperBanachDensity (Gp 2) A ∧
      ¬ AddCommGroup.IsBohrNbhd (A - A)) ∧
    (∀ {A : Set (Gp 2)},
      1 / 2 < AddGroup.folnerUpperBanachDensity (Gp 2) A → A - A = Set.univ) := by
  refine ⟨?_, fun hA ↦ thm_anyPrime_part2 2 (by rwa [deltaP_two])⟩
  obtain ⟨A, h1, h2⟩ := thm_anyPrime_part1 2 (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [deltaP_two] at h1
  exact ⟨A, by linarith, h2⟩

/-- Concrete specialization of Theorem 1.4 and Lemma 1.5 for `p = 3` and `ε = 1 / 6`. -/
theorem thm_anyPrime_three_witness :
    (∃ A : Set (Gp 3),
      1 / 6 < AddGroup.folnerUpperBanachDensity (Gp 3) A ∧
      ¬ AddCommGroup.IsBohrNbhd (A - A)) ∧
    (∀ {A : Set (Gp 3)},
      1 / 3 < AddGroup.folnerUpperBanachDensity (Gp 3) A → A - A = Set.univ) := by
  refine ⟨?_, fun hA ↦ thm_anyPrime_part2 3 (by rwa [deltaP_three])⟩
  obtain ⟨A, h1, h2⟩ := thm_anyPrime_part1 3 (show (0 : ℝ) < 1 / 6 by norm_num)
  rw [deltaP_three] at h1
  exact ⟨A, by linarith, h2⟩

/-- Concrete specialization of Theorem 1.8 for `p = 2` and `ε = 1 / 4`. -/
theorem thm_pwBohr_two_witness :
    ∃ A S : Set (Gp 2),
      1 / 4 < AddGroup.folnerUpperBanachDensity (Gp 2) A ∧
      Dense (Bohr.toBohr '' S) ∧
      ¬ AddCommGroup.IsPiecewiseBohr (A + S) := by
  obtain ⟨A, S, h1, h2, h3⟩ := thm_pwBohr 2 (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [deltaP_two] at h1
  exact ⟨A, S, by linarith, h2, h3⟩

/-- Concrete specialization of Theorem 1.8 for `p = 3` and `ε = 1 / 6`. -/
theorem thm_pwBohr_three_witness :
    ∃ A S : Set (Gp 3),
      1 / 6 < AddGroup.folnerUpperBanachDensity (Gp 3) A ∧
      Dense (Bohr.toBohr '' S) ∧
      ¬ AddCommGroup.IsPiecewiseBohr (A + S) := by
  obtain ⟨A, S, h1, h2, h3⟩ := thm_pwBohr 3 (show (0 : ℝ) < 1 / 6 by norm_num)
  rw [deltaP_three] at h1
  exact ⟨A, S, by linarith, h2, h3⟩

/-- Concrete specialization of Corollary 1.10 for `p = 2` and `p = 3` on `GpDirectSum`. -/
theorem cor_dynamical_witness :
    (∃ S : Set (GpDirectSum 2),
      (∀ g : GpDirectSum 2, IsTopologicalRecurrenceSet (g +ᵥ S)) ∧
      ¬ IsMeasurableRecurrenceSet S) ∧
    (∃ S : Set (GpDirectSum 3),
      Dense (Bohr.toBohr '' S) ∧ ¬ IsMeasurableRecurrenceSet S) :=
  ⟨cor_dynamical_directSum.1, cor_dynamical_directSum.2 3⟩

end Papers.arxiv_1608_01014
