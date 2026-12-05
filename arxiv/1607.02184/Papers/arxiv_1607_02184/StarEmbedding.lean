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

public import Papers.arxiv_1607_02184.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Metric Embedding into Stars

Formalizes Section 2.2 of David Eppstein, *"Maximizing the Sum of Radii of Disjoint Balls or
Disks"* (`arXiv:1607.02184`, `main.tex:128-140`).

## Main definitions

* `metricDiameter`: diameter `D = max_{i, j} d(p_i, p_j)` of a finite metric point set.
* `starTransformDist`, `starTransformPseudoMetricSpace`: transformed distance
  `d^*(i, j) = 2D - d(p_i, p_j)` (`0` on the diagonal) and its pseudometric space structure.
* `IsNoncontractiveStar`, `IsMinHubSum`: non-contractive star embeddings minimizing total hub
  distance `∑_i h_i`.

## Main results

* `IsMinHubSum.le_metricDiameter`: optimal hub distances satisfy `h_i ≤ D`.
* `optimal_starTransform_radii_le_diameter`: optimal radii in `(ι, d^*)` satisfy `r_i ≤ D`.
* `starEmbedding_iff_maxRadiusSum`: exact equivalence between minimum-average-hub-distance star
  embeddings and maximum-radius-sum ball packings in `(ι, d^*)` via `r_i = D - h_i`.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

/-- Diameter `D = max_{i, j} d(p_i, p_j)` of a finite family of points (`main.tex:137`). -/
noncomputable def metricDiameter (p : ι → X) : ℝ :=
  if h : (univ : Finset (ι × ι)).Nonempty then
    (univ : Finset (ι × ι)).sup' h fun q ↦ dist (p q.1) (p q.2)
  else 0

theorem dist_le_metricDiameter (p : ι → X) (i j : ι) :
    dist (p i) (p j) ≤ metricDiameter p := by
  have hne : (univ : Finset (ι × ι)).Nonempty := ⟨(i, j), mem_univ _⟩
  simp only [metricDiameter, hne, ↓reduceDIte]
  exact Finset.le_sup' (f := fun q : ι × ι ↦ dist (p q.1) (p q.2)) (mem_univ (i, j))

theorem metricDiameter_nonneg (p : ι → X) : 0 ≤ metricDiameter p := by
  by_cases h : (univ : Finset (ι × ι)).Nonempty
  · obtain ⟨⟨i, j⟩, _⟩ := h
    exact dist_nonneg.trans (dist_le_metricDiameter p i j)
  · simp [metricDiameter, h]

theorem exists_dist_eq_metricDiameter [Nonempty ι] (p : ι → X) :
    ∃ i j : ι, dist (p i) (p j) = metricDiameter p := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : (univ : Finset (ι × ι)).Nonempty := ⟨(i₀, i₀), mem_univ _⟩
  simp only [metricDiameter, hne, ↓reduceDIte]
  obtain ⟨⟨i, j⟩, _, hij⟩ :=
    Finset.exists_mem_eq_sup' hne (fun q : ι × ι ↦ dist (p q.1) (p q.2))
  exact ⟨i, j, hij.symm⟩

/-- Transformed distance `d^*(i, j) = 2D - d(p_i, p_j)` for `i ≠ j` and `0` for `i = j`
(`main.tex:138`). -/
noncomputable def starTransformDist [DecidableEq ι] (p : ι → X) (i j : ι) : ℝ :=
  if i = j then 0 else 2 * metricDiameter p - dist (p i) (p j)

theorem starTransformDist_nonneg [DecidableEq ι] (p : ι → X) (i j : ι) :
    0 ≤ starTransformDist p i j := by
  unfold starTransformDist
  split_ifs
  · exact le_rfl
  · have h1 := dist_le_metricDiameter p i j
    have h2 := metricDiameter_nonneg p
    linarith

theorem starTransformDist_self [DecidableEq ι] (p : ι → X) (i : ι) :
    starTransformDist p i i = 0 := by
  simp [starTransformDist]

theorem starTransformDist_comm [DecidableEq ι] (p : ι → X) (i j : ι) :
    starTransformDist p i j = starTransformDist p j i := by
  unfold starTransformDist
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h, dist_comm]

theorem starTransformDist_triangle [DecidableEq ι] (p : ι → X) (i j k : ι) :
    starTransformDist p i k ≤ starTransformDist p i j + starTransformDist p j k := by
  unfold starTransformDist
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    have h1 := starTransformDist_nonneg p i j
    have h2 := starTransformDist_nonneg p j i
    unfold starTransformDist at h1 h2
    linarith
  · by_cases hij : i = j
    · subst hij; simp [hik]
    · by_cases hjk : j = k
      · subst hjk; simp [hik]
      · simp only [hik, hij, hjk, ↓reduceIte]
        have h1 := dist_le_metricDiameter p i j
        have h2 := dist_le_metricDiameter p j k
        have h3 : 0 ≤ dist (p i) (p k) := dist_nonneg
        linarith

/-- The transformed space `(ι, d^*)` is a pseudometric space (`main.tex:138`). -/
@[instance_reducible]
noncomputable def starTransformPseudoMetricSpace [DecidableEq ι] (p : ι → X) :
    PseudoMetricSpace ι where
  dist := starTransformDist p
  dist_self := starTransformDist_self p
  dist_comm := starTransformDist_comm p
  dist_triangle := starTransformDist_triangle p

theorem starTransformPseudoMetricSpace_dist [DecidableEq ι] (p : ι → X) (i j : ι) :
    (starTransformPseudoMetricSpace p).dist i j = starTransformDist p i j := by
  rfl

omit [Fintype ι] in
/-- Non-contractive star embedding: hub distances `h_i ≥ 0` satisfying `d(p_i, p_j) ≤ h_i + h_j`
for all `i ≠ j` (`main.tex:128-129`). -/
def IsNoncontractiveStar (p : ι → X) (h : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ h i) ∧ ∀ i j, i ≠ j → dist (p i) (p j) ≤ h i + h j

omit [Fintype ι] in
theorem isNoncontractiveStar_iff {p : ι → X} {h : ι → ℝ} :
    IsNoncontractiveStar p h ↔
      (∀ i, 0 ≤ h i) ∧ ∀ i j, i ≠ j → dist (p i) (p j) ≤ h i + h j :=
  Iff.rfl

/-- `h` minimizes the sum of hub distances among all non-contractive star embeddings of `p`
(`main.tex:128-129`). -/
def IsMinHubSum (p : ι → X) (h : ι → ℝ) : Prop :=
  IsNoncontractiveStar p h ∧ ∀ h', IsNoncontractiveStar p h' → ∑ i, h i ≤ ∑ i, h' i

theorem isMinHubSum_iff {p : ι → X} {h : ι → ℝ} :
    IsMinHubSum p h ↔
      IsNoncontractiveStar p h ∧ ∀ h', IsNoncontractiveStar p h' → ∑ i, h i ≤ ∑ i, h' i :=
  Iff.rfl

/-- Every optimal hub-distance assignment satisfies `h_i ≤ D` (`main.tex:137`). -/
theorem IsMinHubSum.le_metricDiameter {p : ι → X} {h : ι → ℝ} (hh : IsMinHubSum p h) (i : ι) :
    h i ≤ metricDiameter p := by
  classical
  by_contra hgt
  push Not at hgt
  let h' : ι → ℝ := Function.update h i (metricDiameter p)
  have hfeas : IsNoncontractiveStar p h' := by
    refine ⟨fun j ↦ ?_, fun a b hab ↦ ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa [h'] using metricDiameter_nonneg p
      · simpa [h', hj] using hh.1.1 j
    · by_cases ha : a = i
      · subst ha
        have hb : b ≠ a := hab.symm
        simp only [h', Function.update_self, Function.update_of_ne hb]
        linarith [dist_le_metricDiameter p a b, hh.1.1 b]
      · by_cases hb : b = i
        · subst hb
          simp only [h', Function.update_self, Function.update_of_ne ha]
          linarith [dist_le_metricDiameter p a b, hh.1.1 a]
        · simp only [h', Function.update_of_ne ha, Function.update_of_ne hb]
          exact hh.1.2 a b hab
  have hle := hh.2 h' hfeas
  have hsum : ∑ j, h' j = ∑ j, h j + (metricDiameter p - h i) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ h (mem_univ i)]
    have hrest : ∑ j ∈ univ.erase i, h' j = ∑ j ∈ univ.erase i, h j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (mem_erase.mp hj).1 _ _
    rw [hrest]
    simp only [h', Function.update_self]
    ring
  linarith

private theorem dist_eq_metricDiameter_of_card_two {p : ι → X} (h2 : Fintype.card ι = 2)
    {i j : ι} (hij : i ≠ j) : dist (p i) (p j) = metricDiameter p := by
  classical
  apply le_antisymm (dist_le_metricDiameter p i j)
  let _ : Nonempty ι := ⟨i⟩
  obtain ⟨a, b, hab⟩ := exists_dist_eq_metricDiameter p
  rw [← hab]
  have huniv : ({i, j} : Finset ι) = univ := by
    refine Finset.eq_of_subset_of_card_le (fun _ _ ↦ mem_univ _) ?_
    rw [Finset.card_pair hij, Finset.card_univ, h2]
  have ha : a = i ∨ a = j := by
    have hmem : a ∈ ({i, j} : Finset ι) := huniv.symm ▸ mem_univ a
    simpa using hmem
  have hb : b = i ∨ b = j := by
    have hmem : b ∈ ({i, j} : Finset ι) := huniv.symm ▸ mem_univ b
    simpa using hmem
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [dist_nonneg]
  · exact le_rfl
  · rw [dist_comm]
  · simp [dist_nonneg]

/-- Every optimal nonoverlapping radius assignment in the transformed metric `(ι, d^*)` satisfies
`r_i ≤ D`, ensuring `h_i = D - r_i ≥ 0`. -/
theorem optimal_starTransform_radii_le_diameter [DecidableEq ι] {p : ι → X}
    (hcard : 2 ≤ Fintype.card ι) {r : ι → ℝ}
    (hopt : @IsMaxRadiusSum ι ι _ (starTransformPseudoMetricSpace p).toDist id r) (i : ι) :
    r i ≤ metricDiameter p := by
  let _ := starTransformPseudoMetricSpace p
  rw [isMaxRadiusSum_iff, isNonoverlappingRadii_iff] at hopt
  have hdist_eq : ∀ a b : ι, (starTransformPseudoMetricSpace p).dist a b =
      starTransformDist p a b := starTransformPseudoMetricSpace_dist p
  by_contra hgt
  push Not at hgt
  by_cases h2 : Fintype.card ι = 2
  · obtain ⟨j, hj⟩ : ∃ j : ι, j ≠ i := by
      by_contra hall
      push Not at hall
      have : Fintype.card ι ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      omega
    have hpair := hopt.1.2 i j hj.symm
    change r i + r j ≤ (starTransformPseudoMetricSpace p).dist i j at hpair
    rw [hdist_eq] at hpair
    simp only [starTransformDist, hj.symm, ↓reduceIte] at hpair
    have hdiam := dist_eq_metricDiameter_of_card_two (p := p) h2 hj.symm
    linarith [hopt.1.1 j]
  · have h3 : 3 ≤ Fintype.card ι := by omega
    set ε := r i - metricDiameter p
    have hε : 0 < ε := sub_pos.mpr hgt
    let r' : ι → ℝ := fun j ↦ if j = i then metricDiameter p else r j + ε
    have hfeas : @IsNonoverlappingRadii ι ι (starTransformPseudoMetricSpace p).toDist id r' := by
      rw [isNonoverlappingRadii_iff]
      refine ⟨fun j ↦ ?_, fun a b hab ↦ ?_⟩
      · by_cases hj : j = i
        · subst hj; simpa [r'] using metricDiameter_nonneg p
        · simp only [r', hj, ↓reduceIte]; linarith [hopt.1.1 j]
      · change r' a + r' b ≤ (starTransformPseudoMetricSpace p).dist a b
        rw [hdist_eq]
        simp only [starTransformDist, hab, ↓reduceIte]
        by_cases ha : a = i
        · subst ha
          have hb : b ≠ a := hab.symm
          have hpair := hopt.1.2 a b hab
          change r a + r b ≤ (starTransformPseudoMetricSpace p).dist a b at hpair
          rw [hdist_eq] at hpair
          simp only [starTransformDist, hab, ↓reduceIte] at hpair
          simp only [r', ↓reduceIte, hb, ε]
          linarith
        · by_cases hb : b = i
          · subst hb
            have hpair := hopt.1.2 a b hab
            change r a + r b ≤ (starTransformPseudoMetricSpace p).dist a b at hpair
            rw [hdist_eq] at hpair
            simp only [starTransformDist, hab, ↓reduceIte] at hpair
            simp only [r', ha, ↓reduceIte, ε]
            linarith
          · have hia := hopt.1.2 i a (Ne.symm ha)
            have hib := hopt.1.2 i b (Ne.symm hb)
            change r i + r a ≤ (starTransformPseudoMetricSpace p).dist i a at hia
            change r i + r b ≤ (starTransformPseudoMetricSpace p).dist i b at hib
            rw [hdist_eq] at hia hib
            simp only [starTransformDist, Ne.symm ha, Ne.symm hb, ↓reduceIte] at hia hib
            have htri := dist_triangle (p a) (p i) (p b)
            rw [dist_comm (p a) (p i)] at htri
            simp only [r', ha, hb, ↓reduceIte, ε]
            linarith
    have hsum_le := hopt.2 r' hfeas
    have hsum_eq : radiusSum r' = radiusSum r + ((Fintype.card ι : ℝ) - 2) * ε := by
      rw [radiusSum_eq_sum, radiusSum_eq_sum, ← Finset.add_sum_erase _ r' (mem_univ i),
        ← Finset.add_sum_erase _ r (mem_univ i)]
      have hrest : ∑ j ∈ univ.erase i, r' j =
          ∑ j ∈ univ.erase i, r j + ((Fintype.card ι : ℝ) - 1) * ε := by
        have h1 : ∑ j ∈ univ.erase i, r' j = ∑ j ∈ univ.erase i, (r j + ε) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [r', (mem_erase.mp hj).1]
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (mem_univ i), Finset.card_univ]
        have hcard1 : 1 ≤ Fintype.card ι := by omega
        rw [Nat.cast_sub hcard1, Nat.cast_one]
      rw [hrest]
      simp only [r', ↓reduceIte, ε]
      ring
    have hcard_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast h3
      linarith
    nlinarith

/-- Exact equivalence between minimum-average-hub-distance star embeddings of `(ι, p)` and
maximum-radius-sum ball packings in `(ι, d^*)` via `r_i = D - h_i` (`main.tex:137-139`). -/
theorem starEmbedding_iff_maxRadiusSum [DecidableEq ι] {p : ι → X}
    (hcard : 2 ≤ Fintype.card ι) (h : ι → ℝ) :
    IsMinHubSum p h ↔
      @IsMaxRadiusSum ι ι _ (starTransformPseudoMetricSpace p).toDist id
        (fun i ↦ metricDiameter p - h i) := by
  let _ := starTransformPseudoMetricSpace p
  have hdist_eq : ∀ a b : ι, (starTransformPseudoMetricSpace p).dist a b =
      starTransformDist p a b := starTransformPseudoMetricSpace_dist p
  constructor
  · intro hh
    rw [isMaxRadiusSum_iff, isNonoverlappingRadii_iff]
    refine ⟨⟨fun i ↦ sub_nonneg.mpr (hh.le_metricDiameter i), fun i j hij ↦ ?_⟩, fun r' hr' ↦ ?_⟩
    · change (metricDiameter p - h i) + (metricDiameter p - h j) ≤
          (starTransformPseudoMetricSpace p).dist i j
      rw [hdist_eq]
      simp only [starTransformDist, hij, ↓reduceIte]
      linarith [hh.1.2 i j hij]
    · rw [isNonoverlappingRadii_iff] at hr'
      by_cases hleD : ∀ i, r' i ≤ metricDiameter p
      · let h' : ι → ℝ := fun i ↦ metricDiameter p - r' i
        have hh' : IsNoncontractiveStar p h' := by
          refine ⟨fun i ↦ sub_nonneg.mpr (hleD i), fun i j hij ↦ ?_⟩
          have hpair := hr'.2 i j hij
          change r' i + r' j ≤ (starTransformPseudoMetricSpace p).dist i j at hpair
          rw [hdist_eq] at hpair
          simp only [starTransformDist, hij, ↓reduceIte] at hpair
          simp only [h']; linarith
        have hsum := hh.2 h' hh'
        rw [radiusSum_eq_sum, radiusSum_eq_sum, Finset.sum_sub_distrib]
        simp only [h', Finset.sum_sub_distrib] at hsum
        linarith
      · push Not at hleD
        obtain ⟨i₀, hi₀⟩ := hleD
        by_cases h2 : Fintype.card ι = 2
        · obtain ⟨j, hj⟩ : ∃ j : ι, j ≠ i₀ := by
            by_contra hall; push Not at hall
            have : Fintype.card ι ≤ 1 :=
              Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
            omega
          have hpair := hr'.2 i₀ j hj.symm
          change r' i₀ + r' j ≤ (starTransformPseudoMetricSpace p).dist i₀ j at hpair
          rw [hdist_eq] at hpair
          simp only [starTransformDist, hj.symm, ↓reduceIte] at hpair
          have hdiam := dist_eq_metricDiameter_of_card_two (p := p) h2 hj.symm
          linarith [hr'.1 j]
        · have h3 : 3 ≤ Fintype.card ι := by omega
          set ε := r' i₀ - metricDiameter p
          have hε : 0 < ε := sub_pos.mpr hi₀
          let r'' : ι → ℝ := fun j ↦ if j = i₀ then metricDiameter p else r' j + ε
          have hr''_le : ∀ j, r'' j ≤ metricDiameter p := by
            intro j
            by_cases hj : j = i₀
            · subst hj; simp [r'']
            · have hpair := hr'.2 i₀ j (Ne.symm hj)
              change r' i₀ + r' j ≤ (starTransformPseudoMetricSpace p).dist i₀ j at hpair
              rw [hdist_eq] at hpair
              simp only [starTransformDist, Ne.symm hj, ↓reduceIte] at hpair
              have hdn : 0 ≤ dist (p i₀) (p j) := dist_nonneg
              simp only [r'', hj, ↓reduceIte, ε]
              linarith
          let h'' : ι → ℝ := fun j ↦ metricDiameter p - r'' j
          have hh'' : IsNoncontractiveStar p h'' := by
            refine ⟨fun j ↦ sub_nonneg.mpr (hr''_le j), fun a b hab ↦ ?_⟩
            by_cases ha : a = i₀
            · subst ha
              have hb : b ≠ a := hab.symm
              have hpair := hr'.2 a b hab
              change r' a + r' b ≤ (starTransformPseudoMetricSpace p).dist a b at hpair
              rw [hdist_eq] at hpair
              simp only [starTransformDist, hab, ↓reduceIte] at hpair
              simp only [h'', r'', ↓reduceIte, hb, ε]; linarith
            · by_cases hb : b = i₀
              · subst hb
                have hpair := hr'.2 a b hab
                change r' a + r' b ≤ (starTransformPseudoMetricSpace p).dist a b at hpair
                rw [hdist_eq] at hpair
                simp only [starTransformDist, hab, ↓reduceIte] at hpair
                simp only [h'', r'', ha, ↓reduceIte, ε]; linarith
              · have hia := hr'.2 i₀ a (Ne.symm ha)
                have hib := hr'.2 i₀ b (Ne.symm hb)
                change r' i₀ + r' a ≤ (starTransformPseudoMetricSpace p).dist i₀ a at hia
                change r' i₀ + r' b ≤ (starTransformPseudoMetricSpace p).dist i₀ b at hib
                rw [hdist_eq] at hia hib
                simp only [starTransformDist, Ne.symm ha, Ne.symm hb, ↓reduceIte] at hia hib
                have htri := dist_triangle (p a) (p i₀) (p b)
                rw [dist_comm (p a) (p i₀)] at htri
                simp only [h'', r'', ha, hb, ↓reduceIte, ε]; linarith
          have hsum := hh.2 h'' hh''
          have hdiff : radiusSum r'' = radiusSum r' + ((Fintype.card ι : ℝ) - 2) * ε := by
            rw [radiusSum_eq_sum, radiusSum_eq_sum, ← Finset.add_sum_erase _ r'' (mem_univ i₀),
              ← Finset.add_sum_erase _ r' (mem_univ i₀)]
            have hrest : ∑ j ∈ univ.erase i₀, r'' j =
                ∑ j ∈ univ.erase i₀, r' j + ((Fintype.card ι : ℝ) - 1) * ε := by
              have h1 : ∑ j ∈ univ.erase i₀, r'' j = ∑ j ∈ univ.erase i₀, (r' j + ε) :=
                Finset.sum_congr rfl fun j hj ↦ by simp [r'', (mem_erase.mp hj).1]
              rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                Finset.card_erase_of_mem (mem_univ i₀), Finset.card_univ]
              have hcard1 : 1 ≤ Fintype.card ι := by omega
              rw [Nat.cast_sub hcard1, Nat.cast_one]
            rw [hrest]
            simp only [r'', ↓reduceIte, ε]
            ring
          have hcard_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) - 2 := by
            have : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast h3
            linarith
          simp only [h'', Finset.sum_sub_distrib] at hsum
          rw [radiusSum_eq_sum, radiusSum_eq_sum] at hdiff ⊢
          rw [Finset.sum_sub_distrib]
          nlinarith
  · intro hopt
    have hle := optimal_starTransform_radii_le_diameter hcard hopt
    rw [isMaxRadiusSum_iff, isNonoverlappingRadii_iff] at hopt
    refine ⟨⟨fun i ↦ by linarith [hle i], fun i j hij ↦ ?_⟩, fun h' hh' ↦ ?_⟩
    · have hpair := hopt.1.2 i j hij
      change (metricDiameter p - h i) + (metricDiameter p - h j) ≤
          (starTransformPseudoMetricSpace p).dist i j at hpair
      rw [hdist_eq] at hpair
      simp only [starTransformDist, hij, ↓reduceIte] at hpair
      linarith
    · let h'' : ι → ℝ := fun i ↦ min (h' i) (metricDiameter p)
      have hh''_le : ∀ i, h'' i ≤ h' i := fun i ↦ min_le_left _ _
      have hr'' : @IsNonoverlappingRadii ι ι (starTransformPseudoMetricSpace p).toDist id
          (fun i ↦ metricDiameter p - h'' i) := by
        rw [isNonoverlappingRadii_iff]
        refine ⟨fun i ↦ sub_nonneg.mpr (min_le_right _ _), fun i j hij ↦ ?_⟩
        change (metricDiameter p - h'' i) + (metricDiameter p - h'' j) ≤
            (starTransformPseudoMetricSpace p).dist i j
        rw [hdist_eq]
        simp only [starTransformDist, hij, ↓reduceIte]
        have h1 : dist (p i) (p j) ≤ h'' i + h'' j := by
          simp only [h'']
          rcases le_total (h' i) (metricDiameter p) with hi | hi <;>
            rcases le_total (h' j) (metricDiameter p) with hj | hj
          · rw [min_eq_left hi, min_eq_left hj]; exact hh'.2 i j hij
          · rw [min_eq_left hi, min_eq_right hj]
            linarith [dist_le_metricDiameter p i j, hh'.1 i]
          · rw [min_eq_right hi, min_eq_left hj]
            linarith [dist_le_metricDiameter p i j, hh'.1 j]
          · rw [min_eq_right hi, min_eq_right hj]
            linarith [dist_le_metricDiameter p i j, metricDiameter_nonneg p]
        linarith
      have hsum_r := hopt.2 (fun i ↦ metricDiameter p - h'' i) hr''
      rw [radiusSum_eq_sum, radiusSum_eq_sum, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib] at hsum_r
      have hsum_h : ∑ i, h'' i ≤ ∑ i, h' i := Finset.sum_le_sum fun i _ ↦ hh''_le i
      linarith

end Papers.arxiv_1607_02184
