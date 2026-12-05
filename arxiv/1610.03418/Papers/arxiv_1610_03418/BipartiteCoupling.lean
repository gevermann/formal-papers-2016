module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa J. Infeld, "Uniform Avoidance Coupling
   of Simple Random Walks", arXiv:1610.03418, https://arxiv.org/abs/1610.03418. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_1610_03418.SRWUniform

/-!
# Bipartite Uniform Avoidance Coupling and Entropy Excess

This module formalizes Example 5.2 of Ewa J. Infeld, *Uniform Avoidance Coupling of Simple Random
Walks* (`arXiv:1610.03418v1`) under standard Lean axioms. It constructs the explicit three-case
transition distribution `bipartiteCouplingPMF` on any finite nonempty bipartite graph with minimum
degree at least `2`, verifies closedness on same-side distinct pairs and exact simple random walk
marginals, establishes strict Shannon entropy excess over `max (log d(x), log d(y))`, and
exhibits `completeBipartiteGraph (Fin 3) (Fin 3)` as a higher-entropy witness.

## Main declarations & source correspondence

* `uac2.tex:491-532` (Example 5.2): `bipartiteSameSideSet`, `bipartiteStepDen`,
  `bipartiteStepNum`, `bipartiteCouplingPMF`, `bipartiteCouplingPMF_mem_bipartiteSameSideSet`,
  `bipartiteCouplingPMF_map_fst`, `bipartiteCouplingPMF_map_snd`,
  `exists_isUniformSRWAvoidanceCoupling_of_isBipartiteWith`,
  `admitsUniformSRWAvoidanceCoupling_of_isBipartiteWith`,
  `admitsUniformSRWAvoidanceCoupling_of_isBipartite`,
  `log_degree_lt_shannonEntropyReal_bipartiteCoupling`,
  `exists_isUniformSRWAvoidanceCoupling_completeBipartiteFin3`.
-/

public section

namespace Papers.arxiv_1610_03418

open MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability InformationTheory
open scoped ENNReal

section BipartiteExample

private noncomputable def natRatioPMF {α : Type*} [Fintype α] (w : α → ℕ) (den : ℕ)
    (hden : 0 < den) (hsum : ∑ a, w a = den) : PMF α :=
  PMF.ofFintype (fun a ↦ (w a : ℝ≥0∞) * (den : ℝ≥0∞)⁻¹) (by
    rw [← Finset.sum_mul, ← Nat.cast_sum, hsum,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hden.ne') (ENNReal.natCast_ne_top _)])

@[simp]
private theorem natRatioPMF_apply {α : Type*} [Fintype α] (w : α → ℕ) (den : ℕ)
    (hden : 0 < den) (hsum : ∑ a, w a = den) (a : α) :
    natRatioPMF w den hden hsum a = (w a : ℝ≥0∞) * (den : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ a

/-- Set of distinct vertex pairs lying on the same side of a bipartition `(V₁, V₂)`. -/
def bipartiteSameSideSet {V : Type*} (V₁ V₂ : Set V) : Set (V × V) :=
  {q : V × V | ((q.1 ∈ V₁ ∧ q.2 ∈ V₁) ∨ (q.1 ∈ V₂ ∧ q.2 ∈ V₂)) ∧ q.1 ≠ q.2}

theorem bipartiteSameSideSet_def {V : Type*} (V₁ V₂ : Set V) :
    bipartiteSameSideSet V₁ V₂ =
      {q : V × V | ((q.1 ∈ V₁ ∧ q.2 ∈ V₁) ∨ (q.1 ∈ V₂ ∧ q.2 ∈ V₂)) ∧ q.1 ≠ q.2} := by rfl

@[simp]
theorem mem_bipartiteSameSideSet {V : Type*} (V₁ V₂ : Set V) (q : V × V) :
    q ∈ bipartiteSameSideSet V₁ V₂ ↔
      ((q.1 ∈ V₁ ∧ q.2 ∈ V₁) ∨ (q.1 ∈ V₂ ∧ q.2 ∈ V₂)) ∧ q.1 ≠ q.2 :=
  Iff.rfl

/-- In a nonempty finite bipartite graph of minimum degree at least `2`, `bipartiteSameSideSet` is
nonempty and contains only distinct non-adjacent pairs. -/
theorem bipartiteSameSideSet_nonempty_and_not_adj {V : Type*} [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {V₁ V₂ : Set V} (hbi : G.IsBipartiteWith V₁ V₂)
    (hdeg2 : ∀ v, 2 ≤ G.degree v) :
    (bipartiteSameSideSet V₁ V₂).Nonempty ∧
      ∀ q ∈ bipartiteSameSideSet V₁ V₂, q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2 := by
  classical
  refine ⟨?_, fun q hq ↦ ⟨hq.2, fun hadj ↦ ?_⟩⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have h0 : 0 < (G.neighborFinset v₀).card := by
      rw [G.card_neighborFinset_eq_degree]; have := hdeg2 v₀; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp h0
    have hvw : G.Adj v₀ w := (G.mem_neighborFinset v₀ w).mp hw
    have herase : 0 < ((G.neighborFinset w).erase v₀).card := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w v₀).mpr hvw.symm),
        G.card_neighborFinset_eq_degree]
      have := hdeg2 w; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp herase
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (Finset.mem_erase.mp hu).2
    rcases hbi.mem_of_adj hvw with ⟨hv1, hw2'⟩ | ⟨hv2, hw1⟩
    · exact ⟨(v₀, u), Or.inl ⟨hv1, hbi.mem_of_mem_adj' hw2' hwu.symm⟩,
        (Finset.mem_erase.mp hu).1.symm⟩
    · exact ⟨(v₀, u), Or.inr ⟨hv2, hbi.mem_of_mem_adj hw1 hwu⟩,
        (Finset.mem_erase.mp hu).1.symm⟩
  · rcases hq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.disjoint_left.mp hbi.disjoint h2 (hbi.mem_of_mem_adj h1 hadj)
    · exact Set.disjoint_right.mp hbi.disjoint h2 (hbi.mem_of_mem_adj' h1 hadj.symm)

/-- Normalization denominator for `bipartiteCouplingPMF` at `(x, y)`. -/
noncomputable def bipartiteStepDen {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (x y : V) : ℕ := by
  classical
  exact let c := (G.neighborFinset x ∩ G.neighborFinset y).card
    if c = 0 then G.degree x * G.degree y
    else if c = 1 then G.degree x * G.degree y * (G.degree x - 1) * (G.degree y - 1)
    else G.degree x * G.degree y * (c - 1)

/-- Unnormalized transition weight for `bipartiteCouplingPMF` from `(x, y)` to `p`. -/
noncomputable def bipartiteStepNum {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (x y : V) (p : V × V) : ℕ := by
  classical
  exact
    let C := G.neighborFinset x ∩ G.neighborFinset y
    let c := C.card
    let dx := G.degree x
    let dy := G.degree y
    if G.Adj x p.1 ∧ G.Adj y p.2 ∧ p.1 ≠ p.2 then
      if c = 0 then 1
      else if c = 1 then
        if p.1 ∈ C then dy * (dx - 1)
        else if p.2 ∈ C then dx * (dy - 1)
        else dx * dy - dx - dy
      else
        if p.1 ∈ C ∧ p.2 ∈ C then c else c - 1
    else 0

private noncomputable def bipartiteRowVal {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (x y : V) : ℕ := by
  classical
  exact let c := (G.neighborFinset x ∩ G.neighborFinset y).card
    if c = 0 then G.degree y
    else if c = 1 then G.degree y * (G.degree x - 1) * (G.degree y - 1)
    else G.degree y * (c - 1)

private theorem inter_dec_eq {V : Type*} (d₁ d₂ : DecidableEq V) (A B : Finset V) :
    (let _ : DecidableEq V := d₁; A ∩ B) = (let _ : DecidableEq V := d₂; A ∩ B) := by
  cases Subsingleton.elim d₁ d₂; rfl

private theorem bipartiteStepDen_eq_mul_rowVal {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (x y : V) :
    bipartiteStepDen G x y = G.degree x * bipartiteRowVal G x y := by
  classical
  dsimp only [bipartiteStepDen, bipartiteRowVal]; split_ifs <;> ring

private theorem bipartiteStepDen_pos {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg2 : ∀ v, 2 ≤ G.degree v) (x y : V) :
    0 < bipartiteStepDen G x y := by
  classical
  have hdx := hdeg2 x; have hdy := hdeg2 y
  dsimp only [bipartiteStepDen]
  split_ifs with hc0 hc1
  · exact Nat.mul_pos (by omega) (by omega)
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  · have hc2 : 2 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by omega
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

private theorem bipartiteStepDen_swap {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (x y : V) :
    bipartiteStepDen G y x = bipartiteStepDen G x y := by
  classical
  dsimp only [bipartiteStepDen]; rw [Finset.inter_comm]; split_ifs <;> ring

private theorem bipartiteStepNum_swap {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (x y x' y' : V) :
    bipartiteStepNum G y x (y', x') = bipartiteStepNum G x y (x', y') := by
  classical
  dsimp only [bipartiteStepNum]
  rw [Finset.inter_comm]
  by_cases hadj : G.Adj x x' ∧ G.Adj y y' ∧ x' ≠ y'
  · rcases hadj with ⟨hx, hy, hne⟩
    have h1 : G.Adj x x' ∧ G.Adj y y' ∧ x' ≠ y' := ⟨hx, hy, hne⟩
    have h2 : G.Adj y y' ∧ G.Adj x x' ∧ y' ≠ x' := ⟨hy, hx, hne.symm⟩
    simp only [eq_true h1, eq_true h2, ↓reduceIte]
    by_cases hc0 : (G.neighborFinset x ∩ G.neighborFinset y).card = 0
    · simp only [eq_true hc0, ↓reduceIte]
    · by_cases hc1 : (G.neighborFinset x ∩ G.neighborFinset y).card = 1
      · simp only [eq_false hc0, eq_true hc1, ↓reduceIte]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
        have hmem : ∀ u, u ∈ G.neighborFinset x ∩ G.neighborFinset y ↔ u = z :=
          fun u ↦ by rw [hz, Finset.mem_singleton]
        simp only [hmem]
        by_cases hyz : y' = z <;> by_cases hxz : x' = z
        · exact absurd (hxz.trans hyz.symm) hne
        · simp only [eq_true hyz, eq_false hxz, ↓reduceIte]
        · simp only [eq_false hyz, eq_true hxz, ↓reduceIte]
        · simp only [eq_false hyz, eq_false hxz, ↓reduceIte]
          rw [mul_comm (G.degree y), Nat.sub_sub, Nat.sub_sub, add_comm (G.degree y)]
      · have hand : (y' ∈ G.neighborFinset x ∩ G.neighborFinset y ∧
            x' ∈ G.neighborFinset x ∩ G.neighborFinset y) ↔
            (x' ∈ G.neighborFinset x ∩ G.neighborFinset y ∧
            y' ∈ G.neighborFinset x ∩ G.neighborFinset y) := and_comm
        simp only [eq_false hc0, eq_false hc1, ↓reduceIte, hand]
  · have nhadj' : ¬ (G.Adj y y' ∧ G.Adj x x' ∧ y' ≠ x') := fun h ↦ hadj ⟨h.2.1, h.1, h.2.2.symm⟩
    simp only [eq_false hadj, eq_false nhadj', ↓reduceIte]

private theorem bipartiteStepNum_c0 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {x y x' y' : V} (hx : G.Adj x x')
    (hy : G.Adj y y') (hne : x' ≠ y') (hc0 : (G.neighborFinset x ∩ G.neighborFinset y).card = 0) :
    bipartiteStepNum G x y (x', y') = 1 := by
  dsimp only [bipartiteStepNum]; rw [inter_dec_eq (Classical.decEq V) ‹DecidableEq V›]
  simp only [eq_true hx, eq_true hy, eq_true hne, true_and, eq_true hc0, ↓reduceIte]

private theorem bipartiteStepNum_c1_left {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {x y z y' : V} (hx : G.Adj x z) (hy : G.Adj y y')
    (hne : z ≠ y') (hc1 : (G.neighborFinset x ∩ G.neighborFinset y).card = 1)
    (hz : z ∈ G.neighborFinset x ∩ G.neighborFinset y) :
    bipartiteStepNum G x y (z, y') = G.degree y * (G.degree x - 1) := by
  dsimp only [bipartiteStepNum]; rw [inter_dec_eq (Classical.decEq V) ‹DecidableEq V›]
  simp only [eq_true hx, eq_true hy, eq_true hne, true_and,
    eq_false (by omega : (G.neighborFinset x ∩ G.neighborFinset y).card ≠ 0),
    eq_true hc1, eq_true hz, ↓reduceIte]

private theorem bipartiteStepNum_c1_right {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {x y x' z : V} (hx : G.Adj x x') (hy : G.Adj y z)
    (hne : x' ≠ z) (hc1 : (G.neighborFinset x ∩ G.neighborFinset y).card = 1)
    (hxn : x' ∉ G.neighborFinset x ∩ G.neighborFinset y)
    (hz : z ∈ G.neighborFinset x ∩ G.neighborFinset y) :
    bipartiteStepNum G x y (x', z) = G.degree x * (G.degree y - 1) := by
  dsimp only [bipartiteStepNum]; rw [inter_dec_eq (Classical.decEq V) ‹DecidableEq V›]
  simp only [eq_true hx, eq_true hy, eq_true hne, true_and,
    eq_false (by omega : (G.neighborFinset x ∩ G.neighborFinset y).card ≠ 0),
    eq_true hc1, eq_false hxn, eq_true hz, ↓reduceIte]

private theorem bipartiteStepNum_c1_neither {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {x y x' y' : V} (hx : G.Adj x x') (hy : G.Adj y y')
    (hne : x' ≠ y') (hc1 : (G.neighborFinset x ∩ G.neighborFinset y).card = 1)
    (hxn : x' ∉ G.neighborFinset x ∩ G.neighborFinset y)
    (hyn : y' ∉ G.neighborFinset x ∩ G.neighborFinset y) :
    bipartiteStepNum G x y (x', y') = G.degree x * G.degree y - G.degree x - G.degree y := by
  dsimp only [bipartiteStepNum]; rw [inter_dec_eq (Classical.decEq V) ‹DecidableEq V›]
  simp only [eq_true hx, eq_true hy, eq_true hne, true_and,
    eq_false (by omega : (G.neighborFinset x ∩ G.neighborFinset y).card ≠ 0),
    eq_true hc1, eq_false hxn, eq_false hyn, ↓reduceIte]

private theorem bipartiteStepNum_c2 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {x y x' y' : V} (hx : G.Adj x x') (hy : G.Adj y y')
    (hne : x' ≠ y') (hc2 : 2 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card) :
    bipartiteStepNum G x y (x', y') =
      if x' ∈ G.neighborFinset x ∩ G.neighborFinset y ∧
         y' ∈ G.neighborFinset x ∩ G.neighborFinset y
      then (G.neighborFinset x ∩ G.neighborFinset y).card
      else (G.neighborFinset x ∩ G.neighborFinset y).card - 1 := by
  dsimp only [bipartiteStepNum]; rw [inter_dec_eq (Classical.decEq V) ‹DecidableEq V›]
  simp only [eq_true hx, eq_true hy, eq_true hne, true_and,
    eq_false (by omega : (G.neighborFinset x ∩ G.neighborFinset y).card ≠ 0),
    eq_false (by omega : (G.neighborFinset x ∩ G.neighborFinset y).card ≠ 1), ↓reduceIte]

private theorem sum_bipartiteStepNum_snd_of_not_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] {x y x' : V} (hn : ¬ G.Adj x x') :
    ∑ y' : V, bipartiteStepNum G x y (x', y') = 0 := by
  classical
  refine Finset.sum_eq_zero fun y' _ ↦ ?_; dsimp only [bipartiteStepNum]; simp [hn]

private theorem sum_bipartiteStepNum_snd_of_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg2 : ∀ v, 2 ≤ G.degree v)
    {x y x' : V} (hxx' : G.Adj x x') :
    ∑ y' : V, bipartiteStepNum G x y (x', y') = bipartiteRowVal G x y := by
  classical
  have hzero : ∀ y' ∈ (Finset.univ : Finset V), y' ∉ G.neighborFinset y →
      bipartiteStepNum G x y (x', y') = 0 := fun y' _ hy' ↦ by
    have hny : ¬ G.Adj y y' := fun h ↦ hy' ((G.mem_neighborFinset y y').mpr h)
    dsimp only [bipartiteStepNum]; simp [hny]
  rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset y)) hzero]
  set C := G.neighborFinset x ∩ G.neighborFinset y
  have hdx2 := hdeg2 x; have hdy2 := hdeg2 y
  have hx'N : x' ∈ G.neighborFinset x := (G.mem_neighborFinset x x').mpr hxx'
  have hc_le_y : C.card ≤ G.degree y := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card Finset.inter_subset_right
  dsimp only [bipartiteRowVal]
  by_cases hc0 : C.card = 0
  · simp only [eq_true (show (G.neighborFinset x ∩ G.neighborFinset y).card = 0 from hc0),
      ↓reduceIte]
    have hterm : ∀ y' ∈ G.neighborFinset y, bipartiteStepNum G x y (x', y') = 1 := fun y' hy' ↦
      bipartiteStepNum_c0 G hxx' ((G.mem_neighborFinset y y').mp hy')
        (fun h ↦ Finset.notMem_empty x'
          ((Finset.card_eq_zero.mp hc0) ▸ Finset.mem_inter.mpr ⟨hx'N, h ▸ hy'⟩)) hc0
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, G.card_neighborFinset_eq_degree,
      smul_eq_mul, mul_one]
  · have hc0' : (G.neighborFinset x ∩ G.neighborFinset y).card ≠ 0 := hc0
    by_cases hc1 : C.card = 1
    · simp only [eq_false hc0',
        eq_true (show (G.neighborFinset x ∩ G.neighborFinset y).card = 1 from hc1), ↓reduceIte]
      obtain ⟨z, hzC⟩ := Finset.card_eq_one.mp hc1
      have hzC_mem : z ∈ C := hzC ▸ Finset.mem_singleton_self z
      have hzNy : z ∈ G.neighborFinset y := Finset.inter_subset_right hzC_mem
      rw [← Finset.add_sum_erase _ _ hzNy]
      have herase_card : ((G.neighborFinset y).erase z).card = G.degree y - 1 := by
        rw [Finset.card_erase_of_mem hzNy, G.card_neighborFinset_eq_degree]
      by_cases hxz : x' = z
      · subst hxz
        have hz0 : bipartiteStepNum G x y (x', x') = 0 := by dsimp only [bipartiteStepNum]; simp
        have hterm : ∀ y' ∈ (G.neighborFinset y).erase x',
            bipartiteStepNum G x y (x', y') = G.degree y * (G.degree x - 1) := fun y' hy' ↦
          bipartiteStepNum_c1_left G hxx' ((G.mem_neighborFinset y y').mp
            (Finset.mem_erase.mp hy').2) (Finset.mem_erase.mp hy').1.symm hc1 hzC_mem
        rw [hz0, zero_add, Finset.sum_congr rfl hterm, Finset.sum_const, herase_card, smul_eq_mul]
        ring
      · have hxz_nC : x' ∉ C := by rw [hzC, Finset.mem_singleton]; exact hxz
        have hz_term : bipartiteStepNum G x y (x', z) = G.degree x * (G.degree y - 1) :=
          bipartiteStepNum_c1_right G hxx' ((G.mem_neighborFinset y z).mp hzNy) hxz hc1
            hxz_nC hzC_mem
        have hterm : ∀ y' ∈ (G.neighborFinset y).erase z,
            bipartiteStepNum G x y (x', y') = G.degree x * G.degree y - G.degree x - G.degree y :=
          fun y' hy' ↦ bipartiteStepNum_c1_neither G hxx'
            ((G.mem_neighborFinset y y').mp (Finset.mem_erase.mp hy').2)
            (fun heq ↦ hxz_nC (Finset.mem_inter.mpr ⟨hx'N, heq ▸ (Finset.mem_erase.mp hy').2⟩))
            hc1 hxz_nC
            (by change _ ∉ C; rw [hzC, Finset.mem_singleton]; exact (Finset.mem_erase.mp hy').1)
        rw [hz_term, Finset.sum_congr rfl hterm, Finset.sum_const, herase_card, smul_eq_mul]
        have hle1 : G.degree x + G.degree y ≤ G.degree x * G.degree y := by nlinarith
        have hdx1 : 1 ≤ G.degree x := by omega
        have hdy1 : 1 ≤ G.degree y := by omega
        rw [Nat.sub_sub]; zify [hle1, hdx1, hdy1]; ring
    · have hc1' : (G.neighborFinset x ∩ G.neighborFinset y).card ≠ 1 := hc1
      have hc2 : 2 ≤ C.card := by omega
      simp only [eq_false hc0', eq_false hc1', ↓reduceIte]
      change _ = G.degree y * (C.card - 1)
      by_cases hxC : x' ∈ C
      · rw [← Finset.sum_sdiff (Finset.inter_subset_right : C ⊆ G.neighborFinset y)]
        have hsdiff_card : (G.neighborFinset y \ C).card = G.degree y - C.card := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
            G.card_neighborFinset_eq_degree]
        have hterm_out : ∀ y' ∈ G.neighborFinset y \ C,
            bipartiteStepNum G x y (x', y') = C.card - 1 := fun y' hy' ↦ by
          have hy_nC : y' ∉ C := (Finset.mem_sdiff.mp hy').2
          rw [bipartiteStepNum_c2 G hxx'
            ((G.mem_neighborFinset y y').mp (Finset.mem_sdiff.mp hy').1)
            (fun heq ↦ hy_nC (heq ▸ hxC)) hc2]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hy_nC
        have hsum_in : ∑ y' ∈ C, bipartiteStepNum G x y (x', y') = (C.card - 1) * C.card := by
          rw [← Finset.add_sum_erase _ _ hxC]
          have hx0 : bipartiteStepNum G x y (x', x') = 0 := by dsimp only [bipartiteStepNum]; simp
          have hterm_in : ∀ y' ∈ C.erase x',
              bipartiteStepNum G x y (x', y') = C.card := fun y' hy' ↦ by
            have hyC : y' ∈ C := (Finset.mem_erase.mp hy').2
            rw [bipartiteStepNum_c2 G hxx' ((G.mem_neighborFinset y y').mp
              (Finset.inter_subset_right hyC)) (Finset.mem_erase.mp hy').1.symm hc2]
            exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hxC, hyC⟩ h
          rw [hx0, zero_add, Finset.sum_congr rfl hterm_in, Finset.sum_const,
            Finset.card_erase_of_mem hxC, smul_eq_mul]
        rw [Finset.sum_congr rfl hterm_out, Finset.sum_const, hsdiff_card, smul_eq_mul, hsum_in]
        zify [hc_le_y, (by omega : 1 ≤ C.card)]; ring
      · have hterm : ∀ y' ∈ G.neighborFinset y,
            bipartiteStepNum G x y (x', y') = C.card - 1 := fun y' hy' ↦ by
          rw [bipartiteStepNum_c2 G hxx' ((G.mem_neighborFinset y y').mp hy')
            (fun heq ↦ hxC (Finset.mem_inter.mpr ⟨hx'N, heq ▸ hy'⟩)) hc2]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hxC
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, G.card_neighborFinset_eq_degree,
          smul_eq_mul]

private theorem sum_bipartiteStepNum_total {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg2 : ∀ v, 2 ≤ G.degree v) (x y : V) :
    ∑ p : V × V, bipartiteStepNum G x y p = bipartiteStepDen G x y := by
  classical
  rw [Fintype.sum_prod_type]
  calc ∑ x' : V, ∑ y' : V, bipartiteStepNum G x y (x', y')
      = ∑ x' : V, (if x' ∈ G.neighborFinset x then bipartiteRowVal G x y else 0) := by
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        by_cases hx' : x' ∈ G.neighborFinset x
        · simp [hx', sum_bipartiteStepNum_snd_of_adj G hdeg2 ((G.mem_neighborFinset x x').mp hx')]
        · simp [hx', sum_bipartiteStepNum_snd_of_not_adj G
            (fun h ↦ hx' ((G.mem_neighborFinset x x').mpr h))]
    _ = bipartiteStepDen G x y := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          G.card_neighborFinset_eq_degree, smul_eq_mul, ← bipartiteStepDen_eq_mul_rowVal]

/-- Explicit 3-case transition PMF on a bipartite graph with minimum degree at least `2`
(`uac2.tex:509-522`): independent uniform steps when `c = 0`, anti-collision redistribution when
`c = 1`, and boosted off-diagonal weight on `C × C` when `2 ≤ c`. -/
noncomputable def bipartiteCouplingPMF {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg2 : ∀ v, 2 ≤ G.degree v) (q : V × V) :
    PMF (V × V) :=
  natRatioPMF (bipartiteStepNum G q.1 q.2) (bipartiteStepDen G q.1 q.2)
    (bipartiteStepDen_pos G hdeg2 q.1 q.2) (sum_bipartiteStepNum_total G hdeg2 q.1 q.2)

@[simp]
theorem bipartiteCouplingPMF_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg2 : ∀ v, 2 ≤ G.degree v) (q p : V × V) :
    bipartiteCouplingPMF G hdeg2 q p =
      (bipartiteStepNum G q.1 q.2 p : ℝ≥0∞) * (bipartiteStepDen G q.1 q.2 : ℝ≥0∞)⁻¹ :=
  natRatioPMF_apply _ _ _ _ p

theorem bipartiteCouplingPMF_ne_zero_implies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg2 : ∀ v, 2 ≤ G.degree v) {x y x' y' : V}
    (hne : bipartiteCouplingPMF G hdeg2 (x, y) (x', y') ≠ 0) :
    G.Adj x x' ∧ G.Adj y y' ∧ x' ≠ y' := by
  classical
  rw [bipartiteCouplingPMF_apply] at hne
  have hnum : bipartiteStepNum G x y (x', y') ≠ 0 := fun h0 ↦ hne (by simp [h0])
  by_contra hcon; apply hnum; dsimp only [bipartiteStepNum]; simp [hcon]

/-- Closedness of `bipartiteSameSideSet V₁ V₂` under `bipartiteCouplingPMF`. -/
theorem bipartiteCouplingPMF_mem_bipartiteSameSideSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {V₁ V₂ : Set V} (hbi : G.IsBipartiteWith V₁ V₂)
    (hdeg2 : ∀ v, 2 ≤ G.degree v) {q q' : V × V} (hq : q ∈ bipartiteSameSideSet V₁ V₂)
    (hne : bipartiteCouplingPMF G hdeg2 q q' ≠ 0) :
    q' ∈ bipartiteSameSideSet V₁ V₂ := by
  rcases bipartiteCouplingPMF_ne_zero_implies G hdeg2 hne with ⟨hx, hy, hneq⟩
  refine ⟨?_, hneq⟩
  rcases hq.1 with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
  · exact Or.inr ⟨hbi.mem_of_mem_adj hq1 hx, hbi.mem_of_mem_adj hq2 hy⟩
  · exact Or.inl ⟨hbi.mem_of_mem_adj' hq1 hx.symm, hbi.mem_of_mem_adj' hq2 hy.symm⟩

/-- Exact first-coordinate simple random walk marginal of `bipartiteCouplingPMF`. -/
theorem bipartiteCouplingPMF_map_fst {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg2 : ∀ v, 2 ≤ G.degree v)
    (hdeg : ∀ v, 0 < G.degree v) (x y : V) :
    (bipartiteCouplingPMF G hdeg2 (x, y)).map Prod.fst = G.srwPMF hdeg x := by
  classical
  ext x'; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x']
  · simp only [↓reduceIte, bipartiteCouplingPMF_apply]
    rw [← Finset.sum_mul, ← Nat.cast_sum, bipartiteStepDen_eq_mul_rowVal]
    have hrv : 0 < bipartiteRowVal G x y :=
      Nat.pos_of_mul_pos_left (bipartiteStepDen_eq_mul_rowVal G x y ▸
        bipartiteStepDen_pos G hdeg2 x y)
    by_cases hadj : G.Adj x x'
    · rw [sum_bipartiteStepNum_snd_of_adj G hdeg2 hadj, G.srwPMF_apply_of_adj hdeg hadj,
        Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
          (Or.inl (ENNReal.natCast_ne_top _)),
        mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hrv.ne')
          (ENNReal.natCast_ne_top _), mul_one]
    · rw [sum_bipartiteStepNum_snd_of_not_adj G hadj, G.srwPMF_apply_of_not_adj hdeg hadj,
        Nat.cast_zero, zero_mul]
  · exact fun u _ hu ↦ by simp [hu.symm]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Exact second-coordinate simple random walk marginal of `bipartiteCouplingPMF`. -/
theorem bipartiteCouplingPMF_map_snd {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg2 : ∀ v, 2 ≤ G.degree v)
    (hdeg : ∀ v, 0 < G.degree v) (x y : V) :
    (bipartiteCouplingPMF G hdeg2 (x, y)).map Prod.snd = G.srwPMF hdeg y := by
  have hsymm : (bipartiteCouplingPMF G hdeg2 (x, y)).map Prod.snd =
      (bipartiteCouplingPMF G hdeg2 (y, x)).map Prod.fst := by
    ext y'; rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type,
      Fintype.sum_prod_type]; conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    by_cases hy : y' = z'
    · subst hy; simp only [↓reduceIte, bipartiteCouplingPMF_apply, bipartiteStepNum_swap,
        bipartiteStepDen_swap]
    · simp [hy]
  rw [hsymm, bipartiteCouplingPMF_map_fst]

/-- **Example 5.2 (bipartite uniform avoidance coupling)**: every nonempty finite bipartite graph
with all degrees at least `2` admits a uniform avoidance coupling supported on same-side distinct
vertex pairs. -/
theorem exists_isUniformSRWAvoidanceCoupling_of_isBipartiteWith {V : Type*} [Fintype V]
    [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] {V₁ V₂ : Set V} (hbi : G.IsBipartiteWith V₁ V₂)
    (hdeg2 : ∀ v, 2 ≤ G.degree v) :
    ∃ s : Measure (V × V),
      IsUniformSRWAvoidanceCoupling G (fun v ↦ lt_of_lt_of_le Nat.zero_lt_two (hdeg2 v))
        s (Kernel.ofPMF (bipartiteCouplingPMF G hdeg2)) ∧
        ∀ q : V × V, s {q} ≠ 0 → q ∈ bipartiteSameSideSet V₁ V₂ := by
  obtain ⟨hS, hdist⟩ := bipartiteSameSideSet_nonempty_and_not_adj hbi hdeg2
  exact exists_isUniformSRWAvoidanceCoupling_of_closedSet G
    (fun v ↦ lt_of_lt_of_le Nat.zero_lt_two (hdeg2 v)) hS hdist (bipartiteCouplingPMF G hdeg2)
    (fun _ hq _ hne ↦ bipartiteCouplingPMF_mem_bipartiteSameSideSet hbi hdeg2 hq hne)
    (fun q _ ↦ bipartiteCouplingPMF_map_fst G hdeg2 _ q.1 q.2)
    (fun q _ ↦ bipartiteCouplingPMF_map_snd G hdeg2 _ q.1 q.2)

/-- Corollary for `SimpleGraph.IsBipartiteWith`: `G` admits a uniform avoidance coupling. -/
theorem admitsUniformSRWAvoidanceCoupling_of_isBipartiteWith {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    {V₁ V₂ : Set V} (hbi : G.IsBipartiteWith V₁ V₂) (hdeg2 : ∀ v, 2 ≤ G.degree v) :
    AdmitsUniformSRWAvoidanceCoupling G :=
  let ⟨s, hs, _⟩ := exists_isUniformSRWAvoidanceCoupling_of_isBipartiteWith G hbi hdeg2
  (admitsUniformSRWAvoidanceCoupling_iff G).mpr ⟨_, s, _, inferInstance, hs⟩

/-- **Example 5.2**: every nonempty finite bipartite graph (`G.IsBipartite`) with minimum degree
at least `2` admits a uniform avoidance coupling of simple random walks. -/
theorem admitsUniformSRWAvoidanceCoupling_of_isBipartite {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hbi : G.IsBipartite) (hdeg2 : ∀ v, 2 ≤ G.degree v) :
    AdmitsUniformSRWAvoidanceCoupling G :=
  let ⟨_, _, hwith⟩ := hbi.exists_isBipartiteWith
  admitsUniformSRWAvoidanceCoupling_of_isBipartiteWith G hwith hdeg2

private theorem bipartiteCouplingPMF_pos_of_mem_c0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg2 : ∀ v, 2 ≤ G.degree v) {x y x' y' : V}
    (hc0 : (G.neighborFinset x ∩ G.neighborFinset y).card = 0)
    (hx' : x' ∈ G.neighborFinset x) (hy' : y' ∈ G.neighborFinset y) :
    bipartiteCouplingPMF G hdeg2 (x, y) (x', y') ≠ 0 := by
  have hne : x' ≠ y' := fun h ↦ Finset.notMem_empty x'
    ((Finset.card_eq_zero.mp hc0) ▸ Finset.mem_inter.mpr ⟨hx', h ▸ hy'⟩)
  rw [bipartiteCouplingPMF_apply, bipartiteStepNum_c0 G ((G.mem_neighborFinset x x').mp hx')
    ((G.mem_neighborFinset y y').mp hy') hne hc0]
  exact mul_ne_zero (by simp) (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))

private theorem bipartiteCouplingPMF_pos_of_c_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg2 : ∀ v, 2 ≤ G.degree v) {x y x' y' : V}
    (hc3 : 3 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card)
    (hx' : x' ∈ G.neighborFinset x ∩ G.neighborFinset y)
    (hy' : y' ∈ G.neighborFinset x ∩ G.neighborFinset y) (hne : x' ≠ y') :
    bipartiteCouplingPMF G hdeg2 (x, y) (x', y') ≠ 0 := by
  rw [bipartiteCouplingPMF_apply, bipartiteStepNum_c2 G
    ((G.mem_neighborFinset x x').mp (Finset.mem_inter.mp hx').1)
    ((G.mem_neighborFinset y y').mp (Finset.mem_inter.mp hy').2) hne (by omega)]
  simp only [eq_true hx', eq_true hy', and_self, ↓reduceIte]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))

/-- **Strict entropy excess of the bipartite coupling**: whenever `x` and `y` have either `0`
common neighbors, at least `3` common neighbors, or `1` common neighbor with `3 ≤ G.degree x` and
`3 ≤ G.degree y`, the transition Shannon entropy strictly exceeds
`max (Real.log (G.degree x)) (Real.log (G.degree y))`. -/
theorem log_degree_lt_shannonEntropyReal_bipartiteCoupling {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg2 : ∀ v, 2 ≤ G.degree v) {x y : V}
    (hexcess : (G.neighborFinset x ∩ G.neighborFinset y).card = 0 ∨
      3 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card ∨
      ((G.neighborFinset x ∩ G.neighborFinset y).card = 1 ∧ 3 ≤ G.degree x ∧ 3 ≤ G.degree y)) :
    max (Real.log (G.degree x)) (Real.log (G.degree y)) <
      shannonEntropyReal (Kernel.ofPMF (bipartiteCouplingPMF G hdeg2) (x, y)) := by
  have hdeg : ∀ v, 0 < G.degree v := fun v ↦ lt_of_lt_of_le Nat.zero_lt_two (hdeg2 v)
  let p := bipartiteCouplingPMF G hdeg2 (x, y)
  have hs : ∀ a b, p (a, b) ≠ 0 → (a, b) ∈ p.support := fun a b h ↦ (p.mem_support_iff _).2 h
  have hnot_inj : ¬ Set.InjOn Prod.fst p.support ∧ ¬ Set.InjOn Prod.snd p.support := by
    rcases hexcess with hc0 | hc3 | ⟨hc1, hdx3, hdy3⟩
    · obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Finset.one_lt_card.mp
        (by rw [G.card_neighborFinset_eq_degree x]; have := hdeg2 x; omega)
      obtain ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩ := Finset.one_lt_card.mp
        (by rw [G.card_neighborFinset_eq_degree y]; have := hdeg2 y; omega)
      have hpos : ∀ a ∈ G.neighborFinset x, ∀ b ∈ G.neighborFinset y, p (a, b) ≠ 0 :=
        fun a ha b hb ↦ bipartiteCouplingPMF_pos_of_mem_c0 G hdeg2 hc0 ha hb
      exact ⟨fun h ↦ hy₁₂ (congrArg Prod.snd
          (h (hs _ _ (hpos x₁ hx₁ y₁ hy₁)) (hs _ _ (hpos x₁ hx₁ y₂ hy₂)) rfl)),
        fun h ↦ hx₁₂ (congrArg Prod.fst
          (h (hs _ _ (hpos x₁ hx₁ y₁ hy₁)) (hs _ _ (hpos x₂ hx₂ y₁ hy₁)) rfl))⟩
    · obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, hz₁₂, hz₁₃, hz₂₃⟩ :=
        Finset.two_lt_card.mp (by omega : 2 < (G.neighborFinset x ∩ G.neighborFinset y).card)
      have hpos : ∀ a ∈ G.neighborFinset x ∩ G.neighborFinset y,
          ∀ b ∈ G.neighborFinset x ∩ G.neighborFinset y, a ≠ b → p (a, b) ≠ 0 :=
        fun a ha b hb hab ↦ bipartiteCouplingPMF_pos_of_c_ge_three G hdeg2 hc3 ha hb hab
      exact ⟨fun h ↦ hz₂₃ (congrArg Prod.snd
          (h (hs _ _ (hpos z₁ hz₁ z₂ hz₂ hz₁₂)) (hs _ _ (hpos z₁ hz₁ z₃ hz₃ hz₁₃)) rfl)),
        fun h ↦ hz₁₂ (congrArg Prod.fst
          (h (hs _ _ (hpos z₁ hz₁ z₃ hz₃ hz₁₃)) (hs _ _ (hpos z₂ hz₂ z₃ hz₃ hz₂₃)) rfl))⟩
    · set C := G.neighborFinset x ∩ G.neighborFinset y
      obtain ⟨z, hzC⟩ := Finset.card_eq_one.mp hc1
      have hzC_mem : z ∈ C := hzC ▸ Finset.mem_singleton_self z
      have hzNx := (Finset.mem_inter.mp hzC_mem).1; have hzNy := (Finset.mem_inter.mp hzC_mem).2
      obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Finset.one_lt_card.mp
        (by rw [Finset.card_erase_of_mem hzNx, G.card_neighborFinset_eq_degree]; omega :
          1 < ((G.neighborFinset x).erase z).card)
      obtain ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩ := Finset.one_lt_card.mp
        (by rw [Finset.card_erase_of_mem hzNy, G.card_neighborFinset_eq_degree]; omega :
          1 < ((G.neighborFinset y).erase z).card)
      have hpos_zy : ∀ y' ∈ (G.neighborFinset y).erase z, p (z, y') ≠ 0 := fun y' hy' ↦ by
        rcases Finset.mem_erase.mp hy' with ⟨hyz, hyNy⟩
        rw [show p (z, y') = bipartiteCouplingPMF G hdeg2 (x, y) (z, y') from rfl,
          bipartiteCouplingPMF_apply, bipartiteStepNum_c1_left G ((G.mem_neighborFinset x z).mp
            hzNx) ((G.mem_neighborFinset y y').mp hyNy) hyz.symm hc1 hzC_mem]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_pos (hdeg y) (by omega)).ne')
          (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      have hpos_xz : ∀ x' ∈ (G.neighborFinset x).erase z, p (x', z) ≠ 0 := fun x' hx' ↦ by
        rcases Finset.mem_erase.mp hx' with ⟨hxz, hxNx⟩
        have hx_out : x' ∉ C := by rw [hzC, Finset.mem_singleton]; exact hxz
        rw [show p (x', z) = bipartiteCouplingPMF G hdeg2 (x, y) (x', z) from rfl,
          bipartiteCouplingPMF_apply, bipartiteStepNum_c1_right G
            ((G.mem_neighborFinset x x').mp hxNx) ((G.mem_neighborFinset y z).mp hzNy)
            hxz hc1 hx_out hzC_mem]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_pos (hdeg x) (by omega)).ne')
          (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      exact ⟨fun h ↦ hy₁₂ (congrArg Prod.snd
          (h (hs _ _ (hpos_zy y₁ hy₁)) (hs _ _ (hpos_zy y₂ hy₂)) rfl)),
        fun h ↦ hx₁₂ (congrArg Prod.fst
          (h (hs _ _ (hpos_xz x₁ hx₁)) (hs _ _ (hpos_xz x₂ hx₂)) rfl))⟩
  have hlog : ∀ (f : V × V → V) (u : V), p.map f = G.srwPMF hdeg u →
      ¬ Set.InjOn f p.support → Real.log (G.degree u) <
        shannonEntropyReal (Kernel.ofPMF (bipartiteCouplingPMF G hdeg2) (x, y)) := by
    intro f u hmap hni
    rw [Kernel.ofPMF_apply, shannonEntropyReal_toMeasure, ← shannonEntropyReal_srwKernel G hdeg u,
      G.srwKernel_def, Kernel.ofPMF_apply, shannonEntropyReal_toMeasure, ← hmap]
    exact lt_of_le_of_ne (pmfShannonEntropyReal_map_le p f)
      (mt (pmfShannonEntropyReal_map_eq_iff p f).mp hni)
  exact max_lt (hlog Prod.fst x (bipartiteCouplingPMF_map_fst G hdeg2 hdeg x y) hnot_inj.1)
    (hlog Prod.snd y (bipartiteCouplingPMF_map_snd G hdeg2 hdeg x y) hnot_inj.2)

/-- Decidable adjacency instance for `completeBipartiteGraph (Fin 3) (Fin 3)`. -/
local instance instDecidableRelCompleteBipartiteFin3Adj :
    DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj :=
  fun u v ↦ decidable_of_iff (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft)
    (Iff.of_eq (completeBipartiteGraph_adj (Fin 3) (Fin 3) u v)).symm

local instance instMeasurableSingletonClassFin3Sum :
    MeasurableSingletonClass (Fin 3 ⊕ Fin 3) where
  measurableSet_singleton x := by rcases x with a | b <;> simp [measurableSet_sum_iff]

/-- Every vertex of `completeBipartiteGraph (Fin 3) (Fin 3)` has degree `3`. -/
theorem completeBipartiteGraph_fin3_degree (v : Fin 3 ⊕ Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).degree v = 3 := by
  fin_cases v <;> decide

/-- **Explicit higher-entropy uniform avoidance coupling witness**: on
`completeBipartiteGraph (Fin 3) (Fin 3)`, the bipartite coupling yields a uniform avoidance
coupling that is strictly above minimum entropy at every positive-mass state. -/
theorem exists_isUniformSRWAvoidanceCoupling_completeBipartiteFin3 :
    let G := completeBipartiteGraph (Fin 3) (Fin 3)
    let hdeg2 : ∀ v, 2 ≤ G.degree v := fun v ↦ by rw [completeBipartiteGraph_fin3_degree]; omega
    ∃ s : Measure ((Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)),
      IsUniformSRWAvoidanceCoupling G (fun v ↦ lt_of_lt_of_le Nat.zero_lt_two (hdeg2 v))
        s (Kernel.ofPMF (bipartiteCouplingPMF G hdeg2)) ∧
      ¬ IsMinEntropyUniformSRWAvoidanceCoupling G
        (fun v ↦ lt_of_lt_of_le Nat.zero_lt_two (hdeg2 v))
        s (Kernel.ofPMF (bipartiteCouplingPMF G hdeg2)) ∧
      ∀ x y, s {(x, y)} ≠ 0 →
        max (Real.log (G.degree x)) (Real.log (G.degree y)) <
          shannonEntropyReal (Kernel.ofPMF (bipartiteCouplingPMF G hdeg2) (x, y)) := by
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  let hdeg2 : ∀ v, 2 ≤ G.degree v := fun v ↦ by rw [completeBipartiteGraph_fin3_degree]; omega
  obtain ⟨s, hs, hsupp⟩ := exists_isUniformSRWAvoidanceCoupling_of_isBipartiteWith G
    (IsBipartiteWith.completeBipartiteGraph (Fin 3) (Fin 3)) hdeg2
  have hex : ∀ x y, s {(x, y)} ≠ 0 →
      max (Real.log (G.degree x)) (Real.log (G.degree y)) <
        shannonEntropyReal (Kernel.ofPMF (bipartiteCouplingPMF G hdeg2) (x, y)) := fun x y hxy ↦
    log_degree_lt_shannonEntropyReal_bipartiteCoupling G hdeg2 (Or.inr (Or.inl (by
      have hc : ∀ a b : Fin 3,
          3 ≤ (G.neighborFinset (Sum.inl a) ∩ G.neighborFinset (Sum.inl b)).card ∧
          3 ≤ (G.neighborFinset (Sum.inr a) ∩ G.neighborFinset (Sum.inr b)).card := by decide
      rcases (hsupp (x, y) hxy).1 with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ | ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · exact (hc a b).1
      · exact (hc a b).2)))
  refine ⟨s, hs, fun hmin ↦ ?_, hex⟩
  have : IsProbabilityMeasure s :=
    ((isMarkovianAvoidanceProcess_iff s _).mp hs.isMarkovianAvoidanceProcess).1
  obtain ⟨⟨x, y⟩, _, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3), s {p} ≠ 0 by simp)
  exact (hex x y hxy).ne'
    (((isMinEntropyUniformSRWAvoidanceCoupling_iff _ _ _ _).mp hmin).2 x y hxy)

end BipartiteExample

end Papers.arxiv_1610_03418
