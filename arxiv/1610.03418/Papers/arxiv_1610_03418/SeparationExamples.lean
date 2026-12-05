module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa J. Infeld, "Uniform Avoidance Coupling
   of Simple Random Walks", arXiv:1610.03418, https://arxiv.org/abs/1610.03418. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1610_03418.SRWUniform

/-!
# Super-Markovian vs. Uniform and Markovian Separation Constructions

This module formalizes the two coupling-hierarchy separation constructions from Sections 3 and 4
of Ewa J. Infeld, *Uniform Avoidance Coupling of Simple Random Walks* (`arXiv:1610.03418v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1610_03418.completeProd_degree_pos`,
  `Papers.arxiv_1610_03418.clusterStationaryMeasure`,
  `Papers.arxiv_1610_03418.clusterStepF`,
  `Papers.arxiv_1610_03418.clusterStepG`,
  `Papers.arxiv_1610_03418.isSRWStationarySuperMarkovianAvoidanceCoupling_cluster`,
  `Papers.arxiv_1610_03418.not_isUniformSRWAvoidanceCoupling_cluster`,
  `Papers.arxiv_1610_03418.clusterStepF_k4_probs`: cluster super-Markovian avoidance coupling
  on `K_{ab}` (`2 ≤ a`, `2 ≤ b`) and non-uniformity (including explicit probabilities on `K_4`).
* `Papers.arxiv_1610_03418.unifFin3Kernel`,
  `Papers.arxiv_1610_03418.unifFin3AvoidanceMeasure`,
  `Papers.arxiv_1610_03418.unifFin3AvoidanceKernel`,
  `Papers.arxiv_1610_03418.isMarkovianAvoidanceCoupling_unifFin3`,
  `Papers.arxiv_1610_03418.not_isSuperMarkovianAvoidanceCoupling_unifFin3`,
  `Papers.arxiv_1610_03418.not_exists_isStationarySuperMarkovianAvoidanceCoupling_unifFin3`:
  Markovian vs. super-Markovian separation for the uniform Markov chain on `Fin 3` (`K_3^*`).
* `Papers.arxiv_1610_03418.not_isSRWAvoidanceCoupling_completeGraph_three`,
  `Papers.arxiv_1610_03418.not_exists_isSRWAvoidanceCoupling_completeGraph_three`:
  impossibility of any avoidance coupling of simple random walks on `K_3` (`s = 0`).

## Source correspondence

* `uac2.tex:351-370`, `uac2.tex:447-472` (Examples 3.3 and 4.5):
  `isSRWStationarySuperMarkovianAvoidanceCoupling_cluster`,
  `not_isUniformSRWAvoidanceCoupling_cluster`, `clusterStepF_k4_probs`.
* `uac2.tex:374-406` (Theorem 3.4): `isMarkovianAvoidanceCoupling_unifFin3`,
  `not_isSuperMarkovianAvoidanceCoupling_unifFin3`,
  `not_exists_isStationarySuperMarkovianAvoidanceCoupling_unifFin3`.
* `uac2.tex:411`: `not_isSRWAvoidanceCoupling_completeGraph_three`,
  `not_exists_isSRWAvoidanceCoupling_completeGraph_three`.
-/

public section

namespace Papers.arxiv_1610_03418

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

private noncomputable def uniformFinsetPMF {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) : PMF α :=
  PMF.ofFintype (fun a ↦ if a ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) (by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)])

@[simp]
private theorem uniformFinsetPMF_apply {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (a : α) :
    uniformFinsetPMF S hS a = if a ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := PMF.ofFintype_apply _ a

private theorem uniformFinsetPMF_toMeasure_singleton {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (S : Finset α) (hS : S.Nonempty) (a : α) :
    (uniformFinsetPMF S hS).toMeasure {a} = if a ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), uniformFinsetPMF_apply]

private noncomputable def natRatioPMF {α : Type*} [Fintype α] (w : α → ℕ) (den : ℕ)
    (hden : 0 < den) (hsum : ∑ a, w a = den) : PMF α :=
  PMF.ofFintype (fun a ↦ (w a : ℝ≥0∞) * (den : ℝ≥0∞)⁻¹) (by
    rw [← Finset.sum_mul, ← Nat.cast_sum, hsum,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hden.ne') (ENNReal.natCast_ne_top _)])

private theorem natRatioPMF_toMeasure_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℕ) (den : ℕ) (hden : 0 < den)
    (hsum : ∑ a, w a = den) (a : α) :
    (natRatioPMF w den hden hsum).toMeasure {a} = (w a : ℝ≥0∞) * (den : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  exact PMF.ofFintype_apply _ a

private theorem natRatio_mul (a d₁ b d₂ : ℕ) :
    ((a : ℝ≥0∞) * (d₁ : ℝ≥0∞)⁻¹) * ((b : ℝ≥0∞) * (d₂ : ℝ≥0∞)⁻¹) =
      ((a * b : ℕ) : ℝ≥0∞) * ((d₁ * d₂ : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]; ring

private theorem natRatio_scale (a d k : ℕ) (hk : 0 < k) :
    ((k * a : ℕ) : ℝ≥0∞) * ((k * d : ℕ) : ℝ≥0∞)⁻¹ = (a : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ := by
  rw [Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm (k : ℝ≥0∞) (a : ℝ≥0∞), mul_assoc, ← mul_assoc (k : ℝ≥0∞),
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top _), one_mul]

private theorem measure_map_fst_singleton {α β : Type*} [Finite α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ : Measure (α × β)) (x : α) :
    (μ.map Prod.fst) {x} = ∑ y : β, μ {(x, y)} := by
  cases nonempty_fintype α
  rw [Measure.map_apply measurable_fst (measurableSet_singleton x),
    ← Measure.tsum_indicator_apply_singleton μ _
      ((measurableSet_singleton x).preimage measurable_fst),
    tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hx']
  · intro h; exact absurd (Finset.mem_univ x) h

private theorem measure_map_snd_singleton {α β : Type*} [Fintype α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ : Measure (α × β)) (y : β) :
    (μ.map Prod.snd) {y} = ∑ x : α, μ {(x, y)} := by
  cases nonempty_fintype β
  rw [Measure.map_apply measurable_snd (measurableSet_singleton y),
    ← Measure.tsum_indicator_apply_singleton μ _
      ((measurableSet_singleton y).preimage measurable_snd),
    tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hy']
  · intro h; exact absurd (Finset.mem_univ y) h

private theorem isMarkovChainWithKernel_sndCoord_of_map_snd {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] {κ₂ : Kernel M M} [IsMarkovKernel κ₂]
    {s : Measure (M × M)} [IsProbabilityMeasure s] {T : Kernel (M × M) (M × M)} [IsMarkovKernel T]
    (hsnd : ∀ p : M × M, ∀ y' : M, ∑ x' : M, T p {(x', y')} = κ₂ p.2 {y'}) :
    IsMarkovChainWithKernel (markovChainLaw s T) κ₂ sndCoord := by
  rw [isMarkovChainWithKernel_iff, markovChainLaw_map_sndCoord_zero]
  refine ⟨measurable_sndCoord, ⟨(measurable_pi_iff.mpr measurable_sndCoord).aemeasurable, ?_⟩⟩
  simp only [sndCoord_apply]
  exact Measure.markovChainLaw_map_comp s T κ₂ measurable_snd fun p ↦
    Measure.ext_of_singleton fun y' ↦ by rw [measure_map_snd_singleton, hsnd p y']

private theorem measure_prefix_step_eq_mul {Ω α : Type*} [MeasurableSpace Ω]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel α α} [IsMarkovKernel κ]
    {W : ℕ → Ω → α} (hmc : IsMarkovChainWithKernel P κ W)
    (n : ℕ) (A : Set (Fin (n + 1) → α)) (c : α) {r : ℝ≥0∞}
    (hr : ∀ ω, (fun i : Fin (n + 1) ↦ W i ω) ∈ A → κ (W n ω) {c} = r) :
    P {ω | (fun i : Fin (n + 1) ↦ W i ω) ∈ A ∧ W (n + 1) ω = c} =
      P {ω | (fun i : Fin (n + 1) ↦ W i ω) ∈ A} * r := by
  rcases (isMarkovChainWithKernel_iff P κ W).mp hmc with ⟨hW, hlaw⟩
  have h0 : IsProbabilityMeasure (P.map (W 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hW 0).aemeasurable).mpr inferInstance
  have hstep := ((hasLaw_markovChainLaw_iff (P.map (W 0)) κ
    (fun t ↦ (hW t).aemeasurable)).mp hlaw).2 n
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have hpre : {ω | (fun i : Fin (n + 1) ↦ W i ω) ∈ A ∧ W (n + 1) ω = c} =
      (fun ω ↦ ((fun i : Fin (n + 1) ↦ W i ω), W (n + 1) ω)) ⁻¹' (A ×ˢ {c}) := by ext ω; simp
  rw [hpre, ← Measure.map_apply (by fun_prop) (hA.prod (measurableSet_singleton c)), hstep,
    prefixLaw_compProd_apply_prod κ hW n hA (measurableSet_singleton c),
    setLIntegral_congr_fun (hA.preimage (by fun_prop)) (fun ω hω ↦ hr ω hω),
    setLIntegral_const, mul_comm]
  rfl

/-- Every vertex of `⊤ : SimpleGraph (Fin a × Fin b)` (`2 ≤ a`, `2 ≤ b`) has positive degree. -/
theorem completeProd_degree_pos {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (v : Fin a × Fin b) :
    0 < (⊤ : SimpleGraph (Fin a × Fin b)).degree v := by
  have hab : 4 ≤ a * b := Nat.mul_le_mul ha hb
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top,
    Finset.card_compl, Finset.card_singleton, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]; omega

private def sameClusterFinset {a b : ℕ} (u : Fin a × Fin b) : Finset (Fin a × Fin b) :=
  Finset.univ.filter fun z ↦ z.2 = u.2 ∧ z ≠ u

private def diffClusterFinset {a b : ℕ} (u : Fin a × Fin b) : Finset (Fin a × Fin b) :=
  Finset.univ ×ˢ (Finset.univ.erase u.2)

@[simp]
private theorem mem_sameClusterFinset {a b : ℕ} {z u : Fin a × Fin b} :
    z ∈ sameClusterFinset u ↔ z.2 = u.2 ∧ z ≠ u := by simp [sameClusterFinset]

@[simp]
private theorem card_sameClusterFinset {a b : ℕ} (u : Fin a × Fin b) :
    (sameClusterFinset u).card = a - 1 := by
  have hm : sameClusterFinset u =
      (Finset.univ.erase u.1).map ⟨fun i ↦ (i, u.2), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨i, j⟩
    simp only [sameClusterFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨i, ⟨fun e ↦ h2 (Prod.ext e h1), trivial⟩, Prod.ext rfl h1.symm⟩
    · rintro ⟨x, hx, hmk⟩
      exact ⟨(congrArg Prod.snd hmk).symm,
        fun e ↦ hx.1 ((congrArg Prod.fst hmk).trans (congrArg Prod.fst e))⟩
  rw [hm]; simp

@[simp]
private theorem mem_diffClusterFinset {a b : ℕ} {z u : Fin a × Fin b} :
    z ∈ diffClusterFinset u ↔ z.2 ≠ u.2 := by cases z; simp [diffClusterFinset]

@[simp]
private theorem card_diffClusterFinset {a b : ℕ} (u : Fin a × Fin b) :
    (diffClusterFinset u).card = a * (b - 1) := by simp [diffClusterFinset]

private def clusterPairFinset (a b : ℕ) : Finset ((Fin a × Fin b) × (Fin a × Fin b)) :=
  Finset.univ.filter fun p ↦ p.1.2 ≠ p.2.2

@[simp]
private theorem mem_clusterPairFinset {a b : ℕ} {p : (Fin a × Fin b) × (Fin a × Fin b)} :
    p ∈ clusterPairFinset a b ↔ p.1.2 ≠ p.2.2 := by simp [clusterPairFinset]

private theorem card_clusterPairFinset {a b : ℕ} :
    (clusterPairFinset a b).card = a * b * (a * (b - 1)) := by
  have hbi : clusterPairFinset a b = Finset.univ.biUnion fun x : Fin a × Fin b ↦
      (diffClusterFinset x).map ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨x, y⟩
    simp only [clusterPairFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_map, mem_diffClusterFinset]
    constructor
    · intro h; exact ⟨x, y, h.symm, rfl⟩
    · rintro ⟨x', y', hy, hmk⟩
      have hx : x' = x := congrArg Prod.fst hmk
      have hy' : y' = y := congrArg Prod.snd hmk
      rw [← hx, ← hy']; exact hy.symm
  rw [hbi, Finset.card_biUnion]
  · simp [mul_assoc]
  · intro x _ x' _ hxx'; refine Finset.disjoint_left.mpr fun p hp hp' ↦ hxx' ?_
    rcases Finset.mem_map.mp hp with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp' with ⟨_, _, heq⟩
    exact (Prod.mk.inj heq).1.symm

private theorem clusterPairFinset_nonempty {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (clusterPairFinset a b).Nonempty :=
  ⟨((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨1, by omega⟩)), by simp⟩

/-- Uniform stationary distribution on pairs `(x, y)` in distinct clusters (`x.2 ≠ y.2`) of
`Fin a × Fin b` (`b` clusters of size `a`). -/
noncomputable def clusterStationaryMeasure {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Measure ((Fin a × Fin b) × (Fin a × Fin b)) :=
  (uniformFinsetPMF (clusterPairFinset a b) (clusterPairFinset_nonempty ha hb)).toMeasure

private theorem clusterStationaryMeasure_singleton {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x y : Fin a × Fin b) :
    clusterStationaryMeasure ha hb {(x, y)} =
      if x.2 ≠ y.2 then ((a * b * (a * (b - 1)) : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  dsimp only [clusterStationaryMeasure]
  simp only [uniformFinsetPMF_toMeasure_singleton, card_clusterPairFinset, mem_clusterPairFinset]

private theorem prodUniv_nonempty {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (Finset.univ : Finset (Fin a × Fin b)).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩

private noncomputable def clusterUnivMeasure {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Measure (Fin a × Fin b) :=
  (uniformFinsetPMF (Finset.univ : Finset (Fin a × Fin b)) (prodUniv_nonempty ha hb)).toMeasure

private theorem clusterUnivMeasure_singleton {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : Fin a × Fin b) :
    clusterUnivMeasure ha hb {x} = ((a * b : ℕ) : ℝ≥0∞)⁻¹ := by
  dsimp only [clusterUnivMeasure]
  rw [uniformFinsetPMF_toMeasure_singleton, ite_eq_left (Finset.mem_univ x),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private def ownPartner {a b : ℕ} (hb : 2 ≤ b) (x y : Fin a × Fin b) : Fin a × Fin b :=
  if x.2 ≠ y.2 then x else (x.1, ⟨(y.2.val + 1) % b, Nat.mod_lt _ (by omega)⟩)

private theorem ownPartner_snd_ne {a b : ℕ} (hb : 2 ≤ b) (x y : Fin a × Fin b) :
    (ownPartner hb x y).2 ≠ y.2 := by
  by_cases h : x.2 ≠ y.2
  · simp [ownPartner, h]
  · rw [ownPartner, ite_eq_right h]; intro hm
    have hv : (y.2.val + 1) % b = y.2.val := congrArg Fin.val hm
    have hy := y.2.isLt
    by_cases hlt : y.2.val + 1 < b
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show y.2.val + 1 = b by omega, Nat.mod_self] at hv; omega

private def clusterStepFNum {a b : ℕ} (hb : 2 ≤ b)
    (p : (Fin a × Fin b) × (Fin a × Fin b)) (x' : Fin a × Fin b) : ℕ :=
  if x' ∈ sameClusterFinset p.2 then a * (b - 1)
  else if x' ∈ sameClusterFinset (ownPartner hb p.1 p.2) then a - 1 else 0

private theorem clusterStepFNum_sum {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (p : (Fin a × Fin b) × (Fin a × Fin b)) :
    ∑ x', clusterStepFNum hb p x' = (a * b - 1) * (a - 1) := by
  have hdisj : Disjoint (sameClusterFinset p.2) (sameClusterFinset (ownPartner hb p.1 p.2)) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ownPartner_snd_ne hb p.1 p.2
      ((mem_sameClusterFinset.mp hz2).1.symm.trans (mem_sameClusterFinset.mp hz1).1)
  have heq : ∀ x', clusterStepFNum hb p x' =
      (if x' ∈ sameClusterFinset p.2 then a * (b - 1) else 0) +
        (if x' ∈ sameClusterFinset (ownPartner hb p.1 p.2) then a - 1 else 0) := fun x' ↦ by
    dsimp [clusterStepFNum]; split_ifs with h1 h2
    · exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
    · simp
    · simp
    · simp
  simp_rw [heq, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    card_sameClusterFinset, smul_eq_mul]
  have hab : 4 ≤ a * b := Nat.mul_le_mul ha hb
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ a * b by omega]; ring

/-- First-token step kernel `f` of the cluster super-Markovian avoidance coupling on `K_{ab}`. -/
noncomputable def clusterStepF {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Kernel ((Fin a × Fin b) × (Fin a × Fin b)) (Fin a × Fin b) :=
  Kernel.ofPMF fun p ↦ natRatioPMF (clusterStepFNum hb p) ((a * b - 1) * (a - 1))
    (by have := Nat.mul_le_mul ha hb; exact Nat.mul_pos (by omega) (by omega))
    (clusterStepFNum_sum ha hb p)

/-- `clusterStepF` is a Markov kernel. -/
instance instIsMarkovKernelClusterStepF {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsMarkovKernel (clusterStepF ha hb) := by dsimp [clusterStepF]; infer_instance

/-- Second-token step kernel `g` of the cluster super-Markovian avoidance coupling on `K_{ab}`. -/
noncomputable def clusterStepG {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Kernel ((Fin a × Fin b) × (Fin a × Fin b)) (Fin a × Fin b) :=
  Kernel.ofPMF fun q ↦
    if q.1 ∈ sameClusterFinset q.2 then
      uniformFinsetPMF (diffClusterFinset q.2) (Finset.card_pos.mp
        (by rw [card_diffClusterFinset]; exact Nat.mul_pos (by omega) (by omega)))
    else if q.1.2 ≠ q.2.2 then
      uniformFinsetPMF (sameClusterFinset q.2)
        (Finset.card_pos.mp (by rw [card_sameClusterFinset]; omega))
    else
      uniformFinsetPMF (Finset.univ.erase q.2) (Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]; have := Nat.mul_le_mul ha hb; omega))

/-- `clusterStepG` is a Markov kernel. -/
instance instIsMarkovKernelClusterStepG {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsMarkovKernel (clusterStepG ha hb) := by dsimp [clusterStepG]; infer_instance

private theorem clusterCombined_singleton {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x y x' y' : Fin a × Fin b) :
    superMarkovianKernel (clusterStepF ha hb) (clusterStepG ha hb) (x, y) {(x', y')} =
      if (x' ∈ sameClusterFinset y ∧ y' ∈ diffClusterFinset y) ∨
          (x' ∈ sameClusterFinset (ownPartner hb x y) ∧ y' ∈ sameClusterFinset y) then
        (((a * b - 1) * (a - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [superMarkovianKernel_apply_singleton, clusterStepF, Kernel.ofPMF_apply,
    natRatioPMF_toMeasure_singleton, clusterStepG, Kernel.ofPMF_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y')]
  have hne_own := ownPartner_snd_ne hb x y
  by_cases hx1 : x' ∈ sameClusterFinset y
  · have hx2 : x' ∉ sameClusterFinset (ownPartner hb x y) := fun h ↦
      hne_own ((mem_sameClusterFinset.mp h).1.symm.trans (mem_sameClusterFinset.mp hx1).1)
    rw [clusterStepFNum, ite_eq_left hx1, ite_eq_left hx1, uniformFinsetPMF_apply,
      card_diffClusterFinset]
    by_cases hy1 : y' ∈ diffClusterFinset y
    · rw [ite_eq_left hy1, ite_eq_left (Or.inl ⟨hx1, hy1⟩),
        show (((a * (b - 1) : ℕ) : ℝ≥0∞))⁻¹ =
          ((1 : ℕ) : ℝ≥0∞) * ((a * (b - 1) : ℕ) : ℝ≥0∞)⁻¹ by simp,
        natRatio_mul, mul_comm ((a * b - 1) * (a - 1)),
        natRatio_scale 1 ((a * b - 1) * (a - 1)) (a * (b - 1))
          (Nat.mul_pos (by omega) (by omega))]; simp
    · simp [hx2, hy1]
  · rw [clusterStepFNum, ite_eq_right hx1, ite_eq_right hx1]
    by_cases hx2 : x' ∈ sameClusterFinset (ownPartner hb x y)
    · have hcl : x'.2 ≠ y.2 := (mem_sameClusterFinset.mp hx2).1.trans_ne hne_own
      rw [ite_eq_left hx2, ite_eq_left hcl, uniformFinsetPMF_apply, card_sameClusterFinset]
      by_cases hy2 : y' ∈ sameClusterFinset y
      · rw [ite_eq_left hy2, ite_eq_left (Or.inr ⟨hx2, hy2⟩),
          show (((a - 1 : ℕ) : ℝ≥0∞))⁻¹ = ((1 : ℕ) : ℝ≥0∞) * ((a - 1 : ℕ) : ℝ≥0∞)⁻¹ by simp,
          natRatio_mul, mul_comm ((a * b - 1) * (a - 1)),
          natRatio_scale 1 ((a * b - 1) * (a - 1)) (a - 1) (by omega)]; simp
      · simp [hx1, hy2]
    · rw [ite_eq_right hx2, Nat.cast_zero, zero_mul, zero_mul, ite_eq_right (by simp [hx1, hx2])]

private theorem cluster_filter_cond_iff {a b : ℕ} (hb : 2 ≤ b) (x y x' y' : Fin a × Fin b) :
    (x.2 ≠ y.2 ∧ ((x' ∈ sameClusterFinset y ∧ y' ∈ diffClusterFinset y) ∨
      (x' ∈ sameClusterFinset (ownPartner hb x y) ∧ y' ∈ sameClusterFinset y))) ↔
      (x'.2 ≠ y'.2 ∧ x ≠ x' ∧ y ∈ sameClusterFinset (if x'.2 = x.2 then y' else x')) := by
  constructor
  · rintro ⟨hxy, ⟨hx', hy'⟩ | ⟨hx', hy'⟩⟩
    · rcases mem_sameClusterFinset.mp hx' with ⟨hx'1, hx'2⟩
      have hy'1 := mem_diffClusterFinset.mp hy'
      exact ⟨hx'1.trans_ne hy'1.symm, fun e ↦ hxy (e ▸ hx'1), by
        rw [ite_eq_right (hx'1.trans_ne hxy.symm)]
        exact mem_sameClusterFinset.mpr ⟨hx'1.symm, hx'2.symm⟩⟩
    · have hown : ownPartner hb x y = x := by simp [ownPartner, hxy]
      rw [hown] at hx'
      rcases mem_sameClusterFinset.mp hx' with ⟨hx'1, hx'2⟩
      rcases mem_sameClusterFinset.mp hy' with ⟨hy'1, hy'2⟩
      exact ⟨fun e ↦ hxy (hx'1.symm.trans (e.trans hy'1)), hx'2.symm, by
        rw [ite_eq_left hx'1]; exact mem_sameClusterFinset.mpr ⟨hy'1.symm, hy'2.symm⟩⟩
  · rintro ⟨hxy', hxx', hym⟩
    by_cases hcl : x'.2 = x.2
    · rw [ite_eq_left hcl] at hym
      rcases mem_sameClusterFinset.mp hym with ⟨hy1, hy2⟩
      have hxy : x.2 ≠ y.2 := fun e ↦ hxy' (hcl.trans (e.trans hy1))
      have hx'm : x' ∈ sameClusterFinset (ownPartner hb x y) := by
        rw [show ownPartner hb x y = x by simp [ownPartner, hxy]]
        exact mem_sameClusterFinset.mpr ⟨hcl, hxx'.symm⟩
      exact ⟨hxy, Or.inr ⟨hx'm, mem_sameClusterFinset.mpr ⟨hy1.symm, hy2.symm⟩⟩⟩
    · rw [ite_eq_right hcl] at hym
      rcases mem_sameClusterFinset.mp hym with ⟨hy1, hy2⟩
      exact ⟨fun e ↦ hcl (hy1.symm.trans e.symm), Or.inl ⟨mem_sameClusterFinset.mpr
        ⟨hy1.symm, hy2.symm⟩, mem_diffClusterFinset.mpr fun e ↦ hxy' (hy1.symm.trans e.symm)⟩⟩

private theorem topProd_srwKernel_singleton {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x x' : Fin a × Fin b) :
    (⊤ : SimpleGraph (Fin a × Fin b)).srwKernel (completeProd_degree_pos ha hb) x {x'} =
      if x ≠ x' then ((a * b - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  let G := (⊤ : SimpleGraph (Fin a × Fin b))
  have hdeg_eq : G.degree x = a * b - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top,
      Finset.card_compl, Finset.card_singleton, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  by_cases hne : x = x'
  · subst hne
    rw [ite_eq_right (not_not.mpr rfl),
      G.srwKernel_apply_singleton_of_not_adj (completeProd_degree_pos ha hb) (G.loopless.irrefl _)]
  · rw [ite_eq_left hne, G.srwKernel_apply_singleton_of_adj (completeProd_degree_pos ha hb)
      ((SimpleGraph.top_adj x x').mpr hne), hdeg_eq]

private theorem cluster_filter_step {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x x' y' : Fin a × Fin b) :
    ∑ y, (if x.2 ≠ y.2 then ((a * (b - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) *
        superMarkovianKernel (clusterStepF ha hb) (clusterStepG ha hb) (x, y) {(x', y')} =
      (⊤ : SimpleGraph (Fin a × Fin b)).srwKernel (completeProd_degree_pos ha hb) x {x'} *
        (if x'.2 ≠ y'.2 then ((a * (b - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) := by
  have hcancel : ((a - 1 : ℕ) : ℝ≥0∞) * (((a * b - 1) * (a - 1) : ℕ) : ℝ≥0∞)⁻¹ =
      ((a * b - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simpa [mul_comm (a - 1)] using natRatio_scale 1 (a * b - 1) (a - 1) (by omega)
  let c : ℝ≥0∞ := ((a * (b - 1) : ℕ) : ℝ≥0∞)⁻¹ * (((a * b - 1) * (a - 1) : ℕ) : ℝ≥0∞)⁻¹
  have hterm : ∀ y,
      (if x.2 ≠ y.2 then ((a * (b - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) *
        superMarkovianKernel (clusterStepF ha hb) (clusterStepG ha hb) (x, y) {(x', y')} =
      if x'.2 ≠ y'.2 ∧ x ≠ x' then
        if y ∈ sameClusterFinset (if x'.2 = x.2 then y' else x') then c else 0
      else 0 := fun y ↦ by
    by_cases hxy : x.2 ≠ y.2
    · rw [ite_eq_left hxy, clusterCombined_singleton]
      by_cases hc : (x' ∈ sameClusterFinset y ∧ y' ∈ diffClusterFinset y) ∨
          (x' ∈ sameClusterFinset (ownPartner hb x y) ∧ y' ∈ sameClusterFinset y)
      · have hr := (cluster_filter_cond_iff hb x y x' y').mp ⟨hxy, hc⟩
        rw [ite_eq_left hc, ite_eq_left ⟨hr.1, hr.2.1⟩, ite_eq_left hr.2.2]
      · rw [ite_eq_right hc, mul_zero]
        by_cases h1 : x'.2 ≠ y'.2 ∧ x ≠ x'
        · rw [ite_eq_left h1]
          by_cases h2 : y ∈ sameClusterFinset (if x'.2 = x.2 then y' else x')
          · exact absurd ((cluster_filter_cond_iff hb x y x' y').mpr ⟨h1.1, h1.2, h2⟩).2 hc
          · rw [ite_eq_right h2]
        · rw [ite_eq_right h1]
    · rw [ite_eq_right hxy, zero_mul]
      by_cases h1 : x'.2 ≠ y'.2 ∧ x ≠ x'
      · rw [ite_eq_left h1]
        by_cases h2 : y ∈ sameClusterFinset (if x'.2 = x.2 then y' else x')
        · exact absurd ((cluster_filter_cond_iff hb x y x' y').mpr ⟨h1.1, h1.2, h2⟩).1 hxy
        · rw [ite_eq_right h2]
      · rw [ite_eq_right h1]
  simp_rw [hterm, topProd_srwKernel_singleton ha hb]
  by_cases hcond : x'.2 ≠ y'.2 ∧ x ≠ x'
  · simp_rw [ite_eq_left hcond]
    rw [ite_eq_left hcond.2, ite_eq_left hcond.1, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, card_sameClusterFinset, nsmul_eq_mul, ← mul_assoc,
      mul_comm ((a - 1 : ℕ) : ℝ≥0∞), mul_assoc, hcancel, mul_comm]
  · simp_rw [ite_eq_right hcond, Finset.sum_const_zero]
    by_cases hx : x ≠ x'
    · have hy : ¬ x'.2 ≠ y'.2 := fun h ↦ hcond ⟨h, hx⟩
      rw [ite_eq_left hx, ite_eq_right hy, mul_zero]
    · rw [ite_eq_right hx, zero_mul]

private theorem cluster_snd_marginal {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (p : (Fin a × Fin b) × (Fin a × Fin b)) (y' : Fin a × Fin b) :
    ∑ x' : Fin a × Fin b,
        superMarkovianKernel (clusterStepF ha hb) (clusterStepG ha hb) p {(x', y')} =
      (⊤ : SimpleGraph (Fin a × Fin b)).srwKernel (completeProd_degree_pos ha hb) p.2 {y'} := by
  rcases p with ⟨x, y⟩
  have hcancel : ((a - 1 : ℕ) : ℝ≥0∞) * (((a * b - 1) * (a - 1) : ℕ) : ℝ≥0∞)⁻¹ =
      ((a * b - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simpa [mul_comm (a - 1)] using natRatio_scale 1 (a * b - 1) (a - 1) (by omega)
  rw [topProd_srwKernel_singleton ha hb]
  by_cases hy' : y = y'
  · subst hy'; rw [ite_eq_right (not_not.mpr rfl)]
    refine Finset.sum_eq_zero fun x' _ ↦ ?_
    rw [clusterCombined_singleton, ite_eq_right]
    rintro (⟨_, h1⟩ | ⟨_, h2⟩)
    · exact (mem_diffClusterFinset.mp h1) rfl
    · exact (mem_sameClusterFinset.mp h2).2 rfl
  · rw [ite_eq_left hy']
    by_cases hcl : y'.2 = y.2
    · have hy'_same : y' ∈ sameClusterFinset y := mem_sameClusterFinset.mpr ⟨hcl, Ne.symm hy'⟩
      have hy'_ndiff : y' ∉ diffClusterFinset y := fun hm ↦ (mem_diffClusterFinset.mp hm) hcl
      have hterm : ∀ x',
          superMarkovianKernel (clusterStepF ha hb) (clusterStepG ha hb) (x, y) {(x', y')} =
          if x' ∈ sameClusterFinset (ownPartner hb x y) then
            (((a * b - 1) * (a - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun x' ↦ by
        rw [clusterCombined_singleton]
        by_cases hx' : x' ∈ sameClusterFinset (ownPartner hb x y)
        · rw [ite_eq_left hx', ite_eq_left (Or.inr ⟨hx', hy'_same⟩)]
        · rw [ite_eq_right hx', ite_eq_right]
          rintro (⟨_, hc⟩ | ⟨h2, _⟩)
          · exact hy'_ndiff hc
          · exact hx' h2
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_sameClusterFinset,
        nsmul_eq_mul, hcancel]
    · have hy'_diff : y' ∈ diffClusterFinset y := mem_diffClusterFinset.mpr hcl
      have hy'_nsame : y' ∉ sameClusterFinset y := fun hm ↦ hcl (mem_sameClusterFinset.mp hm).1
      have hterm : ∀ x',
          superMarkovianKernel (clusterStepF ha hb) (clusterStepG ha hb) (x, y) {(x', y')} =
          if x' ∈ sameClusterFinset y then
            (((a * b - 1) * (a - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun x' ↦ by
        rw [clusterCombined_singleton]
        by_cases hx' : x' ∈ sameClusterFinset y
        · rw [ite_eq_left hx', ite_eq_left (Or.inl ⟨hx', hy'_diff⟩)]
        · rw [ite_eq_right hx', ite_eq_right]
          rintro (⟨h2, _⟩ | ⟨_, hc⟩)
          · exact hx' h2
          · exact hy'_nsame hc
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_sameClusterFinset,
        nsmul_eq_mul, hcancel]

/-- **Cluster super-Markovian avoidance coupling on `K_{ab}`** (`2 ≤ a`, `2 ≤ b`). -/
theorem isSRWStationarySuperMarkovianAvoidanceCoupling_cluster {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsSRWStationarySuperMarkovianAvoidanceCoupling (⊤ : SimpleGraph (Fin a × Fin b))
      (completeProd_degree_pos ha hb) (clusterStationaryMeasure ha hb)
      (clusterStepF ha hb) (clusterStepG ha hb) := by
  let G := (⊤ : SimpleGraph (Fin a × Fin b))
  let hdeg := completeProd_degree_pos ha hb
  let T := superMarkovianKernel (clusterStepF ha hb) (clusterStepG ha hb)
  let ν := clusterUnivMeasure ha hb
  have hν_prob : IsProbabilityMeasure ν := by dsimp [ν, clusterUnivMeasure]; infer_instance
  let q : (Fin a × Fin b) → (Fin a × Fin b) → ℝ≥0∞ :=
    fun x y ↦ if x.2 ≠ y.2 then ((a * (b - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0
  have h0 : ∀ x y, clusterStationaryMeasure ha hb {(x, y)} = ν {x} * q x y := fun x y ↦ by
    rw [clusterStationaryMeasure_singleton, clusterUnivMeasure_singleton]; dsimp [q]
    by_cases hxy : x.2 ≠ y.2
    · rw [ite_eq_left hxy, ite_eq_left hxy, Nat.cast_mul,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero]
  have hnorm_sum : ∀ x, ∑ y, q x y = 1 := fun x ↦ by
    have hmem : ∀ y, q x y =
        if y ∈ diffClusterFinset x then ((a * (b - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0 :=
      fun y ↦ by simp [q, ne_comm]
    simp_rw [hmem]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_diffClusterFinset,
      nsmul_eq_mul, ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne') (ENNReal.natCast_ne_top _)]
  have hsprob : IsProbabilityMeasure (clusterStationaryMeasure ha hb) := by
    dsimp [clusterStationaryMeasure]; infer_instance
  have hinv : T.Invariant (clusterStationaryMeasure ha hb) :=
    Kernel.invariant_iff_singleton.mpr fun ⟨x', y'⟩ ↦ by
      rw [tsum_fintype, Fintype.sum_prod_type]
      simp_rw [h0, mul_assoc]
      dsimp only [ν, T, q]
      simp_rw [clusterUnivMeasure_singleton, ← Finset.mul_sum,
        cluster_filter_step ha hb, ← Finset.sum_mul]
      have hsum_srw : ∑ x : Fin a × Fin b, G.srwKernel hdeg x {x'} = 1 := by
        have hsymm : ∀ x, G.srwKernel hdeg x {x'} = G.srwKernel hdeg x' {x} := fun x ↦ by
          simp only [G, topProd_srwKernel_singleton ha hb, ne_comm]
        simp_rw [hsymm, G.srwKernel_apply_singleton]
        rw [← tsum_fintype (L := SummationFilter.unconditional (Fin a × Fin b))]
        exact (G.srwPMF hdeg x').tsum_coe
      rw [hsum_srw, one_mul]
  have hmap_fst : (clusterStationaryMeasure ha hb).map Prod.fst = ν :=
    Measure.ext_of_singleton fun x ↦ by
      rw [measure_map_fst_singleton]; simp_rw [h0]; rw [← Finset.mul_sum, hnorm_sum x, mul_one]
  rw [isSRWStationarySuperMarkovianAvoidanceCoupling_iff,
    isStationarySuperMarkovianAvoidanceCoupling_iff, isMarkovianAvoidanceCoupling_iff,
    isMarkovianAvoidanceProcess_iff, isCouplingOfKernels_iff]
  refine ⟨⟨hsprob, hinv, fun x ↦ by simp [clusterStationaryMeasure_singleton], fun x y z _ ↦ ?_⟩,
    inferInstance, ?_, ?_⟩
  · rw [clusterCombined_singleton, ite_eq_right]
    rintro (⟨h1, _⟩ | ⟨h2, _⟩)
    · exact (mem_sameClusterFinset.mp h1).2 rfl
    · exact ownPartner_snd_ne hb x y (mem_sameClusterFinset.mp h2).1.symm
  · rw [isMarkovChainWithKernel_iff, markovChainLaw_map_fstCoord_zero, hmap_fst]
    exact ⟨measurable_fstCoord, hasLaw_fstCoord_of_filtering q h0
      (fun x ↦ by rw [tsum_fintype, hnorm_sum])
      (fun x x' y' ↦ by rw [tsum_fintype]; exact cluster_filter_step ha hb x x' y')⟩
  · exact isMarkovChainWithKernel_sndCoord_of_map_snd (cluster_snd_marginal ha hb)

/-- The cluster super-Markovian avoidance coupling on `K_{ab}` is not uniform. -/
theorem not_isUniformSRWAvoidanceCoupling_cluster {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ¬ IsUniformSRWAvoidanceCoupling (⊤ : SimpleGraph (Fin a × Fin b))
      (completeProd_degree_pos ha hb) (clusterStationaryMeasure ha hb)
      (superMarkovianKernel (clusterStepF ha hb) (clusterStepG ha hb)) :=
  fun huac ↦ not_admitsUniformSRWAvoidanceCoupling_top
    ((admitsUniformSRWAvoidanceCoupling_iff _).mpr
      ⟨completeProd_degree_pos ha hb, _, _, inferInstance, huac⟩)

/-- On `K_4 = (⊤ : SimpleGraph (Fin 2 × Fin 2))`, from `((0, 0), (0, 1))`, token `X` moves to
`(1, 1)` with probability `2 / 3`, `(1, 0)` with probability `1 / 3`, and `(0, 1)` with `0`. -/
theorem clusterStepF_k4_probs :
    clusterStepF (le_refl 2) (le_refl 2) ((0, 0), (0, 1)) {(1, 1)} = 2 / 3 ∧
      clusterStepF (le_refl 2) (le_refl 2) ((0, 0), (0, 1)) {(1, 0)} = 1 / 3 ∧
      clusterStepF (le_refl 2) (le_refl 2) ((0, 0), (0, 1)) {(0, 1)} = 0 := by
  let p0 : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) := ((0, 0), (0, 1))
  change clusterStepF (le_refl 2) (le_refl 2) p0 {(1, 1)} = 2 / 3 ∧
    clusterStepF (le_refl 2) (le_refl 2) p0 {(1, 0)} = 1 / 3 ∧
    clusterStepF (le_refl 2) (le_refl 2) p0 {(0, 1)} = 0
  simp only [clusterStepF, Kernel.ofPMF_apply, natRatioPMF_toMeasure_singleton]
  have hv : clusterStepFNum (le_refl 2) p0 (1, 1) = 2 ∧
      clusterStepFNum (le_refl 2) p0 (1, 0) = 1 ∧
      clusterStepFNum (le_refl 2) p0 (0, 1) = 0 := by decide
  rcases hv with ⟨e1, e2, e3⟩
  rw [e1, e2, e3]; norm_num [div_eq_mul_inv]

private noncomputable def unifFin3PMF : PMF (Fin 3) :=
  uniformFinsetPMF Finset.univ Finset.univ_nonempty

@[simp]
private theorem unifFin3PMF_apply (x : Fin 3) : unifFin3PMF x = (3 : ℝ≥0∞)⁻¹ := by
  simp [unifFin3PMF]

/-- The uniform transition kernel on `Fin 3` (`K_3^*`), transitioning to each of `0, 1, 2` with
probability `1 / 3`. -/
noncomputable def unifFin3Kernel : Kernel (Fin 3) (Fin 3) := Kernel.ofPMF fun _ ↦ unifFin3PMF

/-- `unifFin3Kernel` is a Markov kernel. -/
instance instIsMarkovKernelUnifFin3Kernel : IsMarkovKernel unifFin3Kernel := by
  dsimp [unifFin3Kernel]; infer_instance

@[simp]
theorem unifFin3Kernel_apply_singleton (x y : Fin 3) :
    unifFin3Kernel x {y} = (3 : ℝ≥0∞)⁻¹ := by
  rw [unifFin3Kernel, Kernel.ofPMF_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), unifFin3PMF_apply]

private def unifFin3StatNum (p : Fin 3 × Fin 3) : ℕ := if p.1 ≠ p.2 then 1 else 0
private def unifFin3StepNum (p q : Fin 3 × Fin 3) : ℕ :=
  if p.1 ≠ p.2 then if q.1 ≠ p.2 ∧ q.2 ≠ q.1 ∧ q ≠ p then 1 else 0
  else if q.1 = p.1 then 1 else 0

/-- Uniform stationary distribution on the `6` off-diagonal pairs of `Fin 3 × Fin 3`. -/
noncomputable def unifFin3AvoidanceMeasure : Measure (Fin 3 × Fin 3) :=
  (natRatioPMF unifFin3StatNum 6 (by decide) (by decide)).toMeasure

/-- Joint transition kernel of the Markovian avoidance coupling on `Fin 3 × Fin 3`. -/
noncomputable def unifFin3AvoidanceKernel : Kernel (Fin 3 × Fin 3) (Fin 3 × Fin 3) :=
  Kernel.ofPMF fun p ↦ natRatioPMF (unifFin3StepNum p) 3 (by decide) (by revert p; decide)

/-- `unifFin3AvoidanceKernel` is a Markov kernel. -/
instance instIsMarkovKernelUnifFin3AvoidanceKernel :
    IsMarkovKernel unifFin3AvoidanceKernel := by dsimp [unifFin3AvoidanceKernel]; infer_instance

private theorem unifFin3AvoidanceMeasure_singleton (p : Fin 3 × Fin 3) :
    unifFin3AvoidanceMeasure {p} = (unifFin3StatNum p : ℝ≥0∞) * ((6 : ℕ) : ℝ≥0∞)⁻¹ :=
  natRatioPMF_toMeasure_singleton _ 6 _ _ p

private theorem unifFin3AvoidanceKernel_singleton (p q : Fin 3 × Fin 3) :
    unifFin3AvoidanceKernel p {q} = (unifFin3StepNum p q : ℝ≥0∞) * ((3 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [unifFin3AvoidanceKernel, Kernel.ofPMF_apply, natRatioPMF_toMeasure_singleton]

/-- **Existence of a Markovian avoidance coupling for the uniform chain on `Fin 3`**. -/
theorem isMarkovianAvoidanceCoupling_unifFin3 :
    IsMarkovianAvoidanceCoupling unifFin3Kernel unifFin3Kernel
      unifFin3AvoidanceMeasure unifFin3AvoidanceKernel := by
  have hsprob : IsProbabilityMeasure unifFin3AvoidanceMeasure := by
    dsimp [unifFin3AvoidanceMeasure]; infer_instance
  have hav : ∀ x y z : Fin 3,
      unifFin3StatNum (x, y) = 0 ∨ unifFin3StepNum (x, y) (y, z) = 0 := by decide
  have hproc : IsMarkovianAvoidanceProcess unifFin3AvoidanceMeasure unifFin3AvoidanceKernel := by
    rw [isMarkovianAvoidanceProcess_iff]
    refine ⟨hsprob, Kernel.invariant_iff_singleton.mpr fun q ↦ ?_,
      fun x ↦ by rw [unifFin3AvoidanceMeasure_singleton,
        show unifFin3StatNum (x, x) = 0 by fin_cases x <;> decide]; simp,
      fun x y z hxy ↦ ?_⟩
    · rw [tsum_fintype]
      simp_rw [unifFin3AvoidanceMeasure_singleton, unifFin3AvoidanceKernel_singleton,
        natRatio_mul]
      rw [← Finset.sum_mul, ← Nat.cast_sum,
        show (∑ p, unifFin3StatNum p * unifFin3StepNum p q) = 3 * unifFin3StatNum q by
          revert q; decide,
        show (6 * 3 : ℕ) = 3 * 6 by decide, natRatio_scale _ 6 3 (by decide)]
    · rcases hav x y z with h0 | h0
      · exact absurd (by simp [unifFin3AvoidanceMeasure_singleton, h0]) hxy
      · simp [unifFin3AvoidanceKernel_singleton, h0]
  rw [isMarkovianAvoidanceCoupling_iff, isCouplingOfKernels_iff]
  refine ⟨hproc, inferInstance, ?_, ?_⟩
  · rw [isMarkovChainWithKernel_iff, markovChainLaw_map_fstCoord_zero]
    have hmap_fst : unifFin3AvoidanceMeasure.map Prod.fst = unifFin3PMF.toMeasure := by
      refine Measure.ext_of_singleton fun x ↦ ?_
      rw [measure_map_fst_singleton,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), unifFin3PMF_apply]
      simp_rw [unifFin3AvoidanceMeasure_singleton]
      rw [← Finset.sum_mul, ← Nat.cast_sum,
        show (∑ y : Fin 3, unifFin3StatNum (x, y)) = 2 * 1 by fin_cases x <;> decide,
        show (6 : ℕ) = 2 * 3 by decide, natRatio_scale 1 3 2 (by decide)]; norm_num
    rw [hmap_fst]
    refine ⟨measurable_fstCoord, hasLaw_fstCoord_of_filtering
      (fun x y : Fin 3 ↦ (unifFin3StatNum (x, y) : ℝ≥0∞) * ((2 : ℕ) : ℝ≥0∞)⁻¹) ?_ ?_ ?_⟩
    · intro x y
      rw [unifFin3AvoidanceMeasure_singleton,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), unifFin3PMF_apply,
        show (3 : ℝ≥0∞)⁻¹ = ((1 : ℕ) : ℝ≥0∞) * ((3 : ℕ) : ℝ≥0∞)⁻¹ by norm_num, natRatio_mul]
      norm_num
    · intro x; rw [tsum_fintype, ← Finset.sum_mul, ← Nat.cast_sum,
        show (∑ y : Fin 3, unifFin3StatNum (x, y)) = 2 by fin_cases x <;> decide]
      norm_num; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    · intro x x' y'
      rw [tsum_fintype, unifFin3Kernel_apply_singleton]
      simp_rw [unifFin3AvoidanceKernel_singleton, natRatio_mul]
      rw [← Finset.sum_mul, ← Nat.cast_sum,
        show (∑ y : Fin 3, unifFin3StatNum (x, y) * unifFin3StepNum (x, y) (x', y')) =
          1 * unifFin3StatNum (x', y') by revert x x' y'; decide,
        show (2 * 3 : ℕ) = 3 * 2 by decide, ← natRatio_mul]; norm_num
  · refine isMarkovChainWithKernel_sndCoord_of_map_snd fun p y' ↦ ?_
    simp_rw [unifFin3AvoidanceKernel_singleton, unifFin3Kernel_apply_singleton]
    rw [← Finset.sum_mul, ← Nat.cast_sum,
      show (∑ x' : Fin 3, unifFin3StepNum p (x', y')) = 1 by revert p y'; decide]; norm_num

private theorem measure_unifFin3_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → Fin 3}
    (hmc : IsMarkovChainWithKernel P unifFin3Kernel W) (a b : Fin 3) :
    P {ω | W 1 ω = a ∧ W 2 ω = b} = (9 : ℝ≥0∞)⁻¹ := by
  have h1 : P {ω | W 1 ω = a} = (3 : ℝ≥0∞)⁻¹ := by
    simpa using measure_prefix_step_eq_mul hmc 0 Set.univ a
      (fun _ _ ↦ unifFin3Kernel_apply_singleton _ a)
  have h2 := measure_prefix_step_eq_mul hmc 1 {w | w 1 = a} b
    (fun _ _ ↦ unifFin3Kernel_apply_singleton _ b)
  simp only [Set.mem_ofPred_eq, Fin.val_one] at h2
  rw [h2, h1, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num

private theorem measure_unifFin3_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → Fin 3}
    (hmc : IsMarkovChainWithKernel P unifFin3Kernel W) (a b c : Fin 3) :
    P {ω | (W 1 ω = a ∧ W 2 ω = b) ∧ W 3 ω = c} = (27 : ℝ≥0∞)⁻¹ := by
  have h3 := measure_prefix_step_eq_mul hmc 2 {w | w 1 = a ∧ w 2 = b} c
    (fun _ _ ↦ unifFin3Kernel_apply_singleton _ c)
  simp only [Set.mem_ofPred_eq, Fin.val_one, Fin.val_two] at h3
  rw [h3, measure_unifFin3_two hmc a b,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num

private theorem fin3_eq_of_ne {u a b c : Fin 3} (ha : u ≠ a) (hb : u ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) : u = c := by
  fin_cases u <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private theorem measure_fst_eq_sum_pair_fin3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {E : Set Ω} (hE : MeasurableSet E) {Z : Ω → Fin 3 × Fin 3} (hZ : Measurable Z) (x : Fin 3) :
    P {ω | ω ∈ E ∧ (Z ω).1 = x} = ∑ y : Fin 3, P {ω | ω ∈ E ∧ Z ω = (x, y)} := by
  rw [show {ω | ω ∈ E ∧ (Z ω).1 = x} = ⋃ y : Fin 3, {ω | ω ∈ E ∧ Z ω = (x, y)} by
    ext ω; simp [Prod.ext_iff]; tauto, measure_iUnion]
  · exact tsum_fintype _
  · intro i j hij; refine Set.disjoint_left.mpr fun ω hi hj ↦ hij ?_
    have hzi := hi.2; rw [hj.2, Prod.mk.injEq] at hzi; exact hzi.2.symm
  · exact fun y ↦ hE.inter ((measurableSet_singleton (x, y)).preimage hZ)

private theorem not_isMarkovianCoupling_superMarkovian_unifFin3 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f g : Kernel (Fin 3 × Fin 3) (Fin 3)) [IsMarkovKernel f] [IsMarkovKernel g]
    (X Y : ℕ → Ω → Fin 3)
    (hmc : IsMarkovianCoupling P unifFin3Kernel unifFin3Kernel (superMarkovianKernel f g) X Y)
    (havoid : ∀ᵐ ω ∂P, ∀ t : ℕ, X t ω ≠ Y t ω ∧ X (t + 1) ω ≠ Y t ω) : False := by
  rcases (isMarkovianCoupling_iff _ _ _ _ X Y).mp hmc with ⟨hcoup, hZmc⟩
  rcases (isCouplingOfKernels_iff _ _ _ X Y).mp hcoup with ⟨hP, hXmc, hYmc⟩
  let Z : ℕ → Ω → Fin 3 × Fin 3 := fun t ω ↦ (X t ω, Y t ω)
  rcases (isMarkovChainWithKernel_iff P (superMarkovianKernel f g) Z).mp hZmc with ⟨hZm, _⟩
  have hX12 : P {ω | Z 1 ω = (0, 2) ∧ (Z 2 ω).1 = 1} = (9 : ℝ≥0∞)⁻¹ := by
    rw [← measure_unifFin3_two hXmc 0 1]; refine measure_congr ?_
    filter_upwards [havoid] with ω hω using ⟨fun ⟨h1, h2⟩ ↦ ⟨congrArg Prod.fst h1, h2⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨Prod.ext hx1 (fin3_eq_of_ne (hx1 ▸ (hω 1).1.symm) (hx2 ▸ (hω 1).2.symm)
        (by decide) (by decide) (by decide)), hx2⟩⟩
  have hZ12_part : ∀ y₂ : Fin 3, P {ω | Z 1 ω = (0, 2) ∧ Z 2 ω = (1, y₂)} =
      P {ω | Z 1 ω = (0, 2)} * (f (0, 2) {1} * g (1, 2) {y₂}) := fun y₂ ↦ by
    simpa [Z, Fin.val_one] using measure_prefix_step_eq_mul hZmc 1 {z | z 1 = (0, 2)} (1, y₂)
      (fun ω hω ↦ by
        have hz : (X 1 ω, Y 1 ω) = (0, 2) := hω; rw [hz, superMarkovianKernel_apply_singleton])
  have hg_sum : ∑ y : Fin 3, g (1, 2) {y} = 1 := by simp
  have hf_sum : ∑ x : Fin 3, f (1, 2) {x} = 1 := by simp
  set a02 : ℝ≥0∞ := P {ω | Z 1 ω = (0, 2)} * f (0, 2) {1}
  have ha02 : a02 = (9 : ℝ≥0∞)⁻¹ := by
    have hs := measure_fst_eq_sum_pair_fin3 P
      ((measurableSet_singleton (0, 2)).preimage (hZm 1)) (hZm 2) 1
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hZ12_part, ← mul_assoc] at hs
    rw [← Finset.mul_sum, hg_sum, mul_one] at hs; exact hs.symm.trans hX12
  have hg1 : g (1, 2) {1} = 0 := by
    have h0 : P {ω | Z 1 ω = (0, 2) ∧ Z 2 ω = (1, 1)} = 0 := by
      rw [← measure_empty (μ := P)]; refine measure_congr ?_
      filter_upwards [havoid] with ω hω using
        ⟨fun h ↦ (hω 2).1 (by have := h.2; simp_all [Z]), False.elim⟩
    rw [hZ12_part 1, ← mul_assoc] at h0; change a02 * g (1, 2) {1} = 0 at h0
    rw [ha02, mul_eq_zero] at h0; exact h0.resolve_left (by norm_num)
  have hX123 : P {ω | (Z 1 ω = (0, 2) ∧ Z 2 ω = (1, 2)) ∧ (Z 3 ω).1 = 0} = (27 : ℝ≥0∞)⁻¹ := by
    rw [← measure_unifFin3_three hXmc 0 1 0]; refine measure_congr ?_
    filter_upwards [havoid] with ω hω using
      ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩, h3⟩,
        fun ⟨⟨hx1, hx2⟩, hx3⟩ ↦ ⟨⟨Prod.ext hx1 (fin3_eq_of_ne (hx1 ▸ (hω 1).1.symm)
          (hx2 ▸ (hω 1).2.symm) (by decide) (by decide) (by decide)),
          Prod.ext hx2 (fin3_eq_of_ne (hx2 ▸ (hω 2).1.symm) (hx3 ▸ (hω 2).2.symm)
            (by decide) (by decide) (by decide))⟩, hx3⟩⟩
  have hZ123_sum : ∀ x₃ : Fin 3, P {ω | (Z 1 ω = (0, 2) ∧ Z 2 ω = (1, 2)) ∧ (Z 3 ω).1 = x₃} =
      (a02 * g (1, 2) {2}) * f (1, 2) {x₃} := fun x₃ ↦ by
    have hs := measure_fst_eq_sum_pair_fin3 P
      (((measurableSet_singleton (0, 2)).preimage (hZm 1)).inter
        ((measurableSet_singleton (1, 2)).preimage (hZm 2))) (hZm 3) x₃
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hs
    have hp3 : ∀ y₃ : Fin 3, P {ω | (Z 1 ω = (0, 2) ∧ Z 2 ω = (1, 2)) ∧ Z 3 ω = (x₃, y₃)} =
        ((a02 * g (1, 2) {2}) * f (1, 2) {x₃}) * g (x₃, 2) {y₃} := fun y₃ ↦ by
      have h := measure_prefix_step_eq_mul hZmc 2 {z | z 1 = (0, 2) ∧ z 2 = (1, 2)} (x₃, y₃)
        (fun ω hω ↦ by
          have hz : (X 2 ω, Y 2 ω) = (1, 2) := hω.2
          rw [hz, superMarkovianKernel_apply_singleton])
      simp only [Set.mem_ofPred_eq, Fin.val_one, Fin.val_two] at h
      change P {ω | (Z 1 ω = (0, 2) ∧ Z 2 ω = (1, 2)) ∧ Z 3 ω = (x₃, y₃)} =
        P {ω | Z 1 ω = (0, 2) ∧ Z 2 ω = (1, 2)} * (f (1, 2) {x₃} * g (x₃, 2) {y₃}) at h
      rw [h, hZ12_part 2]; dsimp only [a02]; ring
    simp_rw [hp3] at hs
    have hg0_sum : ∑ y : Fin 3, g (x₃, 2) {y} = 1 := by simp
    rw [hs, ← Finset.mul_sum, hg0_sum, mul_one]
  have heq1 : (9 : ℝ≥0∞)⁻¹ * (g (1, 2) {2} * f (1, 2) {0}) = (27 : ℝ≥0∞)⁻¹ := by
    have h := (hZ123_sum 0).symm.trans hX123; rwa [ha02, mul_assoc] at h
  have hf2 : f (1, 2) {2} = 0 := by
    have hzero : P {ω | (Z 1 ω = (0, 2) ∧ Z 2 ω = (1, 2)) ∧ (Z 3 ω).1 = 2} = 0 := by
      rw [← measure_empty (μ := P)]; refine measure_congr ?_
      filter_upwards [havoid] with ω hω using
        ⟨fun h ↦ (hω 2).2 (by have := h.1.2; have := h.2; simp_all [Z]), False.elim⟩
    rw [hZ123_sum 2, ha02, mul_eq_zero] at hzero
    exact hzero.resolve_left fun hleft ↦
      (by norm_num : (27 : ℝ≥0∞)⁻¹ ≠ 0) (by rw [← heq1, ← mul_assoc, hleft, zero_mul])
  have hY12 : P {ω | Y 1 ω = 0 ∧ Z 2 ω = (1, 2)} = (9 : ℝ≥0∞)⁻¹ := by
    rw [← measure_unifFin3_two hYmc 0 2]; refine measure_congr ?_
    filter_upwards [havoid] with ω hω using ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, congrArg Prod.snd h2⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨hy1, Prod.ext (fin3_eq_of_ne (hy1 ▸ (hω 1).2) (hy2 ▸ (hω 2).1)
        (by decide) (by decide) (by decide)) hy2⟩⟩
  have hY123 : P {ω | (Y 1 ω = 0 ∧ Z 2 ω = (1, 2)) ∧ Z 3 ω = (1, 0)} = (27 : ℝ≥0∞)⁻¹ := by
    rw [← measure_unifFin3_three hYmc 0 2 0]; refine measure_congr ?_
    filter_upwards [havoid] with ω hω using
      ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, congrArg Prod.snd h2⟩, congrArg Prod.snd h3⟩,
        fun ⟨⟨hy1, hy2⟩, hy3⟩ ↦ ⟨⟨hy1, Prod.ext (fin3_eq_of_ne (hy1 ▸ (hω 1).2) (hy2 ▸ (hω 2).1)
          (by decide) (by decide) (by decide)) hy2⟩,
          Prod.ext (fin3_eq_of_ne (hy2 ▸ (hω 2).2) (hy3 ▸ (hω 3).1)
            (by decide) (by decide) (by decide)) hy3⟩⟩
  have heq2 : (9 : ℝ≥0∞)⁻¹ * (f (1, 2) {1} * g (1, 2) {0}) = (27 : ℝ≥0∞)⁻¹ := by
    have h := measure_prefix_step_eq_mul hZmc 2 {z | (z 1).2 = 0 ∧ z 2 = (1, 2)} (1, 0)
      (fun ω hω ↦ by
        have hz : (X 2 ω, Y 2 ω) = (1, 2) := hω.2
        rw [hz, superMarkovianKernel_apply_singleton])
    simp only [Set.mem_ofPred_eq, Fin.val_one, Fin.val_two] at h
    change P {ω | (Y 1 ω = 0 ∧ Z 2 ω = (1, 2)) ∧ Z 3 ω = (1, 0)} =
      P {ω | Y 1 ω = 0 ∧ Z 2 ω = (1, 2)} * (f (1, 2) {1} * g (1, 2) {0}) at h
    rw [hY12] at h; exact h.symm.trans hY123
  rw [Fin.sum_univ_three, hf2, add_zero] at hf_sum
  rw [Fin.sum_univ_three, hg1, add_zero] at hg_sum
  let fp0 := (f (1, 2) {0}).toReal; let fp1 := (f (1, 2) {1}).toReal
  let gq0 := (g (1, 2) {0}).toReal; let gq2 := (g (1, 2) {2}).toReal
  have hf_real : fp0 + fp1 = 1 := by
    dsimp [fp0, fp1]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hf_sum,
      ENNReal.toReal_one]
  have hg_real : gq0 + gq2 = 1 := by
    dsimp [gq0, gq2]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hg_sum,
      ENNReal.toReal_one]
  have hr1 : 3 * (gq2 * fp0) = 1 := by
    have h := congrArg ENNReal.toReal heq1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at h; dsimp [gq2, fp0]; linarith
  have hr2 : 3 * (fp1 * gq0) = 1 := by
    have h := congrArg ENNReal.toReal heq2
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at h; dsimp [fp1, gq0]; linarith
  have hpq : gq2 = fp1 := by linear_combination (hr1 - hr2) / 3 - gq2 * hf_real + fp1 * hg_real
  rw [hpq, show fp0 = 1 - fp1 by linarith] at hr1; nlinarith [sq_nonneg (fp1 - 1 / 2)]

/-- **No super-Markovian avoidance coupling for the uniform chain on `Fin 3`**. -/
theorem not_isSuperMarkovianAvoidanceCoupling_unifFin3 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f g : Kernel (Fin 3 × Fin 3) (Fin 3)) [IsMarkovKernel f] [IsMarkovKernel g]
    (X Y : ℕ → Ω → Fin 3) :
    ¬ IsSuperMarkovianAvoidanceCoupling P unifFin3Kernel unifFin3Kernel f g X Y := by
  intro h; rw [isSuperMarkovianAvoidanceCoupling_iff] at h
  exact not_isMarkovianCoupling_superMarkovian_unifFin3 P f g X Y h.1.isMarkovianCoupling h.2

/-- **No stationary super-Markovian avoidance coupling for the uniform chain on `Fin 3`**. -/
theorem not_exists_isStationarySuperMarkovianAvoidanceCoupling_unifFin3 :
    ¬ ∃ (s : Measure (Fin 3 × Fin 3)) (f g : Kernel (Fin 3 × Fin 3) (Fin 3))
      (_ : IsMarkovKernel f) (_ : IsMarkovKernel g),
      IsStationarySuperMarkovianAvoidanceCoupling unifFin3Kernel unifFin3Kernel s f g := by
  rintro ⟨s, f, g, hf, hg, h⟩; rw [isStationarySuperMarkovianAvoidanceCoupling_iff] at h
  exact not_isMarkovianCoupling_superMarkovian_unifFin3
    (markovChainLaw s (superMarkovianKernel f g)) f g fstCoord sndCoord
    h.isMarkovianCoupling ((isAvoidanceCoupling_iff _ _ _ _ _).mp h.isAvoidanceCoupling).2

private theorem top_fin3_degree (v : Fin 3) : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top,
    Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- **No avoidance coupling of simple random walks on `K_3` (`s = 0`)**: on
`⊤ : SimpleGraph (Fin 3)`, no processes `(X, Y)` on `(Ω, P)` form an avoidance coupling of simple
random walks. -/
theorem not_isSRWAvoidanceCoupling_completeGraph_three {Ω : Type*} [MeasurableSpace Ω]
    (hdeg : ∀ v : Fin 3, 0 < (⊤ : SimpleGraph (Fin 3)).degree v) (P : Measure Ω)
    (X Y : ℕ → Ω → Fin 3) :
    ¬ IsSRWAvoidanceCoupling (⊤ : SimpleGraph (Fin 3)) hdeg P X Y := by
  intro h
  rw [isSRWAvoidanceCoupling_iff, isAvoidanceCoupling_iff, isCouplingOfKernels_iff] at h
  rcases h with ⟨⟨hP, hXmc, hYmc⟩, havoid⟩
  rcases (isMarkovChainWithKernel_iff P _ X).mp hXmc with ⟨hXm, _⟩
  rcases (isMarkovChainWithKernel_iff P _ Y).mp hYmc with ⟨hYm, hYlaw⟩
  have hae_Y : ∀ᵐ ω ∂P, Y 0 ω ≠ Y 1 ω := by
    have h0 : IsProbabilityMeasure (P.map (Y 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hYm 0).aemeasurable).mpr hP
    have hpair := HasLaw.pair_succ_markovChainLaw (P.map (Y 0))
      ((⊤ : SimpleGraph (Fin 3)).srwKernel hdeg) hYlaw 0
    let E : Set (Fin 3 × Fin 3) := {q | q.1 = q.2}
    have hE : MeasurableSet E := E.to_countable.measurableSet
    have hz : P {ω | Y 0 ω = Y 1 ω} = 0 := by
      change P ((fun ω ↦ (Y 0 ω, Y 1 ω)) ⁻¹' E) = 0
      rw [← Measure.map_apply ((hYm 0).prodMk (hYm 1)) hE, hpair.map_eq,
        ← Measure.tsum_indicator_apply_singleton _ E hE]
      refine tsum_eq_zero_iff.mpr fun ⟨u, v⟩ ↦ ?_
      by_cases huv : u = v
      · subst huv
        rw [Set.indicator_of_mem rfl, show ({(u, u)} : Set (Fin 3 × Fin 3)) = {u} ×ˢ {u} by
            ext; simp [Prod.ext_iff],
          Measure.compProd_apply_prod (measurableSet_singleton u) (measurableSet_singleton u),
          lintegral_singleton,
          (⊤ : SimpleGraph (Fin 3)).srwKernel_apply_singleton_of_not_adj hdeg
            ((⊤ : SimpleGraph (Fin 3)).loopless.irrefl u), zero_mul]
      · exact Set.indicator_of_notMem huv _
    exact ae_iff.mpr (by simpa [Classical.not_not] using hz)
  have hzero : ∀ x₀ : Fin 3, P {ω | X 0 ω = x₀} = 0 := fun x₀ ↦ by
    let x₁ : Fin 3 := x₀ + 1
    let x₂ : Fin 3 := x₀ + 2
    have h01 : x₀ ≠ x₁ := by fin_cases x₀ <;> decide
    have h02 : x₀ ≠ x₂ := by fin_cases x₀ <;> decide
    have h12 : x₁ ≠ x₂ := by fin_cases x₀ <;> decide
    have hstep1 : P {ω | X 0 ω = x₀ ∧ X 1 ω = x₁} =
        P {ω | X 0 ω = x₀} * (2 : ℝ≥0∞)⁻¹ := by
      simpa using measure_prefix_step_eq_mul hXmc 0 {w | w 0 = x₀} x₁ (fun ω hω ↦ by
        dsimp at hω
        rw [hω, (⊤ : SimpleGraph (Fin 3)).srwKernel_apply_singleton_of_adj hdeg
          ((SimpleGraph.top_adj x₀ x₁).mpr h01), top_fin3_degree]; simp)
    have hstep2 : P {ω | (X 0 ω = x₀ ∧ X 1 ω = x₁) ∧ X 2 ω = x₀} =
        P {ω | X 0 ω = x₀ ∧ X 1 ω = x₁} * (2 : ℝ≥0∞)⁻¹ := by
      simpa [Fin.val_one] using measure_prefix_step_eq_mul hXmc 1 {w | w 0 = x₀ ∧ w 1 = x₁} x₀
        (fun ω hω ↦ by
          dsimp at hω
          rw [hω.2, (⊤ : SimpleGraph (Fin 3)).srwKernel_apply_singleton_of_adj hdeg
            ((SimpleGraph.top_adj x₁ x₀).mpr h01.symm), top_fin3_degree]; simp)
    have hnull : P {ω | (X 0 ω = x₀ ∧ X 1 ω = x₁) ∧ X 2 ω = x₀} = 0 := by
      rw [← measure_empty (μ := P)]
      refine measure_congr ?_
      filter_upwards [havoid, hae_Y] with ω hω hY01
      refine ⟨fun ⟨⟨hx0, hx1⟩, hx2⟩ ↦ ?_, False.elim⟩
      have hy0 : Y 0 ω = x₂ := fin3_eq_of_ne (hx0 ▸ (hω 0).1.symm)
        (hx1 ▸ (hω 0).2.symm) h02.symm h12.symm h01
      have hy1 : Y 1 ω = x₀ := fin3_eq_of_ne (hx1 ▸ (hω 1).1.symm)
        (hy0 ▸ hY01.symm) h01 h02 h12
      exact (hω 1).2 (hx2.trans hy1.symm)
    rw [hnull, hstep1, mul_assoc] at hstep2
    exact (mul_eq_zero.mp hstep2.symm).resolve_right (by norm_num)
  have hsum : P Set.univ = 0 := by
    rw [show (Set.univ : Set Ω) = ⋃ x₀ : Fin 3, X 0 ⁻¹' {x₀} by ext ω; simp,
      measure_iUnion (f := fun x₀ : Fin 3 ↦ X 0 ⁻¹' {x₀})
        (fun i j hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦
          hij ((Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj)))
        (fun x₀ ↦ (hXm 0) (measurableSet_singleton x₀))]
    exact tsum_eq_zero_iff.mpr hzero
  simp [measure_univ] at hsum

/-- No probability space `(Ω, P)` and processes `X, Y : ℕ → Ω → Fin 3` form an avoidance coupling
of simple random walks on `K_3 = ⊤ : SimpleGraph (Fin 3)`. -/
theorem not_exists_isSRWAvoidanceCoupling_completeGraph_three {Ω : Type*} [MeasurableSpace Ω]
    (hdeg : ∀ v : Fin 3, 0 < (⊤ : SimpleGraph (Fin 3)).degree v) :
    ¬ ∃ (P : Measure Ω) (X Y : ℕ → Ω → Fin 3),
      IsSRWAvoidanceCoupling (⊤ : SimpleGraph (Fin 3)) hdeg P X Y :=
  fun ⟨P, X, Y, h⟩ ↦ not_isSRWAvoidanceCoupling_completeGraph_three hdeg P X Y h

end Papers.arxiv_1610_03418
