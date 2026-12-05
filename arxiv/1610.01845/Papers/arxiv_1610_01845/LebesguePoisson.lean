module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Kozitsky, M. P. Kozlovskii, O. A.
   Dobush, "A phase transition in a Curie-Weiss system with binary interactions",
   arXiv:1610.01845 (v4), https://arxiv.org/abs/1610.01845, DOI:
   https://doi.org/10.5488/CMP.23.23502. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Continuum Curie-Weiss Configuration Space and Lebesgue-Poisson Measure

Formalization of the configuration spaces `Γ`, `Γ^(n)`, `Γ_0`, the finite-tuple encoding, and
the Lebesgue-Poisson measure `λ` (Eq. (2.1) of Section 2.1 of Yu. V. Kozitsky, M. P. Kozlovskii,
and O. A. Dobush, *A phase transition in a Curie-Weiss system with binary interactions*,
`arXiv:1610.01845v4`, `Dobush_cor.tex`, lines 173–220).

## Main declarations

- `Papers.arxiv_1610_01845.tupleToConfig`,
  `Papers.arxiv_1610_01845.measurable_tupleToConfig`,
  `Papers.arxiv_1610_01845.ncard_pts_tupleToConfig_eq_iff`.
- `Papers.arxiv_1610_01845.nPointConfigSet`, `Papers.arxiv_1610_01845.finiteConfigSet`,
  `Papers.arxiv_1610_01845.measurableSet_pts_subset`.
- `Papers.arxiv_1610_01845.lebesguePoissonMeasure`,
  `Papers.arxiv_1610_01845.ae_finite_lebesguePoissonMeasure`,
  `Papers.arxiv_1610_01845.measure_pi_not_injective_eq_zero`,
  `Papers.arxiv_1610_01845.ae_mem_iUnion_nPointConfigSet_lebesguePoissonMeasure`,
  `Papers.arxiv_1610_01845.lintegral_lebesguePoissonMeasure`,
  `Papers.arxiv_1610_01845.lintegral_lebesguePoissonMeasure_subset_eq_tsum`,
  `Papers.arxiv_1610_01845.restrict_lebesguePoissonMeasure_subset`,
  `Papers.arxiv_1610_01845.integral_lebesguePoissonMeasure_subset_eq_tsum`,
  `Papers.arxiv_1610_01845.integral_lebesguePoissonMeasure_subset`,
  `Papers.arxiv_1610_01845.integrableOn_lebesguePoissonMeasure_subset_of_bound`.

## Source correspondence

- `Dobush_cor.tex` (§2.1, lines 173–220):
  `Γ^(n)` (`nPointConfigSet`), `Γ_0` (`finiteConfigSet`), `Γ_V` (`{γ | γ.pts ⊆ V}`), and
  Eq. (2.1) (`lebesguePoissonMeasure` and integration identities).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace WithLp
open TauCeti.Probability
open scoped ENNReal NNReal BigOperators Pointwise

namespace Papers.arxiv_1610_01845

/-! ### 1. Finite Tuple Configurations and Config-Space Strata -/

/-- Map an `n`-tuple of points in `ℝ^d` to the finite configuration formed by its image. -/
@[expose]
def tupleToConfig {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    PointConfig (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact PointConfig.ofFinset (Finset.univ.image x)

/-- Defining equation for `tupleToConfig`. -/
theorem tupleToConfig_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    tupleToConfig x = by classical exact PointConfig.ofFinset (Finset.univ.image x) := (rfl)

/-- Underlying point set of `tupleToConfig x` is `Set.range x`. -/
@[simp, grind =] theorem pts_tupleToConfig {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (tupleToConfig x).pts = Set.range x := by
  rw [tupleToConfig_def, PointConfig.pts_ofFinset]; ext y; simp

/-- Every `0`-tuple maps to `PointConfig.empty`. -/
@[simp, grind =] theorem tupleToConfig_zero {d : ℕ} (x : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    tupleToConfig x = PointConfig.empty := by ext y; simp [pts_tupleToConfig]

/-- Peeling off the last coordinate of `x : Fin (n + 1) → ℝ^d` via `PointConfig.insertPt`. -/
theorem tupleToConfig_succ {d n : ℕ} (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    tupleToConfig x = (tupleToConfig (Fin.init x)).insertPt (x (Fin.last n)) := by
  ext y; simp only [pts_tupleToConfig, PointConfig.pts_insertPt]
  have hr : Set.range x = insert (x (Fin.last n)) (Set.range (Fin.init x)) := by
    conv_lhs => rw [← Fin.snoc_init_self x]; exact Fin.range_snoc _ _
  rw [hr]

/-- Permuting tuple coordinates leaves `tupleToConfig x` unchanged. -/
theorem tupleToConfig_comp_equiv {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (e : Fin n ≃ Fin n) : tupleToConfig (x ∘ e) = tupleToConfig x := by
  ext y; simp only [pts_tupleToConfig, Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩

/-- Measurability of `tupleToConfig` from `(Fin n → ℝ^d)` to `PointConfig`. -/
@[fun_prop] theorem measurable_tupleToConfig (d : ℕ) :
    ∀ n : ℕ, Measurable (tupleToConfig (d := d) (n := n))
  | 0 => by
    convert (measurable_const (a := (PointConfig.empty :
      PointConfig (EuclideanSpace ℝ (Fin d))))) using 1
    funext x; exact tupleToConfig_zero x
  | n + 1 => by
    have hinit : Measurable (Fin.init : (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) →
        Fin n → EuclideanSpace ℝ (Fin d)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    convert measurable_insertPt_pair.comp ((measurable_pi_apply (Fin.last n)).prodMk
      ((measurable_tupleToConfig d n).comp hinit)) using 1
    funext x; exact tupleToConfig_succ x

/-- Cardinality of `(tupleToConfig x).pts` is `n` iff `x` is injective. -/
theorem ncard_pts_tupleToConfig_eq_iff {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (tupleToConfig x).pts.ncard = n ↔ Function.Injective x := by
  classical
  have hpts : (tupleToConfig x).pts =
      (Finset.univ.image x : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [pts_tupleToConfig]; simp
  rw [hpts, Set.ncard_coe_finset]
  exact ⟨fun h i j hij ↦ (Finset.card_image_iff.mp (h.trans (Finset.card_fin n).symm))
      (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij,
    fun hinj ↦ by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩

/-- The set `Γ^(n)` of `n`-point finite configurations in `ℝ^d`. -/
@[expose]
def nPointConfigSet (d n : ℕ) : Set (PointConfig (EuclideanSpace ℝ (Fin d))) :=
  {γ | γ.pts.Finite ∧ γ.pts.ncard = n}

/-- Defining equation for `nPointConfigSet`. -/
theorem nPointConfigSet_def (d n : ℕ) :
    nPointConfigSet d n = {γ : PointConfig (EuclideanSpace ℝ (Fin d)) |
      γ.pts.Finite ∧ γ.pts.ncard = n} := (rfl)

/-- Membership characterization for `nPointConfigSet d n`. -/
@[simp, grind =] theorem mem_nPointConfigSet {d n : ℕ}
    {γ : PointConfig (EuclideanSpace ℝ (Fin d))} :
    γ ∈ nPointConfigSet d n ↔ γ.pts.Finite ∧ γ.pts.ncard = n := (Iff.rfl)

/-- `nPointConfigSet d 0` is the singleton `{PointConfig.empty}`. -/
@[simp, grind =] theorem nPointConfigSet_zero (d : ℕ) :
    nPointConfigSet d 0 = {PointConfig.empty} := by
  ext γ; simp only [mem_nPointConfigSet, Set.mem_singleton_iff, PointConfig.ext_iff,
    PointConfig.pts_empty]
  exact ⟨fun ⟨hf, hc⟩ ↦ (Set.ncard_eq_zero hf).mp hc, fun h ↦ by simp [h]⟩

/-- Pairwise disjointness of `nPointConfigSet d n` across `n : ℕ`. -/
theorem pairwise_disjoint_nPointConfigSet (d : ℕ) :
    Pairwise (Disjoint on nPointConfigSet d) := fun _ _ hmn ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro _ hm hn; exact hmn (hm.2.symm.trans hn.2)

/-- `tupleToConfig x ∈ nPointConfigSet d n` iff `x` is injective. -/
theorem tupleToConfig_mem_nPointConfigSet_iff {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    tupleToConfig x ∈ nPointConfigSet d n ↔ Function.Injective x := by
  rw [mem_nPointConfigSet, ← ncard_pts_tupleToConfig_eq_iff x]
  exact and_iff_right (by rw [pts_tupleToConfig]; exact Set.finite_range x)

/-- Measurability of `nPointConfigSet d n`. -/
theorem measurableSet_nPointConfigSet (d n : ℕ) : MeasurableSet (nPointConfigSet d n) := by
  have heq : nPointConfigSet d n =
      (fun γ : PointConfig (EuclideanSpace ℝ (Fin d)) ↦ (γ.pts ∩ Set.univ).encard) ⁻¹'
        {(n : ℕ∞)} := by
    ext γ; simp only [mem_nPointConfigSet, Set.mem_preimage, Set.mem_singleton_iff, Set.inter_univ]
    refine ⟨fun ⟨hf, h⟩ ↦ h ▸ hf.cast_ncard_eq.symm, fun henc ↦ ?_⟩
    have hf : γ.pts.Finite := Set.encard_lt_top_iff.mp (henc ▸ ENat.natCast_lt_top n)
    exact ⟨hf, ENat.natCast_inj.mp (hf.cast_ncard_eq.trans henc)⟩
  rw [heq]; exact measurable_encard_inter_pointConfig MeasurableSet.univ (measurableSet_singleton _)

/-- The set `Γ_0` of all finite configurations in `ℝ^d`. -/
@[expose]
def finiteConfigSet (d : ℕ) : Set (PointConfig (EuclideanSpace ℝ (Fin d))) := {γ | γ.pts.Finite}

/-- Defining equation for `finiteConfigSet`. -/
theorem finiteConfigSet_def (d : ℕ) :
    finiteConfigSet d = {γ : PointConfig (EuclideanSpace ℝ (Fin d)) | γ.pts.Finite} := (rfl)

/-- Membership characterization for `finiteConfigSet d`. -/
@[simp, grind =] theorem mem_finiteConfigSet {d : ℕ} {γ : PointConfig (EuclideanSpace ℝ (Fin d))} :
    γ ∈ finiteConfigSet d ↔ γ.pts.Finite := (Iff.rfl)

/-- `finiteConfigSet d` is the countable union `⋃ n, nPointConfigSet d n`. -/
theorem iUnion_nPointConfigSet (d : ℕ) :
    (⋃ n : ℕ, nPointConfigSet d n) = finiteConfigSet d := by
  ext γ; simp only [Set.mem_iUnion, mem_nPointConfigSet, mem_finiteConfigSet]
  exact ⟨fun ⟨_, hf, _⟩ ↦ hf, fun hf ↦ ⟨γ.pts.ncard, hf, rfl⟩⟩

/-- Measurability of `finiteConfigSet d`. -/
theorem measurableSet_finiteConfigSet (d : ℕ) : MeasurableSet (finiteConfigSet d) := by
  rw [← iUnion_nPointConfigSet]; exact MeasurableSet.iUnion (measurableSet_nPointConfigSet d)

/-- Every `tupleToConfig x` belongs to `finiteConfigSet d`. -/
theorem tupleToConfig_mem_finiteConfigSet {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    tupleToConfig x ∈ finiteConfigSet d := by
  rw [mem_finiteConfigSet, pts_tupleToConfig]; exact Set.finite_range x

/-- Measurability of `{γ | γ.pts ⊆ V}` for measurable `V ⊆ ℝ^d`. -/
theorem measurableSet_pts_subset {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) :
    MeasurableSet {γ : PointConfig (EuclideanSpace ℝ (Fin d)) | γ.pts ⊆ V} := by
  have heq : {γ : PointConfig (EuclideanSpace ℝ (Fin d)) | γ.pts ⊆ V} =
      {γ | γ.pts ∩ Vᶜ = ∅} := by
    ext γ; simp [Set.subset_def, Set.eq_empty_iff_forall_notMem]
  rw [heq]; exact measurableSet_pts_inter_eq_empty hV.compl

/-! ### 2. Lebesgue-Poisson Measure and Integration Formulas -/

/-- The Lebesgue-Poisson measure `λ` on `PointConfig (EuclideanSpace ℝ (Fin d))` (Eq. (2.1)). -/
@[expose]
def lebesguePoissonMeasure (d : ℕ) : Measure (PointConfig (EuclideanSpace ℝ (Fin d))) :=
  Measure.sum fun n : ℕ ↦ ((n.factorial : ℝ≥0∞)⁻¹) •
    ((Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).map tupleToConfig)

/-- Defining equation for `lebesguePoissonMeasure`. -/
theorem lebesguePoissonMeasure_def (d : ℕ) :
    lebesguePoissonMeasure d =
      Measure.sum fun n : ℕ ↦ ((n.factorial : ℝ≥0∞)⁻¹) •
        ((Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
          tupleToConfig) := (rfl)

/-- Every configuration is `lebesguePoissonMeasure d`-a.e. finite. -/
theorem ae_finite_lebesguePoissonMeasure (d : ℕ) :
    ∀ᵐ γ ∂lebesguePoissonMeasure d, γ.pts.Finite := by
  rw [ae_iff, show {a : PointConfig (EuclideanSpace ℝ (Fin d)) | ¬a.pts.Finite} =
      (finiteConfigSet d)ᶜ from rfl,
    lebesguePoissonMeasure_def, Measure.sum_apply _ (measurableSet_finiteConfigSet d).compl]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_tupleToConfig d n) (measurableSet_finiteConfigSet d).compl,
    show tupleToConfig (d := d) (n := n) ⁻¹' (finiteConfigSet d)ᶜ = ∅ by
      ext x; simp [tupleToConfig_mem_finiteConfigSet x], measure_empty, mul_zero]

/-- Nontriviality of `EuclideanSpace ℝ (Fin d)` when `[NeZero d]`. -/
lemma nontrivial_euclideanSpace_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨0, toLp 2 fun _ ↦ 1, fun h ↦ by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, NeZero.pos d⟩) h⟩⟩

private lemma measure_pi_coord_eq_eq_zero {d : ℕ} [NeZero d] (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
      {x | x i = x j} = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have := nontrivial_euclideanSpace_of_neZero d
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) i
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) i
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    let S : Set (EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d))) :=
      {p | p.1 = p.2 k}
    have hSm : MeasurableSet S :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    have hpre : {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | x i = x j} = e ⁻¹' S := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, e]
      change x i = x j ↔ x i = x (i.succAbove k); rw [hk]
    rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet, Measure.prod_apply_symm hSm]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y ↦ ?_)
    have hslice : (fun u ↦ (u, y)) ⁻¹' S = ({y k} : Set (EuclideanSpace ℝ (Fin d))) := by
      ext u; simp [S]
    dsimp only; rw [hslice, measure_singleton]; rfl

/-- For `d ≥ 1`, off-diagonal tuples `{x : Fin n → ℝ^d | ¬ Function.Injective x}` have
product-Lebesgue measure `0`. -/
theorem measure_pi_not_injective_eq_zero {d : ℕ} [NeZero d] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
      {x | ¬ Function.Injective x} = 0 := by
  have hcov : {x : Fin n → EuclideanSpace ℝ (Fin d) | ¬ Function.Injective x} =
      ⋃ (i : Fin n) (j : Fin n), if i = j then ∅ else {x | x i = x j} := by
    ext x; simp only [Set.mem_ofPred_eq, Function.Injective, not_forall, Set.mem_iUnion]
    refine ⟨fun ⟨i, j, hxy, hij⟩ ↦ ⟨i, j, by simp [hij, hxy]⟩, fun ⟨i, j, hij⟩ ↦ ?_⟩
    by_cases h : i = j
    · simp [h] at hij
    · simp only [h, ↓reduceIte, Set.mem_ofPred_eq] at hij; exact ⟨i, j, hij, h⟩
  rw [hcov]; refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_
  by_cases h : i = j <;> simp [h, measure_pi_coord_eq_eq_zero]

/-- For `d ≥ 1`, `Measure.pi volume`-a.e. `n`-tuple in `ℝ^d` is injective. -/
theorem ae_injective_measure_pi {d : ℕ} [NeZero d] (n : ℕ) :
    ∀ᵐ x : Fin n → EuclideanSpace ℝ (Fin d) ∂Measure.pi (fun _ ↦ volume),
      Function.Injective x := by
  rw [ae_iff]
  have h := measure_pi_not_injective_eq_zero (d := d) n
  simpa using h

/-- For `d ≥ 1`, the `n`-th summand of `lebesguePoissonMeasure d` concentrates on
`nPointConfigSet d n`. -/
theorem map_tupleToConfig_compl_nPointConfigSet {d : ℕ} [NeZero d] (n : ℕ) :
    ((Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
      tupleToConfig) (nPointConfigSet d n)ᶜ = 0 := by
  rw [Measure.map_apply (measurable_tupleToConfig d n) (measurableSet_nPointConfigSet d n).compl,
    show tupleToConfig (d := d) (n := n) ⁻¹' (nPointConfigSet d n)ᶜ = {x | ¬ Function.Injective x}
      by ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
        tupleToConfig_mem_nPointConfigSet_iff]]
  exact measure_pi_not_injective_eq_zero n

/-- For `d ≥ 1`, `lebesguePoissonMeasure d` assigns measure `0` to `(⋃ n, nPointConfigSet d n)ᶜ`. -/
theorem lebesguePoissonMeasure_compl_iUnion_nPointConfigSet {d : ℕ} [NeZero d] :
    lebesguePoissonMeasure d (⋃ n, nPointConfigSet d n)ᶜ = 0 := by
  rw [lebesguePoissonMeasure_def, Measure.sum_apply _
    (MeasurableSet.iUnion (measurableSet_nPointConfigSet d)).compl]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul]
  have hle : ((Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
      tupleToConfig) (⋃ m, nPointConfigSet d m)ᶜ ≤
      ((Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
        tupleToConfig) (nPointConfigSet d n)ᶜ :=
    measure_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion _ n))
  rw [le_zero_iff.mp (hle.trans_eq (map_tupleToConfig_compl_nPointConfigSet n)), mul_zero]

/-- For `d ≥ 1`, `lebesguePoissonMeasure d` concentrates on `⋃ n, nPointConfigSet d n`. -/
theorem ae_mem_iUnion_nPointConfigSet_lebesguePoissonMeasure {d : ℕ} [NeZero d] :
    ∀ᵐ γ ∂lebesguePoissonMeasure d, γ ∈ ⋃ n, nPointConfigSet d n :=
  ae_iff.mpr lebesguePoissonMeasure_compl_iUnion_nPointConfigSet

private lemma pi_empty_eq_dirac {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Measure.pi (fun _ : Fin 0 ↦ μ) = Measure.dirac Fin.elim0 := by
  have hmp := measurePreserving_pi_empty (fun _ : Fin 0 ↦ μ)
  let e := MeasurableEquiv.ofUniqueOfUnique (Fin 0 → α) Unit
  rw [show (Measure.pi fun _ : Fin 0 ↦ μ) = (Measure.dirac ()).map e.symm by
    rw [← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]; simp,
    Measure.map_dirac' e.symm.measurable, Subsingleton.elim (e.symm ()) Fin.elim0]

/-- Integration against `lebesguePoissonMeasure d` (Eq. (2.1) of the source paper). -/
theorem lintegral_lebesguePoissonMeasure {d : ℕ}
    {G : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ γ, G γ ∂lebesguePoissonMeasure d =
      G PointConfig.empty +
        ∑' n : ℕ, (((n + 1).factorial : ℝ≥0∞)⁻¹) *
          ∫⁻ x : Fin (n + 1) → EuclideanSpace ℝ (Fin d),
            G (tupleToConfig x) ∂Measure.pi (fun _ ↦ volume) := by
  rw [lebesguePoissonMeasure_def, lintegral_sum_measure]
  have hterm (n : ℕ) :
      ∫⁻ γ, G γ ∂(((n.factorial : ℝ≥0∞)⁻¹) •
        ((Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
          tupleToConfig)) =
        ((n.factorial : ℝ≥0∞)⁻¹) * ∫⁻ x : Fin n → EuclideanSpace ℝ (Fin d),
          G (tupleToConfig x) ∂Measure.pi (fun _ ↦ volume) := by
    rw [lintegral_smul_measure, lintegral_map hG (measurable_tupleToConfig d n)]; rfl
  simp_rw [hterm]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  congr 1; rw [pi_empty_eq_dirac, show (fun x : Fin 0 → EuclideanSpace ℝ (Fin d) ↦
    G (tupleToConfig x)) = G ∘ tupleToConfig from rfl,
    lintegral_dirac' _ (hG.comp (measurable_tupleToConfig d 0))]; simp

/-- Lebesgue integral over `Γ_V = {γ | γ.pts ⊆ V}` as a series over `n`-particle integrals on
`V^n`. -/
theorem lintegral_lebesguePoissonMeasure_subset_eq_tsum {d : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : MeasurableSet V)
    {G : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ γ in {γ | γ.pts ⊆ V}, G γ ∂lebesguePoissonMeasure d =
      ∑' n : ℕ, ((n.factorial : ℝ≥0∞)⁻¹) *
        ∫⁻ x : Fin n → EuclideanSpace ℝ (Fin d) in Set.univ.pi (fun _ ↦ V),
          G (tupleToConfig x) ∂Measure.pi (fun _ ↦ volume) := by
  have hmV := measurableSet_pts_subset hV
  rw [← lintegral_indicator hmV, lebesguePoissonMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_smul_measure, lintegral_map (hG.indicator hmV) (measurable_tupleToConfig d n)]
  congr 1; rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ hV)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Set.univ.pi (fun _ : Fin n ↦ V)
  · have hsub : tupleToConfig x ∈
        {γ : PointConfig (EuclideanSpace ℝ (Fin d)) | γ.pts ⊆ V} := by
      rintro y hy; rw [pts_tupleToConfig] at hy; rcases hy with ⟨i, rfl⟩
      exact hx i (Set.mem_univ i)
    simp [hx, hsub]
  · have hnsub : tupleToConfig x ∉
        {γ : PointConfig (EuclideanSpace ℝ (Fin d)) | γ.pts ⊆ V} :=
      fun hsub ↦ hx fun i _ ↦ hsub (by rw [pts_tupleToConfig]; exact ⟨i, rfl⟩)
    simp [hx, hnsub]

private lemma lintegral_pi_fin_prod {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [SigmaFinite μ] :
    ∀ (n : ℕ) {g : E → ℝ≥0∞}, Measurable g →
      ∫⁻ x : Fin n → E, (∏ i : Fin n, g (x i)) ∂Measure.pi (fun _ ↦ μ) = (∫⁻ y, g y ∂μ) ^ n
  | 0, g, _ => by
    rw [pi_empty_eq_dirac, show (fun x : Fin 0 → E ↦ ∏ i : Fin 0, g (x i)) = fun _ ↦ 1 from rfl,
      lintegral_dirac' _ measurable_const, pow_zero]
  | n + 1, g, hg => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) (Fin.last n)).symm
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)).symm
    let f : (Fin (n + 1) → E) → ℝ≥0∞ := fun x ↦ ∏ i : Fin (n + 1), g (x i)
    have hf : Measurable f := Finset.measurable_prod Finset.univ fun i _ ↦
      hg.comp (measurable_pi_apply i)
    have hf' : (fun x : Fin (n + 1) → E ↦ ∏ i : Fin (n + 1), g (x i)) = f := rfl
    rw [hf', ← hmp.lintegral_comp hf,
      lintegral_prod (fun p ↦ f (e p)) (hf.comp e.measurable).aemeasurable]
    have hsplit (y : E) (x : Fin n → E) : f (e (y, x)) = g y * (∏ j : Fin n, g (x j)) := by
      have he_eq : e (y, x) = Fin.snoc x y := by
        ext j; rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;>
          simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      dsimp only [f]; rw [he_eq, Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
    simp_rw [hsplit]
    have hm_x : Measurable fun x : Fin n → E ↦ ∏ j : Fin n, g (x j) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ hg.comp (measurable_pi_apply j)
    simp_rw [lintegral_const_mul _ hm_x, lintegral_pi_fin_prod μ n hg, lintegral_mul_const _ hg,
      pow_succ']

private lemma tsum_inv_factorial_mul_ennreal_pow (r : ℝ≥0∞) (hr : r ≠ ⊤) :
    (∑' n : ℕ, ((n.factorial : ℝ≥0∞)⁻¹) * r ^ n) = ENNReal.ofReal (Real.exp r.toReal) := by
  have hsum := (NormedSpace.expSeries_div_hasSum_exp r.toReal).tsum_eq
  rw [← Real.exp_eq_exp_ℝ] at hsum; conv_lhs => rw [← ENNReal.ofReal_toReal hr]
  rw [← hsum, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (Real.summable_pow_div_factorial r.toReal)]
  refine tsum_congr fun n ↦ ?_
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow ENNReal.toReal_nonneg]

/-- The Lebesgue-Poisson mass of `{γ | γ.pts ⊆ V}` is `exp (volume.real V)`. -/
theorem lebesguePoissonMeasure_subset_eq {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hV_top : volume V ≠ ⊤) :
    lebesguePoissonMeasure d {γ | γ.pts ⊆ V} = ENNReal.ofReal (Real.exp (volume.real V)) := by
  have h := lintegral_lebesguePoissonMeasure_subset_eq_tsum (d := d) hV
    (G := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp only [lintegral_one, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
  rw [h]; simp_rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact tsum_inv_factorial_mul_ennreal_pow (volume V) hV_top

/-- Restriction of `lebesguePoissonMeasure d` to `{γ | γ.pts ⊆ V}` is a finite measure when
`V` is measurable with `volume V ≠ ⊤`. -/
theorem isFiniteMeasure_restrict_lebesguePoissonMeasure_subset {d : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : MeasurableSet V) (hV_top : volume V ≠ ⊤) :
    IsFiniteMeasure ((lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ V}) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    lebesguePoissonMeasure_subset_eq hV hV_top]; exact ENNReal.ofReal_lt_top⟩

private lemma toMeasure_tupleToConfig_of_injective {d n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    (tupleToConfig x).toMeasure = Measure.sum fun i : Fin n ↦ Measure.dirac (x i) := by
  ext A hA; rw [PointConfig.toMeasure_apply _ hA, Measure.sum_apply _ hA]
  simp_rw [Measure.dirac_apply' _ hA, pts_tupleToConfig]; classical
  have himg : x '' (↑(Finset.univ.filter fun i : Fin n ↦ x i ∈ A) : Set (Fin n)) =
      Set.range x ∩ A := by
    ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_range]
    exact ⟨fun ⟨i, hiA, hiy⟩ ↦ ⟨⟨i, hiy⟩, hiy ▸ hiA⟩,
      fun ⟨⟨i, hiy⟩, hyA⟩ ↦ ⟨i, hiy.symm ▸ hyA, hiy⟩⟩
  have hcard : ((Set.range x ∩ A).encard : ℝ≥0∞) =
      ((Finset.univ.filter fun i : Fin n ↦ x i ∈ A).card : ℝ≥0∞) := by
    rw [← ((Set.finite_range x).subset Set.inter_subset_left).cast_ncard_eq, ← himg,
      Set.ncard_image_of_injective _ hx, Set.ncard_coe_finset, ENat.toENNReal_coe]
  rw [hcard, Finset.card_filter, tsum_fintype, Nat.cast_sum]
  refine Finset.sum_congr (M := ℝ≥0∞) rfl fun i _ ↦ ?_
  by_cases hi : x i ∈ A <;> simp [hi]

/-- For `d ≥ 1` and measurable `V ⊆ ℝ^d` of finite Lebesgue measure, restricting
`lebesguePoissonMeasure d` to `{γ | γ.pts ⊆ V}` equals `exp (volume.real V)` times
`windowPoissonConfigMeasure 1 volume V`. -/
theorem restrict_lebesguePoissonMeasure_subset {d : ℕ} [NeZero d]
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : MeasurableSet V) (hV_top : volume V ≠ ⊤) :
    (lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ V} =
      ENNReal.ofReal (Real.exp (volume.real V)) • windowPoissonConfigMeasure 1 volume V := by
  have := nontrivial_euclideanSpace_of_neZero d
  let P : Measure (PointConfig (EuclideanSpace ℝ (Fin d))) :=
    ENNReal.ofReal (Real.exp (-volume.real V)) •
      ((lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ V})
  have hP_lap (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f) :
      P.laplaceFunctional PointConfig.toMeasure f =
        (ENNReal.expNeg (∫⁻ y, 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) ∂(volume.restrict V)) : ℝ≥0∞) := by
    rw [Measure.laplaceFunctional_def, lintegral_smul_measure,
      lintegral_lebesguePoissonMeasure_subset_eq_tsum hV
        (Measure.measurable_expNeg_lintegral PointConfig.measurable_toMeasure hf)]
    have hterm (n : ℕ) :
        ∫⁻ x : Fin n → EuclideanSpace ℝ (Fin d) in Set.univ.pi (fun _ ↦ V),
          (ENNReal.expNeg (∫⁻ y, f y ∂(tupleToConfig x).toMeasure) : ℝ≥0∞)
            ∂Measure.pi (fun _ ↦ volume) =
          (∫⁻ y in V, (ENNReal.expNeg (f y) : ℝ≥0∞) ∂volume) ^ n := by
      have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦
            (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict (Set.univ.pi fun _ ↦ V),
          (ENNReal.expNeg (∫⁻ y, f y ∂(tupleToConfig x).toMeasure) : ℝ≥0∞) =
            ∏ i : Fin n, (ENNReal.expNeg (f (x i)) : ℝ≥0∞) := by
        filter_upwards [ae_restrict_of_ae (ae_injective_measure_pi (d := d) n)] with x hx
        rw [toMeasure_tupleToConfig_of_injective hx, lintegral_sum_measure, tsum_fintype,
          ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [lintegral_dirac' _ hf]
      rw [lintegral_congr_ae hae, Measure.restrict_pi_pi]
      exact lintegral_pi_fin_prod (volume.restrict V) n
        (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf))
    simp_rw [hterm]
    let b : ℝ≥0∞ := ∫⁻ y in V, (ENNReal.expNeg (f y) : ℝ≥0∞) ∂volume
    have hb_le : b ≤ volume V :=
      (lintegral_mono fun y ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one (f y))).trans_eq
        (by simp)
    have hb_top : b ≠ ⊤ := (hb_le.trans_lt hV_top.lt_top).ne
    rw [smul_eq_mul, tsum_inv_factorial_mul_ennreal_pow b hb_top,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have hsub : ∫⁻ y, (1 : ℝ≥0∞) - (ENNReal.expNeg (f y) : ℝ≥0∞) ∂(volume.restrict V) =
        volume V - b := by
      rw [lintegral_sub (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun y ↦ (ENNReal.expNeg (f y) : ℝ≥0∞))
        (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf)) hb_top
        (ae_of_all _ fun y ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one (f y)))]; simp [b]
    have hvol_eq : volume V - b = ENNReal.ofReal (volume.real V - b.toReal) := by
      rw [← ENNReal.ofReal_toReal hV_top, ← ENNReal.ofReal_toReal hb_top,
        ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
        ← measureReal_def]
    have hdiff_nn : 0 ≤ volume.real V - b.toReal :=
      sub_nonneg.mpr (ENNReal.toReal_mono hV_top hb_le)
    rw [hsub, hvol_eq,
      show ENNReal.ofReal (volume.real V - b.toReal) =
        ((volume.real V - b.toReal).toNNReal : ℝ≥0∞) from rfl, ENNReal.expNeg_coe]
    have hlhs : ENNReal.ofReal (Real.exp (-volume.real V + b.toReal)) =
        (((Real.exp (-volume.real V + b.toReal)).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hlhs, ENNReal.coe_inj]; ext
    rw [Real.coe_toNNReal _ (Real.exp_nonneg _), Real.coe_toNNReal _ (Real.exp_nonneg _),
      Real.coe_toNNReal _ hdiff_nn]; congr 1; ring
  have hP_prm := isPoissonRandomMeasure_of_laplaceFunctional PointConfig.measurable_toMeasure hP_lap
  have hW_prm : IsPoissonRandomMeasure (windowPoissonConfigMeasure 1 volume V)
      PointConfig.toMeasure (volume.restrict V) := by
    simpa only [one_smul] using isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure
      (1 : ℝ≥0) (volume : Measure (EuclideanSpace ℝ (Fin d))) hV
  have hP_eq : P = windowPoissonConfigMeasure 1 volume V :=
    measure_eq_of_map_toMeasure_eq (hP_prm.map_eq hW_prm)
  calc (lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ V}
      = (ENNReal.ofReal (Real.exp (volume.real V)) *
          ENNReal.ofReal (Real.exp (-volume.real V))) •
          ((lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ V}) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, ENNReal.ofReal_one, one_smul]
    _ = ENNReal.ofReal (Real.exp (volume.real V)) • P := by rw [smul_smul]
    _ = ENNReal.ofReal (Real.exp (volume.real V)) • windowPoissonConfigMeasure 1 volume V := by
        rw [hP_eq]

/-- Bounded-set specialization of `restrict_lebesguePoissonMeasure_subset`. -/
theorem restrict_lebesguePoissonMeasure_subset_of_isBounded {d : ℕ} [NeZero d]
    {V : Set (EuclideanSpace ℝ (Fin d))} (hVb : IsBounded V) (hVm : MeasurableSet V) :
    (lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ V} =
      ENNReal.ofReal (Real.exp (volume.real V)) • windowPoissonConfigMeasure 1 volume V :=
  restrict_lebesguePoissonMeasure_subset hVm hVb.measure_lt_top.ne

private lemma restrict_lebesguePoissonMeasure_subset_eq_sum {d : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : MeasurableSet V) :
    (lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ V} =
      Measure.sum fun n : ℕ ↦ ((n.factorial : ℝ≥0∞)⁻¹) •
        (((Measure.pi fun _ : Fin n ↦
          (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
            (Set.univ.pi fun _ ↦ V)).map tupleToConfig) := by
  have hmV := measurableSet_pts_subset hV
  rw [lebesguePoissonMeasure_def, Measure.restrict_sum _ hmV]
  congr 1; ext n : 1
  rw [Measure.restrict_smul, Measure.restrict_map (measurable_tupleToConfig d n) hmV,
    show tupleToConfig (d := d) (n := n) ⁻¹' {γ | γ.pts ⊆ V} = Set.univ.pi fun _ ↦ V by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, pts_tupleToConfig, Set.mem_pi,
        Set.mem_univ, forall_true_left]
      exact ⟨fun h i ↦ h ⟨i, rfl⟩, by rintro h _ ⟨i, rfl⟩; exact h i⟩]

private lemma integrable_term_of_integrableOn_subset {d : ℕ}
    {E : Type*} [NormedAddCommGroup E]
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : MeasurableSet V)
    {G : PointConfig (EuclideanSpace ℝ (Fin d)) → E}
    (hG : IntegrableOn G {γ | γ.pts ⊆ V} (lebesguePoissonMeasure d)) (n : ℕ) :
    Integrable G (((Measure.pi fun _ : Fin n ↦
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
        (Set.univ.pi fun _ ↦ V)).map tupleToConfig) := by
  let μ : ℕ → Measure (PointConfig (EuclideanSpace ℝ (Fin d))) := fun k ↦
    ((k.factorial : ℝ≥0∞)⁻¹) • (((Measure.pi fun _ : Fin k ↦
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
        (Set.univ.pi fun _ ↦ V)).map tupleToConfig)
  have hG' : Integrable G (Measure.sum μ) :=
    (restrict_lebesguePoissonMeasure_subset_eq_sum (d := d) hV) ▸ hG
  have hsm := (hG'.mono_measure (Measure.le_sum μ n)).smul_measure
    (ENNReal.natCast_ne_top n.factorial)
  have hμ_eq : ((n.factorial : ℝ≥0∞) • μ n) =
      (((Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
        (Set.univ.pi fun _ ↦ V)).map tupleToConfig) := by
    dsimp only [μ]
    rw [smul_smul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (ENNReal.natCast_ne_top _), one_smul]
  rwa [hμ_eq] at hsm

/-- Bochner integral over `{γ | γ.pts ⊆ V}` against `lebesguePoissonMeasure d` as a series of
`n`-particle Bochner integrals on `V^n`. -/
theorem integral_lebesguePoissonMeasure_subset_eq_tsum {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : MeasurableSet V)
    {G : PointConfig (EuclideanSpace ℝ (Fin d)) → E}
    (hG : IntegrableOn G {γ | γ.pts ⊆ V} (lebesguePoissonMeasure d)) :
    ∫ γ in {γ | γ.pts ⊆ V}, G γ ∂lebesguePoissonMeasure d =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) •
        ∫ x : Fin n → EuclideanSpace ℝ (Fin d) in Set.univ.pi (fun _ ↦ V),
          G (tupleToConfig x) ∂Measure.pi (fun _ ↦ volume) := by
  have hsum_eq := restrict_lebesguePoissonMeasure_subset_eq_sum (d := d) hV
  have hG' : Integrable G
      (Measure.sum fun n : ℕ ↦ ((n.factorial : ℝ≥0∞)⁻¹) •
        (((Measure.pi fun _ : Fin n ↦
          (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
            (Set.univ.pi fun _ ↦ V)).map tupleToConfig)) := hsum_eq ▸ hG
  rw [hsum_eq, integral_sum_measure hG']
  refine tsum_congr fun n ↦ ?_
  have hGn' := integrable_term_of_integrableOn_subset hV hG n
  rw [integral_smul_measure, integral_map (measurable_tupleToConfig d n).aemeasurable
    hGn'.aestronglyMeasurable, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Real Bochner integral formula over `{γ | γ.pts ⊆ V}` (Eq. (2.1) restricted to `Γ_V`). -/
theorem integral_lebesguePoissonMeasure_subset {d : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : MeasurableSet V)
    {G : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hG : IntegrableOn G {γ | γ.pts ⊆ V} (lebesguePoissonMeasure d)) :
    ∫ γ in {γ | γ.pts ⊆ V}, G γ ∂lebesguePoissonMeasure d =
      G PointConfig.empty +
        ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ *
          ∫ x : Fin (n + 1) → EuclideanSpace ℝ (Fin d) in Set.univ.pi (fun _ ↦ V),
            G (tupleToConfig x) ∂Measure.pi (fun _ ↦ volume) := by
  rw [integral_lebesguePoissonMeasure_subset_eq_tsum hV hG]
  have hsum_eq := restrict_lebesguePoissonMeasure_subset_eq_sum (d := d) hV
  have hG' : Integrable G
      (Measure.sum fun n : ℕ ↦ ((n.factorial : ℝ≥0∞)⁻¹) •
        (((Measure.pi fun _ : Fin n ↦
          (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
            (Set.univ.pi fun _ ↦ V)).map tupleToConfig)) := hsum_eq ▸ hG
  have hsumm : Summable fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) *
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d) in Set.univ.pi (fun _ ↦ V),
        G (tupleToConfig x) ∂Measure.pi (fun _ ↦ volume) := by
    convert (hasSum_integral_measure hG').summable using 1
    ext n; have hGn' := integrable_term_of_integrableOn_subset hV hG n
    rw [integral_smul_measure, integral_map (measurable_tupleToConfig d n).aemeasurable
      hGn'.aestronglyMeasurable, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  simp_rw [smul_eq_mul]; rw [hsumm.tsum_eq_zero_add]; congr 1
  have hpi0 : (Set.univ.pi fun _ : Fin 0 ↦ V) = Set.univ := by ext x; simp
  have hconst : (fun x : Fin 0 → EuclideanSpace ℝ (Fin d) ↦ G (tupleToConfig x)) =
      fun _ ↦ G PointConfig.empty := funext fun x ↦ by rw [tupleToConfig_zero x]
  rw [hpi0, Measure.restrict_univ, pi_empty_eq_dirac, hconst, integral_const,
    show (Measure.dirac Fin.elim0).real Set.univ = 1 by simp [measureReal_def],
    smul_eq_mul, one_mul, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]

/-- Bounded strongly measurable functions are integrable on `{γ | γ.pts ⊆ V}` for bounded
measurable `V`. -/
theorem integrableOn_lebesguePoissonMeasure_subset_of_bound {d : ℕ}
    {E : Type*} [NormedAddCommGroup E]
    {V : Set (EuclideanSpace ℝ (Fin d))} (hVb : IsBounded V) (hVm : MeasurableSet V)
    {G : PointConfig (EuclideanSpace ℝ (Fin d)) → E}
    (hGm : AEStronglyMeasurable G ((lebesguePoissonMeasure d).restrict {γ | γ.pts ⊆ V}))
    {C : ℝ} (hGb : ∀ γ, γ.pts ⊆ V → ‖G γ‖ ≤ C) :
    IntegrableOn G {γ | γ.pts ⊆ V} (lebesguePoissonMeasure d) := by
  have := isFiniteMeasure_restrict_lebesguePoissonMeasure_subset hVm hVb.measure_lt_top.ne
  refine Integrable.of_bound hGm C ?_
  filter_upwards [ae_restrict_mem (measurableSet_pts_subset hVm)] with γ hγ; exact hGb γ hγ

end Papers.arxiv_1610_01845
