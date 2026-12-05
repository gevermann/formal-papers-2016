module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa J. Infeld, "Uniform Avoidance Coupling
   of Simple Random Walks", arXiv:1610.03418, https://arxiv.org/abs/1610.03418. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1610_03418.Defs

/-!
# Super-Markovian Couplings and Uniform Avoidance Couplings

This module formalizes Sections 3 and 4.1 of Ewa J. Infeld, *Uniform Avoidance Coupling of Simple
Random Walks* (`arXiv:1610.03418v1`), establishing that every turn-based super-Markovian coupling
is Markovian (`IsSuperMarkovianCoupling.isMarkovianCoupling`, Theorem 3.2), proving a general
filtering criterion for coordinate path laws (`hasLaw_fstCoord_of_filtering`,
`hasLaw_sndCoord_of_filtering`), and proving that every uniform avoidance coupling is a Markovian
avoidance coupling and hence an avoidance coupling
(`IsUniformAvoidanceCoupling.isMarkovianAvoidanceCoupling`,
`IsUniformAvoidanceCoupling.isAvoidanceCoupling`, Theorem 4.2).

## Main declarations

* `Papers.arxiv_1610_03418.superMarkovianKernel`,
  `Papers.arxiv_1610_03418.IsSuperMarkovianCoupling`,
  `Papers.arxiv_1610_03418.IsSuperMarkovianAvoidanceCoupling`,
  `Papers.arxiv_1610_03418.IsStationarySuperMarkovianAvoidanceCoupling`: turn-based `2`-walk
  super-Markovian couplings.
* `Papers.arxiv_1610_03418.IsSuperMarkovianCoupling.isMarkovianCoupling`: every super-Markovian
  coupling is Markovian.
* `Papers.arxiv_1610_03418.multiTurnState`,
  `Papers.arxiv_1610_03418.multiSuperMarkovianTurnStep`,
  `Papers.arxiv_1610_03418.multiSuperMarkovianKernel`,
  `Papers.arxiv_1610_03418.IsMultiSuperMarkovianCoupling`,
  `Papers.arxiv_1610_03418.IsMultiSuperMarkovianAvoidanceCoupling`,
  `IsSuperMarkovianAvoidanceCoupling.isMultiSuperMarkovianAvoidanceCoupling`: `k`-walk
  super-Markovian couplings and `k = 2` embedding.
* `Papers.arxiv_1610_03418.hasLaw_fstCoord_of_filtering`,
  `Papers.arxiv_1610_03418.hasLaw_sndCoord_of_filtering`: exact Markov chain marginal laws from
  filtering-invariant conditional weights.
* `Papers.arxiv_1610_03418.IsUniformAvoidanceCoupling`,
  `Papers.arxiv_1610_03418.IsUniformAvoidanceCoupling.isMarkovianAvoidanceCoupling`,
  `Papers.arxiv_1610_03418.IsUniformAvoidanceCoupling.isAvoidanceCoupling`: uniform avoidance
  couplings and the theorem that every uniform avoidance coupling is an avoidance coupling.

## Source correspondence

* `uac2.tex:326-329` (Definition 3.1): `superMarkovianKernel`, `IsSuperMarkovianCoupling`,
  `IsSuperMarkovianAvoidanceCoupling`, `IsStationarySuperMarkovianAvoidanceCoupling`,
  `multiTurnState`, `multiSuperMarkovianKernel`, `IsMultiSuperMarkovianCoupling`,
  `IsMultiSuperMarkovianAvoidanceCoupling`.
* `uac2.tex:337-339` (Theorem 3.2): `IsSuperMarkovianCoupling.isMarkovianCoupling`,
  `IsStationarySuperMarkovianAvoidanceCoupling.isMarkovianAvoidanceCoupling`.
* `uac2.tex:424-426` (Definition 4.1): `IsUniformAvoidanceCoupling`.
* `uac2.tex:428-430` (Theorem 4.2): `IsUniformAvoidanceCoupling.isMarkovianAvoidanceCoupling`,
  `IsUniformAvoidanceCoupling.isAvoidanceCoupling`.
-/

public section

namespace Papers.arxiv_1610_03418

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Super-Markovian couplings and reduction to Markovian couplings -/

section SuperMarkovian

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]

/-- The combined one-round transition kernel on `M × M` induced by turn-based super-Markovian step
kernels `f, g : Kernel (M × M) M`: starting from `(x, y)`, token `X` transitions to `x'` via
`f (x, y)`, and then token `Y` transitions from `(x', y)` to `y'` via `g (x', y)`. -/
noncomputable def superMarkovianKernel (f g : Kernel (M × M) M) : Kernel (M × M) (M × M) :=
  (Kernel.deterministic Prod.fst measurable_fst ×ₖ g) ∘ₖ
    (f ×ₖ Kernel.deterministic Prod.snd measurable_snd)

theorem superMarkovianKernel_def (f g : Kernel (M × M) M) :
    superMarkovianKernel f g =
      (Kernel.deterministic Prod.fst measurable_fst ×ₖ g) ∘ₖ
        (f ×ₖ Kernel.deterministic Prod.snd measurable_snd) :=
  by rfl

/-- `superMarkovianKernel f g` is a Markov kernel whenever `f` and `g` are Markov kernels. -/
instance instIsMarkovKernelSuperMarkovianKernel (f g : Kernel (M × M) M)
    [IsMarkovKernel f] [IsMarkovKernel g] :
    IsMarkovKernel (superMarkovianKernel f g) := by
  rw [superMarkovianKernel_def]
  infer_instance

/-- On a countable state space with measurable singletons, the singleton transition probability of
`superMarkovianKernel f g` from `(x, y)` to `(x', y')` is the product
`f (x, y) {x'} * g (x', y) {y'}`. -/
@[simp]
theorem superMarkovianKernel_apply_singleton [Countable M] [MeasurableSingletonClass M]
    (f g : Kernel (M × M) M) [IsSFiniteKernel f] [IsSFiniteKernel g] (x y x' y' : M) :
    superMarkovianKernel f g (x, y) {(x', y')} = f (x, y) {x'} * g (x', y) {y'} := by
  rw [superMarkovianKernel_def, Kernel.comp_apply' _ _ _ (measurableSet_singleton _)]
  have hstep1 :
      (f ×ₖ Kernel.deterministic Prod.snd measurable_snd) (x, y) =
        (f (x, y)).map (fun u ↦ (u, y)) := by
    ext s hs
    rw [Kernel.prod_apply' _ _ _ hs, Measure.map_apply (by fun_prop) hs,
      ← lintegral_indicator_one (hs.preimage (by fun_prop))]
    refine lintegral_congr fun u ↦ ?_
    rw [Kernel.deterministic_apply' measurable_snd _ (hs.preimage measurable_prodMk_left)]
    rfl
  rw [hstep1, lintegral_map (by fun_prop) (by fun_prop)]
  have hstep2 : ∀ u : M,
      (Kernel.deterministic Prod.fst measurable_fst ×ₖ g) (u, y) {(x', y')} =
        ({x'} : Set M).indicator (fun _ ↦ g (x', y) {y'}) u := by
    intro u
    rw [show ({(x', y')} : Set (M × M)) = {x'} ×ˢ {y'} by ext p; simp [Prod.ext_iff]]
    rw [Kernel.prod_apply_prod, Kernel.deterministic_apply' measurable_fst _
      (measurableSet_singleton x')]
    by_cases hu : u = x'
    · subst hu; simp
    · simp [hu]
  simp_rw [hstep2]
  rw [lintegral_indicator_const (measurableSet_singleton x'), mul_comm]

/-- First-coordinate marginal of `superMarkovianKernel f g` at `p` equals `f p`. -/
@[simp]
theorem superMarkovianKernel_map_fst (f g : Kernel (M × M) M)
    [IsMarkovKernel f] [IsMarkovKernel g] (p : M × M) :
    (superMarkovianKernel f g p).map Prod.fst = f p := by
  ext s hs
  change MeasurableSet s at hs
  rw [Measure.map_apply measurable_fst hs, superMarkovianKernel_def,
    Kernel.comp_apply' _ _ _ (hs.preimage measurable_fst)]
  have hinner : ∀ q : M × M,
      (Kernel.deterministic Prod.fst measurable_fst ×ₖ g) q (Prod.fst ⁻¹' s) =
        s.indicator 1 q.1 := by
    intro q
    rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set M) by ext r; simp,
      Kernel.prod_apply_prod, measure_univ, mul_one,
      Kernel.deterministic_apply' measurable_fst _ hs]
    rfl
  simp_rw [hinner]
  have hstep1 :
      (f ×ₖ Kernel.deterministic Prod.snd measurable_snd) p =
        (f p).map (fun u ↦ (u, p.2)) := by
    ext t ht
    change MeasurableSet t at ht
    rw [Kernel.prod_apply' _ _ _ ht, Measure.map_apply (by fun_prop) ht,
      ← lintegral_indicator_one (ht.preimage (by fun_prop))]
    refine lintegral_congr fun u ↦ ?_
    rw [Kernel.deterministic_apply' measurable_snd _ (ht.preimage measurable_prodMk_left)]
    rfl
  rw [hstep1, lintegral_map (f := fun b : M × M ↦ s.indicator 1 b.1)
    ((measurable_const.indicator hs).comp measurable_fst) (by fun_prop)]
  simp [lintegral_indicator_one hs]

/-- A coupling `(X, Y)` of `κ₁` and `κ₂` on `(Ω, P)` is *super-Markovian* with turn kernels
`f, g : Kernel (M × M) M` if, for every `t : ℕ`, the conditional distribution of `X (t + 1)` given
`((X 0, Y 0), ..., (X t, Y t))` is `f (X t, Y t)`, and the conditional distribution of `Y (t + 1)`
given `(((X 0, Y 0), ..., (X t, Y t)), X (t + 1))` is `g (X (t + 1), Y t)`. -/
def IsSuperMarkovianCoupling (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    (f g : Kernel (M × M) M) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (X Y : ℕ → Ω → M) : Prop :=
  IsCouplingOfKernels P κ₁ κ₂ X Y ∧
    (∀ t : ℕ,
      P.map (fun ω ↦ ((fun i : Fin (t + 1) ↦ (X i ω, Y i ω)), X (t + 1) ω)) =
        (P.map (fun ω (i : Fin (t + 1)) ↦ (X i ω, Y i ω))) ⊗ₘ
          f.comap (fun h : Fin (t + 1) → M × M ↦ h (Fin.last t))
            (measurable_pi_apply (Fin.last t))) ∧
    (∀ t : ℕ,
      P.map (fun ω ↦ (((fun i : Fin (t + 1) ↦ (X i ω, Y i ω)), X (t + 1) ω), Y (t + 1) ω)) =
        (P.map (fun ω ↦ ((fun i : Fin (t + 1) ↦ (X i ω, Y i ω)), X (t + 1) ω))) ⊗ₘ
          g.comap (fun q : (Fin (t + 1) → M × M) × M ↦ (q.2, (q.1 (Fin.last t)).2))
            (measurable_snd.prodMk (measurable_snd.comp
              ((measurable_pi_apply (Fin.last t)).comp measurable_fst))))

theorem isSuperMarkovianCoupling_def (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    (f g : Kernel (M × M) M) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (X Y : ℕ → Ω → M) :
    IsSuperMarkovianCoupling P κ₁ κ₂ f g X Y =
      (IsCouplingOfKernels P κ₁ κ₂ X Y ∧
        (∀ t : ℕ,
          P.map (fun ω ↦ ((fun i : Fin (t + 1) ↦ (X i ω, Y i ω)), X (t + 1) ω)) =
            (P.map (fun ω (i : Fin (t + 1)) ↦ (X i ω, Y i ω))) ⊗ₘ
              f.comap (fun h : Fin (t + 1) → M × M ↦ h (Fin.last t))
                (measurable_pi_apply (Fin.last t))) ∧
        (∀ t : ℕ,
          P.map (fun ω ↦ (((fun i : Fin (t + 1) ↦ (X i ω, Y i ω)), X (t + 1) ω), Y (t + 1) ω)) =
            (P.map (fun ω ↦ ((fun i : Fin (t + 1) ↦ (X i ω, Y i ω)), X (t + 1) ω))) ⊗ₘ
              g.comap (fun q : (Fin (t + 1) → M × M) × M ↦ (q.2, (q.1 (Fin.last t)).2))
                (measurable_snd.prodMk (measurable_snd.comp
                  ((measurable_pi_apply (Fin.last t)).comp measurable_fst))))) :=
  by rfl

/-- A *super-Markovian avoidance coupling* on `(Ω, P)` is a super-Markovian coupling that is also
an avoidance coupling. -/
def IsSuperMarkovianAvoidanceCoupling (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    (f g : Kernel (M × M) M) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (X Y : ℕ → Ω → M) : Prop :=
  IsSuperMarkovianCoupling P κ₁ κ₂ f g X Y ∧
    ∀ᵐ ω ∂P, ∀ t : ℕ, X t ω ≠ Y t ω ∧ X (t + 1) ω ≠ Y t ω

theorem isSuperMarkovianAvoidanceCoupling_def (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    (f g : Kernel (M × M) M) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (X Y : ℕ → Ω → M) :
    IsSuperMarkovianAvoidanceCoupling P κ₁ κ₂ f g X Y =
      (IsSuperMarkovianCoupling P κ₁ κ₂ f g X Y ∧
        ∀ᵐ ω ∂P, ∀ t : ℕ, X t ω ≠ Y t ω ∧ X (t + 1) ω ≠ Y t ω) :=
  by rfl

@[simp]
theorem isSuperMarkovianAvoidanceCoupling_iff (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    (f g : Kernel (M × M) M) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (X Y : ℕ → Ω → M) :
    IsSuperMarkovianAvoidanceCoupling P κ₁ κ₂ f g X Y ↔
      IsSuperMarkovianCoupling P κ₁ κ₂ f g X Y ∧
        ∀ᵐ ω ∂P, ∀ t : ℕ, X t ω ≠ Y t ω ∧ X (t + 1) ω ≠ Y t ω :=
  by rfl

/-- Stationary formulation of a super-Markovian avoidance coupling via an invariant distribution
`s` on `M × M` and turn-based step kernels `f, g : Kernel (M × M) M`. -/
def IsStationarySuperMarkovianAvoidanceCoupling (κ₁ κ₂ : Kernel M M)
    (s : Measure (M × M)) (f g : Kernel (M × M) M)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel f] [IsMarkovKernel g] : Prop :=
  IsMarkovianAvoidanceCoupling κ₁ κ₂ s (superMarkovianKernel f g)

theorem isStationarySuperMarkovianAvoidanceCoupling_def (κ₁ κ₂ : Kernel M M)
    (s : Measure (M × M)) (f g : Kernel (M × M) M)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel f] [IsMarkovKernel g] :
    IsStationarySuperMarkovianAvoidanceCoupling κ₁ κ₂ s f g =
      IsMarkovianAvoidanceCoupling κ₁ κ₂ s (superMarkovianKernel f g) :=
  by rfl

@[simp]
theorem isStationarySuperMarkovianAvoidanceCoupling_iff (κ₁ κ₂ : Kernel M M)
    (s : Measure (M × M)) (f g : Kernel (M × M) M)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel f] [IsMarkovKernel g] :
    IsStationarySuperMarkovianAvoidanceCoupling κ₁ κ₂ s f g ↔
      IsMarkovianAvoidanceCoupling κ₁ κ₂ s (superMarkovianKernel f g) :=
  by rfl

/-- **Any super-Markovian coupling is Markovian**: combining the turn-based step kernels `f` and
`g` into `superMarkovianKernel f g` exhibits the joint pair process `t ↦ (X t, Y t)` as a
time-homogeneous Markov chain on `M × M`. -/
theorem IsSuperMarkovianCoupling.isMarkovianCoupling [Countable M] [MeasurableSingletonClass M]
    {P : Measure Ω} {κ₁ κ₂ : Kernel M M} {f g : Kernel (M × M) M}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel f] [IsMarkovKernel g]
    {X Y : ℕ → Ω → M} (h : IsSuperMarkovianCoupling P κ₁ κ₂ f g X Y) :
    IsMarkovianCoupling P κ₁ κ₂ (superMarkovianKernel f g) X Y := by
  rcases (isCouplingOfKernels_iff P κ₁ κ₂ X Y).mp h.1 with ⟨hP, hXmc, hYmc⟩
  have hX : ∀ t, Measurable (X t) := ((isMarkovChainWithKernel_iff P κ₁ X).mp hXmc).1
  have hY : ∀ t, Measurable (Y t) := ((isMarkovChainWithKernel_iff P κ₂ Y).mp hYmc).1
  let Z : ℕ → Ω → M × M := fun t ω ↦ (X t ω, Y t ω)
  have hZ : ∀ t, Measurable (Z t) := fun t ↦ (hX t).prodMk (hY t)
  have hZ0 : IsProbabilityMeasure (P.map (Z 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0).aemeasurable).mpr hP
  rw [isMarkovianCoupling_iff]
  refine ⟨h.1, ?_⟩
  rw [isMarkovChainWithKernel_iff]
  refine ⟨hZ, ?_⟩
  rw [hasLaw_markovChainLaw_iff (P.map (Z 0)) (superMarkovianKernel f g)
    (X := Z) (μ := P) (fun t ↦ (hZ t).aemeasurable)]
  refine ⟨rfl, fun t ↦ ?_⟩
  refine Measure.ext_of_singleton fun ⟨w, ⟨x', y'⟩⟩ ↦ ?_
  have hlhs :
      P.map (fun ω ↦ ((fun i : Fin (t + 1) ↦ Z i ω), Z (t + 1) ω)) {(w, (x', y'))} =
        P.map (fun ω ↦ (((fun i : Fin (t + 1) ↦ Z i ω), X (t + 1) ω), Y (t + 1) ω))
          {((w, x'), y')} := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    congr 1
    ext ω
    simp [Z, Prod.ext_iff, and_assoc]
  rw [hlhs, h.2.2 t,
    show ({((w, x'), y')} : Set (((Fin (t + 1) → M × M) × M) × M)) = {(w, x')} ×ˢ {y'} by
      ext p; simp [Prod.ext_iff],
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, Kernel.comap_apply, h.2.1 t,
    show ({(w, x')} : Set ((Fin (t + 1) → M × M) × M)) = {w} ×ˢ {x'} by
      ext p; simp [Prod.ext_iff],
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, Kernel.comap_apply]
  have hpre : prefixLaw P Z (t + 1) = P.map (fun ω (i : Fin (t + 1)) ↦ Z i ω) := by
    rw [prefixLaw_def, blockLaw_def]
  rw [hpre,
    show ({(w, (x', y'))} : Set ((Fin (t + 1) → M × M) × (M × M))) = {w} ×ˢ {(x', y')} by
      ext p; simp [Prod.ext_iff],
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, Kernel.comap_apply]
  rcases hlast : w (Fin.last t) with ⟨x₀, y₀⟩
  simp only [Z, hlast, superMarkovianKernel_apply_singleton, mul_assoc]
  exact mul_left_comm _ _ _

/-- Any stationary super-Markovian avoidance coupling is a stationary Markovian avoidance
coupling. -/
theorem IsStationarySuperMarkovianAvoidanceCoupling.isMarkovianAvoidanceCoupling
    {κ₁ κ₂ : Kernel M M} {s : Measure (M × M)} {f g : Kernel (M × M) M}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel f] [IsMarkovKernel g]
    (h : IsStationarySuperMarkovianAvoidanceCoupling κ₁ κ₂ s f g) :
    IsMarkovianAvoidanceCoupling κ₁ κ₂ s (superMarkovianKernel f g) := by
  rwa [← isStationarySuperMarkovianAvoidanceCoupling_iff]

end SuperMarkovian

section MultiSuperMarkovian

/-- Mid-round `k`-token configuration visible immediately before token `i` moves at time `t + 1`:
tokens `j < i` occupy their new positions `next j` while tokens `j ≥ i` remain at `prev j`. -/
def multiTurnState {M : Type*} {k : ℕ} (i : Fin k) (prev : Fin k → M)
    (next : Fin i.val → M) : Fin k → M :=
  fun j ↦ if hj : j.val < i.val then next ⟨j.val, hj⟩ else prev j

@[simp]
theorem multiTurnState_of_lt {M : Type*} {k : ℕ} (i : Fin k) (prev : Fin k → M)
    (next : Fin i.val → M) {j : Fin k} (hj : j.val < i.val) :
    multiTurnState i prev next j = next ⟨j.val, hj⟩ := by
  simp [multiTurnState, hj]

@[simp]
theorem multiTurnState_of_le {M : Type*} {k : ℕ} (i : Fin k) (prev : Fin k → M)
    (next : Fin i.val → M) {j : Fin k} (hj : i.val ≤ j.val) :
    multiTurnState i prev next j = prev j := by
  simp [multiTurnState, Nat.not_lt.mpr hj]

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]

@[fun_prop]
theorem measurable_multiTurnState {k : ℕ} (i : Fin k) :
    Measurable (fun q : (Fin k → M) × (Fin i.val → M) ↦ multiTurnState i q.1 q.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : j.val < i.val
  · have heq : (fun q : (Fin k → M) × (Fin i.val → M) ↦ multiTurnState i q.1 q.2 j) =
        fun q ↦ q.2 ⟨j.val, hj⟩ := funext fun q ↦ multiTurnState_of_lt i q.1 q.2 hj
    rw [heq]
    exact (measurable_pi_apply (⟨j.val, hj⟩ : Fin i.val)).comp measurable_snd
  · have heq : (fun q : (Fin k → M) × (Fin i.val → M) ↦ multiTurnState i q.1 q.2 j) =
        fun q ↦ q.1 j := funext fun q ↦ multiTurnState_of_le i q.1 q.2 (Nat.le_of_not_lt hj)
    rw [heq]
    exact (measurable_pi_apply j).comp measurable_fst

/-- One-step coordinate update kernel for token `i` in a `k`-token super-Markovian coupling: given
the current configuration `v : Fin k → M`, token `i` moves according to `step i v` while all other
tokens stay fixed. -/
noncomputable def multiSuperMarkovianTurnStep {k : ℕ} (step : Fin k → Kernel (Fin k → M) M)
    (i : Fin k) : Kernel (Fin k → M) (Fin k → M) :=
  (Kernel.id ×ₖ step i).map (fun q : (Fin k → M) × M ↦ Function.update q.1 i q.2)

theorem multiSuperMarkovianTurnStep_def {k : ℕ} (step : Fin k → Kernel (Fin k → M) M) (i : Fin k) :
    multiSuperMarkovianTurnStep step i =
      (Kernel.id ×ₖ step i).map (fun q : (Fin k → M) × M ↦ Function.update q.1 i q.2) := by
  rfl

instance instIsMarkovKernelMultiSuperMarkovianTurnStep {k : ℕ}
    (step : Fin k → Kernel (Fin k → M) M) [∀ i, IsMarkovKernel (step i)] (i : Fin k) :
    IsMarkovKernel (multiSuperMarkovianTurnStep step i) := by
  rw [multiSuperMarkovianTurnStep_def]
  have hmeas : Measurable (fun q : (Fin k → M) × M ↦ Function.update q.1 i q.2) := by
    classical
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simpa using measurable_snd
    · have heq : (fun q : (Fin k → M) × M ↦ Function.update q.1 i q.2 j) =
          fun q ↦ q.1 j := funext fun q ↦ Function.update_of_ne hji _ _
      rw [heq]
      exact (measurable_pi_apply j).comp measurable_fst
  exact Kernel.IsMarkovKernel.map _ hmeas

/-- Combined one-round transition kernel on `Fin k → M` obtained by applying the `k` sequential
turn kernels `step 0, step 1, ..., step (k - 1)` in order. -/
noncomputable def multiSuperMarkovianKernel {k : ℕ} (step : Fin k → Kernel (Fin k → M) M) :
    Kernel (Fin k → M) (Fin k → M) :=
  (List.finRange k).foldl (fun K i ↦ multiSuperMarkovianTurnStep step i ∘ₖ K) Kernel.id

theorem multiSuperMarkovianKernel_def {k : ℕ} (step : Fin k → Kernel (Fin k → M) M) :
    multiSuperMarkovianKernel step =
      (List.finRange k).foldl (fun K i ↦ multiSuperMarkovianTurnStep step i ∘ₖ K) Kernel.id := by
  rfl

instance instIsMarkovKernelMultiSuperMarkovianKernel {k : ℕ}
    (step : Fin k → Kernel (Fin k → M) M) [∀ i, IsMarkovKernel (step i)] :
    IsMarkovKernel (multiSuperMarkovianKernel step) := by
  rw [multiSuperMarkovianKernel_def]
  suffices ∀ (l : List (Fin k)) (K : Kernel (Fin k → M) (Fin k → M)),
      IsMarkovKernel K →
        IsMarkovKernel (l.foldl (fun acc i ↦ multiSuperMarkovianTurnStep step i ∘ₖ acc) K) from
    this (List.finRange k) Kernel.id inferInstance
  intro l
  induction l with
  | nil => intro K hK; exact hK
  | cons i tl ih =>
    intro K hK
    exact ih (multiSuperMarkovianTurnStep step i ∘ₖ K) inferInstance

/-- A coupling `X : Fin k → ℕ → Ω → M` of `k` Markov chains `κ i` on `(Ω, P)` is
*super-Markovian* with turn kernels `step : Fin k → Kernel (Fin k → M) M` if, at every round `t`
and token turn `i : Fin k`, the conditional distribution of `X i (t + 1)` given the full prefix
history up to time `t` together with the already-chosen round-`(t + 1)` positions
`(X 0 (t + 1), ..., X (i - 1) (t + 1))` depends only on the current mid-round configuration
`(X 0 (t + 1), ..., X (i - 1) (t + 1), X i t, ..., X (k - 1) t)` via `step i`. -/
def IsMultiSuperMarkovianCoupling {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    (step : Fin k → Kernel (Fin k → M) M) [∀ i, IsMarkovKernel (κ i)]
    (X : Fin k → ℕ → Ω → M) : Prop :=
  IsMultiCouplingOfKernels P κ X ∧
    ∀ (t : ℕ) (i : Fin k),
      P.map (fun ω ↦
        (((fun s : Fin (t + 1) ↦ fun j : Fin k ↦ X j s ω),
          (fun j : Fin i.val ↦ X ⟨j.val, j.isLt.trans i.isLt⟩ (t + 1) ω)),
          X i (t + 1) ω)) =
      (P.map (fun ω ↦
        ((fun s : Fin (t + 1) ↦ fun j : Fin k ↦ X j s ω),
          (fun j : Fin i.val ↦ X ⟨j.val, j.isLt.trans i.isLt⟩ (t + 1) ω)))) ⊗ₘ
        (step i).comap
          (fun q : (Fin (t + 1) → Fin k → M) × (Fin i.val → M) ↦
            multiTurnState i (q.1 (Fin.last t)) q.2)
          ((measurable_multiTurnState i).comp
            (f := fun q : (Fin (t + 1) → Fin k → M) × (Fin i.val → M) ↦
              (q.1 (Fin.last t), q.2))
            (((measurable_pi_apply (Fin.last t)).comp measurable_fst).prodMk measurable_snd))

theorem isMultiSuperMarkovianCoupling_def {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    (step : Fin k → Kernel (Fin k → M) M) [∀ i, IsMarkovKernel (κ i)]
    (X : Fin k → ℕ → Ω → M) :
    IsMultiSuperMarkovianCoupling P κ step X =
      (IsMultiCouplingOfKernels P κ X ∧
        ∀ (t : ℕ) (i : Fin k),
          P.map (fun ω ↦
            (((fun s : Fin (t + 1) ↦ fun j : Fin k ↦ X j s ω),
              (fun j : Fin i.val ↦ X ⟨j.val, j.isLt.trans i.isLt⟩ (t + 1) ω)),
              X i (t + 1) ω)) =
          (P.map (fun ω ↦
            ((fun s : Fin (t + 1) ↦ fun j : Fin k ↦ X j s ω),
              (fun j : Fin i.val ↦ X ⟨j.val, j.isLt.trans i.isLt⟩ (t + 1) ω)))) ⊗ₘ
            (step i).comap
              (fun q : (Fin (t + 1) → Fin k → M) × (Fin i.val → M) ↦
                multiTurnState i (q.1 (Fin.last t)) q.2)
              ((measurable_multiTurnState i).comp
                (f := fun q : (Fin (t + 1) → Fin k → M) × (Fin i.val → M) ↦
                  (q.1 (Fin.last t), q.2))
                (((measurable_pi_apply (Fin.last t)).comp measurable_fst).prodMk
                  measurable_snd))) :=
  by rfl

/-- A `k`-walk *super-Markovian avoidance coupling* on `(Ω, P)` (Definition 3.1, `k`-walk
extension): a `k`-walk super-Markovian coupling satisfying both simultaneous avoidance
(`X i t ≠ X j t` for `i ≠ j`) and sequential turn avoidance (`X i (t + 1) ≠ X j t` for `i < j`)
almost surely at every time `t`. -/
def IsMultiSuperMarkovianAvoidanceCoupling {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    (step : Fin k → Kernel (Fin k → M) M) [∀ i, IsMarkovKernel (κ i)]
    (X : Fin k → ℕ → Ω → M) : Prop :=
  IsMultiSuperMarkovianCoupling P κ step X ∧
    ∀ᵐ ω ∂P, ∀ t : ℕ,
      (∀ i j : Fin k, i ≠ j → X i t ω ≠ X j t ω) ∧
        (∀ i j : Fin k, i < j → X i (t + 1) ω ≠ X j t ω)

theorem isMultiSuperMarkovianAvoidanceCoupling_def {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    (step : Fin k → Kernel (Fin k → M) M) [∀ i, IsMarkovKernel (κ i)]
    (X : Fin k → ℕ → Ω → M) :
    IsMultiSuperMarkovianAvoidanceCoupling P κ step X =
      (IsMultiSuperMarkovianCoupling P κ step X ∧
        ∀ᵐ ω ∂P, ∀ t : ℕ,
          (∀ i j : Fin k, i ≠ j → X i t ω ≠ X j t ω) ∧
            (∀ i j : Fin k, i < j → X i (t + 1) ω ≠ X j t ω)) :=
  by rfl

@[simp]
theorem isMultiSuperMarkovianAvoidanceCoupling_iff {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    (step : Fin k → Kernel (Fin k → M) M) [∀ i, IsMarkovKernel (κ i)]
    (X : Fin k → ℕ → Ω → M) :
    IsMultiSuperMarkovianAvoidanceCoupling P κ step X ↔
      IsMultiSuperMarkovianCoupling P κ step X ∧
        ∀ᵐ ω ∂P, ∀ t : ℕ,
          (∀ i j : Fin k, i ≠ j → X i t ω ≠ X j t ω) ∧
            (∀ i j : Fin k, i < j → X i (t + 1) ω ≠ X j t ω) :=
  by rfl

/-- Every `k`-walk super-Markovian avoidance coupling is a `k`-walk avoidance coupling. -/
theorem IsMultiSuperMarkovianAvoidanceCoupling.isMultiAvoidanceCoupling {k : ℕ}
    {P : Measure Ω} {κ : Fin k → Kernel M M} {step : Fin k → Kernel (Fin k → M) M}
    [∀ i, IsMarkovKernel (κ i)] {X : Fin k → ℕ → Ω → M}
    (h : IsMultiSuperMarkovianAvoidanceCoupling P κ step X) :
    IsMultiAvoidanceCoupling P κ X :=
  (isMultiAvoidanceCoupling_iff P κ X).mpr
    ⟨((isMultiSuperMarkovianAvoidanceCoupling_iff P κ step X).mp h).1.1,
      ((isMultiSuperMarkovianAvoidanceCoupling_iff P κ step X).mp h).2⟩

/-- Measurable equivalence identifying `M × M` with `Fin 2 → M`. -/
def prodEquivFin2 : (M × M) ≃ᵐ (Fin 2 → M) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv p := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  measurable_invFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)

/-- Any 2-walk super-Markovian avoidance coupling `(X, Y)` with turn Markov kernels `(f, g)`
induces a `k = 2` `IsMultiSuperMarkovianAvoidanceCoupling` on `Fin 2`. -/
theorem IsSuperMarkovianAvoidanceCoupling.isMultiSuperMarkovianAvoidanceCoupling
    {P : Measure Ω} {κ₁ κ₂ : Kernel M M} {f g : Kernel (M × M) M}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel f] [IsMarkovKernel g]
    {X Y : ℕ → Ω → M}
    (h : IsSuperMarkovianAvoidanceCoupling P κ₁ κ₂ f g X Y) :
    let κ : Fin 2 → Kernel M M := ![κ₁, κ₂]
    have : ∀ i : Fin 2, IsMarkovKernel (κ i) := fun i ↦ by fin_cases i <;> assumption
    IsMultiSuperMarkovianAvoidanceCoupling P κ
      ![f.comap prodEquivFin2.symm prodEquivFin2.symm.measurable,
        g.comap prodEquivFin2.symm prodEquivFin2.symm.measurable] ![X, Y] := by
  intro κ _
  let step : Fin 2 → Kernel (Fin 2 → M) M :=
    ![f.comap prodEquivFin2.symm prodEquivFin2.symm.measurable,
      g.comap prodEquivFin2.symm prodEquivFin2.symm.measurable]
  rcases (isSuperMarkovianAvoidanceCoupling_iff P κ₁ κ₂ f g X Y).mp h with ⟨hsm, hae⟩
  rcases (isSuperMarkovianCoupling_def P κ₁ κ₂ f g X Y).mp hsm with ⟨hcoup, hf, hg⟩
  rcases (isCouplingOfKernels_iff P κ₁ κ₂ X Y).mp hcoup with ⟨hP, hXmc, hYmc⟩
  have hX : ∀ t, Measurable (X t) := ((isMarkovChainWithKernel_iff P κ₁ X).mp hXmc).1
  have hY : ∀ t, Measurable (Y t) := ((isMarkovChainWithKernel_iff P κ₂ Y).mp hYmc).1
  refine (isMultiSuperMarkovianAvoidanceCoupling_iff P κ step ![X, Y]).mpr ⟨⟨?_, fun t i ↦ ?_⟩, ?_⟩
  · refine (isMultiCouplingOfKernels_iff P κ ![X, Y]).mpr ⟨hP, fun i ↦ ?_⟩
    fin_cases i
    · exact hXmc
    · exact hYmc
  · rcases i with ⟨i, hi⟩
    interval_cases i
    · let e : (Fin (t + 1) → M × M) ≃ᵐ (Fin (t + 1) → Fin 2 → M) × (Fin 0 → M) :=
        { toFun := fun h ↦ (fun s ↦ prodEquivFin2 (h s), Fin.elim0)
          invFun := fun q s ↦ prodEquivFin2.symm (q.1 s)
          left_inv := fun h ↦ by ext s <;> rfl
          right_inv := fun ⟨g, z⟩ ↦ by
            ext s j
            · fin_cases j <;> rfl
            · exact Fin.elim0 s
          measurable_toFun :=
            (measurable_pi_iff.mpr fun s ↦
              prodEquivFin2.measurable.comp (measurable_pi_apply s)).prodMk
              (measurable_pi_iff.mpr fun j ↦ Fin.elim0 j)
          measurable_invFun :=
            measurable_pi_iff.mpr fun s ↦
              prodEquivFin2.symm.measurable.comp
                ((measurable_pi_apply s).comp measurable_fst) }
      have hcomm :
          (fun ω ↦ (((fun s : Fin (t + 1) ↦ fun j : Fin 2 ↦ (![X, Y] : Fin 2 → ℕ → Ω → M) j s ω),
              (fun j : Fin 0 ↦ (![X, Y] : Fin 2 → ℕ → Ω → M) ⟨j.val, j.isLt.trans hi⟩
                (t + 1) ω)),
              (![X, Y] : Fin 2 → ℕ → Ω → M) ⟨0, hi⟩ (t + 1) ω)) =
            (Prod.map e id) ∘
              (fun ω ↦ ((fun s : Fin (t + 1) ↦ (X s ω, Y s ω)), X (t + 1) ω)) := by
        funext ω
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · funext s j; fin_cases j <;> rfl
        · funext j; exact Fin.elim0 j
      have hpref :
          (fun ω ↦ ((fun s : Fin (t + 1) ↦ fun j : Fin 2 ↦ (![X, Y] : Fin 2 → ℕ → Ω → M) j s ω),
              (fun j : Fin 0 ↦ (![X, Y] : Fin 2 → ℕ → Ω → M) ⟨j.val, j.isLt.trans hi⟩
                (t + 1) ω))) =
            e ∘ (fun ω (s : Fin (t + 1)) ↦ (X s ω, Y s ω)) := by
        funext ω
        refine Prod.ext ?_ ?_
        · funext s j; fin_cases j <;> rfl
        · funext j; exact Fin.elim0 j
      have hker :
          (step ⟨0, hi⟩).comap
            (fun q : (Fin (t + 1) → Fin 2 → M) × (Fin 0 → M) ↦
              multiTurnState ⟨0, hi⟩ (q.1 (Fin.last t)) q.2)
            ((measurable_multiTurnState ⟨0, hi⟩).comp
              (f := fun q : (Fin (t + 1) → Fin 2 → M) × (Fin 0 → M) ↦
                (q.1 (Fin.last t), q.2))
              (((measurable_pi_apply (Fin.last t)).comp measurable_fst).prodMk measurable_snd)) =
          (f.comap (fun h : Fin (t + 1) → M × M ↦ h (Fin.last t))
            (measurable_pi_apply (Fin.last t))).comap e.symm e.symm.measurable := by
        refine Kernel.ext fun q ↦ ?_
        rw [Kernel.comap_apply, Kernel.comap_apply]
        change step ⟨0, hi⟩ (multiTurnState ⟨0, hi⟩ (q.1 (Fin.last t)) q.2) =
          f ((e.symm q) (Fin.last t))
        change (f.comap prodEquivFin2.symm prodEquivFin2.symm.measurable)
            (multiTurnState ⟨0, hi⟩ (q.1 (Fin.last t)) q.2) = _
        rw [Kernel.comap_apply]
        rfl
      have hmeas_base : Measurable (fun ω (s : Fin (t + 1)) ↦ (X s ω, Y s ω)) :=
        measurable_pi_iff.mpr fun s ↦ (hX s).prodMk (hY s)
      have hmeas_pair :
          Measurable (fun ω ↦ ((fun s : Fin (t + 1) ↦ (X s ω, Y s ω)), X (t + 1) ω)) :=
        hmeas_base.prodMk (hX (t + 1))
      have hprob_base :
          IsProbabilityMeasure (P.map (fun ω (s : Fin (t + 1)) ↦ (X s ω, Y s ω))) :=
        (Measure.isProbabilityMeasure_map_iff hmeas_base.aemeasurable).mpr hP
      rw [hcomm, ← Measure.map_map (e.measurable.prodMap measurable_id) hmeas_pair, hf t,
        hpref, ← Measure.map_map e.measurable hmeas_base, hker]
      ext s hs
      rw [Measure.map_apply (e.measurable.prodMap measurable_id) hs,
        Measure.compProd_apply hs,
        Measure.compProd_apply (hs.preimage (e.measurable.prodMap measurable_id)),
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e.measurable]
      refine lintegral_congr fun w ↦ ?_
      change f (w (Fin.last t)) (Prod.mk w ⁻¹' Prod.map (⇑e) id ⁻¹' s) =
        ((f.comap (fun h : Fin (t + 1) → M × M ↦ h (Fin.last t))
            (measurable_pi_apply (Fin.last t))).comap e.symm e.symm.measurable)
          (e w) (Prod.mk (e w) ⁻¹' s)
      rw [Kernel.comap_apply, e.symm_apply_apply, Kernel.comap_apply]
      rfl
    · let e : ((Fin (t + 1) → M × M) × M) ≃ᵐ (Fin (t + 1) → Fin 2 → M) × (Fin 1 → M) :=
        { toFun := fun q ↦ (fun s ↦ prodEquivFin2 (q.1 s), fun _ ↦ q.2)
          invFun := fun q ↦ (fun s ↦ prodEquivFin2.symm (q.1 s), q.2 0)
          left_inv := fun ⟨h, x⟩ ↦ by ext s <;> rfl
          right_inv := fun ⟨g, z⟩ ↦ by
            ext s j
            · fin_cases j <;> rfl
            · fin_cases s; rfl
          measurable_toFun :=
            (measurable_pi_iff.mpr fun s ↦
              prodEquivFin2.measurable.comp
                ((measurable_pi_apply s).comp measurable_fst)).prodMk
              (measurable_pi_iff.mpr fun _ ↦ measurable_snd)
          measurable_invFun :=
            (measurable_pi_iff.mpr fun s ↦
              prodEquivFin2.symm.measurable.comp
                ((measurable_pi_apply s).comp measurable_fst)).prodMk
              ((measurable_pi_apply 0).comp measurable_snd) }
      have hcomm :
          (fun ω ↦ (((fun s : Fin (t + 1) ↦ fun j : Fin 2 ↦ (![X, Y] : Fin 2 → ℕ → Ω → M) j s ω),
              (fun j : Fin 1 ↦ (![X, Y] : Fin 2 → ℕ → Ω → M) ⟨j.val, j.isLt.trans hi⟩
                (t + 1) ω)),
              (![X, Y] : Fin 2 → ℕ → Ω → M) ⟨1, hi⟩ (t + 1) ω)) =
            (Prod.map e id) ∘
              (fun ω ↦ (((fun s : Fin (t + 1) ↦ (X s ω, Y s ω)), X (t + 1) ω), Y (t + 1) ω)) := by
        funext ω
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · funext s j; fin_cases j <;> rfl
        · funext j; fin_cases j; rfl
      have hpref :
          (fun ω ↦ ((fun s : Fin (t + 1) ↦ fun j : Fin 2 ↦ (![X, Y] : Fin 2 → ℕ → Ω → M) j s ω),
              (fun j : Fin 1 ↦ (![X, Y] : Fin 2 → ℕ → Ω → M) ⟨j.val, j.isLt.trans hi⟩
                (t + 1) ω))) =
            e ∘ (fun ω ↦ ((fun s : Fin (t + 1) ↦ (X s ω, Y s ω)), X (t + 1) ω)) := by
        funext ω
        refine Prod.ext ?_ ?_
        · funext s j; fin_cases j <;> rfl
        · funext j; fin_cases j; rfl
      have hker :
          (step ⟨1, hi⟩).comap
            (fun q : (Fin (t + 1) → Fin 2 → M) × (Fin 1 → M) ↦
              multiTurnState ⟨1, hi⟩ (q.1 (Fin.last t)) q.2)
            ((measurable_multiTurnState ⟨1, hi⟩).comp
              (f := fun q : (Fin (t + 1) → Fin 2 → M) × (Fin 1 → M) ↦
                (q.1 (Fin.last t), q.2))
              (((measurable_pi_apply (Fin.last t)).comp measurable_fst).prodMk measurable_snd)) =
          (g.comap (fun q : (Fin (t + 1) → M × M) × M ↦ (q.2, (q.1 (Fin.last t)).2))
            (measurable_snd.prodMk (measurable_snd.comp
              ((measurable_pi_apply (Fin.last t)).comp measurable_fst)))).comap
            e.symm e.symm.measurable := by
        refine Kernel.ext fun q ↦ ?_
        rw [Kernel.comap_apply, Kernel.comap_apply]
        change step ⟨1, hi⟩ (multiTurnState ⟨1, hi⟩ (q.1 (Fin.last t)) q.2) =
          g ((e.symm q).2, ((e.symm q).1 (Fin.last t)).2)
        change (g.comap prodEquivFin2.symm prodEquivFin2.symm.measurable)
            (multiTurnState ⟨1, hi⟩ (q.1 (Fin.last t)) q.2) = _
        rw [Kernel.comap_apply]
        congr 1
      have hmeas_base :
          Measurable (fun ω ↦ ((fun s : Fin (t + 1) ↦ (X s ω, Y s ω)), X (t + 1) ω)) :=
        (measurable_pi_iff.mpr fun s : Fin (t + 1) ↦ (hX s).prodMk (hY s)).prodMk (hX (t + 1))
      have hmeas_pair :
          Measurable
            (fun ω ↦ (((fun s : Fin (t + 1) ↦ (X s ω, Y s ω)), X (t + 1) ω), Y (t + 1) ω)) :=
        hmeas_base.prodMk (hY (t + 1))
      have hprob_base :
          IsProbabilityMeasure
            (P.map (fun ω ↦ ((fun s : Fin (t + 1) ↦ (X s ω, Y s ω)), X (t + 1) ω))) :=
        (Measure.isProbabilityMeasure_map_iff hmeas_base.aemeasurable).mpr hP
      rw [hcomm, ← Measure.map_map (e.measurable.prodMap measurable_id) hmeas_pair, hg t,
        hpref, ← Measure.map_map e.measurable hmeas_base, hker]
      ext s hs
      rw [Measure.map_apply (e.measurable.prodMap measurable_id) hs,
        Measure.compProd_apply hs,
        Measure.compProd_apply (hs.preimage (e.measurable.prodMap measurable_id)),
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e.measurable]
      refine lintegral_congr fun w ↦ ?_
      change g (w.2, (w.1 (Fin.last t)).2) (Prod.mk w ⁻¹' Prod.map (⇑e) id ⁻¹' s) =
        ((g.comap (fun q : (Fin (t + 1) → M × M) × M ↦ (q.2, (q.1 (Fin.last t)).2))
            (measurable_snd.prodMk (measurable_snd.comp
              ((measurable_pi_apply (Fin.last t)).comp measurable_fst)))).comap
            e.symm e.symm.measurable)
          (e w) (Prod.mk (e w) ⁻¹' s)
      rw [Kernel.comap_apply, e.symm_apply_apply, Kernel.comap_apply]
      rfl
  · filter_upwards [hae] with ω hω t
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact (hω t).1
      · exact (hω t).1.symm
      · exact (hij rfl).elim
    · fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · exact (hω t).2
      · exact (not_lt_of_ge (by decide : (0 : Fin 2) ≤ 1) hij).elim
      · exact (lt_irrefl _ hij).elim

end MultiSuperMarkovian

/-! ### Uniform avoidance couplings and marginal faithfulness -/

section SnocHelpers

private def snocHom {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) : Fin (n + 1) → α :=
  Fin.snoc f a

@[simp]
private theorem snocHom_castSucc {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) (i : Fin n) :
    snocHom f a i.castSucc = f i := by
  simp [snocHom]

@[simp]
private theorem snocHom_last {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) :
    snocHom f a (Fin.last n) = a := by
  simp [snocHom]

private theorem castSucc_succ_eq {k : ℕ} (i : Fin k) :
    (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := by
  ext
  rfl

/-- Equivalence splitting `Fin (n + 1) → α` into its `Fin n → α` prefix and last entry `α`. -/
private def finSuccEquivSnoc {α : Type*} (n : ℕ) : (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun f := (fun i ↦ f i.castSucc, f (Fin.last n))
  invFun p := snocHom p.1 p.2
  left_inv f := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  right_inv := fun ⟨g, a⟩ ↦ by ext <;> simp

end SnocHelpers

section UniformAvoidance

variable {M : Type*} [MeasurableSpace M]

/-- A *uniform avoidance coupling* of two Markov chains `κ₁` and `κ₂` on state space `M` is a
stationary Markovian avoidance process `(s, T)` on `M × M` such that at every state `(x, y)` with
positive stationary probability `s {(x, y)} ≠ 0`, the first and second marginals of `T (x, y)`
equal `κ₁ x` and `κ₂ y`, respectively. -/
def IsUniformAvoidanceCoupling (κ₁ κ₂ : Kernel M M) (s : Measure (M × M))
    (T : Kernel (M × M) (M × M)) : Prop :=
  IsMarkovianAvoidanceProcess s T ∧
    ∀ x y : M, s {(x, y)} ≠ 0 →
      (T (x, y)).map Prod.fst = κ₁ x ∧ (T (x, y)).map Prod.snd = κ₂ y

theorem isUniformAvoidanceCoupling_def (κ₁ κ₂ : Kernel M M) (s : Measure (M × M))
    (T : Kernel (M × M) (M × M)) :
    IsUniformAvoidanceCoupling κ₁ κ₂ s T =
      (IsMarkovianAvoidanceProcess s T ∧
        ∀ x y : M, s {(x, y)} ≠ 0 →
          (T (x, y)).map Prod.fst = κ₁ x ∧ (T (x, y)).map Prod.snd = κ₂ y) :=
  by rfl

@[simp]
theorem isUniformAvoidanceCoupling_iff (κ₁ κ₂ : Kernel M M) (s : Measure (M × M))
    (T : Kernel (M × M) (M × M)) :
    IsUniformAvoidanceCoupling κ₁ κ₂ s T ↔
      IsMarkovianAvoidanceProcess s T ∧
        ∀ x y : M, s {(x, y)} ≠ 0 →
          (T (x, y)).map Prod.fst = κ₁ x ∧ (T (x, y)).map Prod.snd = κ₂ y :=
  by rfl

section CountableUniform

variable [Countable M] [MeasurableSingletonClass M]

private theorem measure_preimage_fst_singleton (μ : Measure (M × M)) (x' : M) :
    μ (Prod.fst ⁻¹' {x'}) = ∑' y' : M, μ {(x', y')} := by
  have hm : MeasurableSet ((Prod.fst : M × M → M) ⁻¹' ({x'} : Set M)) :=
    (measurableSet_singleton x').preimage measurable_fst
  rw [← Measure.tsum_indicator_apply_singleton μ _ hm, tsum_prod',
    tsum_eq_single x']
  · refine tsum_congr fun y' ↦ ?_
    simp
  · intro u hu
    simp [hu]

private theorem measure_preimage_snd_singleton (μ : Measure (M × M)) (y' : M) :
    μ (Prod.snd ⁻¹' {y'}) = ∑' x' : M, μ {(x', y')} := by
  have hm : MeasurableSet ((Prod.snd : M × M → M) ⁻¹' ({y'} : Set M)) :=
    (measurableSet_singleton y').preimage measurable_snd
  rw [← Measure.tsum_indicator_apply_singleton μ _ hm, tsum_prod',
    tsum_comm, tsum_eq_single y']
  · refine tsum_congr fun x' ↦ ?_
    simp
  · intro v hv
    simp [hv]

/-- Singleton sum form of the first-marginal condition of `IsUniformAvoidanceCoupling`. -/
theorem IsUniformAvoidanceCoupling.tsum_fst_eq {κ₁ κ₂ : Kernel M M} {s : Measure (M × M)}
    {T : Kernel (M × M) (M × M)}
    (h : IsUniformAvoidanceCoupling κ₁ κ₂ s T) {x y : M} (hxy : s {(x, y)} ≠ 0) (x' : M) :
    ∑' y' : M, T (x, y) {(x', y')} = κ₁ x {x'} := by
  rw [← measure_preimage_fst_singleton,
    ← Measure.map_apply measurable_fst (measurableSet_singleton x'), (h.2 x y hxy).1]

/-- Singleton sum form of the second-marginal condition of `IsUniformAvoidanceCoupling`. -/
theorem IsUniformAvoidanceCoupling.tsum_snd_eq {κ₁ κ₂ : Kernel M M} {s : Measure (M × M)}
    {T : Kernel (M × M) (M × M)}
    (h : IsUniformAvoidanceCoupling κ₁ κ₂ s T) {x y : M} (hxy : s {(x, y)} ≠ 0) (y' : M) :
    ∑' x' : M, T (x, y) {(x', y')} = κ₂ y {y'} := by
  rw [← measure_preimage_snd_singleton,
    ← Measure.map_apply measurable_snd (measurableSet_singleton y'), (h.2 x y hxy).2]

private def pairPathEquiv (n : ℕ) : (Fin n → M) × (Fin n → M) ≃ (Fin n → M × M) where
  toFun pq i := (pq.1 i, pq.2 i)
  invFun r := (fun i ↦ (r i).1, fun i ↦ (r i).2)
  left_inv _ := rfl
  right_inv _ := by ext <;> rfl

/-- Marginal singleton probability of `prefixLaw (markovChainLaw s T) fstCoord (n + 1)` as a sum
over hidden second-coordinate paths `ys : Fin (n + 1) → M`. -/
theorem prefixLaw_fstCoord_singleton (s : Measure (M × M)) (T : Kernel (M × M) (M × M))
    [IsMarkovKernel T] (n : ℕ) (w : Fin (n + 1) → M) :
    prefixLaw (markovChainLaw s T) fstCoord (n + 1) {w} =
      ∑' ys : Fin (n + 1) → M,
        s {(w 0, ys 0)} * ∏ i : Fin n, T (w i.castSucc, ys i.castSucc) {(w i.succ, ys i.succ)} := by
  have hcomp :
      prefixLaw (markovChainLaw s T) fstCoord (n + 1) =
        (prefixLaw (markovChainLaw s T) (fun i (ω : ℕ → M × M) ↦ ω i) (n + 1)).map
          (fun p i ↦ (p i).1) := by
    rw [prefixLaw_def, prefixLaw_def, blockLaw_def, blockLaw_def,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext ω i
    simp
  let A : Set (Fin (n + 1) → M × M) := (fun p : Fin (n + 1) → M × M ↦ fun i ↦ (p i).1) ⁻¹' {w}
  have hm : MeasurableSet A := (measurableSet_singleton w).preimage (by fun_prop)
  rw [hcomp, Measure.map_apply (by fun_prop) (measurableSet_singleton w),
    ← Measure.tsum_indicator_apply_singleton _ A hm,
    ← Equiv.tsum_eq (pairPathEquiv (M := M) (n + 1)), tsum_prod', tsum_eq_single w]
  · refine tsum_congr fun ys ↦ ?_
    have hmem : pairPathEquiv (n + 1) (w, ys) ∈ A := rfl
    rw [Set.indicator_of_mem hmem]
    exact Measure.markovChainLaw_prefixLaw_singleton s T n (fun i ↦ (w i, ys i))
  · intro xs hxs
    refine tsum_eq_zero_iff.mpr fun ys ↦ ?_
    have hnmem : pairPathEquiv (n + 1) (xs, ys) ∉ A := hxs
    exact Set.indicator_of_notMem hnmem _

/-- Marginal singleton probability of `prefixLaw (markovChainLaw s T) sndCoord (n + 1)` as a sum
over hidden first-coordinate paths `xs : Fin (n + 1) → M`. -/
theorem prefixLaw_sndCoord_singleton (s : Measure (M × M)) (T : Kernel (M × M) (M × M))
    [IsMarkovKernel T] (n : ℕ) (w : Fin (n + 1) → M) :
    prefixLaw (markovChainLaw s T) sndCoord (n + 1) {w} =
      ∑' xs : Fin (n + 1) → M,
        s {(xs 0, w 0)} * ∏ i : Fin n, T (xs i.castSucc, w i.castSucc) {(xs i.succ, w i.succ)} := by
  have hcomp :
      prefixLaw (markovChainLaw s T) sndCoord (n + 1) =
        (prefixLaw (markovChainLaw s T) (fun i (ω : ℕ → M × M) ↦ ω i) (n + 1)).map
          (fun p i ↦ (p i).2) := by
    rw [prefixLaw_def, prefixLaw_def, blockLaw_def, blockLaw_def,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext ω i
    simp
  let A : Set (Fin (n + 1) → M × M) := (fun p : Fin (n + 1) → M × M ↦ fun i ↦ (p i).2) ⁻¹' {w}
  have hm : MeasurableSet A := (measurableSet_singleton w).preimage (by fun_prop)
  rw [hcomp, Measure.map_apply (by fun_prop) (measurableSet_singleton w),
    ← Measure.tsum_indicator_apply_singleton _ A hm,
    ← Equiv.tsum_eq (pairPathEquiv (M := M) (n + 1)), tsum_prod',
    tsum_comm, tsum_eq_single w]
  · refine tsum_congr fun xs ↦ ?_
    have hmem : pairPathEquiv (n + 1) (xs, w) ∈ A := rfl
    rw [Set.indicator_of_mem hmem]
    exact Measure.markovChainLaw_prefixLaw_singleton s T n (fun i ↦ (xs i, w i))
  · intro ys hys
    refine tsum_eq_zero_iff.mpr fun xs ↦ ?_
    have hnmem : pairPathEquiv (n + 1) (xs, ys) ∉ A := hys
    exact Set.indicator_of_notMem hnmem _

/-- **Filtering-invariant marginal criterion (first coordinate)**: if `s {(x, y)} = ν {x} * q x y`
with `∑' y, q x y = 1` and `∑' y, q x y * T (x, y) {(x', y')} = κ x {x'} * q x' y'`, then
`fstCoord` under `markovChainLaw s T` has exact path law `markovChainLaw ν κ`. -/
theorem hasLaw_fstCoord_of_filtering {κ : Kernel M M} [IsMarkovKernel κ]
    {s : Measure (M × M)} {T : Kernel (M × M) (M × M)} [IsMarkovKernel T]
    {ν : Measure M} [IsProbabilityMeasure ν] (q : M → M → ℝ≥0∞)
    (h0 : ∀ x y : M, s {(x, y)} = ν {x} * q x y)
    (hnorm : ∀ x : M, ∑' y : M, q x y = 1)
    (hstep : ∀ x x' y' : M, ∑' y : M, q x y * T (x, y) {(x', y')} = κ x {x'} * q x' y') :
    HasLaw (fun ω t ↦ fstCoord t ω) (markovChainLaw ν κ) (markovChainLaw s T) := by
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton ν κ
    (X := fstCoord) (μ := markovChainLaw s T) (fun t ↦ (measurable_fstCoord t).aemeasurable)]
  have hjoint : ∀ (n : ℕ) (w : Fin (n + 1) → M) (y_last : M),
      ∑' ys₀ : Fin n → M,
        s {(w 0, snocHom ys₀ y_last 0)} *
          (∏ i : Fin n,
            T (w i.castSucc, snocHom ys₀ y_last i.castSucc)
              {(w i.succ, snocHom ys₀ y_last i.succ)}) =
        (ν {w 0} * ∏ i : Fin n, κ (w i.castSucc) {w i.succ}) * q (w (Fin.last n)) y_last := by
    intro n
    induction n with
    | zero =>
      intro w y_last
      rw [tsum_fintype, Finset.univ_unique]
      simp [snocHom, Fin.snoc, h0]
    | succ n ih =>
      intro w y_last
      let w' : Fin (n + 1) → M := fun i ↦ w i.castSucc
      rw [← Equiv.tsum_eq (finSuccEquivSnoc (α := M) n).symm, tsum_prod']
      have hsplit : ∀ (ys₀ : Fin n → M) (y_mid : M),
          s {(w 0, snocHom (snocHom ys₀ y_mid) y_last 0)} *
            (∏ i : Fin (n + 1),
              T (w i.castSucc, snocHom (snocHom ys₀ y_mid) y_last i.castSucc)
                {(w i.succ, snocHom (snocHom ys₀ y_mid) y_last i.succ)}) =
          (s {(w' 0, snocHom ys₀ y_mid 0)} *
            ∏ i : Fin n,
              T (w' i.castSucc, snocHom ys₀ y_mid i.castSucc)
                {(w' i.succ, snocHom ys₀ y_mid i.succ)}) *
            T (w (Fin.castSucc (Fin.last n)), y_mid) {(w (Fin.last (n + 1)), y_last)} := by
        intro ys₀ y_mid
        rw [Fin.prod_univ_castSucc, ← mul_assoc]
        congr 1
        · congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [castSucc_succ_eq, snocHom_castSucc, w']
        · simp [Fin.succ_last]
      simp_rw [finSuccEquivSnoc, Equiv.coe_fn_symm_mk, hsplit]
      rw [tsum_comm]
      have hrow : ∀ y_mid : M,
          (∑' ys₀ : Fin n → M,
            (s {(w' 0, snocHom ys₀ y_mid 0)} *
              ∏ i : Fin n,
                T (w' i.castSucc, snocHom ys₀ y_mid i.castSucc)
                  {(w' i.succ, snocHom ys₀ y_mid i.succ)}) *
              T (w (Fin.castSucc (Fin.last n)), y_mid) {(w (Fin.last (n + 1)), y_last)}) =
          (ν {w' 0} * ∏ i : Fin n, κ (w' i.castSucc) {w' i.succ}) *
            (q (w' (Fin.last n)) y_mid *
              T (w (Fin.castSucc (Fin.last n)), y_mid) {(w (Fin.last (n + 1)), y_last)}) := by
        intro y_mid
        rw [ENNReal.tsum_mul_right, ih w' y_mid, mul_assoc]
      simp_rw [hrow]
      rw [ENNReal.tsum_mul_left]
      have hw'_last : w' (Fin.last n) = w (Fin.castSucc (Fin.last n)) := rfl
      rw [hw'_last, hstep, Fin.prod_univ_castSucc]
      simp only [w', castSucc_succ_eq, Fin.succ_last, Fin.castSucc_zero, mul_assoc]
  intro n w
  rw [prefixLaw_fstCoord_singleton, ← Equiv.tsum_eq (finSuccEquivSnoc (α := M) n).symm,
    tsum_prod', tsum_comm]
  simp_rw [finSuccEquivSnoc, Equiv.coe_fn_symm_mk, hjoint n w]
  rw [ENNReal.tsum_mul_left, hnorm, mul_one]

/-- **Filtering-invariant marginal criterion (second coordinate)**: if `s {(x, y)} = ν {y} * q y x`
with `∑' x, q y x = 1` and `∑' x, q y x * T (x, y) {(x', y')} = κ y {y'} * q y' x'`, then
`sndCoord` under `markovChainLaw s T` has exact path law `markovChainLaw ν κ`. -/
theorem hasLaw_sndCoord_of_filtering {κ : Kernel M M} [IsMarkovKernel κ]
    {s : Measure (M × M)} {T : Kernel (M × M) (M × M)} [IsMarkovKernel T]
    {ν : Measure M} [IsProbabilityMeasure ν] (q : M → M → ℝ≥0∞)
    (h0 : ∀ x y : M, s {(x, y)} = ν {y} * q y x)
    (hnorm : ∀ y : M, ∑' x : M, q y x = 1)
    (hstep : ∀ y x' y' : M, ∑' x : M, q y x * T (x, y) {(x', y')} = κ y {y'} * q y' x') :
    HasLaw (fun ω t ↦ sndCoord t ω) (markovChainLaw ν κ) (markovChainLaw s T) := by
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton ν κ
    (X := sndCoord) (μ := markovChainLaw s T) (fun t ↦ (measurable_sndCoord t).aemeasurable)]
  have hjoint : ∀ (n : ℕ) (w : Fin (n + 1) → M) (x_last : M),
      ∑' xs₀ : Fin n → M,
        s {(snocHom xs₀ x_last 0, w 0)} *
          (∏ i : Fin n,
            T (snocHom xs₀ x_last i.castSucc, w i.castSucc)
              {(snocHom xs₀ x_last i.succ, w i.succ)}) =
        (ν {w 0} * ∏ i : Fin n, κ (w i.castSucc) {w i.succ}) * q (w (Fin.last n)) x_last := by
    intro n
    induction n with
    | zero =>
      intro w x_last
      rw [tsum_fintype, Finset.univ_unique]
      simp [snocHom, Fin.snoc, h0]
    | succ n ih =>
      intro w x_last
      let w' : Fin (n + 1) → M := fun i ↦ w i.castSucc
      rw [← Equiv.tsum_eq (finSuccEquivSnoc (α := M) n).symm, tsum_prod']
      have hsplit : ∀ (xs₀ : Fin n → M) (x_mid : M),
          s {(snocHom (snocHom xs₀ x_mid) x_last 0, w 0)} *
            (∏ i : Fin (n + 1),
              T (snocHom (snocHom xs₀ x_mid) x_last i.castSucc, w i.castSucc)
                {(snocHom (snocHom xs₀ x_mid) x_last i.succ, w i.succ)}) =
          (s {(snocHom xs₀ x_mid 0, w' 0)} *
            ∏ i : Fin n,
              T (snocHom xs₀ x_mid i.castSucc, w' i.castSucc)
                {(snocHom xs₀ x_mid i.succ, w' i.succ)}) *
            T (x_mid, w (Fin.castSucc (Fin.last n))) {(x_last, w (Fin.last (n + 1)))} := by
        intro xs₀ x_mid
        rw [Fin.prod_univ_castSucc, ← mul_assoc]
        congr 1
        · congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [castSucc_succ_eq, snocHom_castSucc, w']
        · simp [Fin.succ_last]
      simp_rw [finSuccEquivSnoc, Equiv.coe_fn_symm_mk, hsplit]
      rw [tsum_comm]
      have hrow : ∀ x_mid : M,
          (∑' xs₀ : Fin n → M,
            (s {(snocHom xs₀ x_mid 0, w' 0)} *
              ∏ i : Fin n,
                T (snocHom xs₀ x_mid i.castSucc, w' i.castSucc)
                  {(snocHom xs₀ x_mid i.succ, w' i.succ)}) *
              T (x_mid, w (Fin.castSucc (Fin.last n))) {(x_last, w (Fin.last (n + 1)))}) =
          (ν {w' 0} * ∏ i : Fin n, κ (w' i.castSucc) {w' i.succ}) *
            (q (w' (Fin.last n)) x_mid *
              T (x_mid, w (Fin.castSucc (Fin.last n))) {(x_last, w (Fin.last (n + 1)))}) := by
        intro x_mid
        rw [ENNReal.tsum_mul_right, ih w' x_mid, mul_assoc]
      simp_rw [hrow]
      rw [ENNReal.tsum_mul_left]
      have hw'_last : w' (Fin.last n) = w (Fin.castSucc (Fin.last n)) := rfl
      rw [hw'_last, hstep, Fin.prod_univ_castSucc]
      simp only [w', castSucc_succ_eq, Fin.succ_last, Fin.castSucc_zero, mul_assoc]
  intro n w
  rw [prefixLaw_sndCoord_singleton, ← Equiv.tsum_eq (finSuccEquivSnoc (α := M) n).symm,
    tsum_prod', tsum_comm]
  simp_rw [finSuccEquivSnoc, Equiv.coe_fn_symm_mk, hjoint n w]
  rw [ENNReal.tsum_mul_left, hnorm, mul_one]

/-- In any stationary Markovian avoidance process, a finite path `(w i, ys i)` of positive
trajectory mass reaches `(w (Fin.last n), ys (Fin.last n))` with positive stationary mass. -/
private theorem measure_last_ne_zero_of_path_ne_zero
    {s : Measure (M × M)} {T : Kernel (M × M) (M × M)}
    (h : IsMarkovianAvoidanceProcess s T) :
    ∀ (n : ℕ) (p : Fin (n + 1) → M × M),
      s {p 0} * (∏ i : Fin n, T (p i.castSucc) {p i.succ}) ≠ 0 →
        s {p (Fin.last n)} ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    simpa using hp
  | succ n ih =>
    intro p hp
    rw [Fin.prod_univ_castSucc, ← mul_assoc, mul_ne_zero_iff] at hp
    have hprev := ih (fun i ↦ p i.castSucc) hp.1
    exact h.measure_singleton_ne_zero_of_step hprev hp.2

/-- **Any uniform avoidance coupling is a Markovian avoidance coupling** (and hence an avoidance
coupling): the uniform one-step marginal identities on states of positive stationary mass imply
that both coordinate trajectories `fstCoord` and `sndCoord` have exact Markov chain path laws for
`κ₁` and `κ₂`. -/
theorem IsUniformAvoidanceCoupling.isMarkovianAvoidanceCoupling
    {κ₁ κ₂ : Kernel M M} {s : Measure (M × M)} {T : Kernel (M × M) (M × M)}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel T]
    (h : IsUniformAvoidanceCoupling κ₁ κ₂ s T) :
    IsMarkovianAvoidanceCoupling κ₁ κ₂ s T := by
  have hsprob : IsProbabilityMeasure s := ((isMarkovianAvoidanceProcess_iff s T).mp h.1).1
  have hPprob : IsProbabilityMeasure (markovChainLaw s T) := inferInstance
  let e0 : M ≃ (Fin 1 → M) :=
    ⟨fun x _ ↦ x, fun f ↦ f 0, fun _ ↦ rfl, fun f ↦ by ext i; fin_cases i; rfl⟩
  rw [isMarkovianAvoidanceCoupling_iff, isCouplingOfKernels_iff]
  refine ⟨h.1, hPprob, ?_, ?_⟩
  · rw [isMarkovChainWithKernel_iff, markovChainLaw_map_fstCoord_zero]
    have hfstprob : IsProbabilityMeasure (s.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hsprob
    refine ⟨measurable_fstCoord, ?_⟩
    rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton (s.map Prod.fst) κ₁
      (X := fstCoord) (μ := markovChainLaw s T) (fun t ↦ (measurable_fstCoord t).aemeasurable)]
    intro n w
    rw [prefixLaw_fstCoord_singleton]
    induction n with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [← Equiv.tsum_eq e0, Measure.map_apply measurable_fst (measurableSet_singleton _),
        measure_preimage_fst_singleton]
      refine tsum_congr fun y ↦ ?_
      simp [e0]
    | succ n ih =>
      let w' : Fin (n + 1) → M := fun i ↦ w i.castSucc
      rw [← Equiv.tsum_eq (finSuccEquivSnoc (α := M) (n + 1)).symm, tsum_prod']
      have hterm : ∀ ys₀ : Fin (n + 1) → M,
          (∑' y_last : M,
            s {(w 0, snocHom ys₀ y_last 0)} *
              ∏ i : Fin (n + 1),
                T (w i.castSucc, snocHom ys₀ y_last i.castSucc)
                  {(w i.succ, snocHom ys₀ y_last i.succ)}) =
          (s {(w' 0, ys₀ 0)} *
            ∏ i : Fin n, T (w' i.castSucc, ys₀ i.castSucc) {(w' i.succ, ys₀ i.succ)}) *
            κ₁ (w (Fin.castSucc (Fin.last n))) {w (Fin.last (n + 1))} := by
        intro ys₀
        have hsplit : ∀ y_last : M,
            s {(w 0, snocHom ys₀ y_last 0)} *
              (∏ i : Fin (n + 1),
                T (w i.castSucc, snocHom ys₀ y_last i.castSucc)
                  {(w i.succ, snocHom ys₀ y_last i.succ)}) =
            (s {(w' 0, ys₀ 0)} *
              ∏ i : Fin n, T (w' i.castSucc, ys₀ i.castSucc) {(w' i.succ, ys₀ i.succ)}) *
              T (w (Fin.castSucc (Fin.last n)), ys₀ (Fin.last n))
                {(w (Fin.last (n + 1)), y_last)} := by
          intro y_last
          rw [Fin.prod_univ_castSucc, ← mul_assoc]
          congr 1
          · congr 1
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp only [castSucc_succ_eq, snocHom_castSucc, w']
          · simp [Fin.succ_last]
        simp_rw [hsplit]
        rw [ENNReal.tsum_mul_left]
        set pref := s {(w' 0, ys₀ 0)} *
          ∏ i : Fin n, T (w' i.castSucc, ys₀ i.castSucc) {(w' i.succ, ys₀ i.succ)}
        by_cases hpref : pref = 0
        · simp [hpref]
        · have hlast_pos : s {(w' (Fin.last n), ys₀ (Fin.last n))} ≠ 0 :=
            measure_last_ne_zero_of_path_ne_zero h.1 n (fun i ↦ (w' i, ys₀ i)) hpref
          rw [h.tsum_fst_eq hlast_pos]
      simp_rw [finSuccEquivSnoc, Equiv.coe_fn_symm_mk, hterm]
      rw [ENNReal.tsum_mul_right, ih w', Fin.prod_univ_castSucc]
      simp only [w', castSucc_succ_eq, Fin.succ_last, Fin.castSucc_zero, mul_assoc]
  · rw [isMarkovChainWithKernel_iff, markovChainLaw_map_sndCoord_zero]
    have hsndprob : IsProbabilityMeasure (s.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hsprob
    refine ⟨measurable_sndCoord, ?_⟩
    rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton (s.map Prod.snd) κ₂
      (X := sndCoord) (μ := markovChainLaw s T) (fun t ↦ (measurable_sndCoord t).aemeasurable)]
    intro n w
    rw [prefixLaw_sndCoord_singleton]
    induction n with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [← Equiv.tsum_eq e0, Measure.map_apply measurable_snd (measurableSet_singleton _),
        measure_preimage_snd_singleton]
      refine tsum_congr fun x ↦ ?_
      simp [e0]
    | succ n ih =>
      let w' : Fin (n + 1) → M := fun i ↦ w i.castSucc
      rw [← Equiv.tsum_eq (finSuccEquivSnoc (α := M) (n + 1)).symm, tsum_prod']
      have hterm : ∀ xs₀ : Fin (n + 1) → M,
          (∑' x_last : M,
            s {(snocHom xs₀ x_last 0, w 0)} *
              ∏ i : Fin (n + 1),
                T (snocHom xs₀ x_last i.castSucc, w i.castSucc)
                  {(snocHom xs₀ x_last i.succ, w i.succ)}) =
          (s {(xs₀ 0, w' 0)} *
            ∏ i : Fin n, T (xs₀ i.castSucc, w' i.castSucc) {(xs₀ i.succ, w' i.succ)}) *
            κ₂ (w (Fin.castSucc (Fin.last n))) {w (Fin.last (n + 1))} := by
        intro xs₀
        have hsplit : ∀ x_last : M,
            s {(snocHom xs₀ x_last 0, w 0)} *
              (∏ i : Fin (n + 1),
                T (snocHom xs₀ x_last i.castSucc, w i.castSucc)
                  {(snocHom xs₀ x_last i.succ, w i.succ)}) =
            (s {(xs₀ 0, w' 0)} *
              ∏ i : Fin n, T (xs₀ i.castSucc, w' i.castSucc) {(xs₀ i.succ, w' i.succ)}) *
              T (xs₀ (Fin.last n), w (Fin.castSucc (Fin.last n)))
                {(x_last, w (Fin.last (n + 1)))} := by
          intro x_last
          rw [Fin.prod_univ_castSucc, ← mul_assoc]
          congr 1
          · congr 1
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp only [castSucc_succ_eq, snocHom_castSucc, w']
          · simp [Fin.succ_last]
        simp_rw [hsplit]
        rw [ENNReal.tsum_mul_left]
        set pref := s {(xs₀ 0, w' 0)} *
          ∏ i : Fin n, T (xs₀ i.castSucc, w' i.castSucc) {(xs₀ i.succ, w' i.succ)}
        by_cases hpref : pref = 0
        · simp [hpref]
        · have hlast_pos : s {(xs₀ (Fin.last n), w' (Fin.last n))} ≠ 0 :=
            measure_last_ne_zero_of_path_ne_zero h.1 n (fun i ↦ (xs₀ i, w' i)) hpref
          rw [h.tsum_snd_eq hlast_pos]
      simp_rw [finSuccEquivSnoc, Equiv.coe_fn_symm_mk, hterm]
      rw [ENNReal.tsum_mul_right, ih w', Fin.prod_univ_castSucc]
      simp only [w', castSucc_succ_eq, Fin.succ_last, Fin.castSucc_zero, mul_assoc]

/-- **Any uniform avoidance coupling is an avoidance coupling** on canonical trajectory space
`ℕ → M × M` under `markovChainLaw s T`. -/
theorem IsUniformAvoidanceCoupling.isAvoidanceCoupling
    {κ₁ κ₂ : Kernel M M} {s : Measure (M × M)} {T : Kernel (M × M) (M × M)}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel T]
    (h : IsUniformAvoidanceCoupling κ₁ κ₂ s T) :
    IsAvoidanceCoupling (markovChainLaw s T) κ₁ κ₂ fstCoord sndCoord :=
  h.isMarkovianAvoidanceCoupling.isAvoidanceCoupling

end CountableUniform

end UniformAvoidance

end Papers.arxiv_1610_03418
