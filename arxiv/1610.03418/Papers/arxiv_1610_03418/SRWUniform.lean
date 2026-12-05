module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa J. Infeld, "Uniform Avoidance Coupling
   of Simple Random Walks", arXiv:1610.03418, https://arxiv.org/abs/1610.03418. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.MarkovChain.BlockChernoff
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Papers.arxiv_1610_03418.UniformCoupling
public import TauCeti.Probability.Kernel.ClosedClass.Invariance

/-!
# Uniform Avoidance Couplings of Simple Random Walks and Minimum Entropy

This module specializes uniform, Markovian, and super-Markovian avoidance couplings to simple
random walks (`SimpleGraph.srwKernel`) on finite graphs, following Sections 4.2 and 8.2 of
Ewa J. Infeld, *Uniform Avoidance Coupling of Simple Random Walks* (`arXiv:1610.03418v1`). It
establishes non-adjacency of stationary support states, impossibility on complete graphs
(Remark 4.6), the Shannon entropy lower bound `max (log d(x), log d(y))` and minimum-entropy
uniform avoidance couplings, and stationary measure constructors from closed sets of non-adjacent
vertex pairs.

## Main declarations

* `Papers.arxiv_1610_03418.IsSRWAvoidanceCoupling`,
  `Papers.arxiv_1610_03418.IsSRWMarkovianAvoidanceCoupling`,
  `Papers.arxiv_1610_03418.IsSRWSuperMarkovianAvoidanceCoupling`,
  `Papers.arxiv_1610_03418.IsSRWMultiSuperMarkovianAvoidanceCoupling`,
  `Papers.arxiv_1610_03418.IsSRWStationarySuperMarkovianAvoidanceCoupling`,
  `Papers.arxiv_1610_03418.IsUniformSRWAvoidanceCoupling`,
  `Papers.arxiv_1610_03418.AdmitsUniformSRWAvoidanceCoupling`: specializations to simple random
  walks on `SimpleGraph`.
* `Papers.arxiv_1610_03418.IsUniformSRWAvoidanceCoupling.not_adj_of_measure_ne_zero`,
  `Papers.arxiv_1610_03418.not_admitsUniformSRWAvoidanceCoupling_top`: support non-adjacency and
  complete-graph impossibility.
* `Papers.arxiv_1610_03418.shannonEntropyReal_srwKernel`,
  `Papers.arxiv_1610_03418.IsUniformSRWAvoidanceCoupling.log_degree_le_shannonEntropyReal`,
  `Papers.arxiv_1610_03418.IsMinEntropyUniformSRWAvoidanceCoupling`,
  `Papers.arxiv_1610_03418.AdmitsMinEntropyUniformSRWAvoidanceCoupling`: transition Shannon
  entropy lower bound and minimum-entropy uniform avoidance couplings.
* `Papers.arxiv_1610_03418.exists_invariant_prob_of_closedSet`,
  `Papers.arxiv_1610_03418.exists_isUniformSRWAvoidanceCoupling_of_closedSet`: invariant
  probability constructors on nonempty closed subsets of finite state spaces.

## Source correspondence

* `uac2.tex:326-329` (Definition 3.1): `IsSRWSuperMarkovianAvoidanceCoupling`,
  `IsSRWMultiSuperMarkovianAvoidanceCoupling`, `IsSRWStationarySuperMarkovianAvoidanceCoupling`.
* `uac2.tex:437-439` (Definition 4.3): `IsUniformSRWAvoidanceCoupling`,
  `AdmitsUniformSRWAvoidanceCoupling`.
* `uac2.tex:445`, `uac2.tex:474-476` (Remark 4.6):
  `IsUniformSRWAvoidanceCoupling.not_adj_of_measure_ne_zero`,
  `not_admitsUniformSRWAvoidanceCoupling_top`.
* `uac2.tex:721`, `uac2.tex:772-774`: `IsMinEntropyUniformSRWAvoidanceCoupling`,
  `AdmitsMinEntropyUniformSRWAvoidanceCoupling`,
  `IsUniformSRWAvoidanceCoupling.log_degree_le_shannonEntropyReal`.
-/

public section

namespace Papers.arxiv_1610_03418

open MeasureTheory ProbabilityTheory TauCeti.Probability InformationTheory
open scoped ENNReal

section SimpleRandomWalk

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Avoidance coupling of two simple random walks on a finite graph `G` with positive degrees. -/
def IsSRWAvoidanceCoupling {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    (P : Measure Ω) (X Y : ℕ → Ω → V) : Prop :=
  IsAvoidanceCoupling P (G.srwKernel hdeg) (G.srwKernel hdeg) X Y

theorem isSRWAvoidanceCoupling_def {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    (P : Measure Ω) (X Y : ℕ → Ω → V) :
    IsSRWAvoidanceCoupling G hdeg P X Y =
      IsAvoidanceCoupling P (G.srwKernel hdeg) (G.srwKernel hdeg) X Y :=
  by rfl

@[simp]
theorem isSRWAvoidanceCoupling_iff {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    (P : Measure Ω) (X Y : ℕ → Ω → V) :
    IsSRWAvoidanceCoupling G hdeg P X Y ↔
      IsAvoidanceCoupling P (G.srwKernel hdeg) (G.srwKernel hdeg) X Y :=
  by rfl

/-- Stationary Markovian avoidance coupling of two simple random walks on `G`. -/
def IsSRWMarkovianAvoidanceCoupling (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (T : Kernel (V × V) (V × V)) [IsMarkovKernel T] : Prop :=
  IsMarkovianAvoidanceCoupling (G.srwKernel hdeg) (G.srwKernel hdeg) s T

theorem isSRWMarkovianAvoidanceCoupling_def (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (T : Kernel (V × V) (V × V)) [IsMarkovKernel T] :
    IsSRWMarkovianAvoidanceCoupling G hdeg s T =
      IsMarkovianAvoidanceCoupling (G.srwKernel hdeg) (G.srwKernel hdeg) s T :=
  by rfl

@[simp]
theorem isSRWMarkovianAvoidanceCoupling_iff (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (T : Kernel (V × V) (V × V)) [IsMarkovKernel T] :
    IsSRWMarkovianAvoidanceCoupling G hdeg s T ↔
      IsMarkovianAvoidanceCoupling (G.srwKernel hdeg) (G.srwKernel hdeg) s T :=
  by rfl

/-- Super-Markovian avoidance coupling of two simple random walks on `G`. -/
def IsSRWSuperMarkovianAvoidanceCoupling {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    (P : Measure Ω) (f g : Kernel (V × V) V)
    (X Y : ℕ → Ω → V) : Prop :=
  IsSuperMarkovianAvoidanceCoupling P (G.srwKernel hdeg) (G.srwKernel hdeg) f g X Y

theorem isSRWSuperMarkovianAvoidanceCoupling_def {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    (P : Measure Ω) (f g : Kernel (V × V) V)
    (X Y : ℕ → Ω → V) :
    IsSRWSuperMarkovianAvoidanceCoupling G hdeg P f g X Y =
      IsSuperMarkovianAvoidanceCoupling P (G.srwKernel hdeg) (G.srwKernel hdeg) f g X Y :=
  by rfl

@[simp]
theorem isSRWSuperMarkovianAvoidanceCoupling_iff {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    (P : Measure Ω) (f g : Kernel (V × V) V)
    (X Y : ℕ → Ω → V) :
    IsSRWSuperMarkovianAvoidanceCoupling G hdeg P f g X Y ↔
      IsSuperMarkovianAvoidanceCoupling P (G.srwKernel hdeg) (G.srwKernel hdeg) f g X Y :=
  by rfl

/-- Super-Markovian avoidance coupling of `k` simple random walks on `G` (Definition 3.1,
`k`-walk extension). -/
def IsSRWMultiSuperMarkovianAvoidanceCoupling {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    (P : Measure Ω) (step : Fin k → Kernel (Fin k → V) V)
    (X : Fin k → ℕ → Ω → V) : Prop :=
  IsMultiSuperMarkovianAvoidanceCoupling P (fun _ : Fin k ↦ G.srwKernel hdeg) step X

theorem isSRWMultiSuperMarkovianAvoidanceCoupling_def {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    (P : Measure Ω) (step : Fin k → Kernel (Fin k → V) V)
    (X : Fin k → ℕ → Ω → V) :
    IsSRWMultiSuperMarkovianAvoidanceCoupling G hdeg P step X =
      IsMultiSuperMarkovianAvoidanceCoupling P (fun _ : Fin k ↦ G.srwKernel hdeg) step X :=
  by rfl

@[simp]
theorem isSRWMultiSuperMarkovianAvoidanceCoupling_iff {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    (P : Measure Ω) (step : Fin k → Kernel (Fin k → V) V)
    (X : Fin k → ℕ → Ω → V) :
    IsSRWMultiSuperMarkovianAvoidanceCoupling G hdeg P step X ↔
      IsMultiSuperMarkovianAvoidanceCoupling P (fun _ : Fin k ↦ G.srwKernel hdeg) step X :=
  by rfl

/-- Every `k`-walk super-Markovian avoidance coupling of simple random walks is a `k`-walk
avoidance coupling of simple random walks. -/
theorem IsSRWMultiSuperMarkovianAvoidanceCoupling.isMultiAvoidanceCoupling
    {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} [G.LocallyFinite] {hdeg : ∀ v, 0 < G.degree v}
    {P : Measure Ω} {step : Fin k → Kernel (Fin k → V) V}
    {X : Fin k → ℕ → Ω → V}
    (h : IsSRWMultiSuperMarkovianAvoidanceCoupling G hdeg P step X) :
    IsMultiAvoidanceCoupling P (fun _ : Fin k ↦ G.srwKernel hdeg) X :=
  IsMultiSuperMarkovianAvoidanceCoupling.isMultiAvoidanceCoupling h

/-- Any `2`-walk super-Markovian avoidance coupling of simple random walks induces a `k = 2`
`IsSRWMultiSuperMarkovianAvoidanceCoupling`. -/
theorem IsSRWSuperMarkovianAvoidanceCoupling.isSRWMultiSuperMarkovianAvoidanceCoupling
    {Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} [G.LocallyFinite] {hdeg : ∀ v, 0 < G.degree v}
    {P : Measure Ω} {f g : Kernel (V × V) V} [IsMarkovKernel f] [IsMarkovKernel g]
    {X Y : ℕ → Ω → V}
    (h : IsSRWSuperMarkovianAvoidanceCoupling G hdeg P f g X Y) :
    IsSRWMultiSuperMarkovianAvoidanceCoupling G hdeg P
      ![f.comap prodEquivFin2.symm prodEquivFin2.symm.measurable,
        g.comap prodEquivFin2.symm prodEquivFin2.symm.measurable] ![X, Y] := by
  have hm := IsSuperMarkovianAvoidanceCoupling.isMultiSuperMarkovianAvoidanceCoupling h
  rw [isSRWMultiSuperMarkovianAvoidanceCoupling_iff, isMultiSuperMarkovianAvoidanceCoupling_iff]
  rw [isMultiSuperMarkovianAvoidanceCoupling_iff] at hm
  have hκ : ![G.srwKernel hdeg, G.srwKernel hdeg] = fun _ : Fin 2 ↦ G.srwKernel hdeg := by
    funext i; fin_cases i <;> rfl
  simpa only [hκ] using hm

/-- Stationary super-Markovian avoidance coupling of two simple random walks on `G`. -/
def IsSRWStationarySuperMarkovianAvoidanceCoupling (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (f g : Kernel (V × V) V) [IsMarkovKernel f] [IsMarkovKernel g] : Prop :=
  IsStationarySuperMarkovianAvoidanceCoupling (G.srwKernel hdeg) (G.srwKernel hdeg) s f g

@[simp]
theorem isSRWStationarySuperMarkovianAvoidanceCoupling_iff (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (f g : Kernel (V × V) V) [IsMarkovKernel f] [IsMarkovKernel g] :
    IsSRWStationarySuperMarkovianAvoidanceCoupling G hdeg s f g ↔
      IsStationarySuperMarkovianAvoidanceCoupling (G.srwKernel hdeg) (G.srwKernel hdeg) s f g :=
  by rfl

/-- *Uniform avoidance coupling of two simple random walks* on `G`: a stationary Markovian
avoidance process `(s, T)` on `V × V` such that from every state `(x, y)` of positive stationary
probability, `X` moves to each neighbor of `x` with probability `(G.degree x)⁻¹` and `Y` moves to
each neighbor of `y` with probability `(G.degree y)⁻¹`. -/
def IsUniformSRWAvoidanceCoupling (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (T : Kernel (V × V) (V × V)) : Prop :=
  IsUniformAvoidanceCoupling (G.srwKernel hdeg) (G.srwKernel hdeg) s T

theorem isUniformSRWAvoidanceCoupling_def (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (T : Kernel (V × V) (V × V)) :
    IsUniformSRWAvoidanceCoupling G hdeg s T =
      IsUniformAvoidanceCoupling (G.srwKernel hdeg) (G.srwKernel hdeg) s T :=
  by rfl

@[simp]
theorem isUniformSRWAvoidanceCoupling_iff (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (T : Kernel (V × V) (V × V)) :
    IsUniformSRWAvoidanceCoupling G hdeg s T ↔
      IsUniformAvoidanceCoupling (G.srwKernel hdeg) (G.srwKernel hdeg) s T :=
  by rfl

/-- A finite graph `G` *admits a uniform avoidance coupling* of two simple random walks if every
vertex has positive degree and there exist a stationary distribution `s` and Markov transition
kernel `T` on `V × V` forming a uniform avoidance coupling of `G.srwKernel`. -/
def AdmitsUniformSRWAvoidanceCoupling (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∃ (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (T : Kernel (V × V) (V × V)) (_ : IsMarkovKernel T),
    IsUniformSRWAvoidanceCoupling G hdeg s T

theorem admitsUniformSRWAvoidanceCoupling_def (G : SimpleGraph V) [G.LocallyFinite] :
    AdmitsUniformSRWAvoidanceCoupling G =
      ∃ (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
        (T : Kernel (V × V) (V × V)) (_ : IsMarkovKernel T),
        IsUniformSRWAvoidanceCoupling G hdeg s T :=
  by rfl

@[simp]
theorem admitsUniformSRWAvoidanceCoupling_iff (G : SimpleGraph V) [G.LocallyFinite] :
    AdmitsUniformSRWAvoidanceCoupling G ↔
      ∃ (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
        (T : Kernel (V × V) (V × V)) (_ : IsMarkovKernel T),
        IsUniformSRWAvoidanceCoupling G hdeg s T :=
  by rfl

/-- Every uniform avoidance coupling of simple random walks is a stationary Markovian avoidance
process. -/
theorem IsUniformSRWAvoidanceCoupling.isMarkovianAvoidanceProcess
    {G : SimpleGraph V} [G.LocallyFinite] {hdeg : ∀ v, 0 < G.degree v}
    {s : Measure (V × V)} {T : Kernel (V × V) (V × V)}
    (h : IsUniformSRWAvoidanceCoupling G hdeg s T) :
    IsMarkovianAvoidanceProcess s T :=
  ((isUniformAvoidanceCoupling_iff _ _ s T).mp h).1

/-- Every uniform avoidance coupling of simple random walks is a Markovian avoidance coupling of
simple random walks. -/
theorem IsUniformSRWAvoidanceCoupling.isSRWMarkovianAvoidanceCoupling
    {G : SimpleGraph V} [G.LocallyFinite] {hdeg : ∀ v, 0 < G.degree v}
    {s : Measure (V × V)} {T : Kernel (V × V) (V × V)} [IsMarkovKernel T]
    (h : IsUniformSRWAvoidanceCoupling G hdeg s T) :
    IsSRWMarkovianAvoidanceCoupling G hdeg s T :=
  IsUniformAvoidanceCoupling.isMarkovianAvoidanceCoupling h

/-- Every uniform avoidance coupling of simple random walks induces a canonical avoidance coupling
of simple random walks on `ℕ → V × V`. -/
theorem IsUniformSRWAvoidanceCoupling.isSRWAvoidanceCoupling
    {G : SimpleGraph V} [G.LocallyFinite] {hdeg : ∀ v, 0 < G.degree v}
    {s : Measure (V × V)} {T : Kernel (V × V) (V × V)} [IsMarkovKernel T]
    (h : IsUniformSRWAvoidanceCoupling G hdeg s T) :
    IsSRWAvoidanceCoupling G hdeg (markovChainLaw s T) fstCoord sndCoord :=
  IsUniformAvoidanceCoupling.isAvoidanceCoupling h

/-- In any uniform avoidance coupling of simple random walks, states of positive stationary mass
have distinct coordinates. -/
theorem IsUniformSRWAvoidanceCoupling.ne_of_measure_ne_zero
    {G : SimpleGraph V} [G.LocallyFinite] {hdeg : ∀ v, 0 < G.degree v}
    {s : Measure (V × V)} {T : Kernel (V × V) (V × V)}
    (h : IsUniformSRWAvoidanceCoupling G hdeg s T) {x y : V} (hxy : s {(x, y)} ≠ 0) :
    x ≠ y := by
  rintro rfl
  exact hxy (((isMarkovianAvoidanceProcess_iff s T).mp h.isMarkovianAvoidanceProcess).2.2.1 x)

/-- In any uniform avoidance coupling of simple random walks, states of positive stationary mass
are non-adjacent (`¬ G.Adj x y`), because otherwise the first token would have positive marginal
probability `(G.degree x)⁻¹` of stepping onto `y`. -/
theorem IsUniformSRWAvoidanceCoupling.not_adj_of_measure_ne_zero
    {G : SimpleGraph V} [G.LocallyFinite] {hdeg : ∀ v, 0 < G.degree v}
    {s : Measure (V × V)} {T : Kernel (V × V) (V × V)}
    (h : IsUniformSRWAvoidanceCoupling G hdeg s T) {x y : V} (hxy : s {(x, y)} ≠ 0) :
    ¬ G.Adj x y := by
  intro hadj
  have hsum : ∑' y' : V, T (x, y) {(y, y')} = ((G.degree x : ℝ≥0∞))⁻¹ := by
    rw [IsUniformAvoidanceCoupling.tsum_fst_eq h hxy y,
      G.srwKernel_apply_singleton_of_adj hdeg hadj]
  have hproc := (isMarkovianAvoidanceProcess_iff s T).mp h.isMarkovianAvoidanceProcess
  have hzero : ∑' y' : V, T (x, y) {(y, y')} = 0 := by
    simp [hproc.2.2.2 x y _ hxy]
  rw [hzero] at hsum
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _) hsum.symm

/-- In any uniform avoidance coupling of simple random walks, positive transitions from a state of
positive stationary mass move both coordinates along edges of `G` into non-adjacent distinct
states. -/
theorem IsUniformSRWAvoidanceCoupling.adj_and_not_adj_of_step
    {G : SimpleGraph V} [G.LocallyFinite] {hdeg : ∀ v, 0 < G.degree v}
    {s : Measure (V × V)} {T : Kernel (V × V) (V × V)}
    (h : IsUniformSRWAvoidanceCoupling G hdeg s T) {x y x' y' : V}
    (hxy : s {(x, y)} ≠ 0) (ht : T (x, y) {(x', y')} ≠ 0) :
    G.Adj x x' ∧ G.Adj y y' ∧ x' ≠ y' ∧ ¬ G.Adj x' y' := by
  have hs' : s {(x', y')} ≠ 0 :=
    h.isMarkovianAvoidanceProcess.measure_singleton_ne_zero_of_step hxy ht
  have hxadj : G.Adj x x' := by
    by_contra hnadj
    have hsum := IsUniformAvoidanceCoupling.tsum_fst_eq h hxy x'
    rw [G.srwKernel_apply_singleton_of_not_adj hdeg hnadj] at hsum
    have hle : T (x, y) {(x', y')} ≤ ∑' z : V, T (x, y) {(x', z)} :=
      le_tsum (fun z ↦ T (x, y) {(x', z)}) y'
    rw [hsum, nonpos_iff_eq_zero] at hle
    exact ht hle
  have hyadj : G.Adj y y' := by
    by_contra hnadj
    have hsum := IsUniformAvoidanceCoupling.tsum_snd_eq h hxy y'
    rw [G.srwKernel_apply_singleton_of_not_adj hdeg hnadj] at hsum
    have hle : T (x, y) {(x', y')} ≤ ∑' z : V, T (x, y) {(z, y')} :=
      le_tsum (fun z ↦ T (x, y) {(z, y')}) x'
    rw [hsum, nonpos_iff_eq_zero] at hle
    exact ht hle
  exact ⟨hxadj, hyadj, h.ne_of_measure_ne_zero hs', h.not_adj_of_measure_ne_zero hs'⟩

/-- **No uniform avoidance coupling on complete graphs**: the complete graph `⊤ : SimpleGraph V`
on any finite vertex type `V` admits no uniform avoidance coupling of two simple random walks. -/
theorem not_admitsUniformSRWAvoidanceCoupling_top [(⊤ : SimpleGraph V).LocallyFinite] :
    ¬ AdmitsUniformSRWAvoidanceCoupling (⊤ : SimpleGraph V) := by
  rintro ⟨hdeg, s, T, _, h⟩
  have hsprob : IsProbabilityMeasure s :=
    ((isMarkovianAvoidanceProcess_iff s T).mp h.isMarkovianAvoidanceProcess).1
  have hne_univ : ∑ p : V × V, s {p} = 1 := by simp
  obtain ⟨⟨x, y⟩, _, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hne_univ]; exact one_ne_zero)
  have hneq : x ≠ y := h.ne_of_measure_ne_zero hxy
  exact h.not_adj_of_measure_ne_zero hxy ((SimpleGraph.top_adj x y).mpr hneq)

/-- Shannon entropy of the simple random walk step measure `G.srwKernel hdeg x` equals
`Real.log (G.degree x)`. -/
theorem shannonEntropyReal_srwKernel (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (x : V) :
    shannonEntropyReal (G.srwKernel hdeg x) = Real.log (G.degree x) := by
  classical
  rw [shannonEntropyReal_def]
  have hterm : ∀ y : V,
      Real.negMulLog ((G.srwKernel hdeg x).real {y}) =
        if y ∈ G.neighborFinset x then
          (G.degree x : ℝ)⁻¹ * Real.log (G.degree x)
        else 0 := by
    intro y
    by_cases hy : y ∈ G.neighborFinset x
    · have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      rw [ite_eq_left hy, Measure.real, G.srwKernel_apply_singleton_of_adj hdeg hadj,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.negMulLog, Real.log_inv]
      ring
    · have hadj : ¬ G.Adj x y := fun h ↦ hy ((G.mem_neighborFinset x y).mpr h)
      rw [ite_eq_right hy, Measure.real, G.srwKernel_apply_singleton_of_not_adj hdeg hadj,
        ENNReal.toReal_zero, Real.negMulLog_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, G.card_neighborFinset_eq_degree,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hdeg x).ne'), one_mul]

/-- Lower bound on the one-step transition entropy of any uniform avoidance coupling of simple
random walks: at every state `(x, y)` of positive stationary probability, the Shannon entropy of
`T (x, y)` is at least `max (Real.log (G.degree x)) (Real.log (G.degree y))`. -/
theorem IsUniformSRWAvoidanceCoupling.log_degree_le_shannonEntropyReal
    {G : SimpleGraph V} [G.LocallyFinite] {hdeg : ∀ v, 0 < G.degree v}
    {s : Measure (V × V)} {T : Kernel (V × V) (V × V)} [IsMarkovKernel T]
    (h : IsUniformSRWAvoidanceCoupling G hdeg s T) {x y : V} (hxy : s {(x, y)} ≠ 0) :
    max (Real.log (G.degree x)) (Real.log (G.degree y)) ≤ shannonEntropyReal (T (x, y)) := by
  have hmarg := ((isUniformAvoidanceCoupling_iff _ _ s T).mp h).2 x y hxy
  refine max_le ?_ ?_
  · rw [← shannonEntropyReal_srwKernel G hdeg x, ← hmarg.1]
    exact shannonEntropyReal_map_le (T (x, y)) measurable_fst
  · rw [← shannonEntropyReal_srwKernel G hdeg y, ← hmarg.2]
    exact shannonEntropyReal_map_le (T (x, y)) measurable_snd

/-- A uniform avoidance coupling `(s, T)` of simple random walks on `G` has *minimum entropy* if
at every state `(x, y)` of positive stationary mass, the transition distribution `T (x, y)`
attains the marginal Shannon entropy lower bound
`max (Real.log (G.degree x)) (Real.log (G.degree y))`. -/
def IsMinEntropyUniformSRWAvoidanceCoupling (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (T : Kernel (V × V) (V × V)) : Prop :=
  IsUniformSRWAvoidanceCoupling G hdeg s T ∧
    ∀ x y : V, s {(x, y)} ≠ 0 →
      shannonEntropyReal (T (x, y)) = max (Real.log (G.degree x)) (Real.log (G.degree y))

theorem isMinEntropyUniformSRWAvoidanceCoupling_def (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (T : Kernel (V × V) (V × V)) :
    IsMinEntropyUniformSRWAvoidanceCoupling G hdeg s T =
      (IsUniformSRWAvoidanceCoupling G hdeg s T ∧
        ∀ x y : V, s {(x, y)} ≠ 0 →
          shannonEntropyReal (T (x, y)) = max (Real.log (G.degree x)) (Real.log (G.degree y))) :=
  by rfl

@[simp]
theorem isMinEntropyUniformSRWAvoidanceCoupling_iff (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (T : Kernel (V × V) (V × V)) :
    IsMinEntropyUniformSRWAvoidanceCoupling G hdeg s T ↔
      IsUniformSRWAvoidanceCoupling G hdeg s T ∧
        ∀ x y : V, s {(x, y)} ≠ 0 →
          shannonEntropyReal (T (x, y)) = max (Real.log (G.degree x)) (Real.log (G.degree y)) :=
  by rfl

/-- A finite graph `G` *admits a minimum-entropy uniform avoidance coupling* of two simple random
walks if there exist `s` and `T` satisfying `IsMinEntropyUniformSRWAvoidanceCoupling`. -/
def AdmitsMinEntropyUniformSRWAvoidanceCoupling (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∃ (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
    (T : Kernel (V × V) (V × V)) (_ : IsMarkovKernel T),
    IsMinEntropyUniformSRWAvoidanceCoupling G hdeg s T

theorem admitsMinEntropyUniformSRWAvoidanceCoupling_def
    (G : SimpleGraph V) [G.LocallyFinite] :
    AdmitsMinEntropyUniformSRWAvoidanceCoupling G =
      ∃ (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
        (T : Kernel (V × V) (V × V)) (_ : IsMarkovKernel T),
        IsMinEntropyUniformSRWAvoidanceCoupling G hdeg s T :=
  by rfl

@[simp]
theorem admitsMinEntropyUniformSRWAvoidanceCoupling_iff
    (G : SimpleGraph V) [G.LocallyFinite] :
    AdmitsMinEntropyUniformSRWAvoidanceCoupling G ↔
      ∃ (hdeg : ∀ v, 0 < G.degree v) (s : Measure (V × V))
        (T : Kernel (V × V) (V × V)) (_ : IsMarkovKernel T),
        IsMinEntropyUniformSRWAvoidanceCoupling G hdeg s T :=
  by rfl

/-- Every Markov kernel on a finite space with a nonempty closed subset `S` admits an invariant
probability measure concentrated on `S`. -/
theorem exists_invariant_prob_of_closedSet {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    {S : Set α} (hS : S.Nonempty) (hclosed : κ.IsClosedSet S) :
    ∃ s : Measure α, IsProbabilityMeasure s ∧ κ.Invariant s ∧ ∀ u : α, s {u} ≠ 0 → u ∈ S := by
  have : Countable α := Finite.to_countable
  have hs_meas : MeasurableSet S := S.to_countable.measurableSet
  have : Nonempty S := hS.to_subtype
  have : IsMarkovKernel (κ.subtype hs_meas) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet (κ := κ) hs_meas).mpr hclosed
  obtain ⟨y, hy⟩ := Kernel.exists_isRecurrent (κ := κ.subtype hs_meas)
  have hpos := hy.isPositiveRecurrent_of_finite
  have hex : ∃ ν : Measure S, IsProbabilityMeasure ν ∧ (κ.subtype hs_meas).Invariant ν :=
    ⟨(κ.subtype hs_meas).excursionProbMeasure y,
      hpos.isProbabilityMeasure_excursionProbMeasure,
      hpos.invariant_excursionProbMeasure⟩
  obtain ⟨s, hsprob, hsinv, hsc⟩ :=
    (Kernel.exists_invariant_probability_subtype_iff κ hs_meas hclosed).mp hex
  refine ⟨s, hsprob, hsinv, fun u hu ↦ ?_⟩
  by_contra huS
  exact hu (measure_mono_null (Set.singleton_subset_iff.mpr huS) hsc)

/-- Constructor for `IsUniformSRWAvoidanceCoupling` from a nonempty closed set `S ⊆ V × V` of
distinct non-adjacent vertex pairs and a family of step PMFs `p` preserving `S` with simple random
walk marginals on `S`. -/
theorem exists_isUniformSRWAvoidanceCoupling_of_closedSet
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {S : Set (V × V)} (hS : S.Nonempty)
    (hdistinct : ∀ q ∈ S, q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2)
    (p : V × V → PMF (V × V))
    (hclosed : ∀ q ∈ S, ∀ q' : V × V, p q q' ≠ 0 → q' ∈ S)
    (hmarg₁ : ∀ q ∈ S, (p q).map Prod.fst = G.srwPMF hdeg q.1)
    (hmarg₂ : ∀ q ∈ S, (p q).map Prod.snd = G.srwPMF hdeg q.2) :
    ∃ s : Measure (V × V),
      IsUniformSRWAvoidanceCoupling G hdeg s (Kernel.ofPMF p) ∧
        ∀ q : V × V, s {q} ≠ 0 → q ∈ S := by
  have hk_closed : (Kernel.ofPMF p).IsClosedSet S := by
    rw [Kernel.isClosedSet_def]
    intro q hq
    have hsc_meas : MeasurableSet Sᶜ := Sᶜ.to_countable.measurableSet
    rw [← Measure.tsum_indicator_apply_singleton _ Sᶜ hsc_meas]
    refine tsum_eq_zero_iff.mpr fun q' ↦ ?_
    by_cases hq' : q' ∈ Sᶜ
    · rw [Set.indicator_of_mem hq', Kernel.ofPMF_apply,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q')]
      by_contra hne
      exact hq' (hclosed q hq q' hne)
    · exact Set.indicator_of_notMem hq' _
  obtain ⟨s, hsprob, hsinv, hsupp⟩ :=
    exists_invariant_prob_of_closedSet (Kernel.ofPMF p) hS hk_closed
  refine ⟨s, ?_, hsupp⟩
  rw [isUniformSRWAvoidanceCoupling_iff, isUniformAvoidanceCoupling_iff,
    isMarkovianAvoidanceProcess_iff]
  refine ⟨⟨hsprob, hsinv, ?_, ?_⟩, ?_⟩
  · intro x
    by_contra hx
    exact (hdistinct (x, x) (hsupp (x, x) hx)).1 rfl
  · classical
    intro x y z hxy
    rw [Kernel.ofPMF_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    by_contra hne
    have hyz : G.Adj x y := by
      have hm := congrArg (fun m : PMF V ↦ m y) (hmarg₁ (x, y) (hsupp (x, y) hxy))
      dsimp only at hm
      rw [PMF.map_apply] at hm
      have hpos : 0 < ∑' u : V × V, if y = u.1 then p (x, y) u else 0 := by
        refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) ?_
        have hterm_yz :
            (if y = (y, z).1 then p (x, y) (y, z) else 0) = p (x, y) (y, z) := by simp
        rw [← hterm_yz]
        exact le_tsum (fun u ↦ if y = u.1 then p (x, y) u else 0) (y, z)
      rw [hm] at hpos
      by_contra hnadj
      rw [G.srwPMF_apply_of_not_adj hdeg hnadj] at hpos
      exact lt_irrefl 0 hpos
    exact (hdistinct (x, y) (hsupp (x, y) hxy)).2 hyz
  · intro x y hxy
    have hqS := hsupp (x, y) hxy
    constructor
    · rw [Kernel.ofPMF_apply, PMF.toMeasure_map Prod.fst (p (x, y)) measurable_fst,
        hmarg₁ (x, y) hqS, G.srwKernel_def, Kernel.ofPMF_apply]
    · rw [Kernel.ofPMF_apply, PMF.toMeasure_map Prod.snd (p (x, y)) measurable_snd,
        hmarg₂ (x, y) hqS, G.srwKernel_def, Kernel.ofPMF_apply]

end SimpleRandomWalk

end Papers.arxiv_1610_03418
