module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa J. Infeld, "Uniform Avoidance Coupling
   of Simple Random Walks", arXiv:1610.03418, https://arxiv.org/abs/1610.03418. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.Process.MarkovChain

/-!
# Couplings and Stationary Markovian Avoidance Processes

This module formalizes the foundational definitions of couplings, sequential avoidance couplings,
and stationary Markovian avoidance processes from Sections 1--2 of Ewa J. Infeld,
*Uniform Avoidance Coupling of Simple Random Walks* (`arXiv:1610.03418v1`), stated on canonical
`ProbabilityTheory.Kernel` and `TauCeti.Probability.markovChainLaw` carriers under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1610_03418.IsMarkovChainWithKernel`: a discrete-time process `X : ℕ → Ω → M`
  is faithful to transition kernel `κ` under `P`.
* `Papers.arxiv_1610_03418.IsCouplingOfKernels`,
  `Papers.arxiv_1610_03418.IsMultiCouplingOfKernels`: couplings of two or `k` Markov chains on a
  common probability space.
* `Papers.arxiv_1610_03418.IsAvoidanceCoupling`,
  `Papers.arxiv_1610_03418.IsMultiAvoidanceCoupling`: sequential turn-based avoidance couplings.
* `Papers.arxiv_1610_03418.IsMarkovianCoupling`,
  `Papers.arxiv_1610_03418.IsMultiMarkovianCoupling`: history-independent joint couplings.
* `Papers.arxiv_1610_03418.IsMarkovianAvoidanceProcess`,
  `Papers.arxiv_1610_03418.IsMarkovianAvoidanceCoupling`,
  `Papers.arxiv_1610_03418.IsMultiMarkovianAvoidanceProcess`,
  `Papers.arxiv_1610_03418.IsMultiMarkovianAvoidanceCoupling`: stationary Markovian avoidance
  processes and couplings, together with trajectory avoidance (`ae_avoidance`,
  `isAvoidanceCoupling`) and marginal invariance (`invariant_fst`, `invariant_snd`).

## Source correspondence

* `uac2.tex:97-99` (Definition 1.1): `IsMarkovChainWithKernel`, `IsCouplingOfKernels`,
  `IsMultiCouplingOfKernels`.
* `uac2.tex:101-103` (Definition 1.2): `IsAvoidanceCoupling`, `IsMultiAvoidanceCoupling`.
* `uac2.tex:110-116`, `uac2.tex:220-237` (Definition 1.3 & Section 2): `IsMarkovianCoupling`,
  `IsMultiMarkovianCoupling`, `IsMarkovianAvoidanceProcess`, `IsMarkovianAvoidanceCoupling`,
  `IsMultiMarkovianAvoidanceProcess`, `IsMultiMarkovianAvoidanceCoupling`.

## Formalization notes

None in the definitions and basic properties of this file. In the informal `k`-token summary at
`uac2.tex:222`, the display writes `v^i_t = v^j_{t+1}` for `i < j` immediately before clarifying
"no token that moves earlier can step on the previous position of a token that moves later",
matching `uac2.tex:102`, `uac2.tex:228`, and Definition 3.1 (`uac2.tex:329`,
`X^i_{t+1} ≠ X^j_t` for `i < j`); `IsMultiAvoidanceCoupling` and
`IsMultiMarkovianAvoidanceProcess` formalize this sequential condition `X i (t + 1) ≠ X j t` for
`i < j`.
-/

public section

namespace Papers.arxiv_1610_03418

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### General Markov chain couplings and sequential avoidance -/

section GeneralCoupling

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]

/-- A discrete-time stochastic process `X : ℕ → Ω → M` on `(Ω, P)` is a Markov chain faithful to
transition kernel `κ` if each coordinate is measurable and its trajectory law under `P` equals
`markovChainLaw (P.map (X 0)) κ`. -/
def IsMarkovChainWithKernel (P : Measure Ω) (κ : Kernel M M) [IsMarkovKernel κ]
    (X : ℕ → Ω → M) : Prop :=
  (∀ t, Measurable (X t)) ∧ HasLaw (fun ω t ↦ X t ω) (markovChainLaw (P.map (X 0)) κ) P

theorem isMarkovChainWithKernel_def (P : Measure Ω) (κ : Kernel M M) [IsMarkovKernel κ]
    (X : ℕ → Ω → M) :
    IsMarkovChainWithKernel P κ X =
      ((∀ t, Measurable (X t)) ∧ HasLaw (fun ω t ↦ X t ω) (markovChainLaw (P.map (X 0)) κ) P) :=
  by rfl

@[simp]
theorem isMarkovChainWithKernel_iff (P : Measure Ω) (κ : Kernel M M) [IsMarkovKernel κ]
    (X : ℕ → Ω → M) :
    IsMarkovChainWithKernel P κ X ↔
      (∀ t, Measurable (X t)) ∧ HasLaw (fun ω t ↦ X t ω) (markovChainLaw (P.map (X 0)) κ) P :=
  by rfl

/-- A *coupling* of two Markov chains with transition kernels `κ₁` and `κ₂` on a common
probability space `(Ω, P)` is a pair of processes `X, Y : ℕ → Ω → M` on `(Ω, P)` such that `P` is
a probability measure and `X` and `Y` are individually Markov chains faithful to `κ₁` and `κ₂`. -/
def IsCouplingOfKernels (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (X Y : ℕ → Ω → M) : Prop :=
  IsProbabilityMeasure P ∧ IsMarkovChainWithKernel P κ₁ X ∧ IsMarkovChainWithKernel P κ₂ Y

theorem isCouplingOfKernels_def (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (X Y : ℕ → Ω → M) :
    IsCouplingOfKernels P κ₁ κ₂ X Y =
      (IsProbabilityMeasure P ∧ IsMarkovChainWithKernel P κ₁ X ∧
        IsMarkovChainWithKernel P κ₂ Y) :=
  by rfl

@[simp]
theorem isCouplingOfKernels_iff (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (X Y : ℕ → Ω → M) :
    IsCouplingOfKernels P κ₁ κ₂ X Y ↔
      IsProbabilityMeasure P ∧ IsMarkovChainWithKernel P κ₁ X ∧
        IsMarkovChainWithKernel P κ₂ Y :=
  by rfl

/-- A coupling of `k` Markov chains with transition kernels `κ i` on a common probability space
`(Ω, P)`. -/
def IsMultiCouplingOfKernels {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    [∀ i, IsMarkovKernel (κ i)] (X : Fin k → ℕ → Ω → M) : Prop :=
  IsProbabilityMeasure P ∧ ∀ i, IsMarkovChainWithKernel P (κ i) (X i)

theorem isMultiCouplingOfKernels_def {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    [∀ i, IsMarkovKernel (κ i)] (X : Fin k → ℕ → Ω → M) :
    IsMultiCouplingOfKernels P κ X =
      (IsProbabilityMeasure P ∧ ∀ i, IsMarkovChainWithKernel P (κ i) (X i)) :=
  by rfl

@[simp]
theorem isMultiCouplingOfKernels_iff {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    [∀ i, IsMarkovKernel (κ i)] (X : Fin k → ℕ → Ω → M) :
    IsMultiCouplingOfKernels P κ X ↔
      IsProbabilityMeasure P ∧ ∀ i, IsMarkovChainWithKernel P (κ i) (X i) :=
  by rfl

/-- An *avoidance coupling* of two Markov chains `κ₁` and `κ₂` on `(Ω, P)` is a coupling `(X, Y)`
such that almost surely, for every `t : ℕ`, `X t ≠ Y t` and `X (t + 1) ≠ Y t` (reflecting
alternating moves where `X` moves before `Y`). -/
def IsAvoidanceCoupling (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (X Y : ℕ → Ω → M) : Prop :=
  IsCouplingOfKernels P κ₁ κ₂ X Y ∧
    ∀ᵐ ω ∂P, ∀ t : ℕ, X t ω ≠ Y t ω ∧ X (t + 1) ω ≠ Y t ω

theorem isAvoidanceCoupling_def (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (X Y : ℕ → Ω → M) :
    IsAvoidanceCoupling P κ₁ κ₂ X Y =
      (IsCouplingOfKernels P κ₁ κ₂ X Y ∧
        ∀ᵐ ω ∂P, ∀ t : ℕ, X t ω ≠ Y t ω ∧ X (t + 1) ω ≠ Y t ω) :=
  by rfl

@[simp]
theorem isAvoidanceCoupling_iff (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (X Y : ℕ → Ω → M) :
    IsAvoidanceCoupling P κ₁ κ₂ X Y ↔
      IsCouplingOfKernels P κ₁ κ₂ X Y ∧
        ∀ᵐ ω ∂P, ∀ t : ℕ, X t ω ≠ Y t ω ∧ X (t + 1) ω ≠ Y t ω :=
  by rfl

/-- Sequential avoidance coupling of `k` Markov chains `κ i`: almost surely at every time `t`,
all `k` tokens occupy distinct states (`X i t ≠ X j t` for `i ≠ j`) and no earlier-moving token
steps onto the previous position of a later-moving token (`X i (t + 1) ≠ X j t` for `i < j`). -/
def IsMultiAvoidanceCoupling {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    [∀ i, IsMarkovKernel (κ i)] (X : Fin k → ℕ → Ω → M) : Prop :=
  IsMultiCouplingOfKernels P κ X ∧
    ∀ᵐ ω ∂P, ∀ t : ℕ,
      (∀ i j : Fin k, i ≠ j → X i t ω ≠ X j t ω) ∧
        (∀ i j : Fin k, i < j → X i (t + 1) ω ≠ X j t ω)

theorem isMultiAvoidanceCoupling_def {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    [∀ i, IsMarkovKernel (κ i)] (X : Fin k → ℕ → Ω → M) :
    IsMultiAvoidanceCoupling P κ X =
      (IsMultiCouplingOfKernels P κ X ∧
        ∀ᵐ ω ∂P, ∀ t : ℕ,
          (∀ i j : Fin k, i ≠ j → X i t ω ≠ X j t ω) ∧
            (∀ i j : Fin k, i < j → X i (t + 1) ω ≠ X j t ω)) :=
  by rfl

@[simp]
theorem isMultiAvoidanceCoupling_iff {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    [∀ i, IsMarkovKernel (κ i)] (X : Fin k → ℕ → Ω → M) :
    IsMultiAvoidanceCoupling P κ X ↔
      IsMultiCouplingOfKernels P κ X ∧
        ∀ᵐ ω ∂P, ∀ t : ℕ,
          (∀ i j : Fin k, i ≠ j → X i t ω ≠ X j t ω) ∧
            (∀ i j : Fin k, i < j → X i (t + 1) ω ≠ X j t ω) :=
  by rfl

/-- A coupling `(X, Y)` of `κ₁` and `κ₂` is *Markovian* with joint transition kernel
`T : Kernel (M × M) (M × M)` if the paired process `t ↦ (X t, Y t)` is itself a Markov chain
with transition kernel `T` under `P`. -/
def IsMarkovianCoupling (P : Measure Ω) (κ₁ κ₂ : Kernel M M) (T : Kernel (M × M) (M × M))
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel T] (X Y : ℕ → Ω → M) : Prop :=
  IsCouplingOfKernels P κ₁ κ₂ X Y ∧
    IsMarkovChainWithKernel P T (fun t ω ↦ (X t ω, Y t ω))

theorem isMarkovianCoupling_def (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    (T : Kernel (M × M) (M × M)) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel T]
    (X Y : ℕ → Ω → M) :
    IsMarkovianCoupling P κ₁ κ₂ T X Y =
      (IsCouplingOfKernels P κ₁ κ₂ X Y ∧
        IsMarkovChainWithKernel P T (fun t ω ↦ (X t ω, Y t ω))) :=
  by rfl

@[simp]
theorem isMarkovianCoupling_iff (P : Measure Ω) (κ₁ κ₂ : Kernel M M)
    (T : Kernel (M × M) (M × M)) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel T]
    (X Y : ℕ → Ω → M) :
    IsMarkovianCoupling P κ₁ κ₂ T X Y ↔
      IsCouplingOfKernels P κ₁ κ₂ X Y ∧
        IsMarkovChainWithKernel P T (fun t ω ↦ (X t ω, Y t ω)) :=
  by rfl

/-- A `k`-walk coupling `X` is *Markovian* with joint transition kernel `T` on `Fin k → M` if the
joint configuration `t ↦ fun i ↦ X i t` is a Markov chain with transition kernel `T` under `P`. -/
def IsMultiMarkovianCoupling {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    (T : Kernel (Fin k → M) (Fin k → M)) [∀ i, IsMarkovKernel (κ i)] [IsMarkovKernel T]
    (X : Fin k → ℕ → Ω → M) : Prop :=
  IsMultiCouplingOfKernels P κ X ∧
    IsMarkovChainWithKernel P T (fun t ω i ↦ X i t ω)

theorem isMultiMarkovianCoupling_def {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    (T : Kernel (Fin k → M) (Fin k → M)) [∀ i, IsMarkovKernel (κ i)] [IsMarkovKernel T]
    (X : Fin k → ℕ → Ω → M) :
    IsMultiMarkovianCoupling P κ T X =
      (IsMultiCouplingOfKernels P κ X ∧
        IsMarkovChainWithKernel P T (fun t ω i ↦ X i t ω)) :=
  by rfl

@[simp]
theorem isMultiMarkovianCoupling_iff {k : ℕ} (P : Measure Ω) (κ : Fin k → Kernel M M)
    (T : Kernel (Fin k → M) (Fin k → M)) [∀ i, IsMarkovKernel (κ i)] [IsMarkovKernel T]
    (X : Fin k → ℕ → Ω → M) :
    IsMultiMarkovianCoupling P κ T X ↔
      IsMultiCouplingOfKernels P κ X ∧
        IsMarkovChainWithKernel P T (fun t ω i ↦ X i t ω) :=
  by rfl

end GeneralCoupling

/-! ### Stationary Markovian avoidance processes and couplings -/

section CoordProjections

variable {M : Type*}

/-- Coordinate projection of the first token on canonical path space `ℕ → M × M`. -/
def fstCoord (t : ℕ) (ω : ℕ → M × M) : M := (ω t).1

/-- Coordinate projection of the second token on canonical path space `ℕ → M × M`. -/
def sndCoord (t : ℕ) (ω : ℕ → M × M) : M := (ω t).2

@[simp]
theorem fstCoord_apply (t : ℕ) (ω : ℕ → M × M) : fstCoord t ω = (ω t).1 := by rfl

@[simp]
theorem sndCoord_apply (t : ℕ) (ω : ℕ → M × M) : sndCoord t ω = (ω t).2 := by rfl

end CoordProjections

section StationaryMarkovian

variable {M : Type*} [MeasurableSpace M]

@[fun_prop]
theorem measurable_fstCoord (t : ℕ) : Measurable (fstCoord (M := M) t) :=
  measurable_fst.comp (measurable_pi_apply t)

@[fun_prop]
theorem measurable_sndCoord (t : ℕ) : Measurable (sndCoord (M := M) t) :=
  measurable_snd.comp (measurable_pi_apply t)

/-- A stationary *Markovian avoidance process* on `M × M` consists of a probability distribution
`s` invariant under a Markov kernel `T` on `M × M` such that every diagonal pair `(x, x)` has
stationary mass `0`, and from any state `(x, y)` of nonzero stationary mass the transition mass to
`(y, z)` is `0` for every `z`. -/
def IsMarkovianAvoidanceProcess (s : Measure (M × M)) (T : Kernel (M × M) (M × M)) : Prop :=
  IsProbabilityMeasure s ∧ T.Invariant s ∧
    (∀ x : M, s {(x, x)} = 0) ∧
    (∀ x y z : M, s {(x, y)} ≠ 0 → T (x, y) {(y, z)} = 0)

theorem isMarkovianAvoidanceProcess_def (s : Measure (M × M)) (T : Kernel (M × M) (M × M)) :
    IsMarkovianAvoidanceProcess s T =
      (IsProbabilityMeasure s ∧ T.Invariant s ∧
        (∀ x : M, s {(x, x)} = 0) ∧
        (∀ x y z : M, s {(x, y)} ≠ 0 → T (x, y) {(y, z)} = 0)) :=
  by rfl

@[simp]
theorem isMarkovianAvoidanceProcess_iff (s : Measure (M × M)) (T : Kernel (M × M) (M × M)) :
    IsMarkovianAvoidanceProcess s T ↔
      IsProbabilityMeasure s ∧ T.Invariant s ∧
        (∀ x : M, s {(x, x)} = 0) ∧
        (∀ x y z : M, s {(x, y)} ≠ 0 → T (x, y) {(y, z)} = 0) :=
  by rfl

/-- A `k`-token stationary *Markovian avoidance process* on `Fin k → M`. -/
def IsMultiMarkovianAvoidanceProcess {k : ℕ} (s : Measure (Fin k → M))
    (T : Kernel (Fin k → M) (Fin k → M)) : Prop :=
  IsProbabilityMeasure s ∧ T.Invariant s ∧
    (∀ v : Fin k → M, (∃ i j : Fin k, i ≠ j ∧ v i = v j) → s {v} = 0) ∧
    (∀ v w : Fin k → M, s {v} ≠ 0 → (∃ i j : Fin k, i < j ∧ w i = v j) → T v {w} = 0)

theorem isMultiMarkovianAvoidanceProcess_def {k : ℕ} (s : Measure (Fin k → M))
    (T : Kernel (Fin k → M) (Fin k → M)) :
    IsMultiMarkovianAvoidanceProcess s T =
      (IsProbabilityMeasure s ∧ T.Invariant s ∧
        (∀ v : Fin k → M, (∃ i j : Fin k, i ≠ j ∧ v i = v j) → s {v} = 0) ∧
        (∀ v w : Fin k → M, s {v} ≠ 0 → (∃ i j : Fin k, i < j ∧ w i = v j) → T v {w} = 0)) :=
  by rfl

@[simp]
theorem isMultiMarkovianAvoidanceProcess_iff {k : ℕ} (s : Measure (Fin k → M))
    (T : Kernel (Fin k → M) (Fin k → M)) :
    IsMultiMarkovianAvoidanceProcess s T ↔
      IsProbabilityMeasure s ∧ T.Invariant s ∧
        (∀ v : Fin k → M, (∃ i j : Fin k, i ≠ j ∧ v i = v j) → s {v} = 0) ∧
        (∀ v w : Fin k → M, s {v} ≠ 0 → (∃ i j : Fin k, i < j ∧ w i = v j) → T v {w} = 0) :=
  by rfl

/-- A *Markovian avoidance coupling* of two Markov chains `κ₁` and `κ₂` on state space `M` is a
stationary Markovian avoidance process `(s, T)` on `M × M` whose canonical trajectory measure
`markovChainLaw s T` makes the two coordinate processes `fstCoord` and `sndCoord` faithful Markov
chains for `κ₁` and `κ₂`. -/
def IsMarkovianAvoidanceCoupling (κ₁ κ₂ : Kernel M M) (s : Measure (M × M))
    (T : Kernel (M × M) (M × M)) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    [IsMarkovKernel T] : Prop :=
  IsMarkovianAvoidanceProcess s T ∧
    IsCouplingOfKernels (markovChainLaw s T) κ₁ κ₂ fstCoord sndCoord

theorem isMarkovianAvoidanceCoupling_def (κ₁ κ₂ : Kernel M M) (s : Measure (M × M))
    (T : Kernel (M × M) (M × M)) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    [IsMarkovKernel T] :
    IsMarkovianAvoidanceCoupling κ₁ κ₂ s T =
      (IsMarkovianAvoidanceProcess s T ∧
        IsCouplingOfKernels (markovChainLaw s T) κ₁ κ₂ fstCoord sndCoord) :=
  by rfl

@[simp]
theorem isMarkovianAvoidanceCoupling_iff (κ₁ κ₂ : Kernel M M) (s : Measure (M × M))
    (T : Kernel (M × M) (M × M)) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    [IsMarkovKernel T] :
    IsMarkovianAvoidanceCoupling κ₁ κ₂ s T ↔
      IsMarkovianAvoidanceProcess s T ∧
        IsCouplingOfKernels (markovChainLaw s T) κ₁ κ₂ fstCoord sndCoord :=
  by rfl

/-- A `k`-token stationary *Markovian avoidance coupling* of `k` Markov chains `κ i` on `M`. -/
def IsMultiMarkovianAvoidanceCoupling {k : ℕ} (κ : Fin k → Kernel M M)
    (s : Measure (Fin k → M)) (T : Kernel (Fin k → M) (Fin k → M))
    [∀ i, IsMarkovKernel (κ i)] [IsMarkovKernel T] : Prop :=
  IsMultiMarkovianAvoidanceProcess s T ∧
    IsMultiCouplingOfKernels (markovChainLaw s T) κ (fun i t ω ↦ ω t i)

theorem isMultiMarkovianAvoidanceCoupling_def {k : ℕ} (κ : Fin k → Kernel M M)
    (s : Measure (Fin k → M)) (T : Kernel (Fin k → M) (Fin k → M))
    [∀ i, IsMarkovKernel (κ i)] [IsMarkovKernel T] :
    IsMultiMarkovianAvoidanceCoupling κ s T =
      (IsMultiMarkovianAvoidanceProcess s T ∧
        IsMultiCouplingOfKernels (markovChainLaw s T) κ (fun i t ω ↦ ω t i)) :=
  by rfl

@[simp]
theorem isMultiMarkovianAvoidanceCoupling_iff {k : ℕ} (κ : Fin k → Kernel M M)
    (s : Measure (Fin k → M)) (T : Kernel (Fin k → M) (Fin k → M))
    [∀ i, IsMarkovKernel (κ i)] [IsMarkovKernel T] :
    IsMultiMarkovianAvoidanceCoupling κ s T ↔
      IsMultiMarkovianAvoidanceProcess s T ∧
        IsMultiCouplingOfKernels (markovChainLaw s T) κ (fun i t ω ↦ ω t i) :=
  by rfl

/-- Under `markovChainLaw s T`, the time-`0` law of `fstCoord` is `s.map Prod.fst`. -/
theorem markovChainLaw_map_fstCoord_zero (s : Measure (M × M)) (T : Kernel (M × M) (M × M))
    [IsMarkovKernel T] :
    (markovChainLaw s T).map (fstCoord 0) = s.map Prod.fst := by
  have hcomp : (fstCoord 0 : (ℕ → M × M) → M) = Prod.fst ∘ (fun ω : ℕ → M × M ↦ ω 0) := by
    funext ω; simp
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply 0),
    markovChainLaw_map_eval_zero]

/-- Under `markovChainLaw s T`, the time-`0` law of `sndCoord` is `s.map Prod.snd`. -/
theorem markovChainLaw_map_sndCoord_zero (s : Measure (M × M)) (T : Kernel (M × M) (M × M))
    [IsMarkovKernel T] :
    (markovChainLaw s T).map (sndCoord 0) = s.map Prod.snd := by
  have hcomp : (sndCoord 0 : (ℕ → M × M) → M) = Prod.snd ∘ (fun ω : ℕ → M × M ↦ ω 0) := by
    funext ω; simp
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_pi_apply 0),
    markovChainLaw_map_eval_zero]

/-- In any stationary Markovian avoidance process, if `s {p} ≠ 0` and `T p {q} ≠ 0`, then
`s {q} ≠ 0`. -/
theorem IsMarkovianAvoidanceProcess.measure_singleton_ne_zero_of_step
    [Countable M] [MeasurableSingletonClass M]
    {s : Measure (M × M)} {T : Kernel (M × M) (M × M)}
    (h : IsMarkovianAvoidanceProcess s T) {p q : M × M}
    (hp : s {p} ≠ 0) (hpq : T p {q} ≠ 0) :
    s {q} ≠ 0 := by
  have hinv := (Kernel.invariant_iff_singleton.mp h.2.1) q
  intro hq
  rw [hq] at hinv
  have hle : s {p} * T p {q} ≤ ∑' u : M × M, s {u} * T u {q} :=
    le_tsum (fun u ↦ s {u} * T u {q}) p
  rw [hinv, nonpos_iff_eq_zero, mul_eq_zero] at hle
  exact hle.elim hp hpq

/-- In any stationary Markovian avoidance process on a countable state space with measurable
singletons, transitions from states of positive stationary mass never land on the diagonal. -/
theorem IsMarkovianAvoidanceProcess.transition_diag_eq_zero
    [Countable M] [MeasurableSingletonClass M]
    {s : Measure (M × M)} {T : Kernel (M × M) (M × M)}
    (h : IsMarkovianAvoidanceProcess s T) {x y z : M} (hxy : s {(x, y)} ≠ 0) :
    T (x, y) {(z, z)} = 0 := by
  by_contra hne
  exact h.measure_singleton_ne_zero_of_step hxy hne (h.2.2.1 z)

/-- For an invariant initial measure `s`, every time-`t` marginal of `markovChainLaw s T` equals
`s`. -/
theorem markovChainLaw_map_eval_of_invariant {α : Type*} [MeasurableSpace α]
    {s : Measure α} {T : Kernel α α} [IsMarkovKernel T] (hinv : T.Invariant s) (t : ℕ) :
    (markovChainLaw s T).map (fun ω ↦ ω t) = s := by
  induction t with
  | zero => exact markovChainLaw_map_eval_zero s T
  | succ t ih =>
    rw [markovChainLaw_map_eval_succ, ih]
    exact hinv

/-- In any stationary Markovian avoidance process on a countable state space with measurable
singletons, almost every path under `markovChainLaw s T` satisfies `ω t .1 ≠ ω t .2` and
`ω (t + 1) .1 ≠ ω t .2` for all `t : ℕ`. -/
theorem IsMarkovianAvoidanceProcess.ae_avoidance [Countable M] [MeasurableSingletonClass M]
    {s : Measure (M × M)} {T : Kernel (M × M) (M × M)} [IsMarkovKernel T]
    (h : IsMarkovianAvoidanceProcess s T) :
    ∀ᵐ ω ∂markovChainLaw s T,
      ∀ t : ℕ, fstCoord t ω ≠ sndCoord t ω ∧ fstCoord (t + 1) ω ≠ sndCoord t ω := by
  have hsprob : IsProbabilityMeasure s := h.1
  rw [ae_all_iff]
  intro t
  refine Filter.Eventually.and ?_ ?_
  · let D : Set (M × M) := {p : M × M | p.1 = p.2}
    have hmeas : MeasurableSet D := D.to_countable.measurableSet
    have hmap := markovChainLaw_map_eval_of_invariant h.2.1 t
    have hzero : markovChainLaw s T {ω | (ω t).1 = (ω t).2} = 0 := by
      change markovChainLaw s T ((fun ω : ℕ → M × M ↦ ω t) ⁻¹' D) = 0
      rw [← Measure.map_apply (measurable_pi_apply t) hmeas, hmap,
        ← Measure.tsum_indicator_apply_singleton s D hmeas]
      refine tsum_eq_zero_iff.mpr fun ⟨x, y⟩ ↦ ?_
      by_cases hxy : x = y
      · subst hxy
        simp [D, h.2.2.1 x]
      · simp [D, hxy]
    exact ae_iff.mpr (by simpa [Classical.not_not] using hzero)
  · let E : Set ((M × M) × (M × M)) := {q : (M × M) × (M × M) | q.2.1 = q.1.2}
    have hmeas2 : MeasurableSet E := E.to_countable.measurableSet
    have hpair := markovChainLaw_map_pair_succ s T t
    rw [markovChainLaw_map_eval_of_invariant h.2.1 t] at hpair
    have hzero : markovChainLaw s T {ω | (ω (t + 1)).1 = (ω t).2} = 0 := by
      change markovChainLaw s T ((fun ω : ℕ → M × M ↦ (ω t, ω (t + 1))) ⁻¹' E) = 0
      rw [← Measure.map_apply (by fun_prop) hmeas2, hpair,
        ← Measure.tsum_indicator_apply_singleton (s ⊗ₘ T) E hmeas2]
      refine tsum_eq_zero_iff.mpr fun ⟨⟨x, y⟩, ⟨x', y'⟩⟩ ↦ ?_
      by_cases hq : x' = y
      · subst hq
        have hmem : ((x, x'), (x', y')) ∈ E := rfl
        rw [Set.indicator_of_mem hmem,
          show ({((x, x'), (x', y'))} : Set ((M × M) × (M × M))) = {(x, x')} ×ˢ {(x', y')} by
            ext ⟨u, v⟩; simp [Prod.ext_iff],
          Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
          lintegral_singleton]
        by_cases hxy : s {(x, x')} = 0
        · simp [hxy]
        · simp [h.2.2.2 x x' y' hxy]
      · have hnmem : ((x, y), (x', y')) ∉ E := hq
        simp [Set.indicator_of_notMem hnmem]
    exact ae_iff.mpr (by simpa [Classical.not_not] using hzero)

/-- Every stationary Markovian avoidance coupling on a countable state space with measurable
singletons defines an avoidance coupling on `ℕ → M × M` under `markovChainLaw s T`. -/
theorem IsMarkovianAvoidanceCoupling.isAvoidanceCoupling
    [Countable M] [MeasurableSingletonClass M]
    {κ₁ κ₂ : Kernel M M} {s : Measure (M × M)} {T : Kernel (M × M) (M × M)}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel T]
    (h : IsMarkovianAvoidanceCoupling κ₁ κ₂ s T) :
    IsAvoidanceCoupling (markovChainLaw s T) κ₁ κ₂ fstCoord sndCoord :=
  ⟨h.2, h.1.ae_avoidance⟩

/-- Every stationary Markovian avoidance coupling induces an `IsMarkovianCoupling` on canonical
path space `ℕ → M × M`. -/
theorem IsMarkovianAvoidanceCoupling.isMarkovianCoupling
    {κ₁ κ₂ : Kernel M M} {s : Measure (M × M)} {T : Kernel (M × M) (M × M)}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel T]
    (h : IsMarkovianAvoidanceCoupling κ₁ κ₂ s T) :
    IsMarkovianCoupling (markovChainLaw s T) κ₁ κ₂ T fstCoord sndCoord := by
  refine ⟨h.2, ?_⟩
  rw [isMarkovChainWithKernel_iff]
  simp only [fstCoord_apply, sndCoord_apply, Prod.mk.eta]
  refine ⟨fun t ↦ measurable_pi_apply t, ?_⟩
  rw [markovChainLaw_map_eval_zero]
  exact ⟨measurable_id.aemeasurable, Measure.map_id⟩

/-- In a stationary Markovian avoidance coupling, the first marginal `s.map Prod.fst` is
invariant under `κ₁`. -/
theorem IsMarkovianAvoidanceCoupling.invariant_fst
    {κ₁ κ₂ : Kernel M M} {s : Measure (M × M)} {T : Kernel (M × M) (M × M)}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel T]
    (h : IsMarkovianAvoidanceCoupling κ₁ κ₂ s T) :
    κ₁.Invariant (s.map Prod.fst) := by
  have hlaw := h.2.2.1.2
  rw [markovChainLaw_map_fstCoord_zero] at hlaw
  have heval1 :
      (markovChainLaw s T).map (fstCoord 1) =
        (markovChainLaw (s.map Prod.fst) κ₁).map (fun x ↦ x 1) := by
    rw [← hlaw.map_eq, Measure.map_map (measurable_pi_apply 1)
      (measurable_pi_iff.mpr measurable_fstCoord)]
    rfl
  rw [markovChainLaw_map_eval_succ, markovChainLaw_map_eval_zero] at heval1
  have hmap : (markovChainLaw s T).map (fstCoord 1) = s.map Prod.fst := by
    have hc : (fstCoord 1 : (ℕ → M × M) → M) = Prod.fst ∘ (fun ω : ℕ → M × M ↦ ω 1) := by
      funext ω; simp
    rw [hc, ← Measure.map_map measurable_fst (measurable_pi_apply 1),
      markovChainLaw_map_eval_of_invariant h.1.2.1 1]
  exact heval1.symm.trans hmap

/-- In a stationary Markovian avoidance coupling, the second marginal `s.map Prod.snd` is
invariant under `κ₂`. -/
theorem IsMarkovianAvoidanceCoupling.invariant_snd
    {κ₁ κ₂ : Kernel M M} {s : Measure (M × M)} {T : Kernel (M × M) (M × M)}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel T]
    (h : IsMarkovianAvoidanceCoupling κ₁ κ₂ s T) :
    κ₂.Invariant (s.map Prod.snd) := by
  have hlaw := h.2.2.2.2
  rw [markovChainLaw_map_sndCoord_zero] at hlaw
  have heval1 :
      (markovChainLaw s T).map (sndCoord 1) =
        (markovChainLaw (s.map Prod.snd) κ₂).map (fun x ↦ x 1) := by
    rw [← hlaw.map_eq, Measure.map_map (measurable_pi_apply 1)
      (measurable_pi_iff.mpr measurable_sndCoord)]
    rfl
  rw [markovChainLaw_map_eval_succ, markovChainLaw_map_eval_zero] at heval1
  have hmap : (markovChainLaw s T).map (sndCoord 1) = s.map Prod.snd := by
    have hc : (sndCoord 1 : (ℕ → M × M) → M) = Prod.snd ∘ (fun ω : ℕ → M × M ↦ ω 1) := by
      funext ω; simp
    rw [hc, ← Measure.map_map measurable_snd (measurable_pi_apply 1),
      markovChainLaw_map_eval_of_invariant h.1.2.1 1]
  exact heval1.symm.trans hmap

end StationaryMarkovian

end Papers.arxiv_1610_03418
