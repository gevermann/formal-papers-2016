module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirsad Cosovic, Dejan Vukobratovic,
   "Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation Approach",
   arXiv:1605.08336 (v1), https://arxiv.org/abs/1605.08336. Original paper copyright (c) 2016
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_1605_08336.GaussianCalculus
public import Papers.arxiv_1605_08336.StateEstimationWLS

/-!
# Linear-Gaussian Factor Graphs and Variance-Form Gaussian Belief Propagation

This module formalizes linear-Gaussian factor graphs and variance-form Gaussian belief propagation
(BP) updates from Cosovic and Vukobratovic, *Distributed Gauss-Newton Method for AC State
Estimation: A Belief Propagation Approach* (`arXiv:1605.08336v1`, Sections II, III, and V.B):

1. `LinearGaussianFactorGraph`, its bipartite simple graph `bipartiteGraph`, neighborhood
   `Finset`s (`varNeighbors`, `factorNeighbors`), `varNeighbors_nonempty_of_injective`, and
   `LinearGaussianFactorGraph.ofNonlinearModel` bridging nonlinear AC measurement models and
   `jacobianMatrix` to linear-Gaussian factor graphs.
2. Variance-form Gaussian BP messages (`GaussianMsg`, `GaussianBPMessages`, `IsPositiveVar`),
   update maps (`varToFactorUpdate`, `factorToVarUpdate`, `marginalInference`, `bpMarginalMean`),
   synchronous iteration (`bpStep`, `bpIterate`), and damped factor-to-variable updates
   (`dampedFactorMsg`, `dampedBpStep`, `dampedFactorMsg_fixed`, Eq. (20)).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_1605_08336

open scoped BigOperators
open Matrix

/-! ### 1. Linear-Gaussian Factor Graph Structure -/

/-- A linear-Gaussian factor graph over variable nodes `V` and factor nodes `F`, encoding
bipartite incidence `adj`, residual vector `r`, strictly positive measurement variances `v`,
and Jacobian matrix `J` supported on factor graph edges. -/
@[ext]
structure LinearGaussianFactorGraph (V F : Type*) where
  /-- Bipartite incidence relation: variable `m` participates in factor `a`. -/
  adj : V → F → Prop
  /-- Measurement residual `r_a` at factor `a`. -/
  r : F → ℝ
  /-- Measurement variance `σ_a^2` at factor `a`. -/
  v : F → ℝ
  /-- Strict positivity of measurement variances. -/
  hv : ∀ a : F, 0 < v a
  /-- Jacobian matrix `C_{a, m} = ∂h_a / ∂x_m`. -/
  J : Matrix F V ℝ
  /-- The Jacobian is supported on edges of the factor graph. -/
  J_support : ∀ m a, ¬ adj m a → J a m = 0

namespace LinearGaussianFactorGraph

variable {V F : Type*}

/-- Canonical bipartite simple graph on `V ⊕ F` connecting `.inl m` and `.inr a` iff
`FG.adj m a`. -/
def bipartiteGraph (FG : LinearGaussianFactorGraph V F) : SimpleGraph (V ⊕ F) where
  Adj u v := match u, v with
    | .inl m, .inr a => FG.adj m a
    | .inr a, .inl m => FG.adj m a
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

/-- Definitional unfolding of `LinearGaussianFactorGraph.bipartiteGraph`. -/
theorem bipartiteGraph_def (FG : LinearGaussianFactorGraph V F) :
    FG.bipartiteGraph =
      { Adj := fun u v ↦ match u, v with
          | .inl m, .inr a => FG.adj m a
          | .inr a, .inl m => FG.adj m a
          | _, _ => False
        symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
        loopless := ⟨fun u ↦ by cases u <;> simp⟩ } := by
  unfold bipartiteGraph
  rfl

/-- Adjacency in `FG.bipartiteGraph` from variable `.inl m` to factor `.inr a`. -/
@[simp]
theorem bipartiteGraph_adj_inl_inr (FG : LinearGaussianFactorGraph V F) (m : V) (a : F) :
    FG.bipartiteGraph.Adj (.inl m) (.inr a) ↔ FG.adj m a := by
  unfold bipartiteGraph
  rfl

/-- Adjacency in `FG.bipartiteGraph` from factor `.inr a` to variable `.inl m`. -/
@[simp]
theorem bipartiteGraph_adj_inr_inl (FG : LinearGaussianFactorGraph V F) (a : F) (m : V) :
    FG.bipartiteGraph.Adj (.inr a) (.inl m) ↔ FG.adj m a := by
  unfold bipartiteGraph
  rfl

/-- Variable vertices are never adjacent in `FG.bipartiteGraph`. -/
@[simp]
theorem bipartiteGraph_adj_inl_inl (FG : LinearGaussianFactorGraph V F) (m₁ m₂ : V) :
    FG.bipartiteGraph.Adj (.inl m₁) (.inl m₂) ↔ False := by
  unfold bipartiteGraph
  rfl

/-- Factor vertices are never adjacent in `FG.bipartiteGraph`. -/
@[simp]
theorem bipartiteGraph_adj_inr_inr (FG : LinearGaussianFactorGraph V F) (a₁ a₂ : F) :
    FG.bipartiteGraph.Adj (.inr a₁) (.inr a₂) ↔ False := by
  unfold bipartiteGraph
  rfl

/-- Finite set of factor nodes adjacent to variable node `m`. -/
def varNeighbors (FG : LinearGaussianFactorGraph V F) [Fintype F] [DecidableRel FG.adj]
    (m : V) : Finset F :=
  Finset.univ.filter (fun a ↦ FG.adj m a)

theorem varNeighbors_def (FG : LinearGaussianFactorGraph V F) [Fintype F] [DecidableRel FG.adj]
    (m : V) :
    FG.varNeighbors m = Finset.univ.filter (fun a ↦ FG.adj m a) := by
  unfold varNeighbors
  rfl

@[simp]
theorem mem_varNeighbors (FG : LinearGaussianFactorGraph V F) [Fintype F] [DecidableRel FG.adj]
    {m : V} {a : F} :
    a ∈ FG.varNeighbors m ↔ FG.adj m a := by
  simp [varNeighbors]

/-- Finite set of variable nodes adjacent to factor node `a`. -/
def factorNeighbors (FG : LinearGaussianFactorGraph V F) [Fintype V] [DecidableRel FG.adj]
    (a : F) : Finset V :=
  Finset.univ.filter (fun m ↦ FG.adj m a)

theorem factorNeighbors_def (FG : LinearGaussianFactorGraph V F) [Fintype V] [DecidableRel FG.adj]
    (a : F) :
    FG.factorNeighbors a = Finset.univ.filter (fun m ↦ FG.adj m a) := by
  unfold factorNeighbors
  rfl

@[simp]
theorem mem_factorNeighbors (FG : LinearGaussianFactorGraph V F) [Fintype V] [DecidableRel FG.adj]
    {a : F} {m : V} :
    m ∈ FG.factorNeighbors a ↔ FG.adj m a := by
  simp [factorNeighbors]

/-- Full column rank (`Function.Injective FG.J.mulVec`) forces every variable node to be incident
to at least one factor node. -/
theorem varNeighbors_nonempty_of_injective [Fintype V] [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hJ_inj : Function.Injective FG.J.mulVec) (m : V) :
    (FG.varNeighbors m).Nonempty := by
  classical
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hcol : FG.J.mulVec (Pi.single m (1 : ℝ)) = 0 := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = m
    · subst hk
      have hnot : ¬ FG.adj k a := by
        intro ha
        have hmem : a ∈ FG.varNeighbors k := (FG.mem_varNeighbors).mpr ha
        rw [h] at hmem
        exact Finset.notMem_empty a hmem
      rw [FG.J_support k a hnot, zero_mul]
    · simp [hk]
  have heq := hJ_inj (hcol.trans (Matrix.mulVec_zero _).symm)
  have hm := congrFun heq m
  simp at hm

/-- Linear-Gaussian factor graph obtained by linearizing a nonlinear measurement model
`h : (V → ℝ) → (F → ℝ)` at operating point `x`, using `residualVec` and `jacobianMatrix`
(Sections II–III, Eqs. (1), (6), (8), and (15)). -/
def ofNonlinearModel [DecidableEq V]
    (h : (V → ℝ) → (F → ℝ)) (z v : F → ℝ) (hv : ∀ a : F, 0 < v a)
    (adj : V → F → Prop)
    (h_local : ∀ x : V → ℝ, ∀ a : F, ∀ m : V, ¬ adj m a →
      ∀ t : ℝ, h (Function.update x m t) a = h x a)
    (x : V → ℝ) : LinearGaussianFactorGraph V F where
  adj := adj
  r := residualVec h z x
  v := v
  hv := hv
  J := jacobianMatrix h x
  J_support m a hadj := jacobianMatrix_eq_zero_of_const h x a m (h_local x a m hadj)

@[simp]
theorem ofNonlinearModel_adj [DecidableEq V]
    (h : (V → ℝ) → (F → ℝ)) (z v : F → ℝ) (hv : ∀ a : F, 0 < v a)
    (adj : V → F → Prop)
    (h_local : ∀ x a m, ¬ adj m a → ∀ t, h (Function.update x m t) a = h x a)
    (x : V → ℝ) :
    (ofNonlinearModel h z v hv adj h_local x).adj = adj := by
  unfold ofNonlinearModel; rfl

@[simp]
theorem ofNonlinearModel_r [DecidableEq V]
    (h : (V → ℝ) → (F → ℝ)) (z v : F → ℝ) (hv : ∀ a : F, 0 < v a)
    (adj : V → F → Prop)
    (h_local : ∀ x a m, ¬ adj m a → ∀ t, h (Function.update x m t) a = h x a)
    (x : V → ℝ) :
    (ofNonlinearModel h z v hv adj h_local x).r = residualVec h z x := by
  unfold ofNonlinearModel; rfl

@[simp]
theorem ofNonlinearModel_v [DecidableEq V]
    (h : (V → ℝ) → (F → ℝ)) (z v : F → ℝ) (hv : ∀ a : F, 0 < v a)
    (adj : V → F → Prop)
    (h_local : ∀ x a m, ¬ adj m a → ∀ t, h (Function.update x m t) a = h x a)
    (x : V → ℝ) :
    (ofNonlinearModel h z v hv adj h_local x).v = v := by
  unfold ofNonlinearModel; rfl

@[simp]
theorem ofNonlinearModel_J [DecidableEq V]
    (h : (V → ℝ) → (F → ℝ)) (z v : F → ℝ) (hv : ∀ a : F, 0 < v a)
    (adj : V → F → Prop)
    (h_local : ∀ x a m, ¬ adj m a → ∀ t, h (Function.update x m t) a = h x a)
    (x : V → ℝ) :
    (ofNonlinearModel h z v hv adj h_local x).J = jacobianMatrix h x := by
  unfold ofNonlinearModel; rfl

/-- Constructive decidability instance for `(ofNonlinearModel ...).adj`. -/
instance instDecidableRelOfNonlinearModel [DecidableEq V]
    (h : (V → ℝ) → (F → ℝ)) (z v : F → ℝ) (hv : ∀ a : F, 0 < v a)
    (adj : V → F → Prop) [DecidableRel adj]
    (h_local : ∀ x a m, ¬ adj m a → ∀ t, h (Function.update x m t) a = h x a)
    (x : V → ℝ) :
    DecidableRel (ofNonlinearModel h z v hv adj h_local x).adj := fun m a ↦
  decidable_of_iff (adj m a) (by rw [ofNonlinearModel_adj])

end LinearGaussianFactorGraph

/-! ### 2. Variance-Form Gaussian BP Messages and Damped Updates -/

/-- A one-dimensional Gaussian belief propagation message parameterized by mean and variance. -/
@[ext]
structure GaussianMsg where
  /-- Message mean. -/
  mean : ℝ
  /-- Message variance. -/
  var : ℝ

/-- Directed Gaussian message profile assigning variable-to-factor messages `μ_{m → a}` and
factor-to-variable messages `μ_{a → m}` across a factor graph. -/
@[ext]
structure GaussianBPMessages (V F : Type*) where
  /-- Variable-to-factor messages `μ_{m → a}`. -/
  varToFactor : V → F → GaussianMsg
  /-- Factor-to-variable messages `μ_{a → m}`. -/
  factorToVar : F → V → GaussianMsg

namespace GaussianBPMessages

/-- Predicate asserting that every directed message along an edge of `FG` has strictly positive
variance. -/
def IsPositiveVar {V F : Type*} (FG : LinearGaussianFactorGraph V F)
    (msg : GaussianBPMessages V F) : Prop :=
  ∀ m a, FG.adj m a → 0 < (msg.varToFactor m a).var ∧ 0 < (msg.factorToVar a m).var

theorem isPositiveVar_def {V F : Type*} (FG : LinearGaussianFactorGraph V F)
    (msg : GaussianBPMessages V F) :
    msg.IsPositiveVar FG =
      (∀ m a, FG.adj m a → 0 < (msg.varToFactor m a).var ∧ 0 < (msg.factorToVar a m).var) := by
  unfold IsPositiveVar
  rfl

end GaussianBPMessages

/-- Variable-to-factor Gaussian BP message update from variable `m` to factor `s` given incoming
factor-to-variable messages `f2v` (Eq. (11)). -/
def varToFactorUpdate {V F : Type*} [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → GaussianMsg) (m : V) (s : F) : GaussianMsg where
  mean := aggMean ((FG.varNeighbors m).erase s) (fun a ↦ (f2v a m).mean) (fun a ↦ (f2v a m).var)
  var := aggVariance ((FG.varNeighbors m).erase s) (fun a ↦ (f2v a m).var)

theorem varToFactorUpdate_def {V F : Type*} [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → GaussianMsg) (m : V) (s : F) :
    varToFactorUpdate FG f2v m s =
      { mean := aggMean ((FG.varNeighbors m).erase s)
          (fun a ↦ (f2v a m).mean) (fun a ↦ (f2v a m).var)
        var := aggVariance ((FG.varNeighbors m).erase s) (fun a ↦ (f2v a m).var) } := by
  unfold varToFactorUpdate
  rfl

@[simp]
theorem varToFactorUpdate_mean {V F : Type*} [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → GaussianMsg) (m : V) (s : F) :
    (varToFactorUpdate FG f2v m s).mean =
      aggMean ((FG.varNeighbors m).erase s) (fun a ↦ (f2v a m).mean) (fun a ↦ (f2v a m).var) := by
  unfold varToFactorUpdate
  rfl

@[simp]
theorem varToFactorUpdate_var {V F : Type*} [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → GaussianMsg) (m : V) (s : F) :
    (varToFactorUpdate FG f2v m s).var =
      aggVariance ((FG.varNeighbors m).erase s) (fun a ↦ (f2v a m).var) := by
  unfold varToFactorUpdate
  rfl

theorem varToFactorUpdate_var_pos {V F : Type*} [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    {f2v : F → V → GaussianMsg} {m : V} {s : F}
    (hne : ((FG.varNeighbors m).erase s).Nonempty)
    (hpos : ∀ a ∈ (FG.varNeighbors m).erase s, 0 < (f2v a m).var) :
    0 < (varToFactorUpdate FG f2v m s).var :=
  aggVariance_pos hne hpos

/-- Factor-to-variable Gaussian BP message update from factor `s` to variable `m` given incoming
variable-to-factor messages `v2f` (Eq. (14)). -/
def factorToVarUpdate {V F : Type*} [Fintype V] [DecidableEq V]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (v2f : V → F → GaussianMsg) (s : F) (m : V) : GaussianMsg where
  mean := factorToVarMean (FG.r s) (FG.J s m) ((FG.factorNeighbors s).erase m)
    (fun b ↦ FG.J s b) (fun b ↦ (v2f b s).mean)
  var := factorToVarVariance (FG.v s) (FG.J s m) ((FG.factorNeighbors s).erase m)
    (fun b ↦ FG.J s b) (fun b ↦ (v2f b s).var)

theorem factorToVarUpdate_def {V F : Type*} [Fintype V] [DecidableEq V]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (v2f : V → F → GaussianMsg) (s : F) (m : V) :
    factorToVarUpdate FG v2f s m =
      { mean := factorToVarMean (FG.r s) (FG.J s m) ((FG.factorNeighbors s).erase m)
          (fun b ↦ FG.J s b) (fun b ↦ (v2f b s).mean)
        var := factorToVarVariance (FG.v s) (FG.J s m) ((FG.factorNeighbors s).erase m)
          (fun b ↦ FG.J s b) (fun b ↦ (v2f b s).var) } := by
  unfold factorToVarUpdate
  rfl

@[simp]
theorem factorToVarUpdate_mean {V F : Type*} [Fintype V] [DecidableEq V]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (v2f : V → F → GaussianMsg) (s : F) (m : V) :
    (factorToVarUpdate FG v2f s m).mean =
      factorToVarMean (FG.r s) (FG.J s m) ((FG.factorNeighbors s).erase m)
        (fun b ↦ FG.J s b) (fun b ↦ (v2f b s).mean) := by
  unfold factorToVarUpdate
  rfl

@[simp]
theorem factorToVarUpdate_var {V F : Type*} [Fintype V] [DecidableEq V]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (v2f : V → F → GaussianMsg) (s : F) (m : V) :
    (factorToVarUpdate FG v2f s m).var =
      factorToVarVariance (FG.v s) (FG.J s m) ((FG.factorNeighbors s).erase m)
        (fun b ↦ FG.J s b) (fun b ↦ (v2f b s).var) := by
  unfold factorToVarUpdate
  rfl

theorem factorToVarUpdate_var_pos {V F : Type*} [Fintype V] [DecidableEq V]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    {v2f : V → F → GaussianMsg} {s : F} {m : V} (hJ : FG.J s m ≠ 0)
    (hpos : ∀ b ∈ (FG.factorNeighbors s).erase m, 0 < (v2f b s).var) :
    0 < (factorToVarUpdate FG v2f s m).var :=
  factorToVarVariance_pos (FG.hv s) hJ _ hpos

/-- Marginal Gaussian belief at variable node `m` combining all incoming factor-to-variable
messages (Eq. (18)). -/
def marginalInference {V F : Type*} [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → GaussianMsg) (m : V) : GaussianMsg where
  mean := aggMean (FG.varNeighbors m) (fun c ↦ (f2v c m).mean) (fun c ↦ (f2v c m).var)
  var := aggVariance (FG.varNeighbors m) (fun c ↦ (f2v c m).var)

theorem marginalInference_def {V F : Type*} [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → GaussianMsg) (m : V) :
    marginalInference FG f2v m =
      { mean := aggMean (FG.varNeighbors m) (fun c ↦ (f2v c m).mean) (fun c ↦ (f2v c m).var)
        var := aggVariance (FG.varNeighbors m) (fun c ↦ (f2v c m).var) } := by
  unfold marginalInference
  rfl

@[simp]
theorem marginalInference_mean {V F : Type*} [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → GaussianMsg) (m : V) :
    (marginalInference FG f2v m).mean =
      aggMean (FG.varNeighbors m) (fun c ↦ (f2v c m).mean) (fun c ↦ (f2v c m).var) := by
  unfold marginalInference
  rfl

@[simp]
theorem marginalInference_var {V F : Type*} [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → GaussianMsg) (m : V) :
    (marginalInference FG f2v m).var =
      aggVariance (FG.varNeighbors m) (fun c ↦ (f2v c m).var) := by
  unfold marginalInference
  rfl

/-- Vector of marginal mean estimates `Δx̂_m` extracted from a `GaussianBPMessages` profile. -/
def bpMarginalMean {V F : Type*} [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (msg : GaussianBPMessages V F) : V → ℝ :=
  fun m ↦ (marginalInference FG msg.factorToVar m).mean

theorem bpMarginalMean_def {V F : Type*} [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (msg : GaussianBPMessages V F) :
    bpMarginalMean FG msg = fun m ↦ (marginalInference FG msg.factorToVar m).mean := by
  unfold bpMarginalMean
  rfl

@[simp]
theorem bpMarginalMean_apply {V F : Type*} [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (msg : GaussianBPMessages V F) (m : V) :
    bpMarginalMean FG msg m = (marginalInference FG msg.factorToVar m).mean := by
  unfold bpMarginalMean
  rfl

/-- One synchronous parallel Gaussian belief propagation step updating all variable-to-factor
and factor-to-variable messages simultaneously. -/
def bpStep {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (msg : GaussianBPMessages V F) : GaussianBPMessages V F where
  varToFactor := varToFactorUpdate FG msg.factorToVar
  factorToVar := factorToVarUpdate FG msg.varToFactor

theorem bpStep_def {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (msg : GaussianBPMessages V F) :
    bpStep FG msg =
      { varToFactor := varToFactorUpdate FG msg.factorToVar
        factorToVar := factorToVarUpdate FG msg.varToFactor } := by
  unfold bpStep
  rfl

@[simp]
theorem bpStep_varToFactor {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (msg : GaussianBPMessages V F) :
    (bpStep FG msg).varToFactor = varToFactorUpdate FG msg.factorToVar := by
  unfold bpStep
  rfl

@[simp]
theorem bpStep_factorToVar {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (msg : GaussianBPMessages V F) :
    (bpStep FG msg).factorToVar = factorToVarUpdate FG msg.varToFactor := by
  unfold bpStep
  rfl

theorem bpStep_isPositiveVar {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    (hdeg2 : ∀ m a, FG.adj m a → ((FG.varNeighbors m).erase a).Nonempty)
    {msg : GaussianBPMessages V F} (hpos : msg.IsPositiveVar FG) :
    (bpStep FG msg).IsPositiveVar FG := by
  intro m a hadj
  refine ⟨?_, ?_⟩
  · refine varToFactorUpdate_var_pos FG (hdeg2 m a hadj) (fun c hc ↦ ?_)
    exact (hpos m c ((FG.mem_varNeighbors).mp (Finset.mem_of_mem_erase hc))).2
  · refine factorToVarUpdate_var_pos FG (hJ m a hadj) (fun b hb ↦ ?_)
    exact (hpos b a ((FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hb))).1

/-- `k`-step synchronous Gaussian belief propagation trajectory starting from `init`. -/
def bpIterate {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (init : GaussianBPMessages V F) : ℕ → GaussianBPMessages V F
  | 0 => init
  | k + 1 => bpStep FG (bpIterate FG init k)

@[simp]
theorem bpIterate_zero {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (init : GaussianBPMessages V F) :
    bpIterate FG init 0 = init := by
  unfold bpIterate
  rfl

@[simp]
theorem bpIterate_succ {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (init : GaussianBPMessages V F) (k : ℕ) :
    bpIterate FG init (k + 1) = bpStep FG (bpIterate FG init k) := by
  rw [bpIterate]

theorem bpIterate_isPositiveVar {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    (hdeg2 : ∀ m a, FG.adj m a → ((FG.varNeighbors m).erase a).Nonempty)
    {init : GaussianBPMessages V F} (hinit : init.IsPositiveVar FG) (k : ℕ) :
    (bpIterate FG init k).IsPositiveVar FG := by
  induction k with
  | zero => exact hinit
  | succ k ih => exact bpStep_isPositiveVar FG hJ hdeg2 ih

/-- Damped factor-to-variable message update combining previous and current messages with
indicator `δ` and weight `α` (Eq. (20)). -/
def dampedFactorMsg (δ α : ℝ) (prev curr : GaussianMsg) : GaussianMsg where
  mean := (1 - δ) * curr.mean + δ * α * (prev.mean + curr.mean)
  var := (1 - δ) * curr.var + δ * α * (prev.var + curr.var)

theorem dampedFactorMsg_def (δ α : ℝ) (prev curr : GaussianMsg) :
    dampedFactorMsg δ α prev curr =
      { mean := (1 - δ) * curr.mean + δ * α * (prev.mean + curr.mean)
        var := (1 - δ) * curr.var + δ * α * (prev.var + curr.var) } := by
  unfold dampedFactorMsg
  rfl

@[simp]
theorem dampedFactorMsg_mean (δ α : ℝ) (prev curr : GaussianMsg) :
    (dampedFactorMsg δ α prev curr).mean =
      (1 - δ) * curr.mean + δ * α * (prev.mean + curr.mean) := by
  unfold dampedFactorMsg
  rfl

@[simp]
theorem dampedFactorMsg_var (δ α : ℝ) (prev curr : GaussianMsg) :
    (dampedFactorMsg δ α prev curr).var =
      (1 - δ) * curr.var + δ * α * (prev.var + curr.var) := by
  unfold dampedFactorMsg
  rfl

@[simp]
theorem dampedFactorMsg_zero (α : ℝ) (prev curr : GaussianMsg) :
    dampedFactorMsg 0 α prev curr = curr := by
  ext <;> simp

@[simp]
theorem dampedFactorMsg_one (α : ℝ) (prev curr : GaussianMsg) :
    dampedFactorMsg 1 α prev curr =
      { mean := α * (prev.mean + curr.mean)
        var := α * (prev.var + curr.var) } := by
  ext <;> simp

/-- For `α = 1 / 2`, damping preserves every fixed message (`dampedFactorMsg δ (1 / 2) m m = m`)
regardless of the Bernoulli indicator `δ`. -/
theorem dampedFactorMsg_fixed (δ : ℝ) (m : GaussianMsg) :
    dampedFactorMsg δ (1 / 2) m m = m := by
  ext <;> simp <;> ring

/-- Synchronous damped Gaussian BP update (Eq. (20)), applying `dampedFactorMsg (δ a m) α` to
factor-to-variable messages. -/
def dampedBpStep {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (δ : F → V → ℝ) (α : ℝ) (msg : GaussianBPMessages V F) : GaussianBPMessages V F where
  varToFactor := varToFactorUpdate FG msg.factorToVar
  factorToVar a m :=
    dampedFactorMsg (δ a m) α (msg.factorToVar a m) (factorToVarUpdate FG msg.varToFactor a m)

@[simp]
theorem dampedBpStep_varToFactor {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (δ : F → V → ℝ) (α : ℝ) (msg : GaussianBPMessages V F) :
    (dampedBpStep FG δ α msg).varToFactor = varToFactorUpdate FG msg.factorToVar := by
  unfold dampedBpStep; rfl

@[simp]
theorem dampedBpStep_factorToVar {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (δ : F → V → ℝ) (α : ℝ) (msg : GaussianBPMessages V F) (a : F) (m : V) :
    (dampedBpStep FG δ α msg).factorToVar a m =
      dampedFactorMsg (δ a m) α (msg.factorToVar a m)
        (factorToVarUpdate FG msg.varToFactor a m) := by
  unfold dampedBpStep; rfl

/-- Fixed-point invariance of `dampedBpStep` at `α = 1 / 2` for any indicator mask `δ`. -/
theorem dampedBpStep_eq_self_of_fixed {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (δ : F → V → ℝ) {msg : GaussianBPMessages V F}
    (hv2f : msg.varToFactor = varToFactorUpdate FG msg.factorToVar)
    (hf2v : msg.factorToVar = factorToVarUpdate FG msg.varToFactor) :
    dampedBpStep FG δ (1 / 2) msg = msg := by
  refine GaussianBPMessages.ext ?_ ?_
  · rw [dampedBpStep_varToFactor, ← hv2f]
  · ext a m
    · simp [← hf2v]; ring
    · simp [← hf2v]; ring

end Papers.arxiv_1605_08336
