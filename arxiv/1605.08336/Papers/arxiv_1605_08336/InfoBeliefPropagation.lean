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

public import Papers.arxiv_1605_08336.FactorGraphBP

/-!
# Canonical Information-Form Gaussian Belief Propagation

This module formalizes canonical (information/precision-form) Gaussian belief propagation
messages (`InfoGaussianMsg`, `InfoBPMessages`) supporting uninformative (`ξ → ∞`, i.e.,
`prec = 0, info = 0`) initialization and virtual/degree-1 variable nodes from Cosovic and
Vukobratovic, *Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation
Approach* (`arXiv:1605.08336v1`, Sections III and IV):

* `InfoGaussianMsg` (`uninformative`, `IsValid`, `mean`, `toGaussianMsg`, `ofGaussianMsg`).
* `InfoBPMessages`, `GaussianBPMessages.toInfo`.
* `infoVarToFactorUpdate`, `infoFactorToVarUpdate`, `infoMarginal`, `infoMarginalMean`,
  `infoBpStep`, `infoBpIterate`, together with well-formedness, positivity characterizations,
  and edge-local congruence lemmas.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_1605_08336

open scoped BigOperators

/-! ### 1. Information-Form Gaussian Messages -/

/-- A one-dimensional Gaussian BP message in canonical (information) form `(prec, info)` where
`prec = σ⁻² ≥ 0` and `info = r / σ²` (with `uninformative := ⟨0, 0⟩` representing `σ² → ∞`). -/
@[ext]
structure InfoGaussianMsg where
  /-- Precision `τ = σ⁻² ≥ 0`. -/
  prec : ℝ
  /-- Information parameter `h = τ * r = r / σ²`. -/
  info : ℝ

namespace InfoGaussianMsg

/-- Uninformative Gaussian message (`σ² → ∞`, `prec = 0`, `info = 0`). -/
def uninformative : InfoGaussianMsg :=
  ⟨0, 0⟩

@[simp]
theorem uninformative_prec : uninformative.prec = 0 := by
  unfold uninformative; rfl

@[simp]
theorem uninformative_info : uninformative.info = 0 := by
  unfold uninformative; rfl

/-- Well-formedness invariant of `InfoGaussianMsg`: nonnegative precision and zero information
whenever precision is zero. -/
def IsValid (m : InfoGaussianMsg) : Prop :=
  0 ≤ m.prec ∧ (m.prec = 0 → m.info = 0)

theorem isValid_def (m : InfoGaussianMsg) :
    m.IsValid = (0 ≤ m.prec ∧ (m.prec = 0 → m.info = 0)) := by
  unfold IsValid; rfl

theorem IsValid.nonneg {m : InfoGaussianMsg} (h : m.IsValid) : 0 ≤ m.prec :=
  (isValid_def m ▸ h).1

theorem IsValid.info_eq_zero {m : InfoGaussianMsg} (h : m.IsValid) (hp : m.prec = 0) :
    m.info = 0 :=
  (isValid_def m ▸ h).2 hp

theorem isValid_uninformative : uninformative.IsValid :=
  ⟨le_rfl, fun _ ↦ rfl⟩

/-- Mean `info / prec` recovered from an information-form Gaussian message. -/
def mean (m : InfoGaussianMsg) : ℝ :=
  m.info / m.prec

theorem mean_def (m : InfoGaussianMsg) : m.mean = m.info / m.prec := by
  unfold mean; rfl

@[simp]
theorem mean_uninformative : uninformative.mean = 0 := by
  simp [mean]

/-- Conversion from canonical information form to variance form `(mean, var)`. -/
def toGaussianMsg (m : InfoGaussianMsg) : GaussianMsg where
  mean := m.info / m.prec
  var := m.prec⁻¹

@[simp]
theorem toGaussianMsg_mean (m : InfoGaussianMsg) : m.toGaussianMsg.mean = m.mean := by
  unfold toGaussianMsg mean; rfl

@[simp]
theorem toGaussianMsg_var (m : InfoGaussianMsg) : m.toGaussianMsg.var = m.prec⁻¹ := by
  unfold toGaussianMsg; rfl

/-- Conversion from variance form `(r, v)` to canonical information form `(v⁻¹, r / v)`. -/
def ofGaussianMsg (m : GaussianMsg) : InfoGaussianMsg where
  prec := m.var⁻¹
  info := m.mean / m.var

@[simp]
theorem ofGaussianMsg_prec (m : GaussianMsg) : (ofGaussianMsg m).prec = m.var⁻¹ := by
  unfold ofGaussianMsg; rfl

@[simp]
theorem ofGaussianMsg_info (m : GaussianMsg) : (ofGaussianMsg m).info = m.mean / m.var := by
  unfold ofGaussianMsg; rfl

theorem ofGaussianMsg_isValid {m : GaussianMsg} (hm : 0 ≤ m.var) : (ofGaussianMsg m).IsValid := by
  refine ⟨inv_nonneg.mpr hm, fun h ↦ ?_⟩
  rw [ofGaussianMsg_prec] at h
  have hv : m.var = 0 := inv_eq_zero.mp h
  simp [hv]

theorem ofGaussianMsg_toGaussianMsg {m : GaussianMsg} (hm : 0 < m.var) :
    (ofGaussianMsg m).toGaussianMsg = m := by
  have hne : m.var ≠ 0 := ne_of_gt hm
  ext
  · simp [InfoGaussianMsg.mean, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hne]
  · simp [inv_inv]

end InfoGaussianMsg

/-! ### 2. Canonical BP Message Profiles and Updates -/

/-- Directed canonical information-form Gaussian BP messages across a factor graph. -/
@[ext]
structure InfoBPMessages (V F : Type*) where
  /-- Variable-to-factor messages `μ_{m → a}` in canonical form. -/
  varToFactor : V → F → InfoGaussianMsg
  /-- Factor-to-variable messages `μ_{a → m}` in canonical form. -/
  factorToVar : F → V → InfoGaussianMsg

namespace InfoBPMessages

/-- Well-formedness predicate for `InfoBPMessages`: every edge message has nonnegative precision
and zero information when precision is zero. -/
def IsValid {V F : Type*} (FG : LinearGaussianFactorGraph V F)
    (msg : InfoBPMessages V F) : Prop :=
  ∀ m a, FG.adj m a → (msg.varToFactor m a).IsValid ∧ (msg.factorToVar a m).IsValid

theorem isValid_def {V F : Type*} (FG : LinearGaussianFactorGraph V F)
    (msg : InfoBPMessages V F) :
    msg.IsValid FG =
      (∀ m a, FG.adj m a → (msg.varToFactor m a).IsValid ∧ (msg.factorToVar a m).IsValid) := by
  unfold IsValid; rfl

end InfoBPMessages

/-- Conversion from variance-form `GaussianBPMessages` to canonical `InfoBPMessages`. -/
def GaussianBPMessages.toInfo {V F : Type*} (msg : GaussianBPMessages V F) :
    InfoBPMessages V F where
  varToFactor m a := InfoGaussianMsg.ofGaussianMsg (msg.varToFactor m a)
  factorToVar a m := InfoGaussianMsg.ofGaussianMsg (msg.factorToVar a m)

@[simp]
theorem GaussianBPMessages.toInfo_varToFactor {V F : Type*} (msg : GaussianBPMessages V F)
    (m : V) (a : F) :
    msg.toInfo.varToFactor m a = InfoGaussianMsg.ofGaussianMsg (msg.varToFactor m a) := by
  unfold GaussianBPMessages.toInfo; rfl

@[simp]
theorem GaussianBPMessages.toInfo_factorToVar {V F : Type*} (msg : GaussianBPMessages V F)
    (a : F) (m : V) :
    msg.toInfo.factorToVar a m = InfoGaussianMsg.ofGaussianMsg (msg.factorToVar a m) := by
  unfold GaussianBPMessages.toInfo; rfl

/-- Canonical variable-to-factor message update summing incoming factor-to-variable precisions and
information parameters over `(FG.varNeighbors m).erase s` (Eq. (11), naturally yielding
`uninformative` on singly-connected variable leaves). -/
def infoVarToFactorUpdate {V F : Type*} [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → InfoGaussianMsg) (m : V) (s : F) : InfoGaussianMsg where
  prec := ∑ a ∈ (FG.varNeighbors m).erase s, (f2v a m).prec
  info := ∑ a ∈ (FG.varNeighbors m).erase s, (f2v a m).info

@[simp]
theorem infoVarToFactorUpdate_prec {V F : Type*} [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → InfoGaussianMsg) (m : V) (s : F) :
    (infoVarToFactorUpdate FG f2v m s).prec =
      ∑ a ∈ (FG.varNeighbors m).erase s, (f2v a m).prec := by
  unfold infoVarToFactorUpdate; rfl

@[simp]
theorem infoVarToFactorUpdate_info {V F : Type*} [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → InfoGaussianMsg) (m : V) (s : F) :
    (infoVarToFactorUpdate FG f2v m s).info =
      ∑ a ∈ (FG.varNeighbors m).erase s, (f2v a m).info := by
  unfold infoVarToFactorUpdate; rfl

theorem infoVarToFactorUpdate_congr {V F : Type*} [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    {f2v₁ f2v₂ : F → V → InfoGaussianMsg} {m : V} {s : F}
    (h : ∀ a ∈ (FG.varNeighbors m).erase s, f2v₁ a m = f2v₂ a m) :
    infoVarToFactorUpdate FG f2v₁ m s = infoVarToFactorUpdate FG f2v₂ m s := by
  ext
  · simp only [infoVarToFactorUpdate_prec]
    exact Finset.sum_congr rfl fun a ha ↦ congrArg InfoGaussianMsg.prec (h a ha)
  · simp only [infoVarToFactorUpdate_info]
    exact Finset.sum_congr rfl fun a ha ↦ congrArg InfoGaussianMsg.info (h a ha)

theorem infoVarToFactorUpdate_isValid {V F : Type*} [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    {f2v : F → V → InfoGaussianMsg} {m : V} {s : F}
    (hv : ∀ a ∈ (FG.varNeighbors m).erase s, (f2v a m).IsValid) :
    (infoVarToFactorUpdate FG f2v m s).IsValid := by
  refine ⟨Finset.sum_nonneg fun a ha ↦ (hv a ha).1, fun hzero ↦ ?_⟩
  rw [infoVarToFactorUpdate_prec, Finset.sum_eq_zero_iff_of_nonneg (fun a ha ↦ (hv a ha).1)]
    at hzero
  rw [infoVarToFactorUpdate_info]
  exact Finset.sum_eq_zero fun a ha ↦ (hv a ha).2 (hzero a ha)

theorem infoVarToFactorUpdate_prec_pos_iff {V F : Type*} [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    {f2v : F → V → InfoGaussianMsg} {m : V} {s : F}
    (hnn : ∀ a ∈ (FG.varNeighbors m).erase s, 0 ≤ (f2v a m).prec) :
    0 < (infoVarToFactorUpdate FG f2v m s).prec ↔
      ∃ a ∈ (FG.varNeighbors m).erase s, 0 < (f2v a m).prec := by
  rw [infoVarToFactorUpdate_prec]
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∀ a ∈ (FG.varNeighbors m).erase s, (f2v a m).prec = 0 :=
      fun a ha ↦ le_antisymm (hnone a ha) (hnn a ha)
    rw [Finset.sum_eq_zero hzero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨a, ha, hpos⟩
    exact Finset.sum_pos' hnn ⟨a, ha, hpos⟩

/-- Canonical factor-to-variable message update from factor `s` to variable `m` (Eq. (14)). If
`FG.J s m = 0` or any active neighbor `b ∈ (FG.factorNeighbors s).erase m` carries zero precision
(`σ_b² → ∞`), marginalization yields `InfoGaussianMsg.uninformative`. -/
def infoFactorToVarUpdate {V F : Type*} [Fintype V] [DecidableEq V]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (v2f : V → F → InfoGaussianMsg) (s : F) (m : V) : InfoGaussianMsg := by
  classical
  exact if _h : FG.J s m ≠ 0 ∧
      ∀ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ≠ 0 → 0 < (v2f b s).prec then
    let varOut := (FG.J s m ^ 2)⁻¹ *
      (FG.v s + ∑ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ^ 2 * (v2f b s).prec⁻¹)
    let meanOut := (FG.J s m)⁻¹ *
      (FG.r s - ∑ b ∈ (FG.factorNeighbors s).erase m,
        FG.J s b * ((v2f b s).info / (v2f b s).prec))
    { prec := varOut⁻¹
      info := meanOut / varOut }
  else InfoGaussianMsg.uninformative

theorem infoFactorToVarUpdate_varOut_pos {V F : Type*} [Fintype V] [DecidableEq V]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    {v2f : V → F → InfoGaussianMsg} {s : F} {m : V}
    (hJ : FG.J s m ≠ 0)
    (hb : ∀ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ≠ 0 → 0 < (v2f b s).prec) :
    0 < (FG.J s m ^ 2)⁻¹ *
      (FG.v s + ∑ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ^ 2 * (v2f b s).prec⁻¹) := by
  refine mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hJ)) ?_
  refine add_pos_of_pos_of_nonneg (FG.hv s) (Finset.sum_nonneg fun b hmem ↦ ?_)
  by_cases hJb : FG.J s b = 0
  · simp [hJb]
  · exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (le_of_lt (hb b hmem hJb)))

theorem infoFactorToVarUpdate_eq_of_pos {V F : Type*} [Fintype V] [DecidableEq V]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (v2f : V → F → InfoGaussianMsg) (s : F) (m : V)
    (hJ : FG.J s m ≠ 0)
    (hb : ∀ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ≠ 0 → 0 < (v2f b s).prec) :
    let varOut := (FG.J s m ^ 2)⁻¹ *
      (FG.v s + ∑ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ^ 2 * (v2f b s).prec⁻¹)
    let meanOut := (FG.J s m)⁻¹ *
      (FG.r s - ∑ b ∈ (FG.factorNeighbors s).erase m,
        FG.J s b * ((v2f b s).info / (v2f b s).prec))
    infoFactorToVarUpdate FG v2f s m = { prec := varOut⁻¹, info := meanOut / varOut } := by
  unfold infoFactorToVarUpdate
  split_ifs with h
  · rfl
  · exact absurd ⟨hJ, hb⟩ h

theorem infoFactorToVarUpdate_eq_uninformative {V F : Type*} [Fintype V] [DecidableEq V]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (v2f : V → F → InfoGaussianMsg) (s : F) (m : V)
    (hnot : ¬ (FG.J s m ≠ 0 ∧
      ∀ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ≠ 0 → 0 < (v2f b s).prec)) :
    infoFactorToVarUpdate FG v2f s m = InfoGaussianMsg.uninformative := by
  unfold infoFactorToVarUpdate
  split_ifs
  rfl

theorem infoFactorToVarUpdate_congr {V F : Type*} [Fintype V] [DecidableEq V]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    {v2f₁ v2f₂ : V → F → InfoGaussianMsg} {s : F} {m : V}
    (h : ∀ b ∈ (FG.factorNeighbors s).erase m, v2f₁ b s = v2f₂ b s) :
    infoFactorToVarUpdate FG v2f₁ s m = infoFactorToVarUpdate FG v2f₂ s m := by
  have hiff :
      (FG.J s m ≠ 0 ∧
        ∀ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ≠ 0 → 0 < (v2f₁ b s).prec) ↔
      (FG.J s m ≠ 0 ∧
        ∀ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ≠ 0 → 0 < (v2f₂ b s).prec) := by
    constructor <;> rintro ⟨hJ, hb⟩ <;> refine ⟨hJ, fun b hmem hJb ↦ ?_⟩
    · rw [← h b hmem]; exact hb b hmem hJb
    · rw [h b hmem]; exact hb b hmem hJb
  by_cases hc : FG.J s m ≠ 0 ∧
      ∀ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ≠ 0 → 0 < (v2f₁ b s).prec
  · have hc2 := hiff.mp hc
    rw [infoFactorToVarUpdate_eq_of_pos FG v2f₁ s m hc.1 hc.2,
        infoFactorToVarUpdate_eq_of_pos FG v2f₂ s m hc2.1 hc2.2]
    have hvar :
        (∑ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ^ 2 * (v2f₁ b s).prec⁻¹) =
          ∑ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ^ 2 * (v2f₂ b s).prec⁻¹ :=
      Finset.sum_congr rfl fun b hb ↦ by rw [h b hb]
    have hmean :
        (∑ b ∈ (FG.factorNeighbors s).erase m,
            FG.J s b * ((v2f₁ b s).info / (v2f₁ b s).prec)) =
          ∑ b ∈ (FG.factorNeighbors s).erase m,
            FG.J s b * ((v2f₂ b s).info / (v2f₂ b s).prec) :=
      Finset.sum_congr rfl fun b hb ↦ by rw [h b hb]
    simp [hvar, hmean]
  · have hc2 : ¬ (FG.J s m ≠ 0 ∧
        ∀ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ≠ 0 → 0 < (v2f₂ b s).prec) :=
      fun hh ↦ hc (hiff.mpr hh)
    rw [infoFactorToVarUpdate_eq_uninformative FG v2f₁ s m hc,
        infoFactorToVarUpdate_eq_uninformative FG v2f₂ s m hc2]

theorem infoFactorToVarUpdate_prec_pos_iff {V F : Type*} [Fintype V] [DecidableEq V]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (v2f : V → F → InfoGaussianMsg) (s : F) (m : V) :
    0 < (infoFactorToVarUpdate FG v2f s m).prec ↔
      (FG.J s m ≠ 0 ∧
        ∀ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ≠ 0 → 0 < (v2f b s).prec) := by
  by_cases h : FG.J s m ≠ 0 ∧
      ∀ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ≠ 0 → 0 < (v2f b s).prec
  · rw [infoFactorToVarUpdate_eq_of_pos FG v2f s m h.1 h.2]
    exact ⟨fun _ ↦ h, fun _ ↦ inv_pos.mpr (infoFactorToVarUpdate_varOut_pos FG h.1 h.2)⟩
  · rw [infoFactorToVarUpdate_eq_uninformative FG v2f s m h, InfoGaussianMsg.uninformative_prec]
    exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun h1 ↦ absurd h1 h⟩

theorem infoFactorToVarUpdate_isValid {V F : Type*} [Fintype V] [DecidableEq V]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (v2f : V → F → InfoGaussianMsg) (s : F) (m : V) :
    (infoFactorToVarUpdate FG v2f s m).IsValid := by
  by_cases h : FG.J s m ≠ 0 ∧
      ∀ b ∈ (FG.factorNeighbors s).erase m, FG.J s b ≠ 0 → 0 < (v2f b s).prec
  · have hpos : 0 < (infoFactorToVarUpdate FG v2f s m).prec :=
      (infoFactorToVarUpdate_prec_pos_iff FG v2f s m).mpr h
    exact ⟨le_of_lt hpos, fun h0 ↦ absurd h0 (ne_of_gt hpos)⟩
  · rw [infoFactorToVarUpdate_eq_uninformative FG v2f s m h]
    exact InfoGaussianMsg.isValid_uninformative

/-- Canonical marginal Gaussian belief at variable node `m` summing all incoming precisions and
information parameters (Eq. (18)). -/
def infoMarginal {V F : Type*} [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → InfoGaussianMsg) (m : V) : InfoGaussianMsg where
  prec := ∑ c ∈ FG.varNeighbors m, (f2v c m).prec
  info := ∑ c ∈ FG.varNeighbors m, (f2v c m).info

@[simp]
theorem infoMarginal_prec {V F : Type*} [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → InfoGaussianMsg) (m : V) :
    (infoMarginal FG f2v m).prec = ∑ c ∈ FG.varNeighbors m, (f2v c m).prec := by
  unfold infoMarginal; rfl

@[simp]
theorem infoMarginal_info {V F : Type*} [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (f2v : F → V → InfoGaussianMsg) (m : V) :
    (infoMarginal FG f2v m).info = ∑ c ∈ FG.varNeighbors m, (f2v c m).info := by
  unfold infoMarginal; rfl

/-- Marginal mean estimate `Δx̂_m = info / prec` extracted from canonical BP messages. -/
def infoMarginalMean {V F : Type*} [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (msg : InfoBPMessages V F) (m : V) : ℝ :=
  (infoMarginal FG msg.factorToVar m).mean

@[simp]
theorem infoMarginalMean_apply {V F : Type*} [Fintype F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (msg : InfoBPMessages V F) (m : V) :
    infoMarginalMean FG msg m =
      (infoMarginal FG msg.factorToVar m).info / (infoMarginal FG msg.factorToVar m).prec := by
  unfold infoMarginalMean InfoGaussianMsg.mean; rfl

/-- One synchronous canonical-form Gaussian belief propagation step. -/
def infoBpStep {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (msg : InfoBPMessages V F) : InfoBPMessages V F where
  varToFactor := infoVarToFactorUpdate FG msg.factorToVar
  factorToVar := infoFactorToVarUpdate FG msg.varToFactor

@[simp]
theorem infoBpStep_varToFactor {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (msg : InfoBPMessages V F) :
    (infoBpStep FG msg).varToFactor = infoVarToFactorUpdate FG msg.factorToVar := by
  unfold infoBpStep; rfl

@[simp]
theorem infoBpStep_factorToVar {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (msg : InfoBPMessages V F) :
    (infoBpStep FG msg).factorToVar = infoFactorToVarUpdate FG msg.varToFactor := by
  unfold infoBpStep; rfl

theorem infoBpStep_isValid {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    {msg : InfoBPMessages V F} (hvalid : msg.IsValid FG) :
    (infoBpStep FG msg).IsValid FG := by
  intro m a _
  refine ⟨infoVarToFactorUpdate_isValid FG (fun c hc ↦ ?_), infoFactorToVarUpdate_isValid FG _ _ _⟩
  exact (hvalid m c ((FG.mem_varNeighbors).mp (Finset.mem_of_mem_erase hc))).2

/-- `k`-step synchronous canonical-form Gaussian BP trajectory starting from `init`. -/
def infoBpIterate {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (init : InfoBPMessages V F) : ℕ → InfoBPMessages V F
  | 0 => init
  | k + 1 => infoBpStep FG (infoBpIterate FG init k)

@[simp]
theorem infoBpIterate_zero {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (init : InfoBPMessages V F) :
    infoBpIterate FG init 0 = init := by
  unfold infoBpIterate; rfl

@[simp]
theorem infoBpIterate_succ {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (init : InfoBPMessages V F) (k : ℕ) :
    infoBpIterate FG init (k + 1) = infoBpStep FG (infoBpIterate FG init k) := by
  rw [infoBpIterate]

theorem infoBpIterate_isValid {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    {init : InfoBPMessages V F} (hinit : init.IsValid FG) (k : ℕ) :
    (infoBpIterate FG init k).IsValid FG := by
  induction k with
  | zero => exact hinit
  | succ k ih => exact infoBpStep_isValid FG ih

end Papers.arxiv_1605_08336
