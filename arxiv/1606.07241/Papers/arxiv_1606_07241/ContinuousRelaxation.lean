module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Yu, Ke Wang, Hong Ji, Xi Li, Heli
   Zhang, "Joint User Association and Downlink Beamforming for Green Cloud-RANs with Limited
   Fronthaul", arXiv:1606.07241 (v1), https://arxiv.org/abs/1606.07241. Original paper copyright
   (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1606_07241.PowerAndSOC
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid.Defs

/-!
# Continuous Relaxation, Priority Metric, and Exact Subproblem Solver

- **Source correspondence (`arXiv:1606.07241v1`, Section IV)**:
  - `feasibleRef_sub_feasibleCon`, `optimalCon_le_optimalRef`: Continuous relaxation
    `\mathscr{P}^{(con)}` provides a lower bound on the optimal value of `\mathscr{P}^{(ref)}`
    (`CRAN.tex:325-333`, Eqs. (16a)–(16c)).
  - `initialUpperBound`, `refObjective_le_initialUpperBound`,
    `feasibleRef_refObjective_le_initialUpperBound`, `refObjective_lt_initialUpperBound`:
    Initial objective bound `\hat{F}^{(0)}` and strict bound when some RRH sleeps or some link
    is inactive (`CRAN.tex:335`).
  - `priorityLevel`, `priorityLevelInterf`, `priorityLevel_pos`, `priorityLevel_nonneg`:
    Priority score `\alpha_{l,k}` for selecting RRH-MU pairs (`CRAN.tex:339-345`, Eq. (17)),
    guarded by explicit denominator-positivity hypotheses.
  - `FeasibleSubproblem`, `subproblemObjective`, `subproblem_feasible_to_feasibleRef`:
    Fixed-association SOCP subproblem `\mathscr{P}^{(n)}` (`CRAN.tex:347-355`,
    Eqs. (18a)–(18d)).
  - `isCompact_feasibleSubproblem`, `continuous_subproblemObjective`,
    `exists_isMinOn_feasibleSubproblem`, `exactSubproblemSolver`,
    `exactSubproblemSolver_spec`: Constructive compactness proof on the finite-dimensional product
    Euclidean space showing that every nonempty fixed-association subproblem attains its global
    minimum, producing a concrete `Option ℝ` exact solver without unproved oracle assumptions.
- **Formalization notes**:
  - `CRAN.tex:345` states Eq. (17) (`priorityLevel`) can always be calculated whenever
    `\mathscr{P}^{(con)}` is feasible. In fact, the interference denominator
    `\sum_{i \ne k} |\mathbf{h}_{l,i}^H \mathbf{w}_{l,k}^{(con)}|^2` can vanish even on a
    non-degenerate `2 × 2` system with nonzero channels (`CRAN.tex:233` included). See
    `priorityLevel_zero_interference_counterexample` below and `Papers/arxiv_1606_07241/README.md`
    (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1606_07241

/-! ### Continuous Relaxation Lower Bound -/

/-- Every binary configuration feasible for the reformulated MI-SOCP lies in the continuous
relaxation feasible set. -/
theorem feasibleRef_sub_feasibleCon {L K : ℕ} (sys : CRANSystem L K) :
    FeasibleRef sys ⊆ FeasibleCon sys := by
  intro phi hphi
  rw [mem_feasibleRef_iff] at hphi
  rw [mem_feasibleCon_iff]
  refine ⟨hphi.1, hphi.2.1, hphi.2.2.1, hphi.2.2.2.1, ?_⟩
  obtain ⟨ha, hb⟩ := (isBinaryState_def phi).mp hphi.2.2.2.2
  rw [isRelaxedState_def]
  refine ⟨fun l ↦ ?_, fun l k ↦ ?_⟩
  · rcases ha l with h | h <;> simp [h]
  · rcases hb l k with h | h <;> simp [h]

/-- The optimal objective value of the continuous relaxation is a lower bound on the optimal
objective value of the reformulated MI-SOCP. -/
theorem optimalCon_le_optimalRef {L K : ℕ} (sys : CRANSystem L K)
    {phiCon phiRef : NetworkConfig sys}
    (hCon : IsOptimalCon sys phiCon) (hRef : IsOptimalRef sys phiRef) :
    refObjective sys phiCon ≤ refObjective sys phiRef := by
  rw [isOptimalCon_def] at hCon
  rw [isOptimalRef_def] at hRef
  exact hCon.2 (feasibleRef_sub_feasibleCon sys hRef.1)

/-! ### Initial Objective Upper Bound -/

/-- Initial objective upper bound `∑_{l=1}^L (P_l^{CMS} + (1/η_l) P_l^{MAX}) + ζ`. -/
def initialUpperBound {L K : ℕ} (sys : CRANSystem L K) : ℝ :=
  ∑ l : Fin L, (sys.pCMS l + (1 / sys.eta l) * sys.PMax l) + sys.zeta

lemma initialUpperBound_def {L K : ℕ} (sys : CRANSystem L K) :
    initialUpperBound sys =
      ∑ l : Fin L, (sys.pCMS l + (1 / sys.eta l) * sys.PMax l) + sys.zeta := by
  unfold initialUpperBound; rfl

private lemma networkPowerObjective_le_sum_max {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) (phi : NetworkConfig sys)
    (hmax : SatisfiesMaxPower sys phi.w) (ha : ∀ l : Fin L, phi.a l ≤ 1) :
    networkPowerObjective sys phi ≤
      ∑ l : Fin L, (sys.pCMS l + (1 / sys.eta l) * sys.PMax l) := by
  rw [satisfiesMaxPower_def] at hmax
  rw [networkPowerObjective_def]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have h1 : phi.a l * sys.pCMS l ≤ sys.pCMS l := by
    simpa using mul_le_mul_of_nonneg_right (ha l) (hvalid.hPCMS l).le
  have h2 : (1 / sys.eta l) * rrhTransmitPowerNormSq phi.w l ≤
      (1 / sys.eta l) * sys.PMax l :=
    mul_le_mul_of_nonneg_left (hmax l) (one_div_nonneg.mpr (hvalid.heta l).le)
  linarith

private lemma networkPowerObjective_lt_sum_max {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) (phi : NetworkConfig sys)
    (hmax : SatisfiesMaxPower sys phi.w) (ha : ∀ l : Fin L, phi.a l ≤ 1)
    (ha_lt : ∃ l : Fin L, phi.a l < 1) :
    networkPowerObjective sys phi <
      ∑ l : Fin L, (sys.pCMS l + (1 / sys.eta l) * sys.PMax l) := by
  rw [satisfiesMaxPower_def] at hmax
  rw [networkPowerObjective_def]
  refine Finset.sum_lt_sum (fun l _ ↦ ?_) ?_
  · have h1 : phi.a l * sys.pCMS l ≤ sys.pCMS l := by
      simpa using mul_le_mul_of_nonneg_right (ha l) (hvalid.hPCMS l).le
    have h2 : (1 / sys.eta l) * rrhTransmitPowerNormSq phi.w l ≤
        (1 / sys.eta l) * sys.PMax l :=
      mul_le_mul_of_nonneg_left (hmax l) (one_div_nonneg.mpr (hvalid.heta l).le)
    linarith
  · obtain ⟨l₀, hl₀⟩ := ha_lt
    refine ⟨l₀, Finset.mem_univ l₀, ?_⟩
    have h1 : phi.a l₀ * sys.pCMS l₀ < sys.pCMS l₀ := by
      simpa using mul_lt_mul_of_pos_right hl₀ (hvalid.hPCMS l₀)
    have h2 : (1 / sys.eta l₀) * rrhTransmitPowerNormSq phi.w l₀ ≤
        (1 / sys.eta l₀) * sys.PMax l₀ :=
      mul_le_mul_of_nonneg_left (hmax l₀) (one_div_nonneg.mpr (hvalid.heta l₀).le)
    linarith

private lemma regTerm_le_zeta {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) (phi : NetworkConfig sys)
    (hb : ∀ (l : Fin L) (k : Fin K), phi.b l k ≤ 1) :
    (sys.zeta / ((L : ℝ) * (K : ℝ))) * ∑ l : Fin L, ∑ k : Fin K, phi.b l k ≤ sys.zeta := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hvalid.hL
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hvalid.hK
  have hLK_pos : (0 : ℝ) < (L : ℝ) * (K : ℝ) := mul_pos hL_pos hK_pos
  have hsum_le : ∑ l : Fin L, ∑ k : Fin K, phi.b l k ≤ (L : ℝ) * (K : ℝ) := by
    calc
      ∑ l : Fin L, ∑ k : Fin K, phi.b l k
          ≤ ∑ _l : Fin L, ∑ _k : Fin K, (1 : ℝ) :=
        Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ hb l k
      _ = (L : ℝ) * (K : ℝ) := by simp
  calc
    (sys.zeta / ((L : ℝ) * (K : ℝ))) * ∑ l : Fin L, ∑ k : Fin K, phi.b l k
        ≤ (sys.zeta / ((L : ℝ) * (K : ℝ))) * ((L : ℝ) * (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_le (div_nonneg hvalid.hzeta.le hLK_pos.le)
    _ = sys.zeta := div_mul_cancel₀ _ hLK_pos.ne'

private lemma regTerm_lt_zeta {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) (phi : NetworkConfig sys)
    (hb : ∀ (l : Fin L) (k : Fin K), phi.b l k ≤ 1)
    (hb_lt : ∃ (l : Fin L) (k : Fin K), phi.b l k < 1) :
    (sys.zeta / ((L : ℝ) * (K : ℝ))) * ∑ l : Fin L, ∑ k : Fin K, phi.b l k < sys.zeta := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hvalid.hL
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hvalid.hK
  have hLK_pos : (0 : ℝ) < (L : ℝ) * (K : ℝ) := mul_pos hL_pos hK_pos
  have hsum_lt : ∑ l : Fin L, ∑ k : Fin K, phi.b l k < (L : ℝ) * (K : ℝ) := by
    obtain ⟨l₀, k₀, hlk₀⟩ := hb_lt
    calc
      ∑ l : Fin L, ∑ k : Fin K, phi.b l k
          < ∑ _l : Fin L, ∑ _k : Fin K, (1 : ℝ) := by
        refine Finset.sum_lt_sum (fun l _ ↦ Finset.sum_le_sum fun k _ ↦ hb l k) ?_
        refine ⟨l₀, Finset.mem_univ l₀, ?_⟩
        exact Finset.sum_lt_sum (fun k _ ↦ hb l₀ k) ⟨k₀, Finset.mem_univ k₀, hlk₀⟩
      _ = (L : ℝ) * (K : ℝ) := by simp
  calc
    (sys.zeta / ((L : ℝ) * (K : ℝ))) * ∑ l : Fin L, ∑ k : Fin K, phi.b l k
        < (sys.zeta / ((L : ℝ) * (K : ℝ))) * ((L : ℝ) * (K : ℝ)) :=
      mul_lt_mul_of_pos_left hsum_lt (div_pos hvalid.hzeta hLK_pos)
    _ = sys.zeta := div_mul_cancel₀ _ hLK_pos.ne'

/-- Unconditional upper bound `refObjective sys phi ≤ initialUpperBound sys` for any
configuration satisfying transmit power limits and `a_l ≤ 1`, `b_{l,k} ≤ 1`. -/
theorem refObjective_le_initialUpperBound {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) (phi : NetworkConfig sys)
    (hmax : SatisfiesMaxPower sys phi.w)
    (ha : ∀ l : Fin L, phi.a l ≤ 1) (hb : ∀ (l : Fin L) (k : Fin K), phi.b l k ≤ 1) :
    refObjective sys phi ≤ initialUpperBound sys := by
  rw [refObjective_def, initialUpperBound_def]
  exact add_le_add (networkPowerObjective_le_sum_max sys hvalid phi hmax ha)
    (regTerm_le_zeta sys hvalid phi hb)

/-- Every configuration in the reformulated MI-SOCP feasible set has objective bounded above by
`initialUpperBound sys`. -/
theorem feasibleRef_refObjective_le_initialUpperBound {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) {phi : NetworkConfig sys} (hphi : phi ∈ FeasibleRef sys) :
    refObjective sys phi ≤ initialUpperBound sys := by
  rw [mem_feasibleRef_iff] at hphi
  obtain ⟨ha, hb⟩ := (isBinaryState_def phi).mp hphi.2.2.2.2
  refine refObjective_le_initialUpperBound sys hvalid phi hphi.2.1 (fun l ↦ ?_) (fun l k ↦ ?_)
  · rcases ha l with h | h <;> simp [h]
  · rcases hb l k with h | h <;> simp [h]

/-- Strict upper bound `refObjective sys phi < initialUpperBound sys` whenever at least one RRH
is in sleep mode (`a_l = 0`) or at least one user-RRH link is inactive (`b_{l,k} = 0`). -/
theorem refObjective_lt_initialUpperBound {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) (phi : NetworkConfig sys)
    (hmax : SatisfiesMaxPower sys phi.w)
    (ha : ∀ l : Fin L, phi.a l ≤ 1) (hb : ∀ (l : Fin L) (k : Fin K), phi.b l k ≤ 1)
    (hzero : (∃ l : Fin L, phi.a l = 0) ∨ (∃ (l : Fin L) (k : Fin K), phi.b l k = 0)) :
    refObjective sys phi < initialUpperBound sys := by
  rw [refObjective_def, initialUpperBound_def]
  have h1 := networkPowerObjective_le_sum_max sys hvalid phi hmax ha
  have h2 := regTerm_le_zeta sys hvalid phi hb
  rcases hzero with ⟨l₀, ha₀⟩ | ⟨l₀, k₀, hb₀⟩
  · have h1_lt : networkPowerObjective sys phi <
        ∑ l : Fin L, (sys.pCMS l + (1 / sys.eta l) * sys.PMax l) :=
      networkPowerObjective_lt_sum_max sys hvalid phi hmax ha ⟨l₀, by linarith⟩
    linarith
  · have h2_lt :
        (sys.zeta / ((L : ℝ) * (K : ℝ))) * ∑ l : Fin L, ∑ k : Fin K, phi.b l k < sys.zeta :=
      regTerm_lt_zeta sys hvalid phi hb ⟨l₀, k₀, by linarith⟩
    linarith

/-! ### Priority Metric for RRH-MU Selection -/

/-- Total cross-channel interference power `∑_{i ≠ k} ‖⟪h_{l,i}, w_{l,k}⟫‖^2` induced by
beamformer `w_{l,k}` at all other users `i ≠ k`. -/
def priorityLevelInterf {L K : ℕ} (sys : CRANSystem L K)
    (wCon : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (l : Fin L) (k : Fin K) : ℝ :=
  ∑ i ∈ Finset.univ.erase k, ‖inner ℂ (sys.h l i) (wCon l k)‖ ^ 2

lemma priorityLevelInterf_def {L K : ℕ} (sys : CRANSystem L K)
    (wCon : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (l : Fin L) (k : Fin K) :
    priorityLevelInterf sys wCon l k =
      ∑ i ∈ Finset.univ.erase k, ‖inner ℂ (sys.h l i) (wCon l k)‖ ^ 2 := by
  unfold priorityLevelInterf; rfl

/-- Total fronthaul link capacity `∑_{j=1}^L C_j` across all RRHs. -/
def totalFronthaulCapacity {L K : ℕ} (sys : CRANSystem L K) : ℕ :=
  ∑ j : Fin L, sys.C j

lemma totalFronthaulCapacity_def {L K : ℕ} (sys : CRANSystem L K) :
    totalFronthaulCapacity sys = ∑ j : Fin L, sys.C j := by
  unfold totalFronthaulCapacity; rfl

/-- Priority level `(‖⟪h_{l,k}, w_{l,k}⟫‖^2 / ∑_{i ≠ k} ‖⟪h_{l,i}, w_{l,k}⟫‖^2) * (C_l / ∑_j C_j)`
used to rank RRH-MU pairs `(l, k)` from a continuous relaxation beamformer `wCon`. -/
def priorityLevel {L K : ℕ} (sys : CRANSystem L K)
    (wCon : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (l : Fin L) (k : Fin K) : ℝ :=
  (‖inner ℂ (sys.h l k) (wCon l k)‖ ^ 2 / priorityLevelInterf sys wCon l k) *
    ((sys.C l : ℝ) / (totalFronthaulCapacity sys : ℝ))

lemma priorityLevel_def {L K : ℕ} (sys : CRANSystem L K)
    (wCon : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (l : Fin L) (k : Fin K) :
    priorityLevel sys wCon l k =
      (‖inner ℂ (sys.h l k) (wCon l k)‖ ^ 2 / priorityLevelInterf sys wCon l k) *
        ((sys.C l : ℝ) / (totalFronthaulCapacity sys : ℝ)) := by
  unfold priorityLevel; rfl

/-- Whenever the cross-user interference denominator and total fronthaul capacity are strictly
positive (avoiding division by zero), the priority level is strictly nonnegative (and strictly
positive when the desired signal and fronthaul capacity are positive). -/
theorem priorityLevel_nonneg {L K : ℕ} (sys : CRANSystem L K)
    (wCon : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (l : Fin L) (k : Fin K)
    (hInterf : 0 < priorityLevelInterf sys wCon l k)
    (hCap : 0 < totalFronthaulCapacity sys) :
    0 ≤ priorityLevel sys wCon l k := by
  rw [priorityLevel_def]
  have hCap_pos : (0 : ℝ) < (totalFronthaulCapacity sys : ℝ) := Nat.cast_pos.mpr hCap
  exact mul_nonneg (div_nonneg (sq_nonneg _) hInterf.le)
    (div_nonneg (Nat.cast_nonneg _) hCap_pos.le)

/-- Strict positivity of the priority level under positive cross-user interference, positive
desired signal response, and positive RRH fronthaul capacity. -/
theorem priorityLevel_pos {L K : ℕ} (sys : CRANSystem L K)
    (wCon : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (l : Fin L) (k : Fin K)
    (hSig : inner ℂ (sys.h l k) (wCon l k) ≠ 0)
    (hInterf : 0 < priorityLevelInterf sys wCon l k)
    (hC : 0 < sys.C l) (hCap : 0 < totalFronthaulCapacity sys) :
    0 < priorityLevel sys wCon l k := by
  rw [priorityLevel_def]
  have hSig_pos : 0 < ‖inner ℂ (sys.h l k) (wCon l k)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hSig)
  have hC_pos : (0 : ℝ) < (sys.C l : ℝ) := Nat.cast_pos.mpr hC
  have hCap_pos : (0 : ℝ) < (totalFronthaulCapacity sys : ℝ) := Nat.cast_pos.mpr hCap
  exact mul_pos (div_pos hSig_pos hInterf) (div_pos hC_pos hCap_pos)

/-- Counterexample showing that the priority interference denominator can vanish for all `(l, k)`
on a non-degenerate `2`-RRH, `2`-MU C-RAN system with nonzero channels satisfying all standing
assumptions (including `0 < C_l` and all-active primal feasibility) and an optimal continuous
relaxation solution `phiCon`. -/
theorem priorityLevel_zero_interference_counterexample :
    ∃ (sys : CRANSystem 2 2) (phiCon : NetworkConfig sys),
      sys.ValidParams ∧ (∀ l, 0 < sys.C l) ∧ (∀ l k, sys.h l k ≠ 0) ∧
        (∃ phi ∈ FeasiblePri sys, ∀ l, phi.a l = 1) ∧ IsOptimalCon sys phiCon ∧
        ∀ l k, priorityLevelInterf sys phiCon.w l k = 0 := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let h10 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 ((1 / 4 : ℝ) : ℂ)
  let sys : CRANSystem 2 2 :=
    { N := fun _ ↦ 2
      h := fun l k ↦
        if l = 0 ∧ k = 0 then e0
        else if l = 0 ∧ k = 1 then h10
        else if l = 1 ∧ k = 0 then h10
        else e0
      PMax := fun _ ↦ 4
      PCir := fun _ ↦ 11
      PSlp := fun _ ↦ 1
      eta := fun _ ↦ 1
      C := fun _ ↦ 1
      sigmaSq := fun _ ↦ 1
      gamma := fun _ ↦ 1
      zeta := 1 / 1000 }
  let w0 : (l : Fin 2) → Fin 2 → EuclideanSpace ℂ (Fin (sys.N l)) := fun l k ↦
    if l = 0 ∧ k = 0 then (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    else if l = 1 ∧ k = 1 then (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    else 0
  let phi : NetworkConfig sys :=
    { a := ![1 / 2, 1 / 2]
      b := ![![1 / 2, 0], ![0, 1 / 2]]
      w := w0 }
  let phiPri : NetworkConfig sys :=
    { a := ![1, 1]
      b := ![![1, 0], ![0, 1]]
      w := w0 }
  have he0_norm : ‖e0‖ = 1 := by
    simp [e0, PiLp.norm_single]
  have hh10_norm : ‖h10‖ = 1 / 4 := by
    simp [h10, PiLp.norm_single]
  have he0_ne : e0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he0_norm
    norm_num at he0_norm
  have hh10_ne : h10 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hh10_norm
    norm_num at hh10_norm
  have he0_inner_e0 : inner ℂ e0 e0 = (1 : ℂ) := by
    change inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 1
    rw [EuclideanSpace.inner_single_left]
    simp
  have hh10_inner_e0 : inner ℂ h10 e0 = (0 : ℂ) := by
    change inner ℂ (EuclideanSpace.single (1 : Fin 2) ((1 / 4 : ℝ) : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 0
    rw [EuclideanSpace.inner_single_left]
    simp
  have hvalid : sys.ValidParams := by
    refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l; fin_cases l <;> norm_num [sys]
    · intro l; fin_cases l <;> norm_num [sys, CRANSystem.pCMS_def]
    · intro l; fin_cases l <;> norm_num [sys]
    · intro k; fin_cases k <;> norm_num [sys]
    · intro k; fin_cases k <;> norm_num [sys]
    · norm_num [sys]
  have hC : ∀ l : Fin 2, 0 < sys.C l := fun l ↦ by fin_cases l <;> decide
  have hh_ne : ∀ l k, sys.h l k ≠ 0 := by
    intro l k
    fin_cases l <;> fin_cases k <;> simp [sys, he0_ne, hh10_ne]
  have hcross : ∀ k i : Fin 2, crossResponse sys w0 k i = if k = i then (1 : ℂ) else 0 := by
    intro k i
    rw [crossResponse_def, Fin.sum_univ_two]
    fin_cases k <;> fin_cases i
    · change inner ℂ e0 e0 + inner ℂ h10 (0 : EuclideanSpace ℂ (Fin 2)) = 1
      rw [he0_inner_e0, inner_zero_right, add_zero]
    · change inner ℂ e0 (0 : EuclideanSpace ℂ (Fin 2)) + inner ℂ h10 e0 = 0
      rw [inner_zero_right, hh10_inner_e0, add_zero]
    · change inner ℂ h10 e0 + inner ℂ e0 (0 : EuclideanSpace ℂ (Fin 2)) = 0
      rw [hh10_inner_e0, inner_zero_right, add_zero]
    · change inner ℂ h10 (0 : EuclideanSpace ℂ (Fin 2)) + inner ℂ e0 e0 = 1
      rw [inner_zero_right, he0_inner_e0, zero_add]
  have hsoc : SatisfiesSOC sys w0 := by
    rw [satisfiesSOC_def]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have hdes : desiredSignal sys w0 k = 1 := by
        rw [desiredSignal_def, ← crossResponse_def, hcross k k]; simp
      have hinterf : interferencePower sys w0 k = 0 := by
        rw [interferencePower_def]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : k ≠ i := (Finset.mem_erase.mp hi).1.symm
        rw [hcross k i, ite_eq_right hne, norm_zero, sq, zero_mul]
      rw [hdes, hinterf]
      fin_cases k <;> norm_num [sys]
    · have hdes : desiredSignal sys w0 k = 1 := by
        rw [desiredSignal_def, ← crossResponse_def, hcross k k]; simp
      rw [hdes, Complex.one_im]
  have hmaxp : SatisfiesMaxPower sys w0 := by
    rw [satisfiesMaxPower_def]
    intro l
    rw [rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
    fin_cases l <;> dsimp [w0]
    · change ‖e0‖ ^ 2 + ‖(0 : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤ sys.PMax 0
      rw [he0_norm, norm_zero]
      norm_num [sys]
    · change ‖(0 : EuclideanSpace ℂ (Fin 2))‖ ^ 2 + ‖e0‖ ^ 2 ≤ sys.PMax 1
      rw [he0_norm, norm_zero]
      norm_num [sys]
  have hpri_mem : phiPri ∈ FeasiblePri sys := by
    rw [mem_feasiblePri_iff]
    refine ⟨satisfiesSINR_of_satisfiesSOC sys hvalid.hgamma hvalid.hsigma hsoc, hmaxp, ?_, ?_, ?_⟩
    · rw [satisfiesFronthaulPri_def]
      intro l
      rw [Fin.sum_univ_two]
      fin_cases l <;> norm_num [phiPri, sys]
    · rw [userAssocLogical1_def]
      refine ⟨fun l ↦ ?_, fun l k ↦ ?_⟩
      · fin_cases l
        · constructor
          · intro hall; have h0 := hall 0; simp [phiPri] at h0
          · intro ha; simp [phiPri] at ha
        · constructor
          · intro hall; have h1 := hall 1; simp [phiPri] at h1
          · intro ha; simp [phiPri] at ha
      · fin_cases l <;> fin_cases k <;> dsimp [phiPri, w0]
        · have he0' : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) :
              EuclideanSpace ℂ (Fin (sys.N 0))) ≠ 0 := he0_ne
          simp [he0']
        · simp
        · simp
        · have he0' : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) :
              EuclideanSpace ℂ (Fin (sys.N 1))) ≠ 0 := he0_ne
          simp [he0']
    · rw [isBinaryState_def]
      exact ⟨fun l ↦ by fin_cases l <;> simp [phiPri],
        fun l k ↦ by fin_cases l <;> fin_cases k <;> simp [phiPri]⟩
  have hpri_active : ∀ l : Fin 2, phiPri.a l = 1 := fun l ↦ by fin_cases l <;> rfl
  have hcon_mem : phi ∈ FeasibleCon sys := by
    rw [mem_feasibleCon_iff]
    refine ⟨hsoc, hmaxp, ?_, ?_, ?_⟩
    · rw [satisfiesFronthaulRef_def]
      intro l
      rw [Fin.sum_univ_two]
      fin_cases l <;> norm_num [phi, sys]
    · rw [satisfiesBigMPower_def]
      have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      intro l k
      fin_cases l <;> fin_cases k <;> dsimp [phi, w0]
      · change ‖e0‖ ≤ (1 / 2 : ℝ) * Real.sqrt (sys.PMax 0)
        rw [he0_norm]; have hp : sys.PMax 0 = 4 := rfl; rw [hp, hsqrt4]; norm_num
      · simp
      · simp
      · change ‖e0‖ ≤ (1 / 2 : ℝ) * Real.sqrt (sys.PMax 1)
        rw [he0_norm]; have hp : sys.PMax 1 = 4 := rfl; rw [hp, hsqrt4]; norm_num
    · rw [isRelaxedState_def]
      exact ⟨fun l ↦ by fin_cases l <;> constructor <;> norm_num [phi],
        fun l k ↦ by fin_cases l <;> fin_cases k <;> constructor <;> norm_num [phi]⟩
  have hmin : IsMinOn (refObjective sys) (FeasibleCon sys) phi := by
    intro psi hpsi
    have hpsi_con := (mem_feasibleCon_iff sys psi).mp hpsi
    have hsoc_psi := (satisfiesSOC_def sys psi.w).mp hpsi_con.1
    have hfront_psi := (satisfiesFronthaulRef_def sys psi).mp hpsi_con.2.2.1
    have hbigM_psi := (satisfiesBigMPower_def sys psi).mp hpsi_con.2.2.2.1
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hre_lb : ∀ k : Fin 2, 1 ≤ (desiredSignal sys psi.w k).re := by
      intro k
      have hk := hsoc_psi.1 k
      have hi_nn : 0 ≤ interferencePower sys psi.w k := by
        rw [interferencePower_def]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hs : sys.sigmaSq k = 1 := rfl
      have hge1 : 1 ≤ Real.sqrt (interferencePower sys psi.w k + sys.sigmaSq k) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith only [hi_nn, hs])
      have hg : Real.sqrt (sys.gamma k) = 1 := by simp [sys]
      rw [hg] at hk
      linarith only [hge1, hk]
    have hdes0 : 1 ≤ ‖psi.w 0 0‖ + (1 / 4 : ℝ) * ‖psi.w 1 0‖ := by
      have h1 : 1 ≤ ‖desiredSignal sys psi.w 0‖ :=
        le_trans (hre_lb 0) (Complex.re_le_norm _)
      have h2 : ‖desiredSignal sys psi.w 0‖ ≤
          ‖sys.h 0 0‖ * ‖psi.w 0 0‖ + ‖sys.h 1 0‖ * ‖psi.w 1 0‖ := by
        rw [desiredSignal_def, Fin.sum_univ_two]
        have hc0 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (sys.N 0))) _ _ _
          (sys.h 0 0) (psi.w 0 0)
        have hc1 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (sys.N 1))) _ _ _
          (sys.h 1 0) (psi.w 1 0)
        exact le_trans (norm_add_le _ _) (add_le_add hc0 hc1)
      have hh00 : ‖sys.h 0 0‖ = 1 := by simpa [sys] using he0_norm
      have hh10 : ‖sys.h 1 0‖ = 1 / 4 := by simpa [sys] using hh10_norm
      rw [hh00, hh10] at h2
      linarith only [h1, h2]
    have hdes1 : 1 ≤ (1 / 4 : ℝ) * ‖psi.w 0 1‖ + ‖psi.w 1 1‖ := by
      have h1 : 1 ≤ ‖desiredSignal sys psi.w 1‖ :=
        le_trans (hre_lb 1) (Complex.re_le_norm _)
      have h2 : ‖desiredSignal sys psi.w 1‖ ≤
          ‖sys.h 0 1‖ * ‖psi.w 0 1‖ + ‖sys.h 1 1‖ * ‖psi.w 1 1‖ := by
        rw [desiredSignal_def, Fin.sum_univ_two]
        have hc0 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (sys.N 0))) _ _ _
          (sys.h 0 1) (psi.w 0 1)
        have hc1 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (sys.N 1))) _ _ _
          (sys.h 1 1) (psi.w 1 1)
        exact le_trans (norm_add_le _ _) (add_le_add hc0 hc1)
      have hh01 : ‖sys.h 0 1‖ = 1 / 4 := by simpa [sys] using hh10_norm
      have hh11 : ‖sys.h 1 1‖ = 1 := by simpa [sys] using he0_norm
      rw [hh01, hh11] at h2
      linarith only [h1, h2]
    have hb_lb : ∀ l k : Fin 2, ‖psi.w l k‖ / 2 ≤ psi.b l k := by
      intro l k
      have hm := hbigM_psi l k
      have hp : sys.PMax l = 4 := rfl
      rw [hp, hsqrt4] at hm
      linarith only [hm]
    have ha0_lb : psi.b 0 0 + psi.b 0 1 ≤ psi.a 0 := by
      have hf := hfront_psi 0
      rw [Fin.sum_univ_two] at hf
      have hc : (sys.C 0 : ℝ) = 1 := by simp [sys]
      rw [hc, mul_one] at hf
      exact hf
    have ha1_lb : psi.b 1 0 + psi.b 1 1 ≤ psi.a 1 := by
      have hf := hfront_psi 1
      rw [Fin.sum_univ_two] at hf
      have hc : (sys.C 1 : ℝ) = 1 := by simp [sys]
      rw [hc, mul_one] at hf
      exact hf
    have hq0 :
        6 + 1 / 8000 ≤
          (5 + 1 / 8000) * (‖psi.w 0 0‖ + ‖psi.w 1 0‖) +
            ‖psi.w 0 0‖ ^ 2 + ‖psi.w 1 0‖ ^ 2 := by
      have hsq0 : 0 ≤ (‖psi.w 0 0‖ - 1) ^ 2 := sq_nonneg _
      have hsq1 : 0 ≤ ‖psi.w 1 0‖ ^ 2 := sq_nonneg _
      have hn1 : 0 ≤ ‖psi.w 1 0‖ := norm_nonneg _
      linarith only [hsq0, hsq1, hn1, hdes0]
    have hq1 :
        6 + 1 / 8000 ≤
          (5 + 1 / 8000) * (‖psi.w 1 1‖ + ‖psi.w 0 1‖) +
            ‖psi.w 1 1‖ ^ 2 + ‖psi.w 0 1‖ ^ 2 := by
      have hsq0 : 0 ≤ (‖psi.w 1 1‖ - 1) ^ 2 := sq_nonneg _
      have hsq1 : 0 ≤ ‖psi.w 0 1‖ ^ 2 := sq_nonneg _
      have hn0 : 0 ≤ ‖psi.w 0 1‖ := norm_nonneg _
      linarith only [hsq0, hsq1, hn0, hdes1]
    have hphi_obj : refObjective sys phi = 12 + 1 / 4000 := by
      rw [refObjective_def, networkPowerObjective_def]
      simp_rw [Fin.sum_univ_two, rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
      have hp0 : sys.pCMS 0 = 10 := by norm_num [sys, CRANSystem.pCMS_def]
      have hp1 : sys.pCMS 1 = 10 := by norm_num [sys, CRANSystem.pCMS_def]
      have hw00 : ‖phi.w 0 0‖ = 1 := by simp [phi, w0]
      have hw11 : ‖phi.w 1 1‖ = 1 := by simp [phi, w0]
      have hw01 : phi.w 0 1 = 0 := rfl
      have hw10 : phi.w 1 0 = 0 := rfl
      rw [hp0, hp1, hw00, hw11, hw01, hw10]
      norm_num [phi, sys]
    change refObjective sys phi ≤ refObjective sys psi
    rw [hphi_obj, refObjective_def, networkPowerObjective_def]
    simp_rw [Fin.sum_univ_two, rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
    have hp0 : sys.pCMS 0 = 10 := by norm_num [sys, CRANSystem.pCMS_def]
    have hp1 : sys.pCMS 1 = 10 := by norm_num [sys, CRANSystem.pCMS_def]
    have he0' : 1 / sys.eta 0 = 1 := by norm_num [sys]
    have hz : sys.zeta / (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 1 / 4000 := by norm_num [sys]
    rw [hp0, hp1, he0', hz]
    linarith only [hq0, hq1, ha0_lb, ha1_lb, hb_lb 0 0, hb_lb 0 1, hb_lb 1 0, hb_lb 1 1]
  have hinterf_p : ∀ l k : Fin 2, priorityLevelInterf sys phi.w l k = 0 := by
    intro l k
    rw [priorityLevelInterf_def]
    have herase : ∀ j : Fin 2,
        (Finset.univ : Finset (Fin 2)).erase j = {if j = 0 then 1 else 0} := fun j ↦ by
      fin_cases j <;> decide
    rw [herase, Finset.sum_singleton]
    fin_cases l <;> fin_cases k <;> dsimp [sys, phi, w0]
    · rw [show (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = e0 from rfl, hh10_inner_e0]
      simp
    · simp
    · simp
    · rw [show (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = e0 from rfl, hh10_inner_e0]
      simp
  exact ⟨sys, phi, hvalid, hC, hh_ne, ⟨phiPri, hpri_mem, hpri_active⟩,
    (isOptimalCon_def sys phi).mpr ⟨hcon_mem, hmin⟩, hinterf_p⟩

/-! ### Fixed-Association SOCP Subproblem and Compactness Attainment -/

/-- Feasible beamformer set of the fixed-association SOCP subproblem for fixed association
indicators `a` and `b`. -/
def FeasibleSubproblem {L K : ℕ} (sys : CRANSystem L K)
    (a : Fin L → ℝ) (b : Fin L → Fin K → ℝ) :
    Set ((l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) :=
  {w | SatisfiesSOC sys w ∧
    (∀ l : Fin L, rrhTransmitPowerNormSq w l ≤ a l * sys.PMax l) ∧
    (∀ (l : Fin L) (k : Fin K), w l k = b l k • w l k)}

lemma mem_feasibleSubproblem_iff {L K : ℕ} (sys : CRANSystem L K)
    (a : Fin L → ℝ) (b : Fin L → Fin K → ℝ)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) :
    w ∈ FeasibleSubproblem sys a b ↔
      SatisfiesSOC sys w ∧
        (∀ l : Fin L, rrhTransmitPowerNormSq w l ≤ a l * sys.PMax l) ∧
        (∀ (l : Fin L) (k : Fin K), w l k = b l k • w l k) := by
  unfold FeasibleSubproblem; rfl

/-- Objective function of the fixed-association SOCP subproblem. -/
def subproblemObjective {L K : ℕ} (sys : CRANSystem L K)
    (a : Fin L → ℝ) (b : Fin L → Fin K → ℝ)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) : ℝ :=
  refObjective sys ⟨a, b, w⟩

lemma subproblemObjective_def {L K : ℕ} (sys : CRANSystem L K)
    (a : Fin L → ℝ) (b : Fin L → Fin K → ℝ)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) :
    subproblemObjective sys a b w = refObjective sys ⟨a, b, w⟩ := by
  unfold subproblemObjective; rfl

/-- Any feasible beamformer for fixed binary association indicators `a` and `b` satisfying the
fronthaul capacity constraints lifts to a feasible point of the reformulated MI-SOCP. -/
theorem subproblem_feasible_to_feasibleRef {L K : ℕ} (sys : CRANSystem L K)
    (hPMax : ∀ l : Fin L, 0 ≤ sys.PMax l)
    {a : Fin L → ℝ} {b : Fin L → Fin K → ℝ}
    (ha : ∀ l : Fin L, a l = 0 ∨ a l = 1)
    (hb : ∀ (l : Fin L) (k : Fin K), b l k = 0 ∨ b l k = 1)
    (hfront : ∀ l : Fin L, ∑ k : Fin K, b l k ≤ a l * (sys.C l : ℝ))
    {w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))}
    (hw : w ∈ FeasibleSubproblem sys a b) :
    (⟨a, b, w⟩ : NetworkConfig sys) ∈ FeasibleRef sys := by
  rw [mem_feasibleSubproblem_iff] at hw
  rw [mem_feasibleRef_iff, satisfiesMaxPower_def, satisfiesFronthaulRef_def,
    satisfiesBigMPower_def, isBinaryState_def]
  have hmax : ∀ l : Fin L, rrhTransmitPowerNormSq w l ≤ sys.PMax l := by
    intro l
    have hl := hw.2.1 l
    rcases ha l with ha0 | ha1
    · rw [ha0, zero_mul] at hl
      exact le_trans hl (hPMax l)
    · rw [ha1, one_mul] at hl
      exact hl
  refine ⟨hw.1, hmax, hfront, fun l k ↦ ?_, ⟨ha, hb⟩⟩
  dsimp only
  rcases hb l k with hb0 | hb1
  · have hw0 : w l k = 0 := by
      have hwk := hw.2.2 l k
      rw [hb0, zero_smul] at hwk
      exact hwk
    simp [hb0, hw0]
  · rw [hb1, one_mul]
    have hsq_le : ‖w l k‖ ^ 2 ≤ rrhTransmitPowerNormSq w l := by
      rw [rrhTransmitPowerNormSq_def]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (‖w l i‖)) (Finset.mem_univ k)
    have hnorm_sq : ‖w l k‖ ^ 2 ≤ sys.PMax l := le_trans hsq_le (hmax l)
    calc
      ‖w l k‖ = Real.sqrt (‖w l k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (sys.PMax l) := Real.sqrt_le_sqrt hnorm_sq

private lemma continuous_sum_finset {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert has]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `w ↦ crossResponse sys w k i` on the product Euclidean space of beamformers. -/
private lemma continuous_crossResponse {L K : ℕ} (sys : CRANSystem L K) (k i : Fin K) :
    Continuous (fun w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) ↦
      crossResponse sys w k i) := by
  have heq : (fun w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) ↦
      crossResponse sys w k i) =
      fun w ↦ ∑ l : Fin L, inner ℂ (sys.h l k) (w l i) := by
    ext w
    rw [crossResponse_def]
  rw [heq]
  refine continuous_sum_finset Finset.univ _ fun l _ ↦ ?_
  have hcoord : Continuous (fun w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) ↦
      w l i) := (continuous_apply i).comp (continuous_apply l)
  exact Continuous.inner continuous_const hcoord

private lemma continuous_desiredSignal {L K : ℕ} (sys : CRANSystem L K) (k : Fin K) :
    Continuous (fun w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) ↦
      desiredSignal sys w k) := by
  have heq : (fun w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) ↦
      desiredSignal sys w k) =
      fun w ↦ crossResponse sys w k k := by
    ext w
    rw [desiredSignal_def, crossResponse_def]
  rw [heq]
  exact continuous_crossResponse sys k k

private lemma continuous_interferencePower {L K : ℕ} (sys : CRANSystem L K) (k : Fin K) :
    Continuous (fun w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) ↦
      interferencePower sys w k) := by
  have heq : (fun w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) ↦
      interferencePower sys w k) =
      fun w ↦ ∑ i ∈ Finset.univ.erase k, ‖crossResponse sys w k i‖ ^ 2 := by
    ext w
    rw [interferencePower_def]
  rw [heq]
  refine continuous_sum_finset (Finset.univ.erase k) _ fun i _ ↦ ?_
  exact ((continuous_crossResponse sys k i).norm).pow 2

private lemma continuous_rrhTransmitPowerNormSq {L K : ℕ} {N : Fin L → ℕ} (l : Fin L) :
    Continuous (fun w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (N l)) ↦
      rrhTransmitPowerNormSq w l) := by
  have heq : (fun w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (N l)) ↦
      rrhTransmitPowerNormSq w l) = fun w ↦ ∑ k : Fin K, ‖w l k‖ ^ 2 := by
    ext w
    rw [rrhTransmitPowerNormSq_def]
  rw [heq]
  refine continuous_sum_finset Finset.univ _ fun k _ ↦ ?_
  exact (((continuous_apply k).comp (continuous_apply l)).norm).pow 2

/-- Continuity of the fixed-association subproblem objective `subproblemObjective sys a b`. -/
theorem continuous_subproblemObjective {L K : ℕ} (sys : CRANSystem L K)
    (a : Fin L → ℝ) (b : Fin L → Fin K → ℝ) :
    Continuous (subproblemObjective sys a b) := by
  have hfn : subproblemObjective sys a b = fun w ↦
      (∑ l : Fin L, (a l * sys.pCMS l + (1 / sys.eta l) * rrhTransmitPowerNormSq w l)) +
        (sys.zeta / ((L : ℝ) * (K : ℝ))) * ∑ l : Fin L, ∑ k : Fin K, b l k := by
    ext w
    rw [subproblemObjective_def, refObjective_def, networkPowerObjective_def]
  rw [hfn]
  refine Continuous.add ?_ continuous_const
  refine continuous_sum_finset Finset.univ _ fun l _ ↦ ?_
  exact continuous_const.add (continuous_const.mul (continuous_rrhTransmitPowerNormSq l))

/-- Every fixed-association subproblem feasible set `FeasibleSubproblem sys a b` is compact in the
product topology on `(l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))`. -/
theorem isCompact_feasibleSubproblem {L K : ℕ} (sys : CRANSystem L K)
    (a : Fin L → ℝ) (b : Fin L → Fin K → ℝ) :
    IsCompact (FeasibleSubproblem sys a b) := by
  let R : Fin L → ℝ := fun l ↦ Real.sqrt (max (a l * sys.PMax l) 0)
  let box : Set ((l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) :=
    {w | ∀ l : Fin L, ∀ k : Fin K,
      w l k ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (sys.N l))) (R l)}
  have hbox_compact : IsCompact box := by
    have hinner : ∀ l : Fin L,
        IsCompact {v : Fin K → EuclideanSpace ℂ (Fin (sys.N l)) |
          ∀ k : Fin K, v k ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (sys.N l))) (R l)} := by
      intro l
      exact isCompact_pi_infinite fun _ ↦ isCompact_closedBall _ _
    exact isCompact_pi_infinite hinner
  have hsub : FeasibleSubproblem sys a b ⊆ box := by
    intro w hw l k
    rw [mem_feasibleSubproblem_iff] at hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq_le : ‖w l k‖ ^ 2 ≤ rrhTransmitPowerNormSq w l := by
      rw [rrhTransmitPowerNormSq_def]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖w l j‖)) (Finset.mem_univ k)
    have hle : ‖w l k‖ ^ 2 ≤ max (a l * sys.PMax l) 0 :=
      le_trans (le_trans hsq_le (hw.2.1 l)) (le_max_left _ _)
    calc
      ‖w l k‖ = Real.sqrt (‖w l k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ R l := Real.sqrt_le_sqrt hle
  have hclosed_soc : IsClosed {w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) |
      SatisfiesSOC sys w} := by
    have heq : {w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) | SatisfiesSOC sys w} =
        (⋂ k : Fin K, {w | Real.sqrt (interferencePower sys w k + sys.sigmaSq k) ≤
          (1 / Real.sqrt (sys.gamma k)) * (desiredSignal sys w k).re}) ∩
        (⋂ k : Fin K, {w | (desiredSignal sys w k).im = 0}) := by
      ext w
      simp [satisfiesSOC_def]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun k ↦ ?_) (isClosed_iInter fun k ↦ ?_)
    · refine isClosed_le ?_ ?_
      · exact Real.continuous_sqrt.comp ((continuous_interferencePower sys k).add continuous_const)
      · exact continuous_const.mul (Complex.continuous_re.comp (continuous_desiredSignal sys k))
    · refine isClosed_eq ?_ continuous_const
      exact Complex.continuous_im.comp (continuous_desiredSignal sys k)
  have hclosed_pow : IsClosed {w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) |
      ∀ l : Fin L, rrhTransmitPowerNormSq w l ≤ a l * sys.PMax l} := by
    have heq : {w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) |
        ∀ l : Fin L, rrhTransmitPowerNormSq w l ≤ a l * sys.PMax l} =
        ⋂ l : Fin L, {w | rrhTransmitPowerNormSq w l ≤ a l * sys.PMax l} := by
      ext w
      simp
    rw [heq]
    exact isClosed_iInter fun l ↦ isClosed_le (continuous_rrhTransmitPowerNormSq l) continuous_const
  have hclosed_supp : IsClosed {w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) |
      ∀ (l : Fin L) (k : Fin K), w l k = b l k • w l k} := by
    have heq : {w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) |
        ∀ (l : Fin L) (k : Fin K), w l k = b l k • w l k} =
        ⋂ l : Fin L, ⋂ k : Fin K, {w | w l k = b l k • w l k} := by
      ext w
      simp
    rw [heq]
    refine isClosed_iInter fun l ↦ isClosed_iInter fun k ↦ ?_
    have hcoord : Continuous (fun w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) ↦
        w l k) := (continuous_apply k).comp (continuous_apply l)
    have hsmul : Continuous (fun w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) ↦
        b l k • w l k) := hcoord.const_smul (b l k)
    exact isClosed_eq hcoord hsmul
  have hclosed : IsClosed (FeasibleSubproblem sys a b) := by
    have heq : FeasibleSubproblem sys a b =
        {w | SatisfiesSOC sys w} ∩
          ({w | ∀ l : Fin L, rrhTransmitPowerNormSq w l ≤ a l * sys.PMax l} ∩
            {w | ∀ (l : Fin L) (k : Fin K), w l k = b l k • w l k}) := by
      ext w
      simp [mem_feasibleSubproblem_iff]
    rw [heq]
    exact hclosed_soc.inter (hclosed_pow.inter hclosed_supp)
  exact hbox_compact.of_isClosed_subset hclosed hsub

/-- Every nonempty fixed-association subproblem attains its global minimum objective value. -/
theorem exists_isMinOn_feasibleSubproblem {L K : ℕ} (sys : CRANSystem L K)
    (a : Fin L → ℝ) (b : Fin L → Fin K → ℝ)
    (hne : (FeasibleSubproblem sys a b).Nonempty) :
    ∃ w ∈ FeasibleSubproblem sys a b,
      IsMinOn (subproblemObjective sys a b) (FeasibleSubproblem sys a b) w :=
  (isCompact_feasibleSubproblem sys a b).exists_isMinOn hne
    (continuous_subproblemObjective sys a b).continuousOn

/-- Specification of an exact solver for the fixed-association SOCP subproblem: `solve a b = none`
if and only if `FeasibleSubproblem sys a b = ∅`, and `solve a b = some v` implies `v` is the
global minimum objective attained on `FeasibleSubproblem sys a b`. -/
def IsExactSubproblemSolver {L K : ℕ} (sys : CRANSystem L K)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ) : Prop :=
  (∀ (a : Fin L → ℝ) (b : Fin L → Fin K → ℝ),
      solve a b = none ↔ FeasibleSubproblem sys a b = ∅) ∧
    (∀ (a : Fin L → ℝ) (b : Fin L → Fin K → ℝ) (v : ℝ),
      solve a b = some v →
        ∃ w ∈ FeasibleSubproblem sys a b,
          IsMinOn (subproblemObjective sys a b) (FeasibleSubproblem sys a b) w ∧
            subproblemObjective sys a b w = v)

lemma isExactSubproblemSolver_def {L K : ℕ} (sys : CRANSystem L K)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ) :
    IsExactSubproblemSolver sys solve ↔
      (∀ (a : Fin L → ℝ) (b : Fin L → Fin K → ℝ),
          solve a b = none ↔ FeasibleSubproblem sys a b = ∅) ∧
        (∀ (a : Fin L → ℝ) (b : Fin L → Fin K → ℝ) (v : ℝ),
          solve a b = some v →
            ∃ w ∈ FeasibleSubproblem sys a b,
              IsMinOn (subproblemObjective sys a b) (FeasibleSubproblem sys a b) w ∧
                subproblemObjective sys a b w = v) := by
  unfold IsExactSubproblemSolver; rfl

/-- Constructive (noncomputable) exact subproblem solver built directly from compactness attainment
on `FeasibleSubproblem sys a b`, proving that `IsExactSubproblemSolver sys` is unconditionally
inhabited for every C-RAN system without relying on unproved oracle assumptions. -/
def exactSubproblemSolver {L K : ℕ} (sys : CRANSystem L K)
    (a : Fin L → ℝ) (b : Fin L → Fin K → ℝ) : Option ℝ := by
  classical
  exact if hne : (FeasibleSubproblem sys a b).Nonempty then
    some (subproblemObjective sys a b
      (Classical.choose (exists_isMinOn_feasibleSubproblem sys a b hne)))
  else
    none

/-- The constructed `exactSubproblemSolver sys` unconditionally satisfies
`IsExactSubproblemSolver sys`. -/
theorem exactSubproblemSolver_spec {L K : ℕ} (sys : CRANSystem L K) :
    IsExactSubproblemSolver sys (exactSubproblemSolver sys) := by
  rw [isExactSubproblemSolver_def]
  refine ⟨fun a b ↦ ?_, fun a b v hv ↦ ?_⟩
  · classical
    unfold exactSubproblemSolver
    split_ifs with hne
    · simp [Set.nonempty_iff_ne_empty.mp hne]
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  · classical
    unfold exactSubproblemSolver at hv
    split_ifs at hv with hne
    simp only [Option.some.injEq] at hv
    have hspec := Classical.choose_spec (exists_isMinOn_feasibleSubproblem sys a b hne)
    exact ⟨_, hspec.1, hspec.2, hv⟩

/-- When `FeasibleSubproblem sys a b` is nonempty, `exactSubproblemSolver sys a b` returns
`some v` where `v` is the minimum objective over `FeasibleSubproblem sys a b`. -/
lemma exactSubproblemSolver_eq_some_of_nonempty {L K : ℕ} (sys : CRANSystem L K)
    {a : Fin L → ℝ} {b : Fin L → Fin K → ℝ}
    (hne : (FeasibleSubproblem sys a b).Nonempty) :
    ∃ v : ℝ, exactSubproblemSolver sys a b = some v ∧
      ∃ w ∈ FeasibleSubproblem sys a b,
        IsMinOn (subproblemObjective sys a b) (FeasibleSubproblem sys a b) w ∧
          subproblemObjective sys a b w = v := by
  have hspec := exactSubproblemSolver_spec sys
  rcases hres : exactSubproblemSolver sys a b with _ | v
  · exfalso
    have hemp := (hspec.1 a b).mp hres
    rw [hemp] at hne
    exact Set.not_nonempty_empty hne
  · obtain ⟨w, hw, hmin, hv⟩ := hspec.2 a b v hres
    exact ⟨v, rfl, w, hw, hmin, hv⟩

/-- When `FeasibleSubproblem sys a b = ∅`, `exactSubproblemSolver sys a b = none`. -/
lemma exactSubproblemSolver_eq_none_of_empty {L K : ℕ} (sys : CRANSystem L K)
    {a : Fin L → ℝ} {b : Fin L → Fin K → ℝ}
    (hemp : FeasibleSubproblem sys a b = ∅) :
    exactSubproblemSolver sys a b = none :=
  ((exactSubproblemSolver_spec sys).1 a b).mpr hemp

end Papers.arxiv_1606_07241
