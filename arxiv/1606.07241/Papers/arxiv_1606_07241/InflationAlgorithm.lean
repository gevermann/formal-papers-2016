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

public import Papers.arxiv_1606_07241.ContinuousRelaxation

/-!
# Low-Complexity Inflation Algorithm

- **Source correspondence (`arXiv:1606.07241v1`, Section IV, Algorithm 1)**:
  - `InflationState`, `initInflationState`, `selectMaxPriorityPair`, `inflationStep`,
    `runInflationAlgorithm`: Iteration state, initialization (`CRAN.tex:335`, Alg. 1 line 1),
    maximum-priority RRH-MU selection (`CRAN.tex:345`, Alg. 1 line 3), single-step transition
    (`CRAN.tex:347-386`, Alg. 1 lines 3–17), and recursive execution.
  - `runInflationAlgorithm_terminates_empty`, `runInflationAlgorithm_steps_le_card`,
    `runInflationAlgorithm_init_steps_le`: Finite termination with `\mathcal{U}^{(n)} = \emptyset`
    and polynomial loop-iteration bound `steps ≤ L * K` (`CRAN.tex:408`).
  - `ValidInflationState`, `validInflationState_init`, `inflationStep_valid_and_obj_le`,
    `runInflationAlgorithm_valid`, `runInflationAlgorithm_obj_le`,
    `runInflationAlgorithm_feasibleRef_of_lt`: Invariant preservation, monotone non-increasing
    objective `\hat{F}^{(n)} ≤ \hat{F}^{(n-1)}`, and MI-SOCP feasibility whenever
    `final.obj < \hat{F}^{(0)}` (`CRAN.tex:356-386`).
  - `runInflationAlgorithm_exact_valid`, `runInflationAlgorithm_exact_obj_le`,
    `runInflationAlgorithm_exact_feasibleRef_of_lt`,
    `runInflationAlgorithm_fromCon_feasibleRef_of_lt`: Direct instantiations using the
    compactness-based `exactSubproblemSolver` and `priorityLevel sys phiCon.w` from an optimal
    continuous-relaxation solution `IsOptimalCon sys phiCon`.
  - `activeAssociationsCount`, `rrh_saturated_removes_from_U`,
    `nonreverting_rrh_selections_le_min`: Fronthaul saturation pruning and non-reverting
    association bound `∑_{l=1}^L min(C_l, K) ≤ ∑_{l=1}^L C_l`.
- **Formalization notes**:
  - `CRAN.tex:408` states that Algorithm 1 solves `(\sum_{l \in \mathcal{L}} C_l + 1)` SOCP
    problems because an RRH cannot serve further MUs once fronthaul capacity `C_l` is reached.
    Because reverted steps (`v > st.obj`) restore `b_{l*,k*} = 0` while still solving an SOCP
    subproblem, total loop iterations can exceed `\sum_l C_l + 1` (up to `L * K`, i.e., `L * K + 1`
    total SOCPs including `\mathscr{P}^{(con)}`). See `AlgorithmCounterexample.lean` and
    `Papers/arxiv_1606_07241/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1606_07241

/-- Iteration state of the inflation algorithm at step `n`. -/
@[ext]
structure InflationState (L K : ℕ) where
  /-- Indeterminate RRH-MU pair set `𝒰^{(n)}`. -/
  U : Finset (Fin L × Fin K)
  /-- RRH power activity indicators `a_l^{(n)}`. -/
  a : Fin L → ℝ
  /-- User association indicators `b_{l,k}^{(n)}`. -/
  b : Fin L → Fin K → ℝ
  /-- Current objective upper bound `F̂^{(n)}`. -/
  obj : ℝ
  /-- Iteration counter `n`. -/
  steps : ℕ

/-- Initial state of the inflation algorithm: `𝒰^{(0)} = ℒ × 𝒦`, `a_l^{(0)} = 0`,
`b_{l,k}^{(0)} = 0`, `F̂^{(0)} = ∑_l (P_l^{CMS} + (1/η_l) P_l^{MAX}) + ζ`, and `steps = 0`. -/
@[expose]
def initInflationState {L K : ℕ} (sys : CRANSystem L K) : InflationState L K where
  U := Finset.univ
  a := fun _ ↦ 0
  b := fun _ _ ↦ 0
  obj := initialUpperBound sys
  steps := 0

@[simp]
lemma initInflationState_U {L K : ℕ} (sys : CRANSystem L K) :
    (initInflationState sys).U = Finset.univ := rfl

@[simp]
lemma initInflationState_a {L K : ℕ} (sys : CRANSystem L K) :
    (initInflationState sys).a = fun _ ↦ 0 := rfl

@[simp]
lemma initInflationState_b {L K : ℕ} (sys : CRANSystem L K) :
    (initInflationState sys).b = fun _ _ ↦ 0 := rfl

@[simp]
lemma initInflationState_obj {L K : ℕ} (sys : CRANSystem L K) :
    (initInflationState sys).obj = initialUpperBound sys := rfl

@[simp]
lemma initInflationState_steps {L K : ℕ} (sys : CRANSystem L K) :
    (initInflationState sys).steps = 0 := rfl

/-- Selects a pair `(l*, k*) ∈ U` maximizing the priority level `α_{l,k}` over the nonempty
indeterminate set `U`. -/
def selectMaxPriorityPair {L K : ℕ} (alpha : Fin L → Fin K → ℝ)
    (U : Finset (Fin L × Fin K)) (hU : U.Nonempty) : Fin L × Fin K :=
  Classical.choose (U.exists_max_image (fun p ↦ alpha p.1 p.2) hU)

/-- The pair chosen by `selectMaxPriorityPair` belongs to `U`. -/
lemma selectMaxPriorityPair_mem {L K : ℕ} (alpha : Fin L → Fin K → ℝ)
    (U : Finset (Fin L × Fin K)) (hU : U.Nonempty) :
    selectMaxPriorityPair alpha U hU ∈ U :=
  (Classical.choose_spec (U.exists_max_image (fun p ↦ alpha p.1 p.2) hU)).1

/-- The pair chosen by `selectMaxPriorityPair` maximizes `α_{l,k}` over `U`. -/
lemma selectMaxPriorityPair_isMax {L K : ℕ} (alpha : Fin L → Fin K → ℝ)
    (U : Finset (Fin L × Fin K)) (hU : U.Nonempty) :
    ∀ q ∈ U, alpha q.1 q.2 ≤
      alpha (selectMaxPriorityPair alpha U hU).1 (selectMaxPriorityPair alpha U hU).2 :=
  (Classical.choose_spec (U.exists_max_image (fun p ↦ alpha p.1 p.2) hU)).2

/-- Executes one iteration of the inflation algorithm, returning `st` unchanged when
`st.U = ∅`. -/
def inflationStep {L K : ℕ} (sys : CRANSystem L K)
    (alpha : Fin L → Fin K → ℝ)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ)
    (st : InflationState L K) : InflationState L K :=
  if hU : st.U.Nonempty then
    let p := selectMaxPriorityPair alpha st.U hU
    let lStar := p.1
    let kStar := p.2
    let b1 := Function.update st.b lStar (Function.update (st.b lStar) kStar 1)
    let a1 := Function.update st.a lStar 1
    let U1 := st.U.erase p
    let U2 :=
      if (∑ k : Fin K, b1 lStar k) = (sys.C lStar : ℝ) then
        U1.filter (fun q ↦ q.1 ≠ lStar)
      else
        U1
    match solve a1 b1 with
    | none =>
      { U := U2, a := a1, b := b1, obj := initialUpperBound sys, steps := st.steps + 1 }
    | some v =>
      if v > st.obj then
        let b2 := Function.update b1 lStar (Function.update (b1 lStar) kStar 0)
        let a2 := Function.update a1 lStar (if ∃ k : Fin K, b2 lStar k = 1 then 1 else 0)
        { U := U2, a := a2, b := b2, obj := st.obj, steps := st.steps + 1 }
      else
        { U := U2, a := a1, b := b1, obj := v, steps := st.steps + 1 }
  else
    st

/-- Equational unfolding of `inflationStep` when `st.U` is nonempty. -/
lemma inflationStep_eq_of_nonempty {L K : ℕ} (sys : CRANSystem L K)
    (alpha : Fin L → Fin K → ℝ)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ)
    (st : InflationState L K) (hU : st.U.Nonempty) :
    let p := selectMaxPriorityPair alpha st.U hU
    let b1 := Function.update st.b p.1 (Function.update (st.b p.1) p.2 1)
    let a1 := Function.update st.a p.1 1
    let U1 := st.U.erase p
    let U2 :=
      if (∑ k : Fin K, b1 p.1 k) = (sys.C p.1 : ℝ) then
        U1.filter (fun q ↦ q.1 ≠ p.1)
      else
        U1
    inflationStep sys alpha solve st =
      match solve a1 b1 with
      | none =>
        { U := U2, a := a1, b := b1, obj := initialUpperBound sys, steps := st.steps + 1 }
      | some v =>
        if v > st.obj then
          let b2 := Function.update b1 p.1 (Function.update (b1 p.1) p.2 0)
          let a2 := Function.update a1 p.1 (if ∃ k : Fin K, b2 p.1 k = 1 then 1 else 0)
          { U := U2, a := a2, b := b2, obj := st.obj, steps := st.steps + 1 }
        else
          { U := U2, a := a1, b := b1, obj := v, steps := st.steps + 1 } := by
  unfold inflationStep
  simp only [hU, ↓reduceDIte]
  rfl

/-- Equational unfolding of `inflationStep` when `st.U` is empty. -/
lemma inflationStep_eq_of_not_nonempty {L K : ℕ} (sys : CRANSystem L K)
    (alpha : Fin L → Fin K → ℝ)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ)
    (st : InflationState L K) (hU : ¬ st.U.Nonempty) :
    inflationStep sys alpha solve st = st := by
  unfold inflationStep
  simp only [hU, ↓reduceDIte]

/-- Each iteration of the inflation algorithm strictly decreases the cardinality of the
indeterminate set `𝒰^{(n)}` whenever `𝒰^{(n)}` is nonempty. -/
theorem inflationStep_card_lt {L K : ℕ} (sys : CRANSystem L K)
    (alpha : Fin L → Fin K → ℝ)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ)
    (st : InflationState L K) (hU : st.U.Nonempty) :
    (inflationStep sys alpha solve st).U.card < st.U.card := by
  rw [inflationStep_eq_of_nonempty sys alpha solve st hU]
  dsimp only
  set p := selectMaxPriorityPair alpha st.U hU
  have hp : p ∈ st.U := selectMaxPriorityPair_mem alpha st.U hU
  have hU1_lt : (st.U.erase p).card < st.U.card := Finset.card_erase_lt_of_mem hp
  have hU2_le :
      (if (∑ k : Fin K,
            Function.update st.b p.1 (Function.update (st.b p.1) p.2 1) p.1 k) =
          (sys.C p.1 : ℝ) then
        (st.U.erase p).filter (fun q ↦ q.1 ≠ p.1)
      else
        st.U.erase p).card ≤ (st.U.erase p).card := by
    split_ifs
    · exact Finset.card_filter_le _ _
    · exact le_rfl
  cases solve (Function.update st.a p.1 1)
      (Function.update st.b p.1 (Function.update (st.b p.1) p.2 1)) with
  | none => exact lt_of_le_of_lt hU2_le hU1_lt
  | some v =>
    dsimp only
    by_cases hv : v > st.obj <;> simp only [hv, ↓reduceIte] <;> exact lt_of_le_of_lt hU2_le hU1_lt

/-- Runs the inflation algorithm iteratively until the indeterminate set `𝒰^{(n)}` becomes
empty. -/
def runInflationAlgorithm {L K : ℕ} (sys : CRANSystem L K)
    (alpha : Fin L → Fin K → ℝ)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ)
    (st : InflationState L K) : InflationState L K :=
  if _hU : st.U.Nonempty then
    runInflationAlgorithm sys alpha solve (inflationStep sys alpha solve st)
  else
    st
termination_by st.U.card
decreasing_by
  exact inflationStep_card_lt sys alpha solve st _hU

/-- Equational unfolding of `runInflationAlgorithm` when `st.U` is nonempty. -/
lemma runInflationAlgorithm_eq_of_nonempty {L K : ℕ} (sys : CRANSystem L K)
    (alpha : Fin L → Fin K → ℝ)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ)
    (st : InflationState L K) (hU : st.U.Nonempty) :
    runInflationAlgorithm sys alpha solve st =
      runInflationAlgorithm sys alpha solve (inflationStep sys alpha solve st) := by
  rw [runInflationAlgorithm]
  simp only [hU, ↓reduceDIte]

/-- Equational unfolding of `runInflationAlgorithm` when `st.U` is empty. -/
lemma runInflationAlgorithm_eq_of_not_nonempty {L K : ℕ} (sys : CRANSystem L K)
    (alpha : Fin L → Fin K → ℝ)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ)
    (st : InflationState L K) (hU : ¬ st.U.Nonempty) :
    runInflationAlgorithm sys alpha solve st = st := by
  rw [runInflationAlgorithm]
  simp only [hU, ↓reduceDIte]

/-! ### Convergence, Complexity, Monotonicity, and Feasibility of the Inflation Algorithm -/

/-- The inflation algorithm terminates with an empty indeterminate pair set `𝒰^{(n)} = ∅`. -/
theorem runInflationAlgorithm_terminates_empty {L K : ℕ} (sys : CRANSystem L K)
    (alpha : Fin L → Fin K → ℝ)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ)
    (st : InflationState L K) :
    (runInflationAlgorithm sys alpha solve st).U = ∅ := by
  rw [runInflationAlgorithm]
  split_ifs with hU
  · exact runInflationAlgorithm_terminates_empty sys alpha solve
      (inflationStep sys alpha solve st)
  · exact Finset.not_nonempty_iff_eq_empty.mp hU
termination_by st.U.card
decreasing_by
  exact inflationStep_card_lt sys alpha solve st hU

private lemma inflationStep_steps_of_nonempty {L K : ℕ} (sys : CRANSystem L K)
    (alpha : Fin L → Fin K → ℝ)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ)
    (st : InflationState L K) (hU : st.U.Nonempty) :
    (inflationStep sys alpha solve st).steps = st.steps + 1 := by
  rw [inflationStep_eq_of_nonempty sys alpha solve st hU]
  dsimp only
  cases solve _ _ with
  | none => rfl
  | some v =>
    dsimp only
    split_ifs <;> rfl

/-- Total number of iterations executed by the inflation algorithm from state `st` is at most
`st.steps + st.U.card`. -/
theorem runInflationAlgorithm_steps_le_card {L K : ℕ} (sys : CRANSystem L K)
    (alpha : Fin L → Fin K → ℝ)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ)
    (st : InflationState L K) :
    (runInflationAlgorithm sys alpha solve st).steps ≤ st.steps + st.U.card := by
  rw [runInflationAlgorithm]
  split_ifs with hU
  · have hstep := inflationStep_steps_of_nonempty sys alpha solve st hU
    have hcard := inflationStep_card_lt sys alpha solve st hU
    have hih := runInflationAlgorithm_steps_le_card sys alpha solve
      (inflationStep sys alpha solve st)
    omega
  · omega
termination_by st.U.card
decreasing_by
  exact inflationStep_card_lt sys alpha solve st hU

/-- Starting from `initInflationState sys`, the inflation algorithm terminates in at most `L * K`
loop iterations (solving at most `L * K + 1` SOCPs including the initial continuous relaxation). -/
theorem runInflationAlgorithm_init_steps_le {L K : ℕ} (sys : CRANSystem L K)
    (alpha : Fin L → Fin K → ℝ)
    (solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ) :
    (runInflationAlgorithm sys alpha solve (initInflationState sys)).steps ≤ L * K := by
  have h := runInflationAlgorithm_steps_le_card sys alpha solve (initInflationState sys)
  simpa using h

/-- Structural and algorithmic invariants preserved across iterations of the inflation algorithm. -/
structure ValidInflationState {L K : ℕ} (sys : CRANSystem L K)
    (st : InflationState L K) : Prop where
  /-- RRH activity indicators remain binary (`a_l ∈ {0, 1}`). -/
  hbin_a : ∀ l : Fin L, st.a l = 0 ∨ st.a l = 1
  /-- User association indicators remain binary (`b_{l,k} ∈ {0, 1}`). -/
  hbin_b : ∀ (l : Fin L) (k : Fin K), st.b l k = 0 ∨ st.b l k = 1
  /-- Each RRH is active iff at least one user is associated with it (`a_l = max_k b_{l,k}`). -/
  ha_eq : ∀ l : Fin L, st.a l = if ∃ k : Fin K, st.b l k = 1 then 1 else 0
  /-- Indeterminate pairs `(l, k) ∈ 𝒰^{(n)}` still have `b_{l,k}^{(n)} = 0`. -/
  hU_zero : ∀ q ∈ st.U, st.b q.1 q.2 = 0
  /-- Fronthaul link capacity `∑_k b_{l,k}^{(n)} ≤ C_l` holds at every RRH. -/
  hfront : ∀ l : Fin L, ∑ k : Fin K, st.b l k ≤ (sys.C l : ℝ)
  /-- Once RRH `l` reaches fronthaul capacity `C_l`, no pairs `(l, k)` remain in `𝒰^{(n)}`. -/
  hU_cap : ∀ l : Fin L, ∑ k : Fin K, st.b l k = (sys.C l : ℝ) → ∀ k : Fin K, (l, k) ∉ st.U
  /-- Objective value never exceeds the initial upper bound `F̂^{(0)}`. -/
  hobj_le : st.obj ≤ initialUpperBound sys
  /-- Whenever `obj < F̂^{(0)}`, `obj` is attained by a feasible subproblem beamformer. -/
  hobj_lt : st.obj < initialUpperBound sys →
    ∃ w ∈ FeasibleSubproblem sys st.a st.b, subproblemObjective sys st.a st.b w = st.obj

/-- The initial state `initInflationState sys` satisfies `ValidInflationState` whenever every
RRH has positive fronthaul capacity `C_l > 0`. -/
theorem validInflationState_init {L K : ℕ} (sys : CRANSystem L K)
    (hC : ∀ l : Fin L, 0 < sys.C l) :
    ValidInflationState sys (initInflationState sys) where
  hbin_a _ := Or.inl rfl
  hbin_b _ _ := Or.inl rfl
  ha_eq _ := by simp
  hU_zero _ _ := rfl
  hfront _ := by simp
  hU_cap l hsum _ _ := by
    simp only [initInflationState_b, Finset.sum_const_zero] at hsum
    have hpos : (0 : ℝ) < (sys.C l : ℝ) := Nat.cast_pos.mpr (hC l)
    linarith
  hobj_le := le_rfl
  hobj_lt h := False.elim (lt_irrefl _ h)

private lemma feasibleSubproblem_mono_activate {L K : ℕ} (sys : CRANSystem L K)
    (hPMax : ∀ l : Fin L, 0 ≤ sys.PMax l)
    {a : Fin L → ℝ} {b : Fin L → Fin K → ℝ}
    (ha : ∀ l : Fin L, a l = 0 ∨ a l = 1)
    (lStar : Fin L) (kStar : Fin K) :
    FeasibleSubproblem sys a b ⊆
      FeasibleSubproblem sys (Function.update a lStar 1)
        (Function.update b lStar (Function.update (b lStar) kStar 1)) := by
  intro w hw
  rw [mem_feasibleSubproblem_iff] at hw ⊢
  refine ⟨hw.1, fun l ↦ ?_, fun l k ↦ ?_⟩
  · by_cases hl : l = lStar
    · rw [hl, Function.update_self, one_mul]
      have h1 := hw.2.1 lStar
      rcases ha lStar with ha0 | ha1
      · rw [ha0, zero_mul] at h1
        exact le_trans h1 (hPMax lStar)
      · rw [ha1, one_mul] at h1
        exact h1
    · rw [Function.update_of_ne hl]
      exact hw.2.1 l
  · by_cases hl : l = lStar
    · rw [hl, Function.update_self]
      by_cases hk : k = kStar
      · rw [hk, Function.update_self, one_smul]
      · rw [Function.update_of_ne hk]
        exact hw.2.2 lStar k
    · rw [Function.update_of_ne hl]
      exact hw.2.2 l k

private lemma sum_binary_eq_card_filter {K : ℕ} (f : Fin K → ℝ)
    (hf : ∀ k : Fin K, f k = 0 ∨ f k = 1) :
    ∑ k : Fin K, f k = ((Finset.univ.filter fun k : Fin K ↦ f k = 1).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases hf k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- One step of the inflation algorithm preserves `ValidInflationState` and never increases
`obj`. -/
theorem inflationStep_valid_and_obj_le {L K : ℕ} (sys : CRANSystem L K)
    (hPMax : ∀ l : Fin L, 0 ≤ sys.PMax l)
    (alpha : Fin L → Fin K → ℝ)
    {solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ}
    (hsolve : IsExactSubproblemSolver sys solve)
    {st : InflationState L K} (hst : ValidInflationState sys st) :
    ValidInflationState sys (inflationStep sys alpha solve st) ∧
      (inflationStep sys alpha solve st).obj ≤ st.obj := by
  by_cases hU : st.U.Nonempty
  · rw [inflationStep_eq_of_nonempty sys alpha solve st hU]
    dsimp only
    set p := selectMaxPriorityPair alpha st.U hU
    set lStar := p.1
    set kStar := p.2
    have hp_mem : (lStar, kStar) ∈ st.U := selectMaxPriorityPair_mem alpha st.U hU
    have hb_old0 : st.b lStar kStar = 0 := hst.hU_zero (lStar, kStar) hp_mem
    set b1 := Function.update st.b lStar (Function.update (st.b lStar) kStar 1)
    set a1 := Function.update st.a lStar 1
    set U1 := st.U.erase p
    set U2 :=
      if (∑ k : Fin K, b1 lStar k) = (sys.C lStar : ℝ) then
        U1.filter (fun q ↦ q.1 ≠ lStar)
      else
        U1
    have hbin_a1 : ∀ l : Fin L, a1 l = 0 ∨ a1 l = 1 := by
      intro l
      by_cases hl : l = lStar
      · rw [hl]; simp [a1]
      · simp [a1, Function.update_of_ne hl, hst.hbin_a l]
    have hbin_b1 : ∀ (l : Fin L) (k : Fin K), b1 l k = 0 ∨ b1 l k = 1 := by
      intro l k
      by_cases hl : l = lStar
      · rw [hl]
        by_cases hk : k = kStar
        · rw [hk]; simp [b1]
        · simp [b1, Function.update_of_ne hk, hst.hbin_b lStar k]
      · simp [b1, Function.update_of_ne hl, hst.hbin_b l k]
    have ha_eq1 : ∀ l : Fin L, a1 l = if ∃ k : Fin K, b1 l k = 1 then 1 else 0 := by
      intro l
      by_cases hl : l = lStar
      · rw [hl]
        have hex : ∃ k : Fin K, b1 lStar k = 1 := ⟨kStar, by simp [b1]⟩
        simp [a1, hex]
      · simp [a1, b1, Function.update_of_ne hl, hst.ha_eq l]
    have hU_zero1 : ∀ q ∈ U2, b1 q.1 q.2 = 0 := by
      intro q hq
      have hqU1 : q ∈ U1 := by
        dsimp [U2] at hq
        split_ifs at hq
        · exact (Finset.mem_filter.mp hq).1
        · exact hq
      have hq_ne : q ≠ (lStar, kStar) := (Finset.mem_erase.mp hqU1).1
      have hq_mem : q ∈ st.U := (Finset.mem_erase.mp hqU1).2
      have hq0 : st.b q.1 q.2 = 0 := hst.hU_zero q hq_mem
      have hb1_eq : b1 q.1 q.2 = st.b q.1 q.2 := by
        by_cases hl : q.1 = lStar
        · have hk : q.2 ≠ kStar := fun hk' ↦ hq_ne (Prod.ext hl hk')
          simp [b1, hl, Function.update_of_ne hk]
        · simp [b1, Function.update_of_ne hl]
      rw [hb1_eq, hq0]
    have hsum_lStar : ∑ k : Fin K, b1 lStar k = (∑ k : Fin K, st.b lStar k) + 1 := by
      have hsplit : ∑ k : Fin K, b1 lStar k =
          b1 lStar kStar + ∑ k ∈ Finset.univ.erase kStar, b1 lStar k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ kStar)).symm
      have hsplit0 : ∑ k : Fin K, st.b lStar k =
          st.b lStar kStar + ∑ k ∈ Finset.univ.erase kStar, st.b lStar k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ kStar)).symm
      have herase : ∑ k ∈ Finset.univ.erase kStar, b1 lStar k =
          ∑ k ∈ Finset.univ.erase kStar, st.b lStar k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_ne : k ≠ kStar := (Finset.mem_erase.mp hk).1
        simp [b1, Function.update_of_ne hk_ne]
      have hb1_self : b1 lStar kStar = 1 := by simp [b1]
      linarith
    have hfront1 : ∀ l : Fin L, ∑ k : Fin K, b1 l k ≤ (sys.C l : ℝ) := by
      intro l
      by_cases hl : l = lStar
      · rw [hl]
        have hlt_ne : ∑ k : Fin K, st.b lStar k ≠ (sys.C lStar : ℝ) := fun heq ↦
          hst.hU_cap lStar heq kStar hp_mem
        have hcard_eq := sum_binary_eq_card_filter (st.b lStar) (hst.hbin_b lStar)
        have hle_nat :
            (Finset.univ.filter fun k : Fin K ↦ st.b lStar k = 1).card ≤ sys.C lStar := by
          exact Nat.cast_le.mp (hcard_eq ▸ hst.hfront lStar)
        have hne_nat :
            (Finset.univ.filter fun k : Fin K ↦ st.b lStar k = 1).card ≠ sys.C lStar := by
          intro hcn
          apply hlt_ne
          rw [hcard_eq, hcn]
        have hlt_nat :
            (Finset.univ.filter fun k : Fin K ↦ st.b lStar k = 1).card + 1 ≤ sys.C lStar := by
          omega
        have hlt_real :
            ((Finset.univ.filter fun k : Fin K ↦ st.b lStar k = 1).card : ℝ) + 1 ≤
              (sys.C lStar : ℝ) := by
          exact_mod_cast hlt_nat
        linarith
      · simp [b1, Function.update_of_ne hl, hst.hfront l]
    have hU_cap1 : ∀ l : Fin L, ∑ k : Fin K, b1 l k = (sys.C l : ℝ) →
        ∀ k : Fin K, (l, k) ∉ U2 := by
      intro l heq k hk
      by_cases hl : l = lStar
      · rw [hl] at heq hk
        dsimp [U2] at hk
        simp only [heq, ↓reduceIte] at hk
        exact (Finset.mem_filter.mp hk).2 rfl
      · have heq0 : ∑ j : Fin K, st.b l j = (sys.C l : ℝ) := by
          simpa [b1, Function.update_of_ne hl] using heq
        have hkU1 : (l, k) ∈ U1 := by
          dsimp [U2] at hk
          split_ifs at hk
          · exact (Finset.mem_filter.mp hk).1
          · exact hk
        exact hst.hU_cap l heq0 k (Finset.mem_erase.mp hkU1).2
    have hrevert_eq :
        Function.update b1 lStar (Function.update (b1 lStar) kStar 0) = st.b ∧
          Function.update a1 lStar (if ∃ k : Fin K, st.b lStar k = 1 then 1 else 0) = st.a := by
      have hb_rev : Function.update b1 lStar (Function.update (b1 lStar) kStar 0) = st.b := by
        ext l k
        by_cases hl : l = lStar
        · rw [hl]
          by_cases hk : k = kStar
          · rw [hk]; simp [b1, hb_old0]
          · simp [b1, Function.update_of_ne hk]
        · simp [b1, Function.update_of_ne hl]
      refine ⟨hb_rev, ?_⟩
      ext l
      by_cases hl : l = lStar
      · rw [hl]
        simp [a1, hst.ha_eq lStar]
      · simp [a1, Function.update_of_ne hl]
    change ValidInflationState sys
        (match solve a1 b1 with
        | none =>
          ({ U := U2, a := a1, b := b1, obj := initialUpperBound sys,
             steps := st.steps + 1 } : InflationState L K)
        | some v =>
          if v > st.obj then
            let b2 := Function.update b1 lStar (Function.update (b1 lStar) kStar 0)
            let a2 := Function.update a1 lStar (if ∃ k : Fin K, b2 lStar k = 1 then 1 else 0)
            ({ U := U2, a := a2, b := b2, obj := st.obj,
               steps := st.steps + 1 } : InflationState L K)
          else
            ({ U := U2, a := a1, b := b1, obj := v,
               steps := st.steps + 1 } : InflationState L K)) ∧
      (match solve a1 b1 with
        | none =>
          ({ U := U2, a := a1, b := b1, obj := initialUpperBound sys,
             steps := st.steps + 1 } : InflationState L K)
        | some v =>
          if v > st.obj then
            let b2 := Function.update b1 lStar (Function.update (b1 lStar) kStar 0)
            let a2 := Function.update a1 lStar (if ∃ k : Fin K, b2 lStar k = 1 then 1 else 0)
            ({ U := U2, a := a2, b := b2, obj := st.obj,
               steps := st.steps + 1 } : InflationState L K)
          else
            ({ U := U2, a := a1, b := b1, obj := v,
               steps := st.steps + 1 } : InflationState L K)).obj ≤
        st.obj
    rcases (isExactSubproblemSolver_def sys solve).mp hsolve with ⟨hsolve_none, hsolve_some⟩
    rcases hres : solve a1 b1 with _ | v
    · dsimp only
      have hempty : FeasibleSubproblem sys a1 b1 = ∅ := (hsolve_none a1 b1).mp hres
      have hempty0 : FeasibleSubproblem sys st.a st.b = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem] at hempty ⊢
        intro w hw
        exact hempty w
          (feasibleSubproblem_mono_activate sys hPMax hst.hbin_a lStar kStar hw)
      have hnot_lt : ¬ (st.obj < initialUpperBound sys) := by
        intro hlt
        obtain ⟨w, hw, _⟩ := hst.hobj_lt hlt
        rw [hempty0] at hw
        exact hw
      have hobj_eq : st.obj = initialUpperBound sys := le_antisymm hst.hobj_le (not_lt.mp hnot_lt)
      refine ⟨?_, by simp [hobj_eq]⟩
      exact
        { hbin_a := hbin_a1
          hbin_b := hbin_b1
          ha_eq := ha_eq1
          hU_zero := hU_zero1
          hfront := hfront1
          hU_cap := hU_cap1
          hobj_le := le_rfl
          hobj_lt := fun h ↦ False.elim (lt_irrefl _ h) }
    · dsimp only
      by_cases hv : v > st.obj
      · simp only [hv, ↓reduceIte]
        obtain ⟨hb_rev, ha_rev⟩ := hrevert_eq
        refine ⟨?_, le_rfl⟩
        exact
          { hbin_a := by rw [hb_rev, ha_rev]; exact hst.hbin_a
            hbin_b := by rw [hb_rev]; exact hst.hbin_b
            ha_eq := by rw [hb_rev, ha_rev]; exact hst.ha_eq
            hU_zero := fun q hq ↦ by
              rw [hb_rev]
              have hqU1 : q ∈ U1 := by
                dsimp [U2] at hq
                split_ifs at hq
                · exact (Finset.mem_filter.mp hq).1
                · exact hq
              exact hst.hU_zero q (Finset.mem_erase.mp hqU1).2
            hfront := by rw [hb_rev]; exact hst.hfront
            hU_cap := fun l heq k hk ↦ by
              rw [hb_rev] at heq
              have hkU1 : (l, k) ∈ U1 := by
                dsimp [U2] at hk
                split_ifs at hk
                · exact (Finset.mem_filter.mp hk).1
                · exact hk
              exact hst.hU_cap l heq k (Finset.mem_erase.mp hkU1).2
            hobj_le := hst.hobj_le
            hobj_lt := fun hlt ↦ by rw [hb_rev, ha_rev]; exact hst.hobj_lt hlt }
      · simp only [hv, ↓reduceIte]
        obtain ⟨w1, hw1, _, hobj1⟩ := hsolve_some a1 b1 v hres
        have hv_le : v ≤ st.obj := not_lt.mp hv
        refine ⟨?_, hv_le⟩
        exact
          { hbin_a := hbin_a1
            hbin_b := hbin_b1
            ha_eq := ha_eq1
            hU_zero := hU_zero1
            hfront := hfront1
            hU_cap := hU_cap1
            hobj_le := le_trans hv_le hst.hobj_le
            hobj_lt := fun _ ↦ ⟨w1, hw1, hobj1⟩ }
  · rw [inflationStep_eq_of_not_nonempty sys alpha solve st hU]
    exact ⟨hst, le_rfl⟩

/-- The inflation algorithm preserves `ValidInflationState` across the full run. -/
theorem runInflationAlgorithm_valid {L K : ℕ} (sys : CRANSystem L K)
    (hPMax : ∀ l : Fin L, 0 ≤ sys.PMax l)
    (alpha : Fin L → Fin K → ℝ)
    {solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ}
    (hsolve : IsExactSubproblemSolver sys solve)
    {st : InflationState L K} (hst : ValidInflationState sys st) :
    ValidInflationState sys (runInflationAlgorithm sys alpha solve st) := by
  rw [runInflationAlgorithm]
  split_ifs with hU
  · exact runInflationAlgorithm_valid sys hPMax alpha hsolve
      (inflationStep_valid_and_obj_le sys hPMax alpha hsolve hst).1
  · exact hst
termination_by st.U.card
decreasing_by
  exact inflationStep_card_lt sys alpha solve st hU

/-- Monotone non-increasing objective property of the inflation algorithm:
`(runInflationAlgorithm sys alpha solve st).obj ≤ st.obj`. -/
theorem runInflationAlgorithm_obj_le {L K : ℕ} (sys : CRANSystem L K)
    (hPMax : ∀ l : Fin L, 0 ≤ sys.PMax l)
    (alpha : Fin L → Fin K → ℝ)
    {solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ}
    (hsolve : IsExactSubproblemSolver sys solve)
    {st : InflationState L K} (hst : ValidInflationState sys st) :
    (runInflationAlgorithm sys alpha solve st).obj ≤ st.obj := by
  rw [runInflationAlgorithm]
  split_ifs with hU
  · obtain ⟨hvalid', hle1⟩ := inflationStep_valid_and_obj_le sys hPMax alpha hsolve hst
    exact le_trans (runInflationAlgorithm_obj_le sys hPMax alpha hsolve hvalid') hle1
  · exact le_rfl
termination_by st.U.card
decreasing_by
  exact inflationStep_card_lt sys alpha solve st hU

/-- Whenever the inflation algorithm terminates with `final.obj < initialUpperBound sys`, there
exists a beamformer `w` such that `⟨final.a, final.b, w⟩ ∈ FeasibleRef sys` and
`refObjective sys ⟨final.a, final.b, w⟩ = final.obj`. -/
theorem runInflationAlgorithm_feasibleRef_of_lt {L K : ℕ} (sys : CRANSystem L K)
    (hPMax : ∀ l : Fin L, 0 ≤ sys.PMax l)
    (alpha : Fin L → Fin K → ℝ)
    {solve : (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Option ℝ}
    (hsolve : IsExactSubproblemSolver sys solve)
    {st : InflationState L K} (hst : ValidInflationState sys st)
    (hlt : (runInflationAlgorithm sys alpha solve st).obj < initialUpperBound sys) :
    ∃ w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)),
      (⟨(runInflationAlgorithm sys alpha solve st).a,
        (runInflationAlgorithm sys alpha solve st).b, w⟩ : NetworkConfig sys) ∈
          FeasibleRef sys ∧
        refObjective sys
          ⟨(runInflationAlgorithm sys alpha solve st).a,
           (runInflationAlgorithm sys alpha solve st).b, w⟩ =
            (runInflationAlgorithm sys alpha solve st).obj := by
  set final := runInflationAlgorithm sys alpha solve st
  have hfinal : ValidInflationState sys final :=
    runInflationAlgorithm_valid sys hPMax alpha hsolve hst
  obtain ⟨w, hw, hobj⟩ := hfinal.hobj_lt hlt
  have hfront_ref : ∀ l : Fin L, ∑ k : Fin K, final.b l k ≤ final.a l * (sys.C l : ℝ) := by
    intro l
    rw [hfinal.ha_eq l]
    split_ifs with hex
    · rw [one_mul]
      exact hfinal.hfront l
    · rw [zero_mul]
      have hall0 : ∀ k : Fin K, final.b l k = 0 := by
        intro k
        rcases hfinal.hbin_b l k with h0 | h1
        · exact h0
        · exact False.elim (hex ⟨k, h1⟩)
      simp [hall0]
  refine ⟨w, subproblem_feasible_to_feasibleRef sys hPMax hfinal.hbin_a hfinal.hbin_b
    hfront_ref hw, ?_⟩
  simpa [subproblemObjective_def] using hobj

/-! ### Instantiation with `exactSubproblemSolver` and Continuous Relaxation Priorities -/

/-- State validity preservation for the inflation algorithm instantiated with the canonical
compactness-based `exactSubproblemSolver sys`. -/
theorem runInflationAlgorithm_exact_valid {L K : ℕ} (sys : CRANSystem L K)
    (hPMax : ∀ l : Fin L, 0 ≤ sys.PMax l)
    (alpha : Fin L → Fin K → ℝ)
    {st : InflationState L K} (hst : ValidInflationState sys st) :
    ValidInflationState sys
      (runInflationAlgorithm sys alpha (exactSubproblemSolver sys) st) :=
  runInflationAlgorithm_valid sys hPMax alpha (exactSubproblemSolver_spec sys) hst

/-- Objective monotonicity for the inflation algorithm instantiated with
`exactSubproblemSolver sys`. -/
theorem runInflationAlgorithm_exact_obj_le {L K : ℕ} (sys : CRANSystem L K)
    (hPMax : ∀ l : Fin L, 0 ≤ sys.PMax l)
    (alpha : Fin L → Fin K → ℝ)
    {st : InflationState L K} (hst : ValidInflationState sys st) :
    (runInflationAlgorithm sys alpha (exactSubproblemSolver sys) st).obj ≤ st.obj :=
  runInflationAlgorithm_obj_le sys hPMax alpha (exactSubproblemSolver_spec sys) hst

/-- Feasibility in `FeasibleRef sys` for the inflation algorithm instantiated with
`exactSubproblemSolver sys` whenever `final.obj < initialUpperBound sys`. -/
theorem runInflationAlgorithm_exact_feasibleRef_of_lt {L K : ℕ} (sys : CRANSystem L K)
    (hPMax : ∀ l : Fin L, 0 ≤ sys.PMax l)
    (alpha : Fin L → Fin K → ℝ)
    {st : InflationState L K} (hst : ValidInflationState sys st)
    (hlt :
      (runInflationAlgorithm sys alpha (exactSubproblemSolver sys) st).obj <
        initialUpperBound sys) :
    ∃ w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)),
      (⟨(runInflationAlgorithm sys alpha (exactSubproblemSolver sys) st).a,
        (runInflationAlgorithm sys alpha (exactSubproblemSolver sys) st).b, w⟩ :
          NetworkConfig sys) ∈ FeasibleRef sys ∧
        refObjective sys
          ⟨(runInflationAlgorithm sys alpha (exactSubproblemSolver sys) st).a,
           (runInflationAlgorithm sys alpha (exactSubproblemSolver sys) st).b, w⟩ =
            (runInflationAlgorithm sys alpha (exactSubproblemSolver sys) st).obj :=
  runInflationAlgorithm_feasibleRef_of_lt sys hPMax alpha
    (exactSubproblemSolver_spec sys) hst hlt

/-- End-to-end guarantee starting from `initInflationState sys` with priority weights
`priorityLevel sys phiCon.w` derived from an optimal continuous-relaxation solution `phiCon`
and the compactness-based `exactSubproblemSolver sys`: if `final.obj < initialUpperBound sys`,
then `final` yields a feasible point of `FeasibleRef sys` whose reformulated objective is
bounded below by `refObjective sys phiCon` and above by `initialUpperBound sys`. -/
theorem runInflationAlgorithm_fromCon_feasibleRef_of_lt {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) (hC : ∀ l : Fin L, 0 < sys.C l)
    {phiCon : NetworkConfig sys} (hCon : IsOptimalCon sys phiCon)
    (hlt :
      (runInflationAlgorithm sys (priorityLevel sys phiCon.w)
        (exactSubproblemSolver sys) (initInflationState sys)).obj <
        initialUpperBound sys) :
    ∃ w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)),
      (⟨(runInflationAlgorithm sys (priorityLevel sys phiCon.w)
          (exactSubproblemSolver sys) (initInflationState sys)).a,
        (runInflationAlgorithm sys (priorityLevel sys phiCon.w)
          (exactSubproblemSolver sys) (initInflationState sys)).b, w⟩ :
          NetworkConfig sys) ∈ FeasibleRef sys ∧
        refObjective sys phiCon ≤
          refObjective sys
            ⟨(runInflationAlgorithm sys (priorityLevel sys phiCon.w)
              (exactSubproblemSolver sys) (initInflationState sys)).a,
             (runInflationAlgorithm sys (priorityLevel sys phiCon.w)
              (exactSubproblemSolver sys) (initInflationState sys)).b, w⟩ ∧
        refObjective sys
          ⟨(runInflationAlgorithm sys (priorityLevel sys phiCon.w)
            (exactSubproblemSolver sys) (initInflationState sys)).a,
           (runInflationAlgorithm sys (priorityLevel sys phiCon.w)
            (exactSubproblemSolver sys) (initInflationState sys)).b, w⟩ <
          initialUpperBound sys := by
  obtain ⟨w, hmem, hobj⟩ :=
    runInflationAlgorithm_exact_feasibleRef_of_lt sys hvalid.hPMax
      (priorityLevel sys phiCon.w) (validInflationState_init sys hC) hlt
  have hcon_le :
      refObjective sys phiCon ≤
        refObjective sys
          ⟨(runInflationAlgorithm sys (priorityLevel sys phiCon.w)
            (exactSubproblemSolver sys) (initInflationState sys)).a,
           (runInflationAlgorithm sys (priorityLevel sys phiCon.w)
            (exactSubproblemSolver sys) (initInflationState sys)).b, w⟩ :=
    ((isOptimalCon_def sys phiCon).mp hCon).2 (feasibleRef_sub_feasibleCon sys hmem)
  exact ⟨w, hmem, hcon_le, hobj ▸ hlt⟩

/-! ### Non-Reverting Activation Bound `∑_{l=1}^L min(C_l, K) ≤ ∑_{l=1}^L C_l` -/

/-- Total number of active user-RRH associations `∑_{l=1}^L |{k : b_{l,k} = 1}|` in state `st`. -/
def activeAssociationsCount {L K : ℕ} (st : InflationState L K) : ℕ :=
  ∑ l : Fin L, (Finset.univ.filter fun k : Fin K ↦ st.b l k = 1).card

/-- Definitional unfolding lemma for `activeAssociationsCount`. -/
lemma activeAssociationsCount_def {L K : ℕ} (st : InflationState L K) :
    activeAssociationsCount st =
      ∑ l : Fin L, (Finset.univ.filter fun k : Fin K ↦ st.b l k = 1).card := by
  unfold activeAssociationsCount; rfl

/-- At the initial state `initInflationState sys`, there are zero active associations. -/
@[simp]
lemma activeAssociationsCount_init {L K : ℕ} (sys : CRANSystem L K) :
    activeAssociationsCount (initInflationState sys) = 0 := by
  simp [activeAssociationsCount_def]

/-- Once RRH `l` reaches `min (sys.C l) K` active users in a valid inflation state, no pairs
`(l, k)` remain in the indeterminate set `𝒰^{(n)}`. -/
theorem rrh_saturated_removes_from_U {L K : ℕ} (sys : CRANSystem L K)
    {st : InflationState L K} (hst : ValidInflationState sys st) (l : Fin L)
    (hsat : (Finset.univ.filter fun k : Fin K ↦ st.b l k = 1).card = min (sys.C l) K) :
    ∀ k : Fin K, (l, k) ∉ st.U := by
  rcases min_cases (sys.C l) K with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at hsat
    have hsum : ∑ k : Fin K, st.b l k = (sys.C l : ℝ) := by
      rw [sum_binary_eq_card_filter (st.b l) (hst.hbin_b l), hsat]
    exact hst.hU_cap l hsum
  · rw [hmin] at hsat
    have hfilter_eq : (Finset.univ.filter fun k : Fin K ↦ st.b l k = 1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hsat)
    intro k hkU
    have hb1 : st.b l k = 1 := by
      have hkmem : k ∈ Finset.univ.filter fun k : Fin K ↦ st.b l k = 1 := by
        rw [hfilter_eq]; exact Finset.mem_univ k
      exact (Finset.mem_filter.mp hkmem).2
    have hb0 : st.b l k = 0 := hst.hU_zero (l, k) hkU
    linarith

/-- In any valid inflation state, the total number of accepted (non-reverted) user-RRH
associations never exceeds `∑_{l=1}^L min(C_l, K) ≤ ∑_{l=1}^L C_l` (whereas total loop
iterations including reverted trials can reach `L * K`). -/
theorem nonreverting_rrh_selections_le_min {L K : ℕ} (sys : CRANSystem L K)
    {st : InflationState L K} (hst : ValidInflationState sys st) :
    activeAssociationsCount st ≤ ∑ l : Fin L, min (sys.C l) K ∧
      ∑ l : Fin L, min (sys.C l) K ≤ ∑ l : Fin L, sys.C l := by
  refine ⟨?_, Finset.sum_le_sum fun l _ ↦ Nat.min_le_left _ _⟩
  rw [activeAssociationsCount_def]
  refine Finset.sum_le_sum fun l _ ↦ Nat.le_min.mpr ⟨?_, ?_⟩
  · have hsum := hst.hfront l
    rw [sum_binary_eq_card_filter (st.b l) (hst.hbin_b l)] at hsum
    exact Nat.cast_le.mp hsum
  · simpa using (Finset.card_filter_le Finset.univ (fun k : Fin K ↦ st.b l k = 1))

end Papers.arxiv_1606_07241
