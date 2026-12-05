module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kanovich, Tajana Ban Kirigin, Vivek
   Nigam, Andre Scedrov, Carolyn Talcott, "Timed Multiset Rewriting and the Verification of
   Time-Sensitive Distributed Systems", arXiv:1606.07886, https://arxiv.org/abs/1606.07886.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1606_07886.Progressive
public import Papers.arxiv_1606_07886.GroundPTS

/-!
# Section 3 Drone Monitoring PTS, Section 4 Examples 1–3, and Non-Vacuity Witnesses

This module formalizes the motivating drone-surveillance Progressive Timed System (PTS) of
Kanovich et al. (`arXiv:1606.07886`, Section 3, Figure 1, `main.tex:380-454`) together with the
three quantitative and safety critical-configuration specifications of Section 4 (Examples 1–3,
`main.tex:480-511`), and provides unconditional non-degenerate joint-hypothesis witnesses for
`TimedMSR.IsProgressive`, `Realizable`, `Survivable`, `PTSRealizability`, and `PTSSurvivability`
(including a concrete separation witness `PTSRealizability ≠ PTSSurvivability`).

## Main definitions

* `Papers.arxiv_1606_07886.DroneSig`, `Papers.arxiv_1606_07886.DroneParams`: genuine
  many-sorted first-order signature and configuration parameters for the Section 3 drone system.
* `Papers.arxiv_1606_07886.droneMonitoringPTS`: Figure 1 move, charge, click, wind, and
  Example 3 base-station landing/takeoff rules as a `TimedMSR`.
* `Papers.arxiv_1606_07886.example1_zeroEnergyCrit`,
  `Papers.arxiv_1606_07886.example2_stalePictureCrit`,
  `Papers.arxiv_1606_07886.example3_stationTimeoutCrit`: Section 4 Examples 1–3 critical specs.

## Main results

* `Papers.arxiv_1606_07886.droneMonitoringPTS_isBalanced`,
  `Papers.arxiv_1606_07886.droneMonitoringPTS_isProgressive`,
  `Papers.arxiv_1606_07886.droneMonitoringPTS_offsetsBounded`: Figure 1 + Example 3 is a
  progressive timed MSR with bounded time offsets.
* `Papers.arxiv_1606_07886.witness_dronePTS_realizable_survivable`: unconditional non-degenerate
  intended-domain witness of a progressive drone PTS that is both realizable and survivable under
  the combined Example 1 (non-zero energy) and Example 2 (picture freshness) critical spec.
* `Papers.arxiv_1606_07886.witness_groundPTS_realizable_not_survivable`,
  `Papers.arxiv_1606_07886.witness_groundPTS_survivable`: non-degenerate `GroundPTSInstance`
  witnesses establishing `PTSRealizability ≠ PTSSurvivability` and non-emptiness of all bounded
  and unbounded decision problems.
-/

public section

namespace Papers.arxiv_1606_07886

/-! ### Section 3: First-Order Typed Signature for Drone Surveillance (Figure 1) -/

/-- Sorts of the Section 3 drone-monitoring signature. -/
inductive DroneSort : Type where
  /-- Drone identifier sort (`d1, d2, ...`). -/
  | droneId
  /-- Point-of-interest identifier sort (`p1, ..., pn`). -/
  | pointId
  /-- Grid coordinate or base-station landing coordinate (`0, ..., max(xMax, yMax)` or `st`). -/
  | coord
  /-- Battery energy sort (`0, ..., eMax`). -/
  | energy
  /-- Base-station occupancy sort (`empty` or `Id`, Example 3). -/
  | stationVal
  deriving DecidableEq

/-- Predicate symbols of the Section 3 + Example 3 drone-monitoring signature. -/
inductive DronePred : Type where
  /-- Global clock `Time`. -/
  | time
  /-- Drone state `Dr(Id, X, Y, E)`. -/
  | dr
  /-- Point of interest `Pt(p_i, X_i, Y_i)`. -/
  | pt
  /-- Base-station occupancy `St(empty)` / `St(Id)` (Example 3). -/
  | st
  deriving DecidableEq

/-- Constant symbols (0-ary function symbols) for a finite grid and finite drone/point sets. -/
inductive DroneFun (nD nP gridMax eMax : ℕ) : Type where
  /-- Drone identifier constant. -/
  | drone (id : Fin nD)
  /-- Point-of-interest identifier constant. -/
  | point (p : Fin nP)
  /-- Grid coordinate constant `0, ..., gridMax`. -/
  | grid (k : Fin (gridMax + 1))
  /-- Distinguished landed coordinate constant `st` (Example 3). -/
  | stCoord
  /-- Battery energy constant `0, ..., eMax`. -/
  | energy (e : Fin (eMax + 1))
  /-- Empty base-station constant `empty` (Example 3). -/
  | stEmpty
  /-- Occupied base-station constant `Id` (Example 3). -/
  | stDrone (id : Fin nD)
  deriving DecidableEq

/-- Many-sorted first-order `TypedSignature` for the Section 3 drone-monitoring system. -/
@[expose] def DroneSig (nD nP gridMax eMax : ℕ) : TypedSignature where
  SortSym := DroneSort
  PredSym := DronePred
  FunSym := DroneFun nD nP gridMax eMax
  predArgSorts
    | .time => []
    | .dr => [.droneId, .coord, .coord, .energy]
    | .pt => [.pointId, .coord, .coord]
    | .st => [.stationVal]
  funArgSorts _ := []
  funRetSort
    | .drone _ => .droneId
    | .point _ => .pointId
    | .grid _ => .coord
    | .stCoord => .coord
    | .energy _ => .energy
    | .stEmpty => .stationVal
    | .stDrone _ => .stationVal
  timePred := .time
  timePred_args := rfl

/-- Cardinal directions for Figure 1 movement and wind rules. -/
inductive CardinalDir : Type where
  /-- North (`Y ↦ Y + 1`). -/
  | north
  /-- South (`Y + 1 ↦ Y`). -/
  | south
  /-- West (`X + 1 ↦ X`). -/
  | west
  /-- East (`X ↦ X + 1`). -/
  | east
  deriving DecidableEq

/-- Parameters specifying an instance of the Section 3 Figure 1 drone-monitoring PTS. -/
structure DroneParams : Type where
  /-- Number of drones. -/
  nD : ℕ
  /-- Number of points of interest `n`. -/
  nP : ℕ
  /-- Maximum `x`-coordinate (`x_max`). -/
  xMax : ℕ
  /-- Maximum `y`-coordinate (`y_max`). -/
  yMax : ℕ
  /-- Maximum battery energy (`e_max`). -/
  eMax : ℕ
  /-- Base-station `x`-coordinate (`x_b`). -/
  xBase : Fin (xMax + 1)
  /-- Base-station `y`-coordinate (`y_b`). -/
  yBase : Fin (yMax + 1)
  /-- Picture-freshness bound `M` (Section 3 & Example 2). -/
  freshBound : ℕ
  /-- Fixed coordinates `(x_i, y_i)` of each point of interest `p_i`. -/
  pts : Fin nP → Fin (xMax + 1) × Fin (yMax + 1)
  /-- Strategy predicate `doMove(Id, X, Y, E, d₁..dₙ, dir)`. -/
  doMove : Fin nD → Fin (xMax + 1) → Fin (yMax + 1) → Fin (eMax + 1) →
    (Fin nP → Fin (freshBound + 1)) → CardinalDir → Bool
  /-- Strategy predicate `doCharge(Id, E, d₁..dₙ)`. -/
  doCharge : Fin nD → Fin (eMax + 1) → (Fin nP → Fin (freshBound + 1)) → Bool
  /-- Strategy predicate `doClick(Id, X, Y, E, d₁..dₙ)`. -/
  doClick : Fin nD → Fin (xMax + 1) → Fin (yMax + 1) → Fin (eMax + 1) →
    (Fin nP → Fin (freshBound + 1)) → Bool
  /-- Environment predicate `hasWind(X, Y, dir)`. -/
  hasWind : Fin (xMax + 1) → Fin (yMax + 1) → CardinalDir → Bool
  /-- Whether Example 3 base-station landing/takeoff rules are included. -/
  withStation : Bool := false

namespace DroneParams

/-- Ambient coordinate upper bound `max xMax yMax`. -/
@[expose] def gridMax (P : DroneParams) : ℕ := max P.xMax P.yMax

/-- Signature associated to parameter bundle `P`. -/
abbrev sig (P : DroneParams) : TypedSignature :=
  DroneSig P.nD P.nP P.gridMax P.eMax

/-- Embed an `x`-coordinate into `Fin (P.gridMax + 1)`. -/
@[expose] def embX (P : DroneParams) (x : Fin (P.xMax + 1)) : Fin (P.gridMax + 1) :=
  ⟨x.val, by simp only [gridMax]; omega⟩

/-- Embed a `y`-coordinate into `Fin (P.gridMax + 1)`. -/
@[expose] def embY (P : DroneParams) (y : Fin (P.yMax + 1)) : Fin (P.gridMax + 1) :=
  ⟨y.val, by simp only [gridMax]; omega⟩

/-- Constant pattern term helper. -/
@[expose] def constTerm (P : DroneParams) (f : DroneFun P.nD P.nP P.gridMax P.eMax) :
    Term (P.sig.FunSym) :=
  .app f []

/-- Constant ground term helper. -/
@[expose] def constGround (P : DroneParams) (f : DroneFun P.nD P.nP P.gridMax P.eMax) :
    GroundTerm (P.sig.FunSym) :=
  .app f []

/-- Pattern fact `Dr(Id, X, Y, E)` at concrete coordinates. -/
@[expose] def drPat (P : DroneParams) (id : Fin P.nD)
    (x y : Fin (P.gridMax + 1)) (e : Fin (P.eMax + 1)) : PatternFact P.sig :=
  ⟨.dr, [P.constTerm (.drone id), P.constTerm (.grid x),
         P.constTerm (.grid y), P.constTerm (.energy e)]⟩

/-- Pattern fact `Dr(Id, st, st, E)` for a drone landed on the base station (Example 3). -/
@[expose] def drLandedPat (P : DroneParams) (id : Fin P.nD) (e : Fin (P.eMax + 1)) :
    PatternFact P.sig :=
  ⟨.dr, [P.constTerm (.drone id), P.constTerm .stCoord,
         P.constTerm .stCoord, P.constTerm (.energy e)]⟩

/-- Pattern fact `Pt(p_i, x_i, y_i)`. -/
@[expose] def ptPat (P : DroneParams) (p : Fin P.nP) : PatternFact P.sig :=
  ⟨.pt, [P.constTerm (.point p),
         P.constTerm (.grid (P.embX (P.pts p).1)),
         P.constTerm (.grid (P.embY (P.pts p).2))]⟩

/-- Pattern fact `St(empty)` (Example 3). -/
@[expose] def stEmptyPat (P : DroneParams) : PatternFact P.sig :=
  ⟨.st, [P.constTerm .stEmpty]⟩

/-- Pattern fact `St(Id)` (Example 3). -/
@[expose] def stDronePat (P : DroneParams) (id : Fin P.nD) : PatternFact P.sig :=
  ⟨.st, [P.constTerm (.stDrone id)]⟩

/-- Ground fact `Dr(Id, X, Y, E)`. -/
@[expose] def drGround (P : DroneParams) (id : Fin P.nD)
    (x y : Fin (P.gridMax + 1)) (e : Fin (P.eMax + 1)) : GroundFact P.sig :=
  ⟨.dr, [P.constGround (.drone id), P.constGround (.grid x),
         P.constGround (.grid y), P.constGround (.energy e)]⟩

/-- Ground fact `Pt(p_i, x_i, y_i)`. -/
@[expose] def ptGround (P : DroneParams) (p : Fin P.nP) : GroundFact P.sig :=
  ⟨.pt, [P.constGround (.point p),
         P.constGround (.grid (P.embX (P.pts p).1)),
         P.constGround (.grid (P.embY (P.pts p).2))]⟩

/-- `drPat` is non-`Time` and well-typed. -/
theorem drPat_valid (P : DroneParams) (id : Fin P.nD) (x y : Fin (P.gridMax + 1))
    (e : Fin (P.eMax + 1)) (vs : ℕ → DroneSort) :
    (P.drPat id x y e).pred ≠ P.sig.timePred ∧
      PatternFact.WellTyped P.sig vs (P.drPat id x y e) := by
  refine ⟨by simp [drPat, DroneParams.sig, DroneSig], ?_⟩
  simp [drPat, constTerm, DroneParams.sig, DroneSig, Term.WellTypedList, Term.WellTyped]

/-- `drLandedPat` is non-`Time` and well-typed. -/
theorem drLandedPat_valid (P : DroneParams) (id : Fin P.nD) (e : Fin (P.eMax + 1))
    (vs : ℕ → DroneSort) :
    (P.drLandedPat id e).pred ≠ P.sig.timePred ∧
      PatternFact.WellTyped P.sig vs (P.drLandedPat id e) := by
  refine ⟨by simp [drLandedPat, DroneParams.sig, DroneSig], ?_⟩
  simp [drLandedPat, constTerm, DroneParams.sig, DroneSig, Term.WellTypedList, Term.WellTyped]

/-- `ptPat` is non-`Time` and well-typed. -/
theorem ptPat_valid (P : DroneParams) (p : Fin P.nP) (vs : ℕ → DroneSort) :
    (P.ptPat p).pred ≠ P.sig.timePred ∧ PatternFact.WellTyped P.sig vs (P.ptPat p) := by
  refine ⟨by simp [ptPat, DroneParams.sig, DroneSig], ?_⟩
  simp [ptPat, constTerm, DroneParams.sig, DroneSig, Term.WellTypedList, Term.WellTyped]

/-- `stEmptyPat` is non-`Time` and well-typed. -/
theorem stEmptyPat_valid (P : DroneParams) (vs : ℕ → DroneSort) :
    P.stEmptyPat.pred ≠ P.sig.timePred ∧ PatternFact.WellTyped P.sig vs P.stEmptyPat := by
  refine ⟨by simp [stEmptyPat, DroneParams.sig, DroneSig], ?_⟩
  simp [stEmptyPat, constTerm, DroneParams.sig, DroneSig, Term.WellTypedList, Term.WellTyped]

/-- `stDronePat` is non-`Time` and well-typed. -/
theorem stDronePat_valid (P : DroneParams) (id : Fin P.nD) (vs : ℕ → DroneSort) :
    (P.stDronePat id).pred ≠ P.sig.timePred ∧ PatternFact.WellTyped P.sig vs (P.stDronePat id) := by
  refine ⟨by simp [stDronePat, DroneParams.sig, DroneSig], ?_⟩
  simp [stDronePat, constTerm, DroneParams.sig, DroneSig, Term.WellTypedList, Term.WellTyped]

/-- Context facts `P(p_1, x_1, y_1)@T_1, ..., P(p_n, x_n, y_n)@T_n` with time variable `j + 2`
for point `j` (`0` is global `Time@T`, `1` is the drone timestamp `T_dr`). -/
@[expose] def ptContext (P : DroneParams) : List (PatternFact P.sig × ℕ) :=
  (List.finRange P.nP).map fun p => (P.ptPat p, p.val + 2)

/-- Context facts `P(p_j)@T_j` for all points `j ≠ i` (used in the Figure 1 click rule). -/
@[expose] def ptContextExcept (P : DroneParams) (i : Fin P.nP) : List (PatternFact P.sig × ℕ) :=
  ((List.finRange P.nP).filter fun p => decide (p ≠ i)).map fun p => (P.ptPat p, p.val + 2)

/-- Time difference constraints `T(d₁, ..., dₙ) = {T = T_j + d_j | j < nP}` (Section 3,
`main.tex:423`). -/
@[expose] def ageGuard (P : DroneParams) (ages : Fin P.nP → Fin (P.freshBound + 1)) :
    List (TimeConstraint ℕ) :=
  (List.finRange P.nP).map fun p =>
    { lhs := 0, rhs := p.val + 2, op := .eqAdd, offset := (ages p).val }

/-- Single-drone 1-to-1 progressive rule with preserved point context and `ageGuard`. -/
@[expose] def mkDroneActionRule (P : DroneParams) (src dst : PatternFact P.sig)
    (hsrc : ∀ vs, src.pred ≠ P.sig.timePred ∧ PatternFact.WellTyped P.sig vs src)
    (hdst : ∀ vs, dst.pred ≠ P.sig.timePred ∧ PatternFact.WellTyped P.sig vs dst)
    (ages : Fin P.nP → Fin (P.freshBound + 1)) : InstantaneousRule P.sig where
  varSort _ := .droneId
  timeVar := 0
  preserved := P.ptContext
  consumed := [(src, 1)]
  created := [(dst, 1)]
  guard := TimeConstraint.ge 0 1 :: { lhs := 0, rhs := 1, op := .eqAdd, offset := 0 } ::
    P.ageGuard ages
  preserved_valid := by
    intro q hq
    simp only [ptContext, List.mem_map, List.mem_finRange, true_and] at hq
    rcases hq with ⟨p, rfl⟩
    exact P.ptPat_valid p _
  consumed_valid := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hsrc _
  created_valid := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hdst _
  guard_vars_bound := by
    intro c hc
    simp only [List.mem_cons, ageGuard, List.mem_map, List.mem_finRange, true_and] at hc
    rcases hc with rfl | rfl | ⟨p, rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(src, 1), by simp, rfl⟩)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(src, 1), by simp, rfl⟩)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inl ⟨(P.ptPat p, p.val + 2),
        List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩, rfl⟩)⟩

/-- Figure 1 `click` rule (`main.tex:399-401`): updates `Pt(p_i, X, Y)` to current time `T`
(delay `0`) and decrements drone energy `E + 1 ↦ E` at `T + 1` (delay `1`). -/
@[expose] def mkClickRule (P : DroneParams) (id : Fin P.nD) (i : Fin P.nP)
    (e : Fin P.eMax) (ages : Fin P.nP → Fin (P.freshBound + 1)) : InstantaneousRule P.sig :=
  let e1 : Fin (P.eMax + 1) := ⟨e.val + 1, by omega⟩
  let e0 : Fin (P.eMax + 1) := ⟨e.val, by omega⟩
  let x := P.embX (P.pts i).1
  let y := P.embY (P.pts i).2
  { varSort _ := .droneId
    timeVar := 0
    preserved := P.ptContextExcept i
    consumed := [(P.drPat id x y e1, 1), (P.ptPat i, i.val + 2)]
    created := [(P.drPat id x y e0, 1), (P.ptPat i, 0)]
    guard := TimeConstraint.ge 0 1 :: TimeConstraint.ge 0 (i.val + 2) ::
      { lhs := 0, rhs := 1, op := .eqAdd, offset := 0 } :: P.ageGuard ages
    preserved_valid := by
      intro q hq
      simp only [ptContextExcept, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hq
      rcases hq with ⟨p, -, rfl⟩; exact P.ptPat_valid p _
    consumed_valid := by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact P.drPat_valid id x y e1 _
      · exact P.ptPat_valid i _
    created_valid := by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact P.drPat_valid id x y e0 _
      · exact P.ptPat_valid i _
    guard_vars_bound := by
      intro c hc
      simp only [List.mem_cons, ageGuard, List.mem_map, List.mem_finRange, true_and] at hc
      rcases hc with rfl | rfl | rfl | ⟨p, rfl⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(P.drPat id x y e1, 1), by simp, rfl⟩)⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(P.ptPat i, i.val + 2), by simp, rfl⟩)⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(P.drPat id x y e1, 1), by simp, rfl⟩)⟩
      · by_cases hp : p = i
        · subst hp
          exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(P.ptPat p, p.val + 2), by simp, rfl⟩)⟩
        · exact ⟨Or.inl rfl, Or.inr (Or.inl ⟨(P.ptPat p, p.val + 2),
            List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_finRange p, decide_eq_true hp⟩, rfl⟩,
            rfl⟩)⟩ }

/-- Figure 1 `wind` rule (`main.tex:403-409`): shifts drone position without consuming energy. -/
@[expose] def mkWindRule (P : DroneParams) (id : Fin P.nD)
    (x₁ y₁ x₂ y₂ : Fin (P.gridMax + 1)) (e : Fin (P.eMax + 1)) : InstantaneousRule P.sig where
  varSort _ := .droneId
  timeVar := 0
  preserved := []
  consumed := [(P.drPat id x₁ y₁ e, 1)]
  created := [(P.drPat id x₂ y₂ e, 1)]
  guard := [TimeConstraint.ge 0 1, { lhs := 0, rhs := 1, op := .eqAdd, offset := 0 }]
  preserved_valid := by intro _ h; cases h
  consumed_valid := by
    intro q h; simp only [List.mem_singleton] at h; subst h; exact P.drPat_valid ..
  created_valid := by
    intro q h; simp only [List.mem_singleton] at h; subst h; exact P.drPat_valid ..
  guard_vars_bound := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(P.drPat id x₁ y₁ e, 1), by simp, rfl⟩)⟩

/-- Example 3 base-station landing rule (`main.tex:504`). -/
@[expose] def mkLandRule (P : DroneParams) (id : Fin P.nD) (e : Fin (P.eMax + 1)) :
    InstantaneousRule P.sig where
  varSort _ := .droneId
  timeVar := 0
  preserved := []
  consumed := [(P.drPat id (P.embX P.xBase) (P.embY P.yBase) e, 1), (P.stEmptyPat, 2)]
  created := [(P.drLandedPat id e, 1), (P.stDronePat id, 0)]
  guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2,
    { lhs := 0, rhs := 1, op := .eqAdd, offset := 0 }]
  preserved_valid := by intro _ h; cases h
  consumed_valid := by
    intro q h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact P.drPat_valid ..
    · exact P.stEmptyPat_valid _
  created_valid := by
    intro q h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact P.drLandedPat_valid ..
    · exact P.stDronePat_valid ..
  guard_vars_bound := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(P.drPat id (P.embX P.xBase) (P.embY P.yBase) e, 1),
        by simp, rfl⟩)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(P.stEmptyPat, 2), by simp, rfl⟩)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(P.drPat id (P.embX P.xBase) (P.embY P.yBase) e, 1),
        by simp, rfl⟩)⟩

/-- Example 3 base-station takeoff rule (`main.tex:505`). -/
@[expose] def mkTakeoffRule (P : DroneParams) (id : Fin P.nD) (e : Fin (P.eMax + 1)) :
    InstantaneousRule P.sig where
  varSort _ := .droneId
  timeVar := 0
  preserved := []
  consumed := [(P.drLandedPat id e, 1), (P.stDronePat id, 2)]
  created := [(P.drPat id (P.embX P.xBase) (P.embY P.yBase) e, 1), (P.stEmptyPat, 0)]
  guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2,
    { lhs := 0, rhs := 1, op := .eqAdd, offset := 0 }]
  preserved_valid := by intro _ h; cases h
  consumed_valid := by
    intro q h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact P.drLandedPat_valid ..
    · exact P.stDronePat_valid ..
  created_valid := by
    intro q h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact P.drPat_valid ..
    · exact P.stEmptyPat_valid _
  guard_vars_bound := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(P.drLandedPat id e, 1), by simp, rfl⟩)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(P.stDronePat id, 2), by simp, rfl⟩)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(P.drLandedPat id e, 1), by simp, rfl⟩)⟩

/-- **Figure 1 & Example 3 Drone Monitoring PTS (`main.tex:380-454, 504-505`)**: the timed MSR
consisting of all enabled move (north/south/west/east), recharge, click, wind, and (when
`P.withStation = true`) base-station landing/takeoff rules. -/
@[expose] def droneMonitoringPTS (P : DroneParams) : TimedMSR P.sig where
  rules :=
    -- Move north (`Y < yMax`, `E + 1 → E`)
    { r | ∃ (id : Fin P.nD) (x : Fin (P.xMax + 1)) (y : Fin P.yMax) (e : Fin P.eMax)
        (ages : Fin P.nP → Fin (P.freshBound + 1)),
        P.doMove id x ⟨y.val, by omega⟩ ⟨e.val + 1, by omega⟩ ages .north = true ∧
        r = P.mkDroneActionRule
          (P.drPat id (P.embX x) (P.embY ⟨y.val, by omega⟩) ⟨e.val + 1, by omega⟩)
          (P.drPat id (P.embX x) (P.embY ⟨y.val + 1, by omega⟩) ⟨e.val, by omega⟩)
          (P.drPat_valid _ _ _ _) (P.drPat_valid _ _ _ _) ages } ∪
    -- Move south (`Y + 1 → Y`, `E + 1 → E`)
    { r | ∃ (id : Fin P.nD) (x : Fin (P.xMax + 1)) (y : Fin P.yMax) (e : Fin P.eMax)
        (ages : Fin P.nP → Fin (P.freshBound + 1)),
        P.doMove id x ⟨y.val + 1, by omega⟩ ⟨e.val + 1, by omega⟩ ages .south = true ∧
        r = P.mkDroneActionRule
          (P.drPat id (P.embX x) (P.embY ⟨y.val + 1, by omega⟩) ⟨e.val + 1, by omega⟩)
          (P.drPat id (P.embX x) (P.embY ⟨y.val, by omega⟩) ⟨e.val, by omega⟩)
          (P.drPat_valid _ _ _ _) (P.drPat_valid _ _ _ _) ages } ∪
    -- Move west (`X + 1 → X`, `E + 1 → E`)
    { r | ∃ (id : Fin P.nD) (x : Fin P.xMax) (y : Fin (P.yMax + 1)) (e : Fin P.eMax)
        (ages : Fin P.nP → Fin (P.freshBound + 1)),
        P.doMove id ⟨x.val + 1, by omega⟩ y ⟨e.val + 1, by omega⟩ ages .west = true ∧
        r = P.mkDroneActionRule
          (P.drPat id (P.embX ⟨x.val + 1, by omega⟩) (P.embY y) ⟨e.val + 1, by omega⟩)
          (P.drPat id (P.embX ⟨x.val, by omega⟩) (P.embY y) ⟨e.val, by omega⟩)
          (P.drPat_valid _ _ _ _) (P.drPat_valid _ _ _ _) ages } ∪
    -- Move east (`X → X + 1`, `E + 1 → E`)
    { r | ∃ (id : Fin P.nD) (x : Fin P.xMax) (y : Fin (P.yMax + 1)) (e : Fin P.eMax)
        (ages : Fin P.nP → Fin (P.freshBound + 1)),
        P.doMove id ⟨x.val, by omega⟩ y ⟨e.val + 1, by omega⟩ ages .east = true ∧
        r = P.mkDroneActionRule
          (P.drPat id (P.embX ⟨x.val, by omega⟩) (P.embY y) ⟨e.val + 1, by omega⟩)
          (P.drPat id (P.embX ⟨x.val + 1, by omega⟩) (P.embY y) ⟨e.val, by omega⟩)
          (P.drPat_valid _ _ _ _) (P.drPat_valid _ _ _ _) ages } ∪
    -- Charge at base station (`E → E + 1`)
    { r | ∃ (id : Fin P.nD) (e : Fin P.eMax) (ages : Fin P.nP → Fin (P.freshBound + 1)),
        P.doCharge id ⟨e.val, by omega⟩ ages = true ∧
        r = P.mkDroneActionRule
          (P.drPat id (P.embX P.xBase) (P.embY P.yBase) ⟨e.val, by omega⟩)
          (P.drPat id (P.embX P.xBase) (P.embY P.yBase) ⟨e.val + 1, by omega⟩)
          (P.drPat_valid _ _ _ _) (P.drPat_valid _ _ _ _) ages } ∪
    -- Click picture at point `p_i` (`E + 1 → E`, refreshes `Pt(p_i)@T`)
    { r | ∃ (id : Fin P.nD) (i : Fin P.nP) (e : Fin P.eMax)
        (ages : Fin P.nP → Fin (P.freshBound + 1)),
        P.doClick id (P.pts i).1 (P.pts i).2 ⟨e.val + 1, by omega⟩ ages = true ∧
        r = P.mkClickRule id i e ages } ∪
    -- Wind rules (north, south, west, east)
    { r | ∃ (id : Fin P.nD) (x : Fin (P.xMax + 1)) (y : Fin P.yMax) (e : Fin (P.eMax + 1)),
        P.hasWind x ⟨y.val, by omega⟩ .north = true ∧
        r = P.mkWindRule id (P.embX x) (P.embY ⟨y.val, by omega⟩)
          (P.embX x) (P.embY ⟨y.val + 1, by omega⟩) e } ∪
    { r | ∃ (id : Fin P.nD) (x : Fin (P.xMax + 1)) (y : Fin P.yMax) (e : Fin (P.eMax + 1)),
        P.hasWind x ⟨y.val, by omega⟩ .south = true ∧
        r = P.mkWindRule id (P.embX x) (P.embY ⟨y.val + 1, by omega⟩)
          (P.embX x) (P.embY ⟨y.val, by omega⟩) e } ∪
    { r | ∃ (id : Fin P.nD) (x : Fin P.xMax) (y : Fin (P.yMax + 1)) (e : Fin (P.eMax + 1)),
        P.hasWind ⟨x.val, by omega⟩ y .west = true ∧
        r = P.mkWindRule id (P.embX ⟨x.val + 1, by omega⟩) (P.embY y)
          (P.embX ⟨x.val, by omega⟩) (P.embY y) e } ∪
    { r | ∃ (id : Fin P.nD) (x : Fin P.xMax) (y : Fin (P.yMax + 1)) (e : Fin (P.eMax + 1)),
        P.hasWind ⟨x.val, by omega⟩ y .east = true ∧
        r = P.mkWindRule id (P.embX ⟨x.val, by omega⟩) (P.embY y)
          (P.embX ⟨x.val + 1, by omega⟩) (P.embY y) e } ∪
    -- Example 3 landing & takeoff rules
    { r | P.withStation = true ∧ ∃ (id : Fin P.nD) (e : Fin (P.eMax + 1)),
        r = P.mkLandRule id e ∨ r = P.mkTakeoffRule id e }

/-- Every rule of `droneMonitoringPTS` is balanced (Section 3, Figure 1). -/
theorem droneMonitoringPTS_isBalanced (P : DroneParams) :
    P.droneMonitoringPTS.IsBalanced := by
  intro r hr
  rcases hr with ((((((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr)
  · rcases hr with ⟨_, _, _, _, _, -, rfl⟩; rfl
  · rcases hr with ⟨_, _, _, _, _, -, rfl⟩; rfl
  · rcases hr with ⟨_, _, _, _, _, -, rfl⟩; rfl
  · rcases hr with ⟨_, _, _, _, _, -, rfl⟩; rfl
  · rcases hr with ⟨_, _, _, -, rfl⟩; rfl
  · rcases hr with ⟨_, _, _, _, -, rfl⟩; rfl
  · rcases hr with ⟨_, _, _, _, -, rfl⟩; rfl
  · rcases hr with ⟨_, _, _, _, -, rfl⟩; rfl
  · rcases hr with ⟨_, _, _, _, -, rfl⟩; rfl
  · rcases hr with ⟨_, _, _, _, -, rfl⟩; rfl
  · rcases hr with ⟨-, _, _, rfl | rfl⟩ <;> rfl

/-- **Section 3 (Figure 1) Progressiveness**: `droneMonitoringPTS` is a Progressive Timed System
(Definition 3). -/
theorem droneMonitoringPTS_isProgressive (P : DroneParams) :
    P.droneMonitoringPTS.IsProgressive := by
  refine ⟨P.droneMonitoringPTS_isBalanced, fun r hr => ?_⟩
  rcases hr with ((((((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr)
  · rcases hr with ⟨_, _, _, _, _, -, rfl⟩
    exact ⟨⟨_, List.mem_cons_self, le_rfl⟩, fun f hf => by
      simp only [mkDroneActionRule, List.mem_singleton] at hf; subst hf; simp [mkDroneActionRule]⟩
  · rcases hr with ⟨_, _, _, _, _, -, rfl⟩
    exact ⟨⟨_, List.mem_cons_self, le_rfl⟩, fun f hf => by
      simp only [mkDroneActionRule, List.mem_singleton] at hf; subst hf; simp [mkDroneActionRule]⟩
  · rcases hr with ⟨_, _, _, _, _, -, rfl⟩
    exact ⟨⟨_, List.mem_cons_self, le_rfl⟩, fun f hf => by
      simp only [mkDroneActionRule, List.mem_singleton] at hf; subst hf; simp [mkDroneActionRule]⟩
  · rcases hr with ⟨_, _, _, _, _, -, rfl⟩
    exact ⟨⟨_, List.mem_cons_self, le_rfl⟩, fun f hf => by
      simp only [mkDroneActionRule, List.mem_singleton] at hf; subst hf; simp [mkDroneActionRule]⟩
  · rcases hr with ⟨_, _, _, -, rfl⟩
    exact ⟨⟨_, List.mem_cons_self, le_rfl⟩, fun f hf => by
      simp only [mkDroneActionRule, List.mem_singleton] at hf; subst hf; simp [mkDroneActionRule]⟩
  · rcases hr with ⟨_, _, _, _, -, rfl⟩
    exact ⟨⟨_, List.mem_cons_self, le_rfl⟩, fun f hf => by
      simp only [mkClickRule, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [mkClickRule]⟩
  · rcases hr with ⟨_, _, _, _, -, rfl⟩
    exact ⟨⟨_, List.mem_cons_self, le_rfl⟩, fun f hf => by
      simp only [mkWindRule, List.mem_singleton] at hf; subst hf; simp [mkWindRule]⟩
  · rcases hr with ⟨_, _, _, _, -, rfl⟩
    exact ⟨⟨_, List.mem_cons_self, le_rfl⟩, fun f hf => by
      simp only [mkWindRule, List.mem_singleton] at hf; subst hf; simp [mkWindRule]⟩
  · rcases hr with ⟨_, _, _, _, -, rfl⟩
    exact ⟨⟨_, List.mem_cons_self, le_rfl⟩, fun f hf => by
      simp only [mkWindRule, List.mem_singleton] at hf; subst hf; simp [mkWindRule]⟩
  · rcases hr with ⟨_, _, _, _, -, rfl⟩
    exact ⟨⟨_, List.mem_cons_self, le_rfl⟩, fun f hf => by
      simp only [mkWindRule, List.mem_singleton] at hf; subst hf; simp [mkWindRule]⟩
  · rcases hr with ⟨-, _, _, rfl | rfl⟩
    · exact ⟨⟨_, List.mem_cons_self, le_rfl⟩, fun f hf => by
        simp only [mkLandRule, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> simp [mkLandRule]⟩
    · exact ⟨⟨_, List.mem_cons_self, le_rfl⟩, fun f hf => by
        simp only [mkTakeoffRule, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> simp [mkTakeoffRule]⟩

/-- All rule offsets and guard constants in `droneMonitoringPTS` are bounded by
`max 1 P.freshBound`. -/
theorem droneMonitoringPTS_offsetsBounded (P : DroneParams) :
    P.droneMonitoringPTS.OffsetsBounded (max 1 P.freshBound) := by
  have hage : ∀ (ages : Fin P.nP → Fin (P.freshBound + 1)) (c : TimeConstraint ℕ),
      c ∈ P.ageGuard ages → c.offset ≤ max 1 P.freshBound := by
    intro ages c hc
    simp only [ageGuard, List.mem_map, List.mem_finRange, true_and] at hc
    rcases hc with ⟨p, rfl⟩
    exact le_trans (Nat.lt_succ_iff.mp (ages p).isLt) (le_max_right 1 P.freshBound)
  intro r hr
  rcases hr with ((((((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr)
  · rcases hr with ⟨_, _, _, _, ages, -, rfl⟩
    refine ⟨fun q hq => by simp only [mkDroneActionRule, List.mem_singleton] at hq; subst hq; omega,
      fun c hc => by
        simp only [mkDroneActionRule, List.mem_cons] at hc
        rcases hc with rfl | rfl | hc <;> [simp [TimeConstraint.ge]; simp; exact hage ages c hc]⟩
  · rcases hr with ⟨_, _, _, _, ages, -, rfl⟩
    refine ⟨fun q hq => by simp only [mkDroneActionRule, List.mem_singleton] at hq; subst hq; omega,
      fun c hc => by
        simp only [mkDroneActionRule, List.mem_cons] at hc
        rcases hc with rfl | rfl | hc <;> [simp [TimeConstraint.ge]; simp; exact hage ages c hc]⟩
  · rcases hr with ⟨_, _, _, _, ages, -, rfl⟩
    refine ⟨fun q hq => by simp only [mkDroneActionRule, List.mem_singleton] at hq; subst hq; omega,
      fun c hc => by
        simp only [mkDroneActionRule, List.mem_cons] at hc
        rcases hc with rfl | rfl | hc <;> [simp [TimeConstraint.ge]; simp; exact hage ages c hc]⟩
  · rcases hr with ⟨_, _, _, _, ages, -, rfl⟩
    refine ⟨fun q hq => by simp only [mkDroneActionRule, List.mem_singleton] at hq; subst hq; omega,
      fun c hc => by
        simp only [mkDroneActionRule, List.mem_cons] at hc
        rcases hc with rfl | rfl | hc <;> [simp [TimeConstraint.ge]; simp; exact hage ages c hc]⟩
  · rcases hr with ⟨_, _, ages, -, rfl⟩
    refine ⟨fun q hq => by simp only [mkDroneActionRule, List.mem_singleton] at hq; subst hq; omega,
      fun c hc => by
        simp only [mkDroneActionRule, List.mem_cons] at hc
        rcases hc with rfl | rfl | hc <;> [simp [TimeConstraint.ge]; simp; exact hage ages c hc]⟩
  · rcases hr with ⟨_, _, _, ages, -, rfl⟩
    refine ⟨fun q hq => by
        simp only [mkClickRule, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> omega,
      fun c hc => by
        simp only [mkClickRule, List.mem_cons] at hc
        rcases hc with rfl | rfl | rfl | hc
        · simp
        · simp
        · simp
        · exact hage ages c hc⟩
  · rcases hr with ⟨_, _, _, _, -, rfl⟩
    refine ⟨fun q hq => by simp only [mkWindRule, List.mem_singleton] at hq; subst hq; omega,
      fun c hc => by
        simp only [mkWindRule, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp⟩
  · rcases hr with ⟨_, _, _, _, -, rfl⟩
    refine ⟨fun q hq => by simp only [mkWindRule, List.mem_singleton] at hq; subst hq; omega,
      fun c hc => by
        simp only [mkWindRule, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp⟩
  · rcases hr with ⟨_, _, _, _, -, rfl⟩
    refine ⟨fun q hq => by simp only [mkWindRule, List.mem_singleton] at hq; subst hq; omega,
      fun c hc => by
        simp only [mkWindRule, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp⟩
  · rcases hr with ⟨_, _, _, _, -, rfl⟩
    refine ⟨fun q hq => by simp only [mkWindRule, List.mem_singleton] at hq; subst hq; omega,
      fun c hc => by
        simp only [mkWindRule, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp⟩
  · rcases hr with ⟨-, _, _, rfl | rfl⟩
    · refine ⟨fun q hq => by
          simp only [mkLandRule, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> omega,
        fun c hc => by
          simp only [mkLandRule, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> simp⟩
    · refine ⟨fun q hq => by
          simp only [mkTakeoffRule, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> omega,
        fun c hc => by
          simp only [mkTakeoffRule, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> simp⟩

/-! ### Section 4: Critical Configuration Specifications (Examples 1–3) -/

/-- **Example 1 (`main.tex:480-487`)**: safety specification forbidding any drone from reaching
zero battery energy (`⟨{Dr(Id, X, Y, 0)@T}, ∅⟩`). -/
@[expose] def example1_zeroEnergyCrit (P : DroneParams) : CriticalSpec P.sig where
  patterns :=
    { cp | ∃ (id : Fin P.nD) (x : Fin (P.xMax + 1)) (y : Fin (P.yMax + 1)),
        cp = { varSort := fun _ => .droneId
               facts := [(P.drPat id (P.embX x) (P.embY y) ⟨0, Nat.zero_lt_succ _⟩, 1)]
               guard := []
               facts_wellTyped := fun q hq => by
                 simp only [List.mem_singleton] at hq; subst hq
                 exact (P.drPat_valid ..).2
               guard_vars_bound := fun _ h => by cases h } }

/-- **Example 2 (`main.tex:489-497`)**: quantitative freshness specification forbidding any point
of interest from having its last picture older than `P.freshBound` time units
(`⟨{Pt(p_i, x_i, y_i)@T_1, Time@T}, {T > T_1 + M}⟩`). -/
@[expose] def example2_stalePictureCrit (P : DroneParams) : CriticalSpec P.sig where
  patterns :=
    { cp | ∃ i : Fin P.nP,
        cp = { varSort := fun _ => .droneId
               facts := [(P.ptPat i, 1), (⟨.time, []⟩, 0)]
               guard := [{ lhs := 0, rhs := 1, op := .gtAdd, offset := P.freshBound }]
               facts_wellTyped := fun q hq => by
                 simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                 rcases hq with rfl | rfl
                 · exact (P.ptPat_valid i _).2
                 · simp [DroneParams.sig, DroneSig, Term.WellTypedList]
               guard_vars_bound := fun c hc => by
                 simp only [List.mem_singleton] at hc; subst hc
                 exact ⟨⟨(⟨.time, []⟩, 0), by simp, rfl⟩, ⟨(P.ptPat i, 1), by simp, rfl⟩⟩ } }

/-- **Example 3 (`main.tex:499-511`)**: quantitative occupancy specification forbidding any drone
from occupying the base station for more than `M₁` time units
(`⟨{St(Id)@T_1, Time@T}, {T > T_1 + M₁}⟩`). -/
@[expose] def example3_stationTimeoutCrit (P : DroneParams) (M₁ : ℕ) : CriticalSpec P.sig where
  patterns :=
    { cp | ∃ id : Fin P.nD,
        cp = { varSort := fun _ => .droneId
               facts := [(P.stDronePat id, 1), (⟨.time, []⟩, 0)]
               guard := [{ lhs := 0, rhs := 1, op := .gtAdd, offset := M₁ }]
               facts_wellTyped := fun q hq => by
                 simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                 rcases hq with rfl | rfl
                 · exact (P.stDronePat_valid id _).2
                 · simp [DroneParams.sig, DroneSig, Term.WellTypedList]
               guard_vars_bound := fun c hc => by
                 simp only [List.mem_singleton] at hc; subst hc
                 exact ⟨⟨(⟨.time, []⟩, 0), by simp, rfl⟩, ⟨(P.stDronePat id, 1), by simp, rfl⟩⟩ } }

end DroneParams

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Concrete 1-drone, 1-point-of-interest `DroneParams` (non-empty `2 × 2` grid, `eMax = 2`,
`freshBound = 2`) where the drone alternates clicking (`E = 2 → 1`) and recharging (`E = 1 → 2`)
at `(0, 0)`, keeping battery strictly positive and picture age `≤ 2`. -/
@[expose] def demoDroneParams : DroneParams where
  nD := 1
  nP := 1
  xMax := 1
  yMax := 1
  eMax := 2
  xBase := ⟨0, by omega⟩
  yBase := ⟨0, by omega⟩
  freshBound := 2
  pts := fun _ => (⟨0, by omega⟩, ⟨0, by omega⟩)
  doMove := fun _ _ _ _ _ _ => false
  doCharge := fun _ e _ => decide (e.val = 1)
  doClick := fun _ _ _ e _ => decide (e.val = 2)
  hasWind := fun _ _ _ => false
  withStation := false

/-- Concrete drone configuration for `demoDroneParams` at global time `T`, drone timestamp `tDr`,
point timestamp `tPt`, and battery level `e`. -/
@[expose] def demoDroneCfg (T tDr tPt : ℕ) (e : Fin 3) : Configuration demoDroneParams.sig where
  globalTime := T
  body := Multiset.ofList
    [⟨demoDroneParams.drGround ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ e, tDr⟩,
     ⟨demoDroneParams.ptGround ⟨0, by decide⟩, tPt⟩]
  body_nonTime := by
    intro tf htf
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at htf
    rcases htf with rfl | rfl <;>
      simp [DroneParams.drGround, DroneParams.ptGround, DroneParams.sig, DroneSig]
  body_wellTyped := by
    intro tf htf
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at htf
    rcases htf with rfl | rfl <;>
      simp [DroneParams.drGround, DroneParams.ptGround, DroneParams.constGround, DroneParams.sig,
        DroneSig, GroundTerm.WellTypedList, GroundTerm.WellTyped]

/-- **Intended-Domain Joint-Hypothesis Non-Vacuity Witness (Sections 3–4)**: `demoDroneParams`
yields a genuine first-order progressive timed MSR (`droneMonitoringPTS`) that is simultaneously
`Realizable` and `Survivable` (and `TimeBoundedRealizable n` / `TimeBoundedSurvivable n` for
every `n : ℕ`) under the combined Example 1 (no zero-energy) and Example 2 (picture freshness
`≤ 2`) critical specification. -/
theorem witness_dronePTS_realizable_survivable :
    let P := demoDroneParams
    let CS : CriticalSpec P.sig :=
      ⟨(P.example1_zeroEnergyCrit).patterns ∪ (P.example2_stalePictureCrit).patterns⟩
    let S₀ := demoDroneCfg 0 0 0 ⟨2, by omega⟩
    P.droneMonitoringPTS.IsProgressive ∧
      Realizable P.droneMonitoringPTS CS S₀ ∧
      Survivable P.droneMonitoringPTS CS S₀ := by
  dsimp only
  let P := demoDroneParams
  let CS : CriticalSpec P.sig :=
    ⟨(P.example1_zeroEnergyCrit).patterns ∪ (P.example2_stalePictureCrit).patterns⟩
  let S₀ := demoDroneCfg 0 0 0 ⟨2, by omega⟩
  have hprog : P.droneMonitoringPTS.IsProgressive := P.droneMonitoringPTS_isProgressive
  let zD : Fin P.nD := ⟨0, by simp [P, demoDroneParams]⟩
  let zP : Fin P.nP := ⟨0, by simp [P, demoDroneParams]⟩
  let zG : Fin (P.gridMax + 1) := ⟨0, by simp [P, demoDroneParams, DroneParams.gridMax]⟩
  let e1 : Fin P.eMax := ⟨1, by simp [P, demoDroneParams]⟩
  let e1' : Fin (P.eMax + 1) := ⟨1, by simp [P, demoDroneParams]⟩
  let e2' : Fin (P.eMax + 1) := ⟨2, by simp [P, demoDroneParams]⟩
  have hfrP : List.finRange P.nP = [zP] := rfl
  let Inv (S : Configuration P.sig) : Prop :=
    (∃ k tPt, tPt ≤ 2 * k ∧ 2 * k ≤ tPt + 2 ∧ S = demoDroneCfg (2 * k) (2 * k) tPt ⟨2, by omega⟩) ∨
    (∃ k, S = demoDroneCfg (2 * k) (2 * k + 1) (2 * k) ⟨1, by omega⟩) ∨
    (∃ k, S = demoDroneCfg (2 * k + 1) (2 * k + 1) (2 * k) ⟨1, by omega⟩) ∨
    (∃ k, S = demoDroneCfg (2 * k + 1) (2 * k + 2) (2 * k) ⟨2, by omega⟩)
  have hrules : ∀ r ∈ P.droneMonitoringPTS.rules,
      (∃ ages, r = P.mkClickRule zD zP e1 ages) ∨
      (∃ ages, r = P.mkDroneActionRule
        (P.drPat zD zG zG e1') (P.drPat zD zG zG e2')
        (P.drPat_valid _ _ _ _) (P.drPat_valid _ _ _ _) ages) := by
    intro r hr
    rcases hr with ((((((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr)
    · rcases hr with ⟨_, _, _, _, _, h, _⟩; simp [P, demoDroneParams] at h
    · rcases hr with ⟨_, _, _, _, _, h, _⟩; simp [P, demoDroneParams] at h
    · rcases hr with ⟨_, _, _, _, _, h, _⟩; simp [P, demoDroneParams] at h
    · rcases hr with ⟨_, _, _, _, _, h, _⟩; simp [P, demoDroneParams] at h
    · rcases hr with ⟨id, e, ages, h, rfl⟩
      have hid : id = zD := Fin.ext (by have := id.isLt; simp [P, demoDroneParams] at this; omega)
      have he : e = e1 := Fin.ext (by simpa [P, demoDroneParams] using h)
      subst hid; subst he; exact Or.inr ⟨ages, rfl⟩
    · rcases hr with ⟨id, i, e, ages, h, rfl⟩
      have hid : id = zD := Fin.ext (by have := id.isLt; simp [P, demoDroneParams] at this; omega)
      have hi : i = zP := Fin.ext (by have := i.isLt; simp [P, demoDroneParams] at this; omega)
      have he : e = e1 := Fin.ext (by simp [P, demoDroneParams] at h; omega)
      subst hid; subst hi; subst he; exact Or.inl ⟨ages, rfl⟩
    · rcases hr with ⟨_, _, _, _, h, _⟩; simp [P, demoDroneParams] at h
    · rcases hr with ⟨_, _, _, _, h, _⟩; simp [P, demoDroneParams] at h
    · rcases hr with ⟨_, _, _, _, h, _⟩; simp [P, demoDroneParams] at h
    · rcases hr with ⟨_, _, _, _, h, _⟩; simp [P, demoDroneParams] at h
    · rcases hr with ⟨h, _⟩; simp [P, demoDroneParams] at h
  have hclick_applies : ∀ k tPt (hle : tPt ≤ 2 * k) (hage : 2 * k ≤ tPt + 2),
      ∃ r ∈ P.droneMonitoringPTS.rules,
        r.AppliesTo (demoDroneCfg (2 * k) (2 * k) tPt ⟨2, by omega⟩)
          (demoDroneCfg (2 * k) (2 * k + 1) (2 * k) ⟨1, by omega⟩) := by
    intro k tPt hle hage
    let ages : Fin P.nP → Fin (P.freshBound + 1) :=
      fun _ => ⟨2 * k - tPt, by simp [P, demoDroneParams]; omega⟩
    let r := P.mkClickRule zD zP e1 ages
    refine ⟨r, ?_, fun _ => P.constGround (.drone zD),
      fun v => if v = 0 then 2 * k else if v = 1 then 2 * k else tPt, 0,
      fun _ => by simp [r, DroneParams.mkClickRule, DroneParams.constGround, DroneParams.sig,
        DroneSig, GroundTerm.WellTyped, GroundTerm.WellTypedList], rfl, ?_, ?_, ?_, rfl, ?_⟩
    · left; left; left; left; left; right
      exact ⟨zD, zP, e1, ages, rfl, rfl⟩
    · intro c hc
      simp only [r, DroneParams.mkClickRule, DroneParams.ageGuard, hfrP,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · simp
      · simp [hle, zP]
      · simp
      · simp [ages, zP]; omega
    · simp [r, DroneParams.mkClickRule, DroneParams.ptContextExcept, hfrP]
    · simp only [add_zero]; rfl
    · simp only [zero_add]; rfl
  have hcharge_applies : ∀ k,
      ∃ r ∈ P.droneMonitoringPTS.rules,
        r.AppliesTo (demoDroneCfg (2 * k + 1) (2 * k + 1) (2 * k) ⟨1, by omega⟩)
          (demoDroneCfg (2 * k + 1) (2 * k + 2) (2 * k) ⟨2, by omega⟩) := by
    intro k
    let ages : Fin P.nP → Fin (P.freshBound + 1) :=
      fun _ => ⟨1, by simp [P, demoDroneParams]⟩
    let r := P.mkDroneActionRule
      (P.drPat zD zG zG e1') (P.drPat zD zG zG e2')
      (P.drPat_valid _ _ _ _) (P.drPat_valid _ _ _ _) ages
    refine ⟨r, ?_, fun _ => P.constGround (.drone zD),
      fun v => if v = 0 then 2 * k + 1 else if v = 1 then 2 * k + 1 else 2 * k,
      {⟨P.ptGround zP, 2 * k⟩},
      fun _ => by simp [r, DroneParams.mkDroneActionRule, DroneParams.constGround, DroneParams.sig,
        DroneSig, GroundTerm.WellTyped, GroundTerm.WellTypedList], rfl, ?_, ?_, ?_, rfl, ?_⟩
    · left; left; left; left; left; left; right
      exact ⟨zD, e1, ages, rfl, rfl⟩
    · intro c hc
      simp only [r, DroneParams.mkDroneActionRule, DroneParams.ageGuard, hfrP,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · simp
      · simp
      · simp [ages, zP]
    · have hpre : InstantaneousRule.instPre (fun _ => P.constGround (.drone zD))
          (fun v => if v = 0 then 2 * k + 1 else if v = 1 then 2 * k + 1 else 2 * k)
          r.preserved = [⟨P.ptGround zP, 2 * k⟩] := rfl
      rw [hpre]; simp
    · have hcons : InstantaneousRule.instPre (fun _ => P.constGround (.drone zD))
          (fun v => if v = 0 then 2 * k + 1 else if v = 1 then 2 * k + 1 else 2 * k)
          r.consumed = [⟨P.drGround zD zG zG e1', 2 * k + 1⟩] := rfl
      rw [hcons, Multiset.coe_singleton, Multiset.singleton_add]
      rfl
    · have hcr : InstantaneousRule.instCreated (fun _ => P.constGround (.drone zD)) (2 * k + 1)
          r.created = [⟨P.drGround zD zG zG e2', 2 * k + 2⟩] := rfl
      change (demoDroneCfg (2 * k + 1) (2 * k + 2) (2 * k) ⟨2, by omega⟩).body =
        ({⟨P.ptGround zP, 2 * k⟩} : Multiset _) +
        Multiset.ofList (InstantaneousRule.instCreated (fun _ => P.constGround (.drone zD))
          (2 * k + 1) r.created)
      have hcomm : ({⟨P.ptGround zP, 2 * k⟩} : Multiset (TimestampedFact (GroundFact P.sig))) +
          {⟨P.drGround zD zG zG e2', 2 * k + 2⟩} =
          {⟨P.drGround zD zG zG e2', 2 * k + 2⟩} + {⟨P.ptGround zP, 2 * k⟩} := add_comm _ _
      rw [hcr, Multiset.coe_singleton, hcomm, Multiset.singleton_add]
      rfl
  have hmem_dr : ∀ T tDr tPt (e e' : Fin 3) t',
      ⟨P.drGround zD zG zG e', t'⟩ ∈
        (demoDroneCfg T tDr tPt e).body → e' = e ∧ t' = tDr := by
    intro T tDr tPt e e' t' hmem
    simp only [demoDroneCfg, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq
    · have h1 := congrArg (fun x => x.fact.args) heq
      have h2 := congrArg TimestampedFact.time heq
      simp only [DroneParams.drGround, DroneParams.constGround, List.cons.injEq] at h1
      cases h1.2.2.2.1
      exact ⟨rfl, h2⟩
    · have h1 := congrArg (fun x => x.fact.pred) heq
      simp [DroneParams.drGround, DroneParams.ptGround] at h1
  have hclick_dr : ∀ {T tDr tPt e σ τ rest ages},
      (demoDroneCfg T tDr tPt e).body =
        Multiset.ofList (InstantaneousRule.instPre σ τ (P.mkClickRule zD zP e1 ages).consumed) +
        rest → e2' = e ∧ τ 1 = tDr := by
    intro T tDr tPt e σ τ rest ages hb
    refine hmem_dr T tDr tPt e e2' (τ 1) ?_
    rw [hb]
    refine Multiset.mem_add.mpr (Or.inl ?_)
    exact Multiset.mem_coe.mpr List.mem_cons_self
  have hact_dr : ∀ {T tDr tPt e σ τ rest ages},
      (demoDroneCfg T tDr tPt e).body =
        Multiset.ofList (InstantaneousRule.instPre σ τ
          (P.mkDroneActionRule (P.drPat zD zG zG e1') (P.drPat zD zG zG e2')
            (P.drPat_valid _ _ _ _) (P.drPat_valid _ _ _ _) ages).consumed) + rest →
      e1' = e ∧ τ 1 = tDr := by
    intro T tDr tPt e σ τ rest ages hb
    refine hmem_dr T tDr tPt e e1' (τ 1) ?_
    rw [hb]
    refine Multiset.mem_add.mpr (Or.inl ?_)
    exact Multiset.mem_coe.mpr List.mem_cons_self
  have hinv_step : ∀ {S S'}, Inv S → P.droneMonitoringPTS.LazyStep S S' → Inv S' := by
    intro S S' hS hlazy
    rcases hS with ⟨k, tPt, hle, hage, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases hlazy with ⟨r, hr, σ, τ, rest, -, hT0, hguard, hpres, hbody1, hT2, hbody2⟩ | ⟨hno, -⟩
      · rcases hrules r hr with ⟨ages, rfl⟩ | ⟨ages, rfl⟩
        · have hrest0 : rest = 0 := by
            have hcard := congrArg Multiset.card hbody1
            simp only [demoDroneCfg, DroneParams.mkClickRule, Multiset.card_add, Multiset.coe_card,
              InstantaneousRule.length_instPre, List.length_cons, List.length_nil] at hcard
            exact Multiset.card_eq_zero.mp (by omega)
          subst hrest0
          right; left; refine ⟨k, ?_⟩
          apply Configuration.ext
          · exact hT2
          · rw [hbody2, zero_add]; rfl
        · have hv := congrArg Fin.val (hact_dr hbody1).1; simp [e1'] at hv
      · obtain ⟨r, hr, happ⟩ := hclick_applies k tPt hle hage
        exact False.elim (hno ⟨r, hr, _, happ⟩)
    · rcases hlazy with ⟨r, hr, σ, τ, rest, -, hT0, hguard, -, hbody1, -, -⟩ | ⟨-, rfl⟩
      · exfalso
        have hT0' : τ 0 = 2 * k := by
          rcases hrules r hr with ⟨ages, rfl⟩ | ⟨ages, rfl⟩ <;>
            simpa [DroneParams.mkClickRule, DroneParams.mkDroneActionRule, demoDroneCfg] using hT0
        rcases hrules r hr with ⟨ages, rfl⟩ | ⟨ages, rfl⟩
        · have hv := congrArg Fin.val (hclick_dr hbody1).1; simp [e2'] at hv
        · have ht := (hact_dr hbody1).2
          have hg := hguard (TimeConstraint.ge 0 1) (by simp [DroneParams.mkDroneActionRule])
          simp only [TimeConstraint.eval_ge, hT0', ht] at hg; omega
      · right; right; left; exact ⟨k, rfl⟩
    · rcases hlazy with ⟨r, hr, σ, τ, rest, -, hT0, hguard, hpres, hbody1, hT2, hbody2⟩ | ⟨hno, -⟩
      · rcases hrules r hr with ⟨ages, rfl⟩ | ⟨ages, rfl⟩
        · have hv := congrArg Fin.val (hclick_dr hbody1).1; simp [e2'] at hv
        · have hrest : rest = {⟨P.ptGround zP, 2 * k⟩} := by
            have ht := (hact_dr hbody1).2
            have hcons : InstantaneousRule.instPre σ τ
                (P.mkDroneActionRule (P.drPat zD zG zG e1') (P.drPat zD zG zG e2')
                  (P.drPat_valid _ _ _ _) (P.drPat_valid _ _ _ _) ages).consumed =
                [⟨P.drGround zD zG zG e1', 2 * k + 1⟩] := by
              change ([⟨P.drGround zD zG zG e1', τ 1⟩] :
                List (TimestampedFact (GroundFact P.sig))) = _
              rw [ht]
            rw [hcons, Multiset.coe_singleton] at hbody1
            have h1 : ({⟨P.drGround zD zG zG e1', 2 * k + 1⟩} : Multiset _) +
                {⟨P.ptGround zP, 2 * k⟩} =
                {⟨P.drGround zD zG zG e1', 2 * k + 1⟩} + rest := by
              rw [← hbody1]; rfl
            exact (add_left_cancel h1).symm
          subst hrest
          right; right; right; refine ⟨k, ?_⟩
          apply Configuration.ext
          · exact hT2
          · have hcr : InstantaneousRule.instCreated σ (2 * k + 1)
                (P.mkDroneActionRule (P.drPat zD zG zG e1') (P.drPat zD zG zG e2')
                  (P.drPat_valid _ _ _ _) (P.drPat_valid _ _ _ _) ages).created =
                [⟨P.drGround zD zG zG e2', 2 * k + 2⟩] := rfl
            rw [hbody2]
            change ({⟨P.ptGround zP, 2 * k⟩} : Multiset _) + Multiset.ofList
                (InstantaneousRule.instCreated σ (2 * k + 1) _) = _
            rw [hcr, Multiset.coe_singleton, add_comm, Multiset.singleton_add]
            rfl
      · obtain ⟨r, hr, happ⟩ := hcharge_applies k
        exact False.elim (hno ⟨r, hr, _, happ⟩)
    · rcases hlazy with ⟨r, hr, σ, τ, rest, -, hT0, hguard, -, hbody1, -, -⟩ | ⟨-, rfl⟩
      · exfalso
        have hT0' : τ 0 = 2 * k + 1 := by
          rcases hrules r hr with ⟨ages, rfl⟩ | ⟨ages, rfl⟩ <;>
            simpa [DroneParams.mkClickRule, DroneParams.mkDroneActionRule, demoDroneCfg] using hT0
        rcases hrules r hr with ⟨ages, rfl⟩ | ⟨ages, rfl⟩
        · have ht := (hclick_dr hbody1).2
          have hg := hguard (TimeConstraint.ge 0 1) (by simp [DroneParams.mkClickRule])
          simp only [TimeConstraint.eval_ge, hT0', ht] at hg; omega
        · have hv := congrArg Fin.val (hact_dr hbody1).1; simp [e1'] at hv
      · left
        refine ⟨k + 1, 2 * k, by omega, by omega, ?_⟩
        have h2k : 2 * k + 2 = 2 * (k + 1) := by omega
        apply Configuration.ext
        · simp only [demoDroneCfg, Configuration.tick_globalTime]; omega
        · simp [demoDroneCfg, h2k]
  have hinv_noncrit : ∀ {S}, Inv S → ¬ CS.IsCritical S := by
    rintro S hS ⟨cp, hcp, σ, τ, -, hguard, hsub⟩
    have hnon : ∀ T tDr tPt (e : Fin 3), 1 ≤ e.val → T ≤ tPt + 2 →
        ¬ (Multiset.ofList (InstantaneousRule.instPre σ τ cp.facts) ≤
            (demoDroneCfg T tDr tPt e).toMultiset ∧ ∀ c ∈ cp.guard, c.eval τ) := by
      intro T tDr tPt e he hage ⟨hsub', hguard'⟩
      rcases hcp with ⟨id, x, y, rfl⟩ | ⟨i, rfl⟩
      · have hmem : ⟨P.drGround id (P.embX x) (P.embY y) ⟨0, by decide⟩, τ 1⟩ ∈
            (demoDroneCfg T tDr tPt e).toMultiset :=
          Multiset.mem_of_le hsub' (Multiset.mem_coe.mpr List.mem_cons_self)
        rcases ((demoDroneCfg T tDr tPt e).mem_toMultiset_iff _).mp hmem with htime | hb
        · have hp := congrArg (fun z => z.fact.pred) htime
          simp [DroneParams.drGround, DroneParams.sig, DroneSig] at hp
        · simp only [demoDroneCfg, Multiset.mem_coe, List.mem_cons, List.not_mem_nil,
            or_false] at hb
          rcases hb with h1 | h2
          · have ha := congrArg (fun z => z.fact.args) h1
            simp only [DroneParams.drGround, DroneParams.constGround, List.cons.injEq] at ha
            cases ha.2.2.2.1
            dsimp only at he; omega
          · have hp := congrArg (fun z => z.fact.pred) h2
            simp [DroneParams.drGround, DroneParams.ptGround] at hp
      · have hgt : τ 0 > τ 1 + 2 := by
          have hg := hguard' { lhs := 0, rhs := 1, op := .gtAdd, offset := 2 }
            (by simp [P, demoDroneParams])
          simpa using hg
        have hT0 : τ 0 = T := by
          have hmem : ⟨GroundFact.time P.sig, τ 0⟩ ∈ (demoDroneCfg T tDr tPt e).toMultiset :=
            Multiset.mem_of_le hsub' (Multiset.mem_coe.mpr
              (List.mem_cons_of_mem _ List.mem_cons_self))
          rcases ((demoDroneCfg T tDr tPt e).mem_toMultiset_iff _).mp hmem with htime | hb
          · exact congrArg TimestampedFact.time htime
          · exact False.elim ((demoDroneCfg T tDr tPt e).body_nonTime _ hb rfl)
        have hT1 : τ 1 = tPt := by
          have hi : i = zP := Fin.ext (by have := i.isLt; simp [P, demoDroneParams] at this; omega)
          subst hi
          have hmem : ⟨P.ptGround zP, τ 1⟩ ∈ (demoDroneCfg T tDr tPt e).toMultiset :=
            Multiset.mem_of_le hsub' (Multiset.mem_coe.mpr List.mem_cons_self)
          rcases ((demoDroneCfg T tDr tPt e).mem_toMultiset_iff _).mp hmem with htime | hb
          · have hp := congrArg (fun z => z.fact.pred) htime
            simp [DroneParams.ptGround, DroneParams.sig, DroneSig] at hp
          · simp only [demoDroneCfg, Multiset.mem_coe, List.mem_cons, List.not_mem_nil,
              or_false] at hb
            rcases hb with h1 | h2
            · have hp := congrArg (fun z => z.fact.pred) h1
              simp [DroneParams.drGround, DroneParams.ptGround] at hp
            · exact congrArg TimestampedFact.time h2
        omega
    rcases hS with ⟨k, tPt, -, hage, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hnon _ _ _ _ (by dsimp only; omega) hage ⟨hsub, hguard⟩
    · exact hnon _ _ _ _ (by dsimp only; omega) (by omega) ⟨hsub, hguard⟩
    · exact hnon _ _ _ _ (by dsimp only; omega) (by omega) ⟨hsub, hguard⟩
    · exact hnon _ _ _ _ (by dsimp only; omega) (by omega) ⟨hsub, hguard⟩
  have hsurv : Survivable P.droneMonitoringPTS CS S₀ := by
    rw [progressive_survivable_iff_no_critical_reachable hprog]
    rintro ⟨L, tr, hlazy, hcrit⟩
    have hinvL : ∀ i : Fin (L + 1), Inv (tr.cfg i) := by
      intro ⟨n, hn⟩
      induction n with
      | zero =>
        have hz : (⟨0, hn⟩ : Fin (L + 1)) = 0 := rfl
        rw [hz, tr.start_eq]
        exact Or.inl ⟨0, 0, le_rfl, by omega, rfl⟩
      | succ n ih => exact hinv_step (ih (by omega)) (hlazy ⟨n, by omega⟩)
    exact hinv_noncrit (hinvL (Fin.last L)) hcrit
  exact ⟨hprog, hsurv.1, hsurv⟩

/-- Non-degenerate valid `GroundPTSInstance` that is **realizable** (`∈ PTSRealizability`) and
**2-time-bounded realizable**, yet **NOT survivable** (`∉ PTSSurvivability`), witnessing that
`PTSRealizability ≠ PTSSurvivability` on genuine progressive ground instances. -/
@[expose] def demoBranchingGroundPTS : GroundPTSInstance where
  numPreds := 3
  Dmax := 1
  initTime := 0
  initFacts := [(1, 0), (2, 0)]
  rules :=
    [{ consumed := [1], preserved := [], created := [(1, 1)], guard := [TimeConstraint.ge 0 1] },
     { consumed := [1], preserved := [], created := [(3, 1)], guard := [TimeConstraint.ge 0 1] }]
  crit := [{ useTime := false, preds := [3], guard := [] }]

/-- Non-degenerate valid `GroundPTSInstance` that is both **survivable** (`∈ PTSSurvivability`)
and **`n`-time-bounded survivable** for every `n : ℕ`. -/
@[expose] def demoSafeGroundPTS : GroundPTSInstance where
  numPreds := 2
  Dmax := 1
  initTime := 0
  initFacts := [(1, 0), (2, 0)]
  rules :=
    [{ consumed := [1], preserved := [2], created := [(1, 1)],
       guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2] }]
  crit := [{ useTime := true, preds := [1],
             guard := [{ lhs := 0, rhs := 1, op := .gtAdd, offset := 1 }] }]

/-- Concrete separation witness: `demoBranchingGroundPTS` is valid, `∈ PTSRealizability`,
`∈ BoundedPTSRealizability 2`, and `∉ PTSSurvivability`. -/
theorem witness_groundPTS_realizable_not_survivable :
    demoBranchingGroundPTS.isValid = true ∧
    demoBranchingGroundPTS ∈ PTSRealizability ∧
    demoBranchingGroundPTS ∈ BoundedPTSRealizability 2 ∧
    demoBranchingGroundPTS ∉ PTSSurvivability := by
  have hval : demoBranchingGroundPTS.isValid = true := by
    rw [GroundPTSInstance.isValid_iff]
    simp [demoBranchingGroundPTS, GroundRule.isValid_iff, GroundCritPattern.isValid_iff]
  let mkF (p t : ℕ) (hp : p ≤ 3) :
      TimestampedFact (GroundFact (GroundSig 3)) :=
    ⟨groundFactMk 3 ⟨p, Nat.lt_succ_of_le hp⟩, t⟩
  let cfgSafe (n : ℕ) : Configuration (GroundSig 3) :=
    { globalTime := n / 2
      body := Multiset.ofList [mkF 1 ((n + 1) / 2) (by decide), mkF 2 0 (by decide)]
      body_nonTime := by
        intro tf htf h
        have hv := congrArg Fin.val h
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at htf
        rcases htf with rfl | rfl <;>
          simp only [mkF, groundFactMk_pred, GroundSig_timePred] at hv <;> omega
      body_wellTyped := by
        intro tf htf
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at htf
        rcases htf with rfl | rfl <;> exact groundFactMk_wellTyped _ _ }
  have hS0 : cfgSafe 0 = demoBranchingGroundPTS.toInitConfig := by
    apply Configuration.ext
    · rfl
    · have hb := demoBranchingGroundPTS.toInitBodyList_eq_map hval
      change Multiset.ofList [mkF 1 0 (by decide), mkF 2 0 (by decide)] = Multiset.ofList _
      rw [hb]; rfl
  let rSafe : GroundRule :=
    { consumed := [1], preserved := [], created := [(1, 1)], guard := [TimeConstraint.ge 0 1] }
  let rBad : GroundRule :=
    { consumed := [1], preserved := [], created := [(3, 1)], guard := [TimeConstraint.ge 0 1] }
  have hrSafe_mem : rSafe ∈ demoBranchingGroundPTS.rules := by simp [rSafe, demoBranchingGroundPTS]
  have hrBad_mem : rBad ∈ demoBranchingGroundPTS.rules := by simp [rBad, demoBranchingGroundPTS]
  have hrSafe_val : rSafe.isValid 3 1 = true := by rw [GroundRule.isValid_iff]; simp [rSafe]
  have hrBad_val : rBad.isValid 3 1 = true := by rw [GroundRule.isValid_iff]; simp [rBad]
  have hstep_safe : ∀ n, demoBranchingGroundPTS.toTimedMSR.LazyStep (cfgSafe n) (cfgSafe (n +
    1)) := by
    intro n
    by_cases hpar : n % 2 = 0
    · left
      refine ⟨rSafe.toInstRule 3 1 hrSafe_val, ⟨rSafe, hrSafe_mem, hrSafe_val, rfl⟩,
        fun _ => groundDummyTerm, fun _ => n / 2, {mkF 2 0 (by decide)},
        fun _ => groundDummyTerm_wellTyped _, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc; simp only [GroundRule.toInstRule_guard, rSafe, List.mem_singleton] at hc
        subst hc; simp
      · change (0 : Multiset _) ≤ _; exact Multiset.zero_le _
      · have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hcons : InstantaneousRule.instPre (fun _ => groundDummyTerm) (fun _ => n / 2)
            (rSafe.toInstRule 3 1 hrSafe_val).consumed = [mkF 1 (n / 2) (by decide)] := by
          simp [rSafe, mkF]
        change (cfgSafe n).body =
          Multiset.ofList (InstantaneousRule.instPre (fun _ => groundDummyTerm) (fun _ => n / 2)
            (rSafe.toInstRule 3 1 hrSafe_val).consumed) + {mkF 2 0 (by decide)}
        rw [hcons, Multiset.coe_singleton, Multiset.singleton_add]
        simp only [cfgSafe, hdiv]; rfl
      · simp only [cfgSafe]; omega
      · have hdiv : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
        have hcr : InstantaneousRule.instCreated (fun _ => groundDummyTerm) (n / 2)
            (rSafe.toInstRule 3 1 hrSafe_val).created = [mkF 1 (n / 2 + 1) (by decide)] := by
          simp [rSafe, mkF]
        change (cfgSafe (n + 1)).body = ({mkF 2 0 (by decide)} : Multiset _) +
          Multiset.ofList (InstantaneousRule.instCreated (fun _ => groundDummyTerm) (n / 2)
            (rSafe.toInstRule 3 1 hrSafe_val).created)
        rw [hcr, Multiset.coe_singleton, add_comm ({mkF 2 0 (by decide)} : Multiset _),
          Multiset.singleton_add]
        simp only [cfgSafe, hdiv]; rfl
    · right
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, _, σ, τ, rest, -, hT0, hguard, -, hbody1, -, -⟩
        dsimp only [demoBranchingGroundPTS] at σ
        have hT0' : τ 0 = n / 2 := by simpa [cfgSafe] using hT0
        have hcons : r.consumed = [1] ∧ TimeConstraint.ge 0 1 ∈ r.guard := by
          simp only [demoBranchingGroundPTS, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rcases hr_mem with rfl | rfl <;> simp
        have hmem1 : mkF 1 (τ 1) (by decide) ∈ (cfgSafe n).body := by
          rw [hbody1]
          refine Multiset.mem_add.mpr (Or.inl ?_)
          exact Multiset.mem_coe.mpr (by simp [hcons.1, mkF, demoBranchingGroundPTS])
        simp only [cfgSafe, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem1
        rcases hmem1 with h1 | h2
        · have ht : τ 1 = (n + 1) / 2 := congrArg TimestampedFact.time h1
          have hg := hguard (TimeConstraint.ge 0 1) (by simpa using hcons.2)
          simp only [TimeConstraint.eval_ge, hT0', ht] at hg
          omega
        · have hp := congrArg (fun x => x.fact.pred.val) h2
          simp [mkF] at hp
      · dsimp only [demoBranchingGroundPTS]
        apply Configuration.ext
        · simp only [cfgSafe, Configuration.tick_globalTime]; omega
        · have hdiv : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
          simp only [cfgSafe, Configuration.tick_body, hdiv]
  have hnoncrit : ∀ n, ¬ demoBranchingGroundPTS.toCriticalSpec.IsCritical (cfgSafe n) := by
    rintro n ⟨_, ⟨pat, hpat, hp, rfl⟩, σ, τ, -, -, hsub⟩
    dsimp only [demoBranchingGroundPTS] at σ
    simp only [demoBranchingGroundPTS, List.mem_singleton] at hpat
    subst hpat
    have hmem3 : mkF 3 (τ 1) (by decide) ∈ (cfgSafe n).toMultiset :=
      Multiset.mem_of_le hsub (Multiset.mem_coe.mpr (by simp [mkF, demoBranchingGroundPTS]))
    rcases ((cfgSafe n).mem_toMultiset_iff _).mp hmem3 with htime | hb
    · have hp := congrArg (fun x => x.fact.pred.val) htime
      simp [mkF] at hp
    · simp only [cfgSafe, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with h1 | h2
      · have hp := congrArg (fun x => x.fact.pred.val) h1; simp [mkF] at hp
      · have hp := congrArg (fun x => x.fact.pred.val) h2; simp [mkF] at hp
  have hreal : Realizable demoBranchingGroundPTS.toTimedMSR
      demoBranchingGroundPTS.toCriticalSpec demoBranchingGroundPTS.toInitConfig :=
    ⟨⟨cfgSafe, hS0, fun n => (hstep_safe n).toStep⟩, hstep_safe, hnoncrit,
      progressive_infTrace_timeTendsToInfty demoBranchingGroundPTS.toTimedMSR_isProgressive _⟩
  have hreal2 : TimeBoundedRealizable 2 demoBranchingGroundPTS.toTimedMSR
      demoBranchingGroundPTS.toCriticalSpec demoBranchingGroundPTS.toInitConfig := by
    let P4 : FiniteTrace demoBranchingGroundPTS.toTimedMSR demoBranchingGroundPTS.toInitConfig 4 :=
      ⟨fun i => cfgSafe i.val, hS0, fun i => (hstep_safe i.val).toStep⟩
    refine ⟨4, P4, fun i => hstep_safe i.val, fun i => hnoncrit i.val, ?_⟩
    have htc := P4.last_globalTime_eq
    have hlast : (P4.cfg (Fin.last 4)).globalTime = 2 := rfl
    have hinit : demoBranchingGroundPTS.toInitConfig.globalTime = 0 := rfl
    omega
  have hnot_surv : ¬ Survivable demoBranchingGroundPTS.toTimedMSR
      demoBranchingGroundPTS.toCriticalSpec demoBranchingGroundPTS.toInitConfig := by
    rw [progressive_survivable_iff_no_critical_reachable
      demoBranchingGroundPTS.toTimedMSR_isProgressive]
    push Not
    let Sbad : Configuration (GroundSig 3) :=
      { globalTime := 0
        body := Multiset.ofList [mkF 3 1 (by decide), mkF 2 0 (by decide)]
        body_nonTime := by
          intro tf htf h
          have hv := congrArg Fin.val h
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at htf
          rcases htf with rfl | rfl <;>
            simp only [mkF, groundFactMk_pred, GroundSig_timePred] at hv <;> omega
        body_wellTyped := by
          intro tf htf
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at htf
          rcases htf with rfl | rfl <;> exact groundFactMk_wellTyped _ _ }
    have hbad_step : demoBranchingGroundPTS.toTimedMSR.LazyStep
        demoBranchingGroundPTS.toInitConfig Sbad := by
      rw [← hS0]
      left
      refine ⟨rBad.toInstRule 3 1 hrBad_val, ⟨rBad, hrBad_mem, hrBad_val, rfl⟩,
        fun _ => groundDummyTerm, fun _ => 0, {mkF 2 0 (by decide)},
        fun _ => groundDummyTerm_wellTyped _, rfl, ?_, ?_, ?_, rfl, ?_⟩
      · intro c hc; simp only [GroundRule.toInstRule_guard, rBad, List.mem_singleton] at hc
        subst hc; simp
      · change (0 : Multiset _) ≤ _; exact Multiset.zero_le _
      · have hcons : InstantaneousRule.instPre (fun _ => groundDummyTerm) (fun _ => 0)
            (rBad.toInstRule 3 1 hrBad_val).consumed = [mkF 1 0 (by decide)] := by
          simp [rBad, mkF]
        change (cfgSafe 0).body =
          Multiset.ofList (InstantaneousRule.instPre (fun _ => groundDummyTerm) (fun _ => 0)
            (rBad.toInstRule 3 1 hrBad_val).consumed) + {mkF 2 0 (by decide)}
        rw [hcons, Multiset.coe_singleton, Multiset.singleton_add]
        rfl
      · have hcr : InstantaneousRule.instCreated (fun _ => groundDummyTerm) 0
            (rBad.toInstRule 3 1 hrBad_val).created = [mkF 3 1 (by decide)] := by
          simp [rBad, mkF]
        change Sbad.body = ({mkF 2 0 (by decide)} : Multiset _) +
          Multiset.ofList (InstantaneousRule.instCreated (fun _ => groundDummyTerm) 0
            (rBad.toInstRule 3 1 hrBad_val).created)
        rw [hcr, Multiset.coe_singleton, add_comm ({mkF 2 0 (by decide)} : Multiset _),
          Multiset.singleton_add]
        rfl
    let Pbad : FiniteTrace demoBranchingGroundPTS.toTimedMSR
        demoBranchingGroundPTS.toInitConfig 1 :=
      ⟨fun i => if i.val = 0 then demoBranchingGroundPTS.toInitConfig else Sbad,
       rfl, fun i => by have hi : i = 0 := Fin.ext (by omega); subst hi; exact hbad_step.toStep⟩
    refine ⟨1, Pbad, fun i => by have hi : i = 0 := Fin.ext (by omega); subst hi; exact hbad_step,
      ?_⟩
    let pat : GroundCritPattern := { useTime := false, preds := [3], guard := [] }
    have hpat_mem : pat ∈ demoBranchingGroundPTS.crit := by simp [pat, demoBranchingGroundPTS]
    have hpat_val : pat.isValid 3 1 = true := by rw [GroundCritPattern.isValid_iff]; simp [pat]
    refine ⟨pat.toCritPattern 3 1 hpat_val, ⟨pat, hpat_mem, hpat_val, rfl⟩,
      fun _ => groundDummyTerm, fun _ => 1, fun _ => groundDummyTerm_wellTyped _,
      by simp [pat], ?_⟩
    have hmem : mkF 3 1 (by decide) ∈ Sbad.toMultiset :=
      (Sbad.mem_toMultiset_iff _).mpr (Or.inr (by simp [Sbad]))
    have hpre : InstantaneousRule.instPre (fun _ => groundDummyTerm) (fun _ => 1)
        (pat.toCritPattern 3 1 hpat_val).facts = [mkF 3 1 (by decide)] := by
      simp [pat, mkF]
    change Multiset.ofList (InstantaneousRule.instPre (fun _ => groundDummyTerm) (fun _ => 1)
      (pat.toCritPattern 3 1 hpat_val).facts) ≤ Sbad.toMultiset
    rw [hpre, Multiset.coe_singleton]
    exact Multiset.singleton_le.mpr hmem
  exact ⟨hval, ⟨hval, hreal⟩, ⟨hval, hreal2⟩, fun h => hnot_surv h.2⟩

/-- Concrete positive witness: `demoSafeGroundPTS` is valid and belongs to `PTSSurvivability`
(hence also `PTSRealizability`), and for every `n : ℕ`, belongs to `BoundedPTSSurvivability n`
and `BoundedPTSRealizability n`. -/
theorem witness_groundPTS_survivable :
    demoSafeGroundPTS.isValid = true ∧
    demoSafeGroundPTS ∈ PTSSurvivability ∧
    demoSafeGroundPTS ∈ PTSRealizability ∧
    ∀ n : ℕ, demoSafeGroundPTS ∈ BoundedPTSSurvivability n ∧
      demoSafeGroundPTS ∈ BoundedPTSRealizability n := by
  have hval : demoSafeGroundPTS.isValid = true := by
    rw [GroundPTSInstance.isValid_iff]
    simp [demoSafeGroundPTS, GroundRule.isValid_iff, GroundCritPattern.isValid_iff]
  let mkF (p t : ℕ) (hp : p ≤ 2) : TimestampedFact (GroundFact (GroundSig 2)) :=
    ⟨groundFactMk 2 ⟨p, Nat.lt_succ_of_le hp⟩, t⟩
  let cfg (n : ℕ) : Configuration (GroundSig 2) :=
    { globalTime := n / 2
      body := Multiset.ofList [mkF 1 ((n + 1) / 2) (by decide), mkF 2 0 (by decide)]
      body_nonTime := by
        intro tf htf h
        have hv := congrArg Fin.val h
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at htf
        rcases htf with rfl | rfl <;>
          simp only [mkF, groundFactMk_pred, GroundSig_timePred] at hv <;> omega
      body_wellTyped := by
        intro tf htf
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at htf
        rcases htf with rfl | rfl <;> exact groundFactMk_wellTyped _ _ }
  have hS0 : cfg 0 = demoSafeGroundPTS.toInitConfig := by
    apply Configuration.ext
    · rfl
    · have hb := demoSafeGroundPTS.toInitBodyList_eq_map hval
      change Multiset.ofList [mkF 1 0 (by decide), mkF 2 0 (by decide)] = Multiset.ofList _
      rw [hb]; rfl
  let r0 : GroundRule :=
    { consumed := [1], preserved := [2], created := [(1, 1)],
      guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2] }
  have hr0_mem : r0 ∈ demoSafeGroundPTS.rules := by simp [r0, demoSafeGroundPTS]
  have hr0_val : r0.isValid 2 1 = true := by rw [GroundRule.isValid_iff]; simp [r0]
  -- Every lazy step from `cfg n` deterministically produces `cfg (n + 1)`.
  have hstep_det : ∀ n S', demoSafeGroundPTS.toTimedMSR.LazyStep (cfg n) S' → S' = cfg (n + 1) := by
    intro n S' hlazy
    by_cases hpar : n % 2 = 0
    · rcases hlazy with ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, σ, τ, rest, -, hT0, -, -, hbody1, hT2,
      hbody2⟩ |
        ⟨hno, -⟩
      · simp only [demoSafeGroundPTS, List.mem_singleton] at hr_mem; subst hr_mem
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hdiv1 : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
        let rest' : Multiset (TimestampedFact (GroundFact (GroundSig 2))) := rest
        let σ' : ℕ → GroundTerm (GroundSig 2).FunSym := σ
        have hcons : InstantaneousRule.instPre σ' τ (r0.toInstRule 2 1 hr_val).consumed =
            [mkF 1 (τ 1) (by decide)] := rfl
        have hb1 : (cfg n).body = {mkF 1 (τ 1) (by decide)} + rest' := by
          have hb1' : (cfg n).body =
              Multiset.ofList (InstantaneousRule.instPre σ' τ (r0.toInstRule 2 1 hr_val).consumed) +
                rest' := hbody1
          rw [hcons, Multiset.coe_singleton] at hb1'
          exact hb1'
        have hmem1 : mkF 1 (τ 1) (by decide) ∈ (cfg n).body := by
          rw [hb1]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
        have ht1 : τ 1 = n / 2 := by
          simp only [cfg, hdiv, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false]
            at hmem1
          rcases hmem1 with h1 | h2
          · exact congrArg TimestampedFact.time h1
          · have hp := congrArg (fun x => x.fact.pred.val) h2; simp [mkF] at hp
        have hrest : rest' = {mkF 2 0 (by decide)} := by
          rw [ht1] at hb1
          have h1 : ({mkF 1 (n / 2) (by decide)} : Multiset _) + {mkF 2 0 (by decide)} =
              {mkF 1 (n / 2) (by decide)} + rest' := by
            rw [← hb1]; simp only [cfg, hdiv]; rfl
          exact (add_left_cancel h1).symm
        apply Configuration.ext
        · simp only [cfg] at hT2 ⊢; omega
        · have hcr : InstantaneousRule.instCreated σ' (n / 2)
              (r0.toInstRule 2 1 hr_val).created = [mkF 1 (n / 2 + 1) (by decide)] := rfl
          have hb2' : S'.body = rest' +
              Multiset.ofList (InstantaneousRule.instCreated σ' (n / 2)
                (r0.toInstRule 2 1 hr_val).created) := hbody2
          rw [hb2', hrest, hcr, Multiset.coe_singleton,
            add_comm ({mkF 2 0 (by decide)} : Multiset _), Multiset.singleton_add]
          simp only [cfg, hdiv1]; rfl
      · exfalso
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        refine hno ⟨r0.toInstRule 2 1 hr0_val, ⟨r0, hr0_mem, hr0_val, rfl⟩, ?_⟩
        change (r0.toInstRule 2 1 hr0_val).EnabledAt (cfg n)
        rw [InstantaneousRule.enabledAt_iff]
        refine ⟨fun _ => groundDummyTerm, fun k => if k = 2 then 0 else n / 2,
          {mkF 2 0 (by decide)}, fun _ => groundDummyTerm_wellTyped _, rfl, ?_, ?_, ?_⟩
        · intro c hc
          simp only [GroundRule.toInstRule_guard, r0, List.mem_cons, List.not_mem_nil,
            or_false] at hc
          rcases hc with rfl | rfl <;> simp
        · have hpr : InstantaneousRule.instPre (fun _ => groundDummyTerm)
              (fun k => if k = 2 then 0 else n / 2) (r0.toInstRule 2 1 hr0_val).preserved =
              [mkF 2 0 (by decide)] := by
            simp [r0, mkF]
          rw [hpr]; simp
        · have hcons : InstantaneousRule.instPre (fun _ => groundDummyTerm)
              (fun k => if k = 2 then 0 else n / 2) (r0.toInstRule 2 1 hr0_val).consumed =
              [mkF 1 (n / 2) (by decide)] := by
            simp [r0, mkF]
          rw [hcons, Multiset.coe_singleton, Multiset.singleton_add]
          simp only [cfg, hdiv]; rfl
    · rcases hlazy with ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, σ, τ, rest, -, hT0, hguard, -, hbody1, -, -⟩ |
        ⟨-, rfl⟩
      · exfalso
        dsimp only [demoSafeGroundPTS] at σ
        simp only [demoSafeGroundPTS, List.mem_singleton] at hr_mem; subst hr_mem
        have hT0' : τ 0 = n / 2 := by simpa [cfg] using hT0
        have hmem1 : mkF 1 (τ 1) (by decide) ∈ (cfg n).body := by
          rw [hbody1]
          refine Multiset.mem_add.mpr (Or.inl ?_)
          exact Multiset.mem_coe.mpr (by simp [mkF, demoSafeGroundPTS])
        simp only [cfg, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem1
        rcases hmem1 with h1 | h2
        · have ht : τ 1 = (n + 1) / 2 := congrArg TimestampedFact.time h1
          have hg := hguard (TimeConstraint.ge 0 1) (by simp)
          simp only [TimeConstraint.eval_ge, hT0', ht] at hg; omega
        · have hp := congrArg (fun x => x.fact.pred.val) h2; simp [mkF] at hp
      · dsimp only [demoSafeGroundPTS]
        apply Configuration.ext
        · simp only [cfg, Configuration.tick_globalTime]; omega
        · have hdiv : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
          simp only [cfg, Configuration.tick_body, hdiv]
  have hnoncrit : ∀ n, ¬ demoSafeGroundPTS.toCriticalSpec.IsCritical (cfg n) := by
    rintro n ⟨_, ⟨pat, hpat, hp, rfl⟩, σ, τ, -, hguard, hsub⟩
    dsimp only [demoSafeGroundPTS] at σ
    simp only [demoSafeGroundPTS, List.mem_singleton] at hpat; subst hpat
    have hgt : τ 0 > τ 1 + 1 := by
      have hg := hguard { lhs := 0, rhs := 1, op := .gtAdd, offset := 1 } (by simp)
      simpa using hg
    have hT0 : τ 0 = n / 2 := by
      have hmem : ⟨GroundFact.time (GroundSig 2), τ 0⟩ ∈ (cfg n).toMultiset :=
        Multiset.mem_of_le hsub (Multiset.mem_coe.mpr (by
          simp [groundFact_time_eq_mk, demoSafeGroundPTS]))
      rcases ((cfg n).mem_toMultiset_iff _).mp hmem with heq | hb
      · exact congrArg TimestampedFact.time heq
      · exact False.elim ((cfg n).body_nonTime _ hb rfl)
    have hT1 : τ 1 = (n + 1) / 2 := by
      have hmem : mkF 1 (τ 1) (by decide) ∈ (cfg n).toMultiset :=
        Multiset.mem_of_le hsub (Multiset.mem_coe.mpr (by simp [mkF, demoSafeGroundPTS]))
      rcases ((cfg n).mem_toMultiset_iff _).mp hmem with heq | hb
      · have hp := congrArg (fun x => x.fact.pred.val) heq
        simp [mkF] at hp
      · simp only [cfg, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with h1 | h2
        · exact congrArg TimestampedFact.time h1
        · have hp := congrArg (fun x => x.fact.pred.val) h2; simp [mkF] at hp
    omega
  have hsurv : Survivable demoSafeGroundPTS.toTimedMSR
      demoSafeGroundPTS.toCriticalSpec demoSafeGroundPTS.toInitConfig := by
    rw [progressive_survivable_iff_no_critical_reachable demoSafeGroundPTS.toTimedMSR_isProgressive]
    rintro ⟨L, P, hlazy, hcrit⟩
    have htrack : ∀ i : Fin (L + 1), P.cfg i = cfg i.val := by
      intro ⟨k, hk⟩
      induction k with
      | zero =>
        have hz : (⟨0, hk⟩ : Fin (L + 1)) = 0 := rfl
        rw [hz, P.start_eq, ← hS0]; rfl
      | succ k ih =>
        have hprev := ih (by omega)
        have hl := hlazy ⟨k, by omega⟩
        rw [show (⟨k, by omega⟩ : Fin L).castSucc = ⟨k, by omega⟩ from rfl, hprev] at hl
        exact hstep_det k _ hl
    exact hnoncrit L (htrack (Fin.last L) ▸ hcrit)
  refine ⟨hval, ⟨hval, hsurv⟩, ⟨hval, hsurv.1⟩, fun n => ?_⟩
  have htb : TimeBoundedSurvivable n demoSafeGroundPTS.toTimedMSR
      demoSafeGroundPTS.toCriticalSpec demoSafeGroundPTS.toInitConfig := by
    have hP0 : FiniteTrace demoSafeGroundPTS.toTimedMSR demoSafeGroundPTS.toInitConfig 0 :=
      ⟨fun _ => demoSafeGroundPTS.toInitConfig, rfl, fun i => Fin.elim0 i⟩
    obtain ⟨L', -, Qn, hQnlazy, hQnticks, -⟩ :=
      progressive_extend_lazy_to_exact_ticks demoSafeGroundPTS.toTimedMSR_isProgressive hP0
        (fun i => Fin.elim0 i) (Nat.zero_le n)
    have hsurv_no :=
      (progressive_survivable_iff_no_critical_reachable
        demoSafeGroundPTS.toTimedMSR_isProgressive _ _).mp hsurv
    have hQn_comp : Qn.IsCompliant demoSafeGroundPTS.toCriticalSpec := fun i hcrit =>
      hsurv_no ⟨i.val, Qn.take i.val (by omega), hQnlazy.take i.val (by omega), hcrit⟩
    rw [progressive_timeBoundedSurvivable_iff demoSafeGroundPTS.toTimedMSR_isProgressive]
    refine ⟨⟨L', Qn, hQnlazy, hQn_comp, hQnticks⟩, ?_⟩
    rintro ⟨L, P, hlazy, -, hcrit⟩
    exact hsurv_no ⟨L, P, hlazy, hcrit⟩
  exact ⟨⟨hval, htb⟩, ⟨hval, htb.1⟩⟩

end Papers.arxiv_1606_07886
