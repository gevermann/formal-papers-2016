module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sewon Park, Franz Brauße, Pieter Collins,
   SunYoung Kim, Michal Konečný, Gyesik Lee, Norbert Müller, Eike Neumann, Norbert Preining,
   Martin Ziegler, "Semantics, Specification Logic, and Hoare Logic of Exact Real Computation",
   arXiv:1608.05787 (v10), https://arxiv.org/abs/1608.05787, DOI:
   https://doi.org/10.46298/lmcs-20(2:17)2024. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_05787.ExamplePrograms

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Extension and Iterative Exponential (`Section 5.2.2–5.2.3`, Algorithms 3–4)

Formalizes Algorithms 3 and 4 of `arXiv:1608.05787v10` (`lmcs_final.tex` lines 1705–1790):

- **Algorithm 3 (`posExp`)** in `ERC({pExp}, ∅)` realizing `Real.exp` on `[-1, ∞)`, together with
  the full-line continuous-conditional program `fullExpProg` realizing `Real.exp` on all of `ℝ`.
- **Algorithm 4 (`iExp`)**: `[0, 2]` iterative bracket `exp_bracket_zero_two` and `ERC₀` program
  `iExpProg` realizing `Real.exp` on `[0, 2]`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 3. Algorithm 3 (`posExp`, Figure `fig:Exp`) and Full-Line `fullExpProg` -/

/-- Signature `ERC({pExp}, ∅)` extending `ERC₀` with the primitive `pExp : ℝ → ℝ`. -/
def posExpSig : ExtSig := ExtSig.empty.addF [.real]

/-- Standard interpretation of `ERC({pExp}, ∅)` via `pExpProg`. -/
noncomputable def posExpInterp : ExtInterp posExpSig :=
  ExtInterp.empty.extendByRealProg pExpProg pExpProg_wellTyped

/-- **Algorithm 3 (`posExp`, Figure `fig:Exp`)**: program in `ERC({pExp}, ∅)` realizing
`Real.exp` on `[-1, ∞)` (`lmcs_final.tex` lines 1714–1730). -/
def posExpProg : RealProgram posExpSig where
  precVar := 0
  inputs := [(1, .real)]
  body :=
    .seq (.letDecl 2 .real (.callF ⟨0, by decide⟩ [termHalf])) <|
    .seq (.letDecl 3 .real termOne) <|
    .whileLoop
      (.binOp .intEq (.choose [.binOp .realLt (.var 1) termOne,
        .binOp .realLt termHalf (.var 1)]) (.intLit 1))
      (.seq (.assign 3 (.binOp .realMul (.var 3) (.var 2)))
        (.assign 1 ((Term.var 1).sub termHalf)))
  ret := .binOp .realMul (.var 3) (.callF ⟨0, by decide⟩ [.var 1])

private abbrev posExpCtx : Ctx := [(0, .int), (1, .real), (2, .real), (3, .real)]

private lemma posExpLoop_wf :
    CmdWellFormed (sig := posExpSig) posExpCtx
      (.whileLoop
        (.binOp .intEq (.choose [.binOp .realLt (.var 1) termOne,
          .binOp .realLt termHalf (.var 1)]) (.intLit 1))
        (.seq (.assign 3 (.binOp .realMul (.var 3) (.var 2)))
          (.assign 1 ((Term.var 1).sub termHalf)))) posExpCtx := by
  refine .whileLoop (Γ' := posExpCtx) (.binOp .intEq (.choose fun b hb ↦ ?_) (.intLit 1))
    (.seq (.assign (.binOp .realMul (.var (by decide)) (.var (by decide))) (by decide))
      (.assign (HasType.sub_real (.var (by decide)) (hasType_termHalf _)) (by decide)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact .binOp .realLt (.var (by decide)) (hasType_termOne _)
  · exact .binOp .realLt (hasType_termHalf _) (.var (by decide))

private lemma hasType_callPExp {Γ : Ctx} {u : Term posExpSig} (hu : HasType Γ u .real) :
    HasType Γ (.callF ⟨0, by decide⟩ [u]) .real :=
  .callF (by rfl) (fun | ⟨0, _⟩ => hu)

theorem posExpProg_wellTyped : posExpProg.WellTyped := by
  refine ⟨by simp [inputCtx_def, Ctx.NoDup_def, Ctx.dom_def, posExpProg], posExpCtx, ?_,
    .binOp .realMul (.var (by decide)) (hasType_callPExp (.var (by decide)))⟩
  exact .seq (.letDecl (by decide) (hasType_callPExp (hasType_termHalf _))) <|
    .seq (.letDecl (by decide) (hasType_termOne _)) posExpLoop_wf

private lemma evalTerm_callPExp {Γ : Ctx} {u : Term posExpSig} (hu : HasType Γ u .real)
    {σ : State Γ} {r : ℝ} (eu : evalTerm posExpInterp u hu σ = PlotkinFlat.pure r)
    (hlo : -1 ≤ r) (hhi : r ≤ 1) :
    evalTerm posExpInterp (.callF ⟨0, by decide⟩ [u]) (hasType_callPExp hu) σ =
      PlotkinFlat.pure (Real.exp r) := by
  have hval : denoteRealProg ExtInterp.empty pExpProg pExpProg_wellTyped (r, ()) =
      .val (Real.exp r) := by
    have hle := pExpProg_realizes (r, ())
    simp only [hlo, hhi, and_self, ↓reduceIte] at hle
    rcases hle with h | h
    · cases h
    · exact h.symm
  rw [evalTerm_callF posExpInterp (by rfl) (fun | ⟨0, _⟩ => hu) σ]
  have harg : evalArgsTuple posExpInterp [.real] [u] (by rfl) (fun | ⟨0, _⟩ => hu) σ =
      PlotkinFlat.pure (r, PUnit.unit) := by
    rw [evalArgsTuple_cons, evalArgsTuple_nil]
    exact (congrArg (fun p ↦ PlotkinFlat.extPair (fun v vs ↦ PlotkinFlat.pure (v, vs)) p
      (PlotkinFlat.pure PUnit.unit)) eu).trans (PlotkinFlat.extPair_pure _ _ _)
  exact (congrArg (PlotkinFlat.ext (PlotkinFlat.embed (posExpInterp.evalF ⟨0, by decide⟩)))
    harg).trans <| (PlotkinFlat.ext_pure _ (r, PUnit.unit)).trans (PlotkinFlat.embed_val _ hval)

/-- **Algorithm 3 correctness**: `posExpProg` in `ERC({pExp}, ∅)` realizes `Real.exp` on
`[-1, ∞)`. -/
theorem posExpProg_realizes :
    posExpProg.Realizes posExpInterp posExpProg_wellTyped
      (fun (args : ℝ × Unit) ↦ if -1 ≤ args.1 then .val (Real.exp args.1) else .bot) := by
  intro (args : ℝ × Unit); dsimp only
  split_ifs with hx
  · refine le_of_eq (Eq.symm (denoteRealProg_eq_val_of_step posExpInterp posExpProg
      posExpProg_wellTyped args (Real.exp args.1) fun p ↦ ?_))
    have hbody : CmdWellFormed ((posExpProg.precVar, Ty.int) :: inputCtx posExpProg.inputs)
        posExpProg.body posExpCtx :=
      .seq (.letDecl (by decide) (hasType_callPExp (hasType_termHalf _))) <|
      .seq (.letDecl (by decide) (hasType_termOne _)) posExpLoop_wf
    have hret : HasType posExpCtx posExpProg.ret .real :=
      .binOp .realMul (.var (by decide)) (hasType_callPExp (.var (by decide)))
    rw [evalRealProgStep_eq posExpInterp posExpProg posExpProg_wellTyped hbody hret (p, args)]
    let Γ0 : Ctx := (posExpProg.precVar, Ty.int) :: inputCtx posExpProg.inputs
    let Γ1 : Ctx := Γ0 ++ [(2, Ty.real)]
    set σ0 : State Γ0 := stateOfPrecTuple posExpProg.precVar posExpProg.inputs (p, args)
    set σ1 : State Γ1 := σ0.extend (τ := Ty.real) 2 (Real.exp (1 / 2))
    set δ0 : State posExpCtx := σ1.extend (τ := Ty.real) 3 1
    have hgx0 : σ0.getVar (by decide : Γ0.lookup 1 = some Ty.real) = args.1 := by
      rw [State.getVar_eq_at σ0 (by decide : Γ0.lookup 1 = some Ty.real)
        (i := ⟨1, by decide⟩) (by decide) rfl]; rfl
    have hs1 : evalCmd posExpInterp (.letDecl 2 .real (.callF ⟨0, by decide⟩ [termHalf]))
        (.letDecl (by decide : (2 : Var) ∉ Γ0.dom) (hasType_callPExp (hasType_termHalf _))) σ0 =
        PlotkinFlat.pure σ1 :=
      evalCmd_letDecl_pure posExpInterp (by decide : (2 : Var) ∉ Γ0.dom)
        (evalTerm_callPExp (hasType_termHalf _) (evalTerm_termHalf posExpInterp σ0)
          (by norm_num) (by norm_num))
    have hs2 := evalCmd_letDecl_pure posExpInterp (by decide : (3 : Var) ∉ Γ1.dom)
      (evalTerm_termOne posExpInterp σ1)
    have hpref : evalCmd posExpInterp posExpProg.body hbody σ0 =
        evalCmd posExpInterp _ posExpLoop_wf δ0 :=
      (evalCmd_seq_pure posExpInterp hs1).trans (evalCmd_seq_pure posExpInterp hs2)
    rw [hpref]
    have hlx : posExpCtx.lookup 1 = some Ty.real := by decide
    have hlz : posExpCtx.lookup 2 = some Ty.real := by decide
    have hly : posExpCtx.lookup 3 = some Ty.real := by decide
    let b : Term posExpSig :=
      .binOp .intEq (.choose [.binOp .realLt (.var 1) termOne,
        .binOp .realLt termHalf (.var 1)]) (.intLit 1)
    let s : Cmd posExpSig :=
      .seq (.assign 3 (.binOp .realMul (.var 3) (.var 2)))
        (.assign 1 ((Term.var 1).sub termHalf))
    have hb : HasType posExpCtx b .kleene := by
      refine .binOp .intEq (.choose fun t ht ↦ ?_) (.intLit 1)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact .binOp .realLt (.var hlx) (hasType_termOne _)
      · exact .binOp .realLt (hasType_termHalf _) (.var hlx)
    have hs : CmdWellFormed posExpCtx s posExpCtx :=
      .seq (.assign (.binOp .realMul (.var hly) (.var hlz)) hly)
        (.assign (HasType.sub_real (.var hlx) (hasType_termHalf _)) hlx)
    let Inv : State posExpCtx → Prop := fun δ ↦
      δ.getVar hlz = Real.exp (1 / 2) ∧ -1 ≤ (δ.getVar hlx : ℝ) ∧
        (δ.getVar hly : ℝ) * Real.exp (δ.getVar hlx) = Real.exp args.1
    let μ : State posExpCtx → ℕ := fun δ ↦ Int.toNat (⌈2 * (δ.getVar hlx : ℝ)⌉ + 1)
    have hgeval : ∀ δ : State posExpCtx,
        Flat.bot ∉ evalTerm posExpInterp b hb δ ∧ Flat.val .uu ∉ evalTerm posExpInterp b hb δ ∧
        (Flat.val .tt ∈ evalTerm posExpInterp b hb δ ↔ (1 / 2 : ℝ) < (δ.getVar hlx : ℝ)) ∧
        (Flat.val .ff ∈ evalTerm posExpInterp b hb δ ↔ (δ.getVar hlx : ℝ) < 1) := by
      intro δ
      have e0 := evalTerm_realLt posExpInterp (.var hlx) (hasType_termOne _)
        (evalTerm_var posExpInterp hlx δ) (evalTerm_termOne posExpInterp δ)
      have e1 := evalTerm_realLt posExpInterp (hasType_termHalf _) (.var hlx)
        (evalTerm_termHalf posExpInterp δ) (evalTerm_var posExpInterp hlx δ)
      have htot : ercLt (δ.getVar hlx) 1 = .tt ∨ ercLt (1 / 2) (δ.getVar hlx) = .tt := by
        by_cases hlt : (δ.getVar hlx : ℝ) < 1
        · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
        · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
      have hc := evalTerm_choose2_eq_one posExpInterp
        (.binOp .realLt (.var hlx) (hasType_termOne _))
        (.binOp .realLt (hasType_termHalf _) (.var hlx)) (h := hb) e0 e1 htot
      exact ⟨hc.1, hc.2.1, hc.2.2.1.trans (ercLt_eq_tt_iff _ _),
        hc.2.2.2.trans (ercLt_eq_tt_iff _ _)⟩
    have hstep : ∀ δ, Inv δ → Flat.val .tt ∈ evalTerm posExpInterp b hb δ →
        Flat.bot ∉ PlotkinFlat.ext
          (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
          (evalCmd posExpInterp s hs δ) ∧
        ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
          (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
          (evalCmd posExpInterp s hs δ) → Inv δ' ∧ μ δ' < μ δ := by
      intro δ ⟨hz', _, hinv'⟩ htt
      have hgt : (1 / 2 : ℝ) < (δ.getVar hlx : ℝ) := (hgeval δ).2.2.1.mp htt
      have hbody' : evalCmd posExpInterp s hs δ =
          PlotkinFlat.pure ((δ.setVar hly ((δ.getVar hly : ℝ) * Real.exp (1 / 2))).setVar hlx
            ((δ.getVar hlx : ℝ) - 1 / 2)) := by
        have ha1 := evalCmd_assign_pure posExpInterp hly
          (evalTerm_mul_real posExpInterp (.var hly) (.var hlz)
            (evalTerm_var posExpInterp hly δ) (evalTerm_var posExpInterp hlz δ))
        rw [hz'] at ha1
        have ha2 : evalCmd posExpInterp (.assign 1 ((Term.var 1).sub termHalf))
            (.assign (HasType.sub_real (.var hlx) (hasType_termHalf _)) hlx)
            (δ.setVar hly ((δ.getVar hly : ℝ) * Real.exp (1 / 2))) =
            PlotkinFlat.pure ((δ.setVar hly ((δ.getVar hly : ℝ) * Real.exp (1 / 2))).setVar hlx
              ((δ.getVar hlx : ℝ) - 1 / 2)) := by
          have hv : evalTerm posExpInterp (.var 1) (.var hlx)
              (δ.setVar hly ((δ.getVar hly : ℝ) * Real.exp (1 / 2))) =
              PlotkinFlat.pure (δ.getVar hlx) := by
            rw [evalTerm_var posExpInterp hlx, State.getVar_setVar_ne _ hly hlx (by decide)]
          exact evalCmd_assign_pure posExpInterp hlx
            (evalTerm_sub_real posExpInterp (.var hlx) (hasType_termHalf _) hv
              (evalTerm_termHalf posExpInterp _))
        exact (evalCmd_seq_pure posExpInterp ha1).trans ha2
      rw [hbody', PlotkinFlat.ext_pure, State.restrictEq_refl]
      refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun δ' hδ' ↦ ?_⟩
      have hδeq := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδ')
      subst hδeq
      have hgz1 : ((δ.setVar hly ((δ.getVar hly : ℝ) * Real.exp (1 / 2))).setVar hlx
          ((δ.getVar hlx : ℝ) - 1 / 2)).getVar hlz = Real.exp (1 / 2) := by
        rw [State.getVar_setVar_ne _ hlx hlz (by decide),
          State.getVar_setVar_ne _ hly hlz (by decide), hz']
      have hgx1 : ((δ.setVar hly ((δ.getVar hly : ℝ) * Real.exp (1 / 2))).setVar hlx
          ((δ.getVar hlx : ℝ) - 1 / 2)).getVar hlx = (δ.getVar hlx : ℝ) - 1 / 2 :=
        State.getVar_setVar_self _ hlx _
      have hgy1 : ((δ.setVar hly ((δ.getVar hly : ℝ) * Real.exp (1 / 2))).setVar hlx
          ((δ.getVar hlx : ℝ) - 1 / 2)).getVar hly = (δ.getVar hly : ℝ) * Real.exp (1 / 2) := by
        rw [State.getVar_setVar_ne _ hlx hly (by decide), State.getVar_setVar_self]
      refine ⟨⟨hgz1, by rw [hgx1]; linarith, ?_⟩, ?_⟩
      · rw [hgy1, hgx1, mul_assoc, ← Real.exp_add, show (1 / 2 : ℝ) + ((δ.getVar hlx : ℝ) - 1 / 2) =
          (δ.getVar hlx : ℝ) by ring, hinv']
      · dsimp only [μ]; rw [hgx1]
        have hsub : 2 * ((δ.getVar hlx : ℝ) - 1 / 2) = 2 * (δ.getVar hlx : ℝ) - 1 := by ring
        rw [hsub, Int.ceil_sub_one]
        have hc1 : (1 : ℤ) ≤ ⌈2 * (δ.getVar hlx : ℝ)⌉ := Int.one_le_ceil_iff.mpr (by linarith)
        omega
    have hzero : ∀ δ, Inv δ → μ δ = 0 → Flat.val .tt ∉ evalTerm posExpInterp b hb δ := by
      intro δ _ hμ htt
      have hgt := (hgeval δ).2.2.1.mp htt
      have hc1 : (1 : ℤ) ≤ ⌈2 * (δ.getVar hlx : ℝ)⌉ := Int.one_le_ceil_iff.mpr (by linarith)
      dsimp only [μ] at hμ; omega
    have hinv0 : Inv δ0 := by
      have hdx : δ0.getVar hlx = args.1 :=
        (State.getVar_extend_left σ1 (by decide : Γ1.lookup 1 = some Ty.real) _).trans <|
        (State.getVar_extend_left σ0 (by decide : Γ0.lookup 1 = some Ty.real) _).trans hgx0
      have hdz : δ0.getVar hlz = Real.exp (1 / 2) :=
        (State.getVar_extend_left σ1 (by decide : Γ1.lookup 2 = some Ty.real) _).trans <|
        State.getVar_extend_self σ0 (by decide) _
      have hdy : δ0.getVar hly = 1 := State.getVar_extend_self σ1 (by decide) _
      exact ⟨hdz, by rw [hdx]; exact hx, by rw [hdy, hdx, one_mul]⟩
    have hloop := whileLfp_terminating_invariant (evalTerm posExpInterp b hb)
      (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
        (evalCmd posExpInterp s hs δ)) Inv μ (fun δ _ ↦ ⟨(hgeval δ).1, (hgeval δ).2.1⟩)
      hstep hzero δ0 hinv0
    change Flat.bot ∉ PlotkinFlat.ext (evalTerm posExpInterp posExpProg.ret hret)
        (evalCmd posExpInterp (.whileLoop b s) (.whileLoop hb hs) δ0) ∧
      ∀ r, Flat.val r ∈ PlotkinFlat.ext (evalTerm posExpInterp posExpProg.ret hret)
        (evalCmd posExpInterp (.whileLoop b s) (.whileLoop hb hs) δ0) → _
    rw [evalCmd_whileLoop posExpInterp hb hs δ0]
    have hret_eval : ∀ δ, Flat.val δ ∈ PlotkinFlat.whileLfp (evalTerm posExpInterp b hb)
        (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
          (evalCmd posExpInterp s hs δ)) δ0 →
        evalTerm posExpInterp posExpProg.ret hret δ = PlotkinFlat.pure (Real.exp args.1) := by
      intro δ hδ
      obtain ⟨⟨_, hlo, hinv'⟩, hff⟩ := hloop.2 δ hδ
      have hhi : (δ.getVar hlx : ℝ) < 1 := (hgeval δ).2.2.2.mp hff
      change evalTerm posExpInterp (.binOp .realMul (.var 3) (.callF ⟨0, by decide⟩ [.var 1]))
        (.binOp .realMul (.var hly) (hasType_callPExp (.var hlx))) δ = _
      rw [evalTerm_mul_real posExpInterp (.var hly) (hasType_callPExp (.var hlx))
        (evalTerm_var posExpInterp hly δ)
        (evalTerm_callPExp (.var hlx) (evalTerm_var posExpInterp hlx δ) hlo hhi.le), hinv']
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨hloop.1, fun δ hδ ↦ ?_⟩
      rw [hret_eval δ hδ]; simp [PlotkinFlat.mem_pure_iff]
    · rw [PlotkinFlat.val_mem_ext_iff] at hr
      rcases hr with ⟨δ, hδ, hr'⟩
      rw [hret_eval δ hδ, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hr'
      subst hr'; simp only [sub_self, abs_zero]; positivity
  · exact bot_le

/-- Signature `ERC({pExp, posExp}, ∅)` for the full-line continuous-conditional exponential. -/
def fullExpSig : ExtSig := posExpSig.addF [.real]

/-- Standard interpretation of `ERC({pExp, posExp}, ∅)`. -/
noncomputable def fullExpInterp : ExtInterp fullExpSig :=
  posExpInterp.extendByRealProg posExpProg posExpProg_wellTyped

/-- Full-line exponential program `kond(0 < x, posExp(x), 1 / posExp(-x))` in
`ERC({pExp, posExp}, ∅)` (`lmcs_final.tex` line 1708). -/
def fullExpProg : RealProgram fullExpSig where
  precVar := 0
  inputs := [(1, .real)]
  body := .skip
  ret := .kond (.binOp .realLt (Term.intReal 0) (.var 1))
    (.callF ⟨1, by decide⟩ [.var 1])
    (termOne.div (.callF ⟨1, by decide⟩ [.unOp .neg (.var 1)]))

private lemma hasType_callPosExp {Γ : Ctx} {u : Term fullExpSig} (hu : HasType Γ u .real) :
    HasType Γ (.callF ⟨1, by decide⟩ [u]) .real :=
  .callF (by rfl) (fun | ⟨0, _⟩ => hu)

theorem fullExpProg_wellTyped : fullExpProg.WellTyped := by
  refine ⟨by simp [inputCtx_def, Ctx.NoDup_def, Ctx.dom_def, fullExpProg], [(0, .int), (1, .real)],
    .skip _,
    .kond (.binOp .realLt (HasType.intReal _ 0) (.var (by decide)))
      (hasType_callPosExp (.var (by decide)))
      (HasType.div_real (hasType_termOne _)
        (hasType_callPosExp (.unOp .negReal (.var (by decide)))))⟩

private lemma evalTerm_callPosExp {Γ : Ctx} {u : Term fullExpSig} (hu : HasType Γ u .real)
    {σ : State Γ} {r : ℝ} (eu : evalTerm fullExpInterp u hu σ = PlotkinFlat.pure r)
    (hlo : -1 ≤ r) :
    evalTerm fullExpInterp (.callF ⟨1, by decide⟩ [u]) (hasType_callPosExp hu) σ =
      PlotkinFlat.pure (Real.exp r) := by
  have hval : denoteRealProg posExpInterp posExpProg posExpProg_wellTyped (r, ()) =
      .val (Real.exp r) := by
    have hle := posExpProg_realizes (r, ())
    simp only [hlo, ↓reduceIte] at hle
    rcases hle with h | h
    · cases h
    · exact h.symm
  rw [evalTerm_callF fullExpInterp (by rfl) (fun | ⟨0, _⟩ => hu) σ]
  have harg : evalArgsTuple fullExpInterp [.real] [u] (by rfl) (fun | ⟨0, _⟩ => hu) σ =
      PlotkinFlat.pure (r, PUnit.unit) := by
    rw [evalArgsTuple_cons, evalArgsTuple_nil]
    exact (congrArg (fun p ↦ PlotkinFlat.extPair (fun v vs ↦ PlotkinFlat.pure (v, vs)) p
      (PlotkinFlat.pure PUnit.unit)) eu).trans (PlotkinFlat.extPair_pure _ _ _)
  exact (congrArg (PlotkinFlat.ext (PlotkinFlat.embed (fullExpInterp.evalF ⟨1, by decide⟩)))
    harg).trans <| (PlotkinFlat.ext_pure _ (r, PUnit.unit)).trans (PlotkinFlat.embed_val _ hval)

/-- Full-line correctness: `fullExpProg` realizes `Real.exp` on all of `ℝ` (`lmcs_final.tex`
line 1708). -/
theorem fullExpProg_realizes :
    fullExpProg.Realizes fullExpInterp fullExpProg_wellTyped
      (fun (args : ℝ × Unit) ↦ .val (Real.exp args.1)) := by
  intro (args : ℝ × Unit)
  refine le_of_eq (Eq.symm (denoteRealProg_eq_val_of_step fullExpInterp fullExpProg
    fullExpProg_wellTyped args (Real.exp args.1) fun p ↦ ?_))
  let Γ0 : Ctx := (fullExpProg.precVar, Ty.int) :: inputCtx fullExpProg.inputs
  have hbody : CmdWellFormed Γ0 fullExpProg.body Γ0 := .skip _
  have hlx : Γ0.lookup 1 = some Ty.real := by decide
  have hret : HasType Γ0 fullExpProg.ret .real :=
    .kond (.binOp .realLt (HasType.intReal _ 0) (.var hlx))
      (hasType_callPosExp (.var hlx))
      (HasType.div_real (hasType_termOne _) (hasType_callPosExp (.unOp .negReal (.var hlx))))
  rw [evalRealProgStep_eq fullExpInterp fullExpProg fullExpProg_wellTyped hbody hret (p, args)]
  set σ0 : State Γ0 := stateOfPrecTuple fullExpProg.precVar fullExpProg.inputs (p, args)
  have hgx0 : σ0.getVar hlx = args.1 := by
    rw [State.getVar_eq_at σ0 hlx (i := ⟨1, by decide⟩) (by decide) rfl]; rfl
  have hskip : evalCmd fullExpInterp fullExpProg.body hbody σ0 = PlotkinFlat.pure σ0 :=
    evalCmd_skip fullExpInterp σ0
  rw [hskip, PlotkinFlat.ext_pure]
  have hret_val : evalTerm fullExpInterp fullExpProg.ret hret σ0 =
      PlotkinFlat.pure (Real.exp args.1) := by
    change evalTerm fullExpInterp (.kond _ _ _)
      (.kond (.binOp .realLt (HasType.intReal _ 0) (.var hlx)) (hasType_callPosExp (.var hlx))
        (HasType.div_real (hasType_termOne _)
          (hasType_callPosExp (.unOp .negReal (.var hlx))))) σ0 = _
    rw [evalTerm_kond fullExpInterp (.binOp .realLt (HasType.intReal _ 0) (.var hlx))
      (hasType_callPosExp (.var hlx))
      (HasType.div_real (hasType_termOne _)
        (hasType_callPosExp (.unOp .negReal (.var hlx)))) σ0]
    have eb : evalTerm fullExpInterp (.binOp .realLt (Term.intReal 0) (.var 1))
        (.binOp .realLt (HasType.intReal _ 0) (.var hlx)) σ0 =
        PlotkinFlat.pure (ercLt 0 args.1) := by
      rw [evalTerm_realLt fullExpInterp (HasType.intReal _ 0) (.var hlx)
        (evalTerm_intReal fullExpInterp 0 σ0) (evalTerm_var fullExpInterp hlx σ0), hgx0]; simp
    rw [eb]
    have hvx : evalTerm fullExpInterp (.var 1) (.var hlx) σ0 = PlotkinFlat.pure args.1 := by
      rw [evalTerm_var fullExpInterp hlx, hgx0]
    rcases lt_trichotomy (0 : ℝ) args.1 with hpos | heq | hneg
    · have hc : ercLt 0 args.1 = .tt := (ercLt_eq_tt_iff _ _).mpr hpos
      rw [hc, PlotkinFlat.ext1_pure, PlotkinFlat.semkond_tt]
      exact evalTerm_callPosExp (.var hlx) hvx (by linarith)
    · have hc : ercLt 0 args.1 = .uu := by rw [← heq]; simp [ercLt_def]
      rw [hc, PlotkinFlat.ext1_pure]
      have he1 : evalTerm fullExpInterp (.callF ⟨1, by decide⟩ [.var 1])
          (hasType_callPosExp (.var hlx)) σ0 = PlotkinFlat.pure (Real.exp args.1) :=
        evalTerm_callPosExp (.var hlx) hvx (by linarith)
      have he2 : evalTerm fullExpInterp
          (termOne.div (.callF ⟨1, by decide⟩ [.unOp .neg (.var 1)]))
          (HasType.div_real (hasType_termOne _)
            (hasType_callPosExp (.unOp .negReal (.var hlx)))) σ0 =
          PlotkinFlat.pure (Real.exp args.1) := by
        rw [evalTerm_div_real fullExpInterp (hasType_termOne _)
          (hasType_callPosExp (.unOp .negReal (.var hlx)))
          (evalTerm_termOne fullExpInterp σ0)
          (evalTerm_callPosExp (.unOp .negReal (.var hlx))
            (evalTerm_neg_real fullExpInterp (.var hlx) hvx)
            (by linarith)) (Real.exp_pos _).ne', one_div, ← Real.exp_neg, neg_neg]
      rw [he1, he2]
      exact PlotkinFlat.semkond_uu_of_eq_pure
    · have hc : ercLt 0 args.1 = .ff := by rw [ercLt_def]; simp [not_lt.mpr hneg.le, hneg]
      rw [hc, PlotkinFlat.ext1_pure, PlotkinFlat.semkond_ff,
        evalTerm_div_real fullExpInterp (hasType_termOne _)
        (hasType_callPosExp (.unOp .negReal (.var hlx)))
        (evalTerm_termOne fullExpInterp σ0)
        (evalTerm_callPosExp (.unOp .negReal (.var hlx))
          (evalTerm_neg_real fullExpInterp (.var hlx) hvx)
          (by linarith)) (Real.exp_pos _).ne', one_div, ← Real.exp_neg, neg_neg]
  rw [hret_val]
  refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun r hr ↦ ?_⟩
  rw [PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hr
  subst hr; simp only [sub_self, abs_zero]; positivity

/-! ### 4. Algorithm 4 (`iExp`, Figure `fig:Exp2`) and `[0, 2]` Exponential Bracket -/

private lemma two_mul_div_two_add_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    2 * t / (2 + t) ≤ Real.log (1 + t) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) - 2 * u / (2 + u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (u ^ 2 / ((1 + u) * (2 + u) ^ 2)) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu
    have h1 : (1 + u : ℝ) ≠ 0 := by linarith
    have h2 : (2 + u : ℝ) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + u)) u :=
      ((hasDerivAt_id u).const_add 1).log h1
    have hd2 : HasDerivAt (fun s ↦ 2 * s / (2 + s))
        ((2 * (2 + u) - 2 * u * 1) / (2 + u) ^ 2) u := by
      have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 u := by
        simpa using (hasDerivAt_id' u).const_mul 2
      have hden : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 u := (hasDerivAt_id' u).const_add 2
      exact hnum.div hden h2
    convert hd1.sub hd2 using 1
    field_simp [h1, h2]; ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hu' : 0 ≤ u := interior_subset hu
        rw [(hderiv u hu').deriv]
        positivity)
  have h0 : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp only [g] at h0; linarith

/-- **Section 5.2.3 `[0, 2]` exponential bracket** (`lmcs_final.tex` line 1741): for every
`x ∈ [0, 2]` and `n ≥ 1`, `(1 + x / n)^n ≤ exp(x) ≤ (1 + x / n)^(n + 1)`. -/
theorem exp_bracket_zero_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) {n : ℕ} (hn : 1 ≤ n) :
    (1 + x / (n : ℝ)) ^ n ≤ Real.exp x ∧ Real.exp x ≤ (1 + x / (n : ℝ)) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht_nn : 0 ≤ x / (n : ℝ) := div_nonneg hx0 hn_pos.le
  have h1t_pos : 0 < 1 + x / (n : ℝ) := by linarith
  constructor
  · have h1 : 1 + x / (n : ℝ) ≤ Real.exp (x / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (x / (n : ℝ))]
    calc
      (1 + x / (n : ℝ)) ^ n ≤ (Real.exp (x / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ h1t_pos.le h1 n
      _ = Real.exp ((n : ℝ) * (x / (n : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp x := by rw [mul_div_cancel₀ x hn_pos.ne']
  · have hlog := two_mul_div_two_add_le_log_one_add ht_nn
    have hfrac : x / ((n : ℝ) + 1) ≤ 2 * (x / (n : ℝ)) / (2 + x / (n : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hmul : (n : ℝ) * (2 + x / (n : ℝ)) = 2 * (n : ℝ) + x := by
        field_simp [hn_pos.ne']
      have hkey : x * (2 + x / (n : ℝ)) ≤ ((n : ℝ) + 1) * (2 * (x / (n : ℝ))) := by
        have hstep : (n : ℝ) * (x * (2 + x / (n : ℝ))) ≤
            (n : ℝ) * (((n : ℝ) + 1) * (2 * (x / (n : ℝ)))) := by
          have hL : (n : ℝ) * (x * (2 + x / (n : ℝ))) = x * (2 * (n : ℝ) + x) := by
            field_simp [hn_pos.ne']
          have hR : (n : ℝ) * (((n : ℝ) + 1) * (2 * (x / (n : ℝ)))) =
              x * (2 * (n : ℝ) + 2) := by
            field_simp [hn_pos.ne']
          rw [hL, hR]; nlinarith
        exact le_of_mul_le_mul_left hstep hn_pos
      linarith
    have hx_le : x ≤ ((n : ℝ) + 1) * Real.log (1 + x / (n : ℝ)) := by
      have h1 := (div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 1)).mp (hfrac.trans hlog)
      linarith
    calc
      Real.exp x ≤ Real.exp (((n + 1 : ℕ) : ℝ) * Real.log (1 + x / (n : ℝ))) :=
        Real.exp_le_exp.mpr (by push_cast; exact hx_le)
      _ = Real.exp (Real.log ((1 + x / (n : ℝ)) ^ (n + 1))) := by rw [Real.log_pow]
      _ = (1 + x / (n : ℝ)) ^ (n + 1) := Real.exp_log (pow_pos h1t_pos _)

/-- Typing context of `iExpProg`. -/
abbrev iExpCtx : Ctx :=
  [(0, .int), (1, .real), (2, .int), (3, .real), (4, .real), (5, .real), (6, .real)]

/-- **Algorithm 4 (`iExp`, Figure `fig:Exp2`)**: iterative `ERC₀` program realizing `Real.exp`
on `[0, 2]` via `realPowCmd` (`lmcs_final.tex` lines 1753–1775). -/
def iExpProg : RealProgram ExtSig.empty where
  precVar := 0
  inputs := [(1, .real)]
  body :=
    .seq (.letDecl 2 .int (.intLit 1)) <|                           -- n
    .seq (.letDecl 3 .real termOne) <|                              -- n_r
    .seq (.letDecl 4 .real (.binOp .add termOne (.var 1))) <|       -- c = 1 + x
    .seq (.letDecl 5 .real (.var 4)) <|                             -- a = c
    .seq (.letDecl 6 .real (.binOp .realMul (.var 5) (.var 4))) <|  -- b = a * c
    .whileLoop
      (.binOp .intEq
        (.choose [.binOp .realLt ((Term.var 6).sub (.var 5)) (.unOp .prec (.var 0)),
          .binOp .realLt (.unOp .prec ((Term.var 0).sub (.intLit 1))) ((Term.var 6).sub (.var 5))])
        (.intLit 1))
      (.seq (.assign 2 (.binOp .add (.var 2) (.var 2))) <|
       .seq (.assign 3 (.binOp .realMul termTwo (.var 3))) <|
       .seq (.assign 4 (.binOp .add termOne ((Term.var 1).div (.var 3)))) <|
       .seq (realPowCmd iExpCtx 5 (.var 4) (.var 2))
         (.assign 6 (.binOp .realMul (.var 5) (.var 4))))
  ret := .var 5

private lemma iExpLoop_wf :
    CmdWellFormed (sig := ExtSig.empty) iExpCtx
      (.whileLoop
        (.binOp .intEq
          (.choose [.binOp .realLt ((Term.var 6).sub (.var 5)) (.unOp .prec (.var 0)),
            .binOp .realLt (.unOp .prec ((Term.var 0).sub (.intLit 1)))
              ((Term.var 6).sub (.var 5))]) (.intLit 1))
        (.seq (.assign 2 (.binOp .add (.var 2) (.var 2))) <|
         .seq (.assign 3 (.binOp .realMul termTwo (.var 3))) <|
         .seq (.assign 4 (.binOp .add termOne ((Term.var 1).div (.var 3)))) <|
         .seq (realPowCmd iExpCtx 5 (.var 4) (.var 2))
           (.assign 6 (.binOp .realMul (.var 5) (.var 4))))) iExpCtx := by
  refine .whileLoop (Γ' := iExpCtx) (.binOp .intEq (.choose fun b hb ↦ ?_) (.intLit 1))
    (.seq (.assign (.binOp .addInt (.var (by decide)) (.var (by decide))) (by decide)) <|
     .seq (.assign (.binOp .realMul (hasType_termTwo _) (.var (by decide))) (by decide)) <|
     .seq (.assign (.binOp .addReal (hasType_termOne _)
        (HasType.div_real (.var (by decide)) (.var (by decide)))) (by decide)) <|
     .seq (realPowCmd_wellFormed (by decide) (.var (by decide)) (.var (by decide)))
       (.assign (.binOp .realMul (.var (by decide)) (.var (by decide))) (by decide)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact .binOp .realLt (HasType.sub_real (.var (by decide)) (.var (by decide)))
      (.unOp .prec (.var (by decide)))
  · exact .binOp .realLt (.unOp .prec (HasType.sub_int (.var (by decide)) (.intLit 1)))
      (HasType.sub_real (.var (by decide)) (.var (by decide)))

theorem iExpProg_wellTyped : iExpProg.WellTyped := by
  refine ⟨by simp [inputCtx_def, Ctx.NoDup_def, Ctx.dom_def, iExpProg], iExpCtx, ?_,
    .var (by decide)⟩
  exact .seq (.letDecl (by decide) (.intLit 1)) <|
    .seq (.letDecl (by decide) (hasType_termOne _)) <|
    .seq (.letDecl (by decide) (.binOp .addReal (hasType_termOne _) (.var (by decide)))) <|
    .seq (.letDecl (by decide) (.var (by decide))) <|
    .seq (.letDecl (by decide) (.binOp .realMul (.var (by decide)) (.var (by decide))))
      iExpLoop_wf

/-- **Algorithm 4 correctness**: `iExpProg` realizes `Real.exp` on `[0, 2]` (`lmcs_final.tex`
lines 1780–1790). -/
theorem iExpProg_realizes :
    iExpProg.Realizes ExtInterp.empty iExpProg_wellTyped
      (fun (args : ℝ × Unit) ↦
        if 0 ≤ args.1 ∧ args.1 ≤ 2 then .val (Real.exp args.1) else .bot) := by
  intro (args : ℝ × Unit); dsimp only
  split_ifs with hdom
  · refine le_of_eq (Eq.symm (denoteRealProg_eq_val_of_step ExtInterp.empty iExpProg
      iExpProg_wellTyped args (Real.exp args.1) fun p ↦ ?_))
    have hbody : CmdWellFormed ((iExpProg.precVar, Ty.int) :: inputCtx iExpProg.inputs)
        iExpProg.body iExpCtx :=
      .seq (.letDecl (by decide) (.intLit 1)) <|
      .seq (.letDecl (by decide) (hasType_termOne _)) <|
      .seq (.letDecl (by decide) (.binOp .addReal (hasType_termOne _) (.var (by decide)))) <|
      .seq (.letDecl (by decide) (.var (by decide))) <|
      .seq (.letDecl (by decide) (.binOp .realMul (.var (by decide)) (.var (by decide))))
        iExpLoop_wf
    have hret : HasType iExpCtx iExpProg.ret .real := .var (by decide)
    rw [evalRealProgStep_eq ExtInterp.empty iExpProg iExpProg_wellTyped hbody hret (p, args)]
    let Γ0 : Ctx := (iExpProg.precVar, Ty.int) :: inputCtx iExpProg.inputs
    let Γ1 : Ctx := Γ0 ++ [(2, Ty.int)]
    let Γ2 : Ctx := Γ1 ++ [(3, Ty.real)]
    let Γ3 : Ctx := Γ2 ++ [(4, Ty.real)]
    let Γ4 : Ctx := Γ3 ++ [(5, Ty.real)]
    set σ0 : State Γ0 := stateOfPrecTuple iExpProg.precVar iExpProg.inputs (p, args)
    set σ1 : State Γ1 := σ0.extend (τ := Ty.int) 2 1
    set σ2 : State Γ2 := σ1.extend (τ := Ty.real) 3 1
    set σ3 : State Γ3 := σ2.extend (τ := Ty.real) 4 (1 + args.1)
    set σ4 : State Γ4 := σ3.extend (τ := Ty.real) 5 (1 + args.1)
    set δ0 : State iExpCtx := σ4.extend (τ := Ty.real) 6 ((1 + args.1) * (1 + args.1))
    have hgp0 : σ0.getVar (by decide : Γ0.lookup 0 = some Ty.int) = p := by
      rw [State.getVar_eq_at σ0 (by decide : Γ0.lookup 0 = some Ty.int)
        (i := ⟨0, by decide⟩) (by decide) rfl]; rfl
    have hgx0 : σ0.getVar (by decide : Γ0.lookup 1 = some Ty.real) = args.1 := by
      rw [State.getVar_eq_at σ0 (by decide : Γ0.lookup 1 = some Ty.real)
        (i := ⟨1, by decide⟩) (by decide) rfl]; rfl
    have hgx2 : σ2.getVar (by decide : Γ2.lookup 1 = some Ty.real) = args.1 :=
      (State.getVar_extend_left σ1 (by decide : Γ1.lookup 1 = some Ty.real) _).trans <|
      (State.getVar_extend_left σ0 (by decide : Γ0.lookup 1 = some Ty.real) _).trans hgx0
    have hs1 := evalCmd_letDecl_pure ExtInterp.empty (by decide : (2 : Var) ∉ Γ0.dom)
      (evalTerm_intLit ExtInterp.empty 1 σ0)
    have hs2 := evalCmd_letDecl_pure ExtInterp.empty (by decide : (3 : Var) ∉ Γ1.dom)
      (evalTerm_termOne ExtInterp.empty σ1)
    have hs3 : evalCmd ExtInterp.empty (.letDecl 4 .real (.binOp .add termOne (.var 1)))
        (.letDecl (by decide : (4 : Var) ∉ Γ2.dom)
          (.binOp .addReal (hasType_termOne _) (.var (by decide : Γ2.lookup 1 = some Ty.real))))
        σ2 = PlotkinFlat.pure σ3 :=
      evalCmd_letDecl_pure ExtInterp.empty (by decide : (4 : Var) ∉ Γ2.dom)
        (evalTerm_add_real ExtInterp.empty (hasType_termOne _)
          (.var (by decide : Γ2.lookup 1 = some Ty.real)) (evalTerm_termOne ExtInterp.empty σ2)
          (by rw [evalTerm_var ExtInterp.empty (by decide : Γ2.lookup 1 = some Ty.real), hgx2]))
    have hs4 : evalCmd ExtInterp.empty (.letDecl 5 .real (.var 4))
        (.letDecl (by decide : (5 : Var) ∉ Γ3.dom)
          (.var (by decide : Γ3.lookup 4 = some Ty.real))) σ3 = PlotkinFlat.pure σ4 :=
      evalCmd_letDecl_pure ExtInterp.empty (by decide : (5 : Var) ∉ Γ3.dom)
        (by rw [evalTerm_var ExtInterp.empty (by decide : Γ3.lookup 4 = some Ty.real),
          State.getVar_extend_self σ2 (by decide)])
    have hs5 : evalCmd ExtInterp.empty (.letDecl 6 .real (.binOp .realMul (.var 5) (.var 4)))
        (.letDecl (by decide : (6 : Var) ∉ Γ4.dom)
          (.binOp .realMul (.var (by decide : Γ4.lookup 5 = some Ty.real))
            (.var (by decide : Γ4.lookup 4 = some Ty.real)))) σ4 = PlotkinFlat.pure δ0 := by
      have hv5 : evalTerm ExtInterp.empty (.var 5) (.var (by decide : Γ4.lookup 5 = some Ty.real))
          σ4 = PlotkinFlat.pure (1 + args.1) := by
        rw [evalTerm_var ExtInterp.empty (by decide : Γ4.lookup 5 = some Ty.real),
          State.getVar_extend_self σ3 (by decide)]
      have hv4 : evalTerm ExtInterp.empty (.var 4) (.var (by decide : Γ4.lookup 4 = some Ty.real))
          σ4 = PlotkinFlat.pure (1 + args.1) := by
        rw [evalTerm_var ExtInterp.empty (by decide : Γ4.lookup 4 = some Ty.real),
          State.getVar_extend_left σ3 (by decide : Γ3.lookup 4 = some Ty.real),
          State.getVar_extend_self σ2 (by decide)]
      exact evalCmd_letDecl_pure ExtInterp.empty (by decide : (6 : Var) ∉ Γ4.dom)
        (evalTerm_mul_real ExtInterp.empty _ _ hv5 hv4)
    have hpref : evalCmd ExtInterp.empty iExpProg.body hbody σ0 =
        evalCmd ExtInterp.empty _ iExpLoop_wf δ0 :=
      (evalCmd_seq_pure ExtInterp.empty hs1).trans <|
      (evalCmd_seq_pure ExtInterp.empty hs2).trans <|
      (evalCmd_seq_pure ExtInterp.empty hs3).trans <|
      (evalCmd_seq_pure ExtInterp.empty hs4).trans <|
      evalCmd_seq_pure ExtInterp.empty hs5
    rw [hpref]
    -- Loop invariant and measure
    have hlp : iExpCtx.lookup 0 = some Ty.int := by decide
    have hlx : iExpCtx.lookup 1 = some Ty.real := by decide
    have hln : iExpCtx.lookup 2 = some Ty.int := by decide
    have hlnr : iExpCtx.lookup 3 = some Ty.real := by decide
    have hlc : iExpCtx.lookup 4 = some Ty.real := by decide
    have hla : iExpCtx.lookup 5 = some Ty.real := by decide
    have hlb : iExpCtx.lookup 6 = some Ty.real := by decide
    let b : Term ExtSig.empty :=
      .binOp .intEq
        (.choose [.binOp .realLt ((Term.var 6).sub (.var 5)) (.unOp .prec (.var 0)),
          .binOp .realLt (.unOp .prec ((Term.var 0).sub (.intLit 1))) ((Term.var 6).sub (.var 5))])
        (.intLit 1)
    let s : Cmd ExtSig.empty :=
      .seq (.assign 2 (.binOp .add (.var 2) (.var 2))) <|
      .seq (.assign 3 (.binOp .realMul termTwo (.var 3))) <|
      .seq (.assign 4 (.binOp .add termOne ((Term.var 1).div (.var 3)))) <|
      .seq (realPowCmd iExpCtx 5 (.var 4) (.var 2))
        (.assign 6 (.binOp .realMul (.var 5) (.var 4)))
    have hb : HasType iExpCtx b .kleene := by
      refine .binOp .intEq (.choose fun t ht ↦ ?_) (.intLit 1)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact .binOp .realLt (HasType.sub_real (.var hlb) (.var hla)) (.unOp .prec (.var hlp))
      · exact .binOp .realLt (.unOp .prec (HasType.sub_int (.var hlp) (.intLit 1)))
          (HasType.sub_real (.var hlb) (.var hla))
    have hs : CmdWellFormed iExpCtx s iExpCtx :=
      .seq (.assign (.binOp .addInt (.var hln) (.var hln)) hln) <|
      .seq (.assign (.binOp .realMul (hasType_termTwo _) (.var hlnr)) hlnr) <|
      .seq (.assign (.binOp .addReal (hasType_termOne _)
        (HasType.div_real (.var hlx) (.var hlnr))) hlc) <|
      .seq (realPowCmd_wellFormed hla (.var hlc) (.var hln))
        (.assign (.binOp .realMul (.var hla) (.var hlc)) hlb)
    have hK_ex : ∃ K : ℕ, Real.exp 2 * 2 / (2 : ℝ) ^ (p - 1) < (2 : ℝ) ^ K := by
      obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp 2 * 2 / (2 : ℝ) ^ (p - 1))
      exact ⟨K, hK.trans (by exact_mod_cast Nat.lt_two_pow_self (n := K))⟩
    obtain ⟨K, hK⟩ := hK_ex
    let Inv : State iExpCtx → Prop := fun δ ↦
      ∃ k : ℕ, δ.getVar hlp = p ∧ δ.getVar hlx = args.1 ∧
        δ.getVar hln = ((2 ^ k : ℕ) : ℤ) ∧ δ.getVar hlnr = (2 : ℝ) ^ k ∧
        δ.getVar hlc = 1 + args.1 / (2 : ℝ) ^ k ∧
        δ.getVar hla = (1 + args.1 / (2 : ℝ) ^ k) ^ (2 ^ k) ∧
        δ.getVar hlb = (1 + args.1 / (2 : ℝ) ^ k) ^ (2 ^ k + 1)
    let μ : State iExpCtx → ℕ := fun δ ↦ K - Nat.log 2 (δ.getVar hln : ℤ).toNat
    have hgeval : ∀ δ : State iExpCtx, δ.getVar hlp = p →
        Flat.bot ∉ evalTerm ExtInterp.empty b hb δ ∧
        Flat.val .uu ∉ evalTerm ExtInterp.empty b hb δ ∧
        (Flat.val .tt ∈ evalTerm ExtInterp.empty b hb δ ↔
          (2 : ℝ) ^ (p - 1) < (δ.getVar hlb : ℝ) - (δ.getVar hla : ℝ)) ∧
        (Flat.val .ff ∈ evalTerm ExtInterp.empty b hb δ ↔
          (δ.getVar hlb : ℝ) - (δ.getVar hla : ℝ) < (2 : ℝ) ^ p) := by
      intro δ hp
      have e0 := evalTerm_realLt ExtInterp.empty (HasType.sub_real (.var hlb) (.var hla))
        (.unOp .prec (.var hlp))
        (evalTerm_sub_real ExtInterp.empty (.var hlb) (.var hla)
          (evalTerm_var ExtInterp.empty hlb δ) (evalTerm_var ExtInterp.empty hla δ))
        (evalTerm_prec ExtInterp.empty (.var hlp) (evalTerm_var ExtInterp.empty hlp δ))
      have e1 := evalTerm_realLt ExtInterp.empty
        (.unOp .prec (HasType.sub_int (.var hlp) (.intLit 1)))
        (HasType.sub_real (.var hlb) (.var hla))
        (evalTerm_prec ExtInterp.empty (HasType.sub_int (.var hlp) (.intLit 1))
          (evalTerm_sub_int ExtInterp.empty (.var hlp) (.intLit 1)
            (evalTerm_var ExtInterp.empty hlp δ) (evalTerm_intLit ExtInterp.empty 1 δ)))
        (evalTerm_sub_real ExtInterp.empty (.var hlb) (.var hla)
          (evalTerm_var ExtInterp.empty hlb δ) (evalTerm_var ExtInterp.empty hla δ))
      rw [hp] at e0 e1
      have hpow_lt : (2 : ℝ) ^ (p - 1) < (2 : ℝ) ^ p := by
        have : p = (p - 1) + 1 := by omega
        conv_rhs => rw [this, zpow_add₀ (by norm_num), zpow_one]
        linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (p - 1)]
      have htot : ercLt ((δ.getVar hlb : ℝ) - (δ.getVar hla : ℝ)) (iota p) = .tt ∨
          ercLt (iota (p - 1)) ((δ.getVar hlb : ℝ) - (δ.getVar hla : ℝ)) = .tt := by
        by_cases hlt : (δ.getVar hlb : ℝ) - (δ.getVar hla : ℝ) < (2 : ℝ) ^ p
        · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
        · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by rw [iota_def]; linarith))
      have hc := evalTerm_choose2_eq_one ExtInterp.empty
        (.binOp .realLt (HasType.sub_real (.var hlb) (.var hla)) (.unOp .prec (.var hlp)))
        (.binOp .realLt (.unOp .prec (HasType.sub_int (.var hlp) (.intLit 1)))
          (HasType.sub_real (.var hlb) (.var hla))) (h := hb) e0 e1 htot
      exact ⟨hc.1, hc.2.1, hc.2.2.1.trans (ercLt_eq_tt_iff _ _),
        hc.2.2.2.trans (ercLt_eq_tt_iff _ _)⟩
    have hdiff_bound : ∀ k : ℕ,
        (1 + args.1 / (2 : ℝ) ^ k) ^ (2 ^ k + 1) - (1 + args.1 / (2 : ℝ) ^ k) ^ (2 ^ k) ≤
          Real.exp 2 * 2 / (2 : ℝ) ^ k := by
      intro k
      have hbr := (exp_bracket_zero_two hdom.1 hdom.2
        (Nat.one_le_two_pow : 1 ≤ 2 ^ k)).1
      have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
      rw [hcast] at hbr
      have heq : (1 + args.1 / (2 : ℝ) ^ k) ^ (2 ^ k + 1) - (1 + args.1 / (2 : ℝ) ^ k) ^ (2 ^ k) =
          (1 + args.1 / (2 : ℝ) ^ k) ^ (2 ^ k) * (args.1 / (2 : ℝ) ^ k) := by
        rw [pow_succ]; ring
      rw [heq]
      have hexp_le : Real.exp args.1 ≤ Real.exp 2 := Real.exp_le_exp.mpr hdom.2
      have hdiv_le : args.1 / (2 : ℝ) ^ k ≤ 2 / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hdom.2 (by positivity)
      calc
        (1 + args.1 / (2 : ℝ) ^ k) ^ (2 ^ k) * (args.1 / (2 : ℝ) ^ k) ≤
            Real.exp 2 * (2 / (2 : ℝ) ^ k) :=
          mul_le_mul (hbr.trans hexp_le) hdiv_le (div_nonneg hdom.1 (by positivity))
            (Real.exp_pos 2).le
        _ = Real.exp 2 * 2 / (2 : ℝ) ^ k := by ring
    have hstep : ∀ δ, Inv δ → Flat.val .tt ∈ evalTerm ExtInterp.empty b hb δ →
        Flat.bot ∉ PlotkinFlat.ext
          (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
          (evalCmd ExtInterp.empty s hs δ) ∧
        ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
          (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
          (evalCmd ExtInterp.empty s hs δ) → Inv δ' ∧ μ δ' < μ δ := by
      intro δ ⟨k, hp', hx', hn', hnr', _, ha', hb'⟩ htt
      have hgt : (2 : ℝ) ^ (p - 1) < (δ.getVar hlb : ℝ) - (δ.getVar hla : ℝ) :=
        (hgeval δ hp').2.2.1.mp htt
      have hk_lt_K : k < K := by
        by_contra hge; push Not at hge
        have hpow_ge : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
        have hbd := hdiff_bound k
        rw [hb', ha'] at hgt
        have hK' : Real.exp 2 * 2 / (2 : ℝ) ^ K < (2 : ℝ) ^ (p - 1) := by
          have hppos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := zpow_pos (by positivity) _
          have hKpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
          rw [div_lt_iff₀ hKpos]; rw [div_lt_iff₀ hppos] at hK; linarith
        have hmono : Real.exp 2 * 2 / (2 : ℝ) ^ k ≤ Real.exp 2 * 2 / (2 : ℝ) ^ K :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
        linarith
      set n' : ℤ := ((2 ^ (k + 1) : ℕ) : ℤ)
      set nr' : ℝ := (2 : ℝ) ^ (k + 1)
      set c' : ℝ := 1 + args.1 / nr'
      set a' : ℝ := c' ^ (2 ^ (k + 1))
      set b' : ℝ := a' * c'
      set δ1 := δ.setVar hln n'
      set δ2 := δ1.setVar hlnr nr'
      set δ3 := δ2.setVar hlc c'
      set δ4 := δ3.setVar hla a'
      set δ5 := δ4.setVar hlb b'
      have he1 : evalCmd ExtInterp.empty (.assign 2 (.binOp .add (.var 2) (.var 2)))
          (.assign (.binOp .addInt (.var hln) (.var hln)) hln) δ = PlotkinFlat.pure δ1 := by
        have hsum : ((2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) = n' := by
          dsimp only [n']; rw [pow_succ]; push_cast; ring
        have h := evalCmd_assign_pure ExtInterp.empty hln
          (evalTerm_add_int ExtInterp.empty (.var hln) (.var hln)
            (evalTerm_var ExtInterp.empty hln δ) (evalTerm_var ExtInterp.empty hln δ))
        rwa [hn', hsum] at h
      have he2 : evalCmd ExtInterp.empty (.assign 3 (.binOp .realMul termTwo (.var 3)))
          (.assign (.binOp .realMul (hasType_termTwo _) (.var hlnr)) hlnr) δ1 =
          PlotkinFlat.pure δ2 := by
        have hv : evalTerm ExtInterp.empty (.var 3) (.var hlnr) δ1 =
            PlotkinFlat.pure ((2 : ℝ) ^ k) := by
          rw [evalTerm_var ExtInterp.empty hlnr,
            State.getVar_setVar_ne _ hln hlnr (by decide), hnr']
        have h := evalCmd_assign_pure ExtInterp.empty hlnr
          (evalTerm_mul_real ExtInterp.empty (hasType_termTwo _) (.var hlnr)
            (evalTerm_termTwo ExtInterp.empty δ1) hv)
        have hprod : (2 : ℝ) * (2 : ℝ) ^ k = nr' := by dsimp only [nr']; rw [pow_succ]; ring
        rwa [hprod] at h
      have he3 : evalCmd ExtInterp.empty
          (.assign 4 (.binOp .add termOne ((Term.var 1).div (.var 3))))
          (.assign (.binOp .addReal (hasType_termOne _)
            (HasType.div_real (.var hlx) (.var hlnr))) hlc) δ2 = PlotkinFlat.pure δ3 := by
        have hvx : evalTerm ExtInterp.empty (.var 1) (.var hlx) δ2 = PlotkinFlat.pure args.1 := by
          rw [evalTerm_var ExtInterp.empty hlx, State.getVar_setVar_ne _ hlnr hlx (by decide),
            State.getVar_setVar_ne _ hln hlx (by decide), hx']
        have hvnr : evalTerm ExtInterp.empty (.var 3) (.var hlnr) δ2 = PlotkinFlat.pure nr' := by
          rw [evalTerm_var ExtInterp.empty hlnr, State.getVar_setVar_self]
        exact evalCmd_assign_pure ExtInterp.empty hlc
          (evalTerm_add_real ExtInterp.empty (hasType_termOne _)
            (HasType.div_real (.var hlx) (.var hlnr)) (evalTerm_termOne ExtInterp.empty δ2)
            (evalTerm_div_real ExtInterp.empty (.var hlx) (.var hlnr) hvx hvnr (by positivity)))
      have he4 : evalCmd ExtInterp.empty (realPowCmd iExpCtx 5 (.var 4) (.var 2))
          (realPowCmd_wellFormed hla (.var hlc) (.var hln)) δ3 = PlotkinFlat.pure δ4 := by
        have hvc : evalTerm ExtInterp.empty (.var 4) (.var hlc) δ3 = PlotkinFlat.pure c' := by
          rw [evalTerm_var ExtInterp.empty hlc, State.getVar_setVar_self]
        have hvn : evalTerm ExtInterp.empty (.var 2) (.var hln) δ3 = PlotkinFlat.pure n' := by
          rw [evalTerm_var ExtInterp.empty hln, State.getVar_setVar_ne _ hlc hln (by decide),
            State.getVar_setVar_ne _ hlnr hln (by decide), State.getVar_setVar_self]
        have hpow := evalCmd_realPowCmd_pure ExtInterp.empty hla (.var hlc) (.var hln) hvc hvn
          (Or.inl (by dsimp only [n']; positivity))
        have hzp : c' ^ n' = a' := by dsimp only [a', n']; rw [zpow_natCast]
        rwa [hzp] at hpow
      have he5 : evalCmd ExtInterp.empty (.assign 6 (.binOp .realMul (.var 5) (.var 4)))
          (.assign (.binOp .realMul (.var hla) (.var hlc)) hlb) δ4 = PlotkinFlat.pure δ5 := by
        have hva : evalTerm ExtInterp.empty (.var 5) (.var hla) δ4 = PlotkinFlat.pure a' := by
          rw [evalTerm_var ExtInterp.empty hla, State.getVar_setVar_self]
        have hvc : evalTerm ExtInterp.empty (.var 4) (.var hlc) δ4 = PlotkinFlat.pure c' := by
          rw [evalTerm_var ExtInterp.empty hlc, State.getVar_setVar_ne _ hla hlc (by decide),
            State.getVar_setVar_self]
        exact evalCmd_assign_pure ExtInterp.empty hlb
          (evalTerm_mul_real ExtInterp.empty (.var hla) (.var hlc) hva hvc)
      have hall : evalCmd ExtInterp.empty s hs δ = PlotkinFlat.pure δ5 :=
        (evalCmd_seq_pure ExtInterp.empty he1).trans <|
        (evalCmd_seq_pure ExtInterp.empty he2).trans <|
        (evalCmd_seq_pure ExtInterp.empty he3).trans <|
        (evalCmd_seq_pure ExtInterp.empty he4).trans he5
      rw [hall, PlotkinFlat.ext_pure, State.restrictEq_refl]
      refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun δ' hδ' ↦ ?_⟩
      have hδeq := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδ')
      subst hδeq
      have h5p : δ5.getVar hlp = p := by
        dsimp only [δ5, δ4, δ3, δ2, δ1]
        rw [State.getVar_setVar_ne _ hlb hlp (by decide),
          State.getVar_setVar_ne _ hla hlp (by decide),
          State.getVar_setVar_ne _ hlc hlp (by decide),
          State.getVar_setVar_ne _ hlnr hlp (by decide),
          State.getVar_setVar_ne _ hln hlp (by decide), hp']
      have h5x : δ5.getVar hlx = args.1 := by
        dsimp only [δ5, δ4, δ3, δ2, δ1]
        rw [State.getVar_setVar_ne _ hlb hlx (by decide),
          State.getVar_setVar_ne _ hla hlx (by decide),
          State.getVar_setVar_ne _ hlc hlx (by decide),
          State.getVar_setVar_ne _ hlnr hlx (by decide),
          State.getVar_setVar_ne _ hln hlx (by decide), hx']
      have h5n : δ5.getVar hln = n' := by
        dsimp only [δ5, δ4, δ3, δ2, δ1]
        rw [State.getVar_setVar_ne _ hlb hln (by decide),
          State.getVar_setVar_ne _ hla hln (by decide),
          State.getVar_setVar_ne _ hlc hln (by decide),
          State.getVar_setVar_ne _ hlnr hln (by decide), State.getVar_setVar_self]
      have h5nr : δ5.getVar hlnr = nr' := by
        dsimp only [δ5, δ4, δ3, δ2]
        rw [State.getVar_setVar_ne _ hlb hlnr (by decide),
          State.getVar_setVar_ne _ hla hlnr (by decide),
          State.getVar_setVar_ne _ hlc hlnr (by decide), State.getVar_setVar_self]
      have h5c : δ5.getVar hlc = c' := by
        dsimp only [δ5, δ4, δ3]
        rw [State.getVar_setVar_ne _ hlb hlc (by decide),
          State.getVar_setVar_ne _ hla hlc (by decide), State.getVar_setVar_self]
      have h5a : δ5.getVar hla = a' := by
        dsimp only [δ5, δ4]
        rw [State.getVar_setVar_ne _ hlb hla (by decide), State.getVar_setVar_self]
      have h5b : δ5.getVar hlb = c' ^ (2 ^ (k + 1) + 1) := by
        dsimp only [δ5, b', a']; rw [State.getVar_setVar_self, pow_succ c' (2 ^ (k + 1))]
      refine ⟨⟨k + 1, h5p, h5x, h5n, h5nr, h5c, h5a, h5b⟩, ?_⟩
      dsimp only [μ]; rw [h5n, hn']; dsimp only [n']
      simp only [Int.toNat_natCast, Nat.log_pow (by decide : 1 < 2)]; omega
    have hzero : ∀ δ, Inv δ → μ δ = 0 → Flat.val .tt ∉ evalTerm ExtInterp.empty b hb δ := by
      intro δ ⟨k, hp', _, hn', _, _, ha', hb'⟩ hμ htt
      have hgt := (hgeval δ hp').2.2.1.mp htt
      dsimp only [μ] at hμ; rw [hn', Int.toNat_natCast, Nat.log_pow (by decide : 1 < 2)] at hμ
      have hpow_ge : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hbd := hdiff_bound k
      rw [hb', ha'] at hgt
      have hK' : Real.exp 2 * 2 / (2 : ℝ) ^ K < (2 : ℝ) ^ (p - 1) := by
        have hppos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := zpow_pos (by positivity) _
        have hKpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
        rw [div_lt_iff₀ hKpos]; rw [div_lt_iff₀ hppos] at hK; linarith
      have hmono : Real.exp 2 * 2 / (2 : ℝ) ^ k ≤ Real.exp 2 * 2 / (2 : ℝ) ^ K :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
      linarith
    have hinv0 : Inv δ0 := by
      have hdp : δ0.getVar hlp = p :=
        (State.getVar_extend_left σ4 (by decide : Γ4.lookup 0 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ3 (by decide : Γ3.lookup 0 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ2 (by decide : Γ2.lookup 0 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ1 (by decide : Γ1.lookup 0 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ0 (by decide : Γ0.lookup 0 = some Ty.int) _).trans hgp0
      have hdx : δ0.getVar hlx = args.1 :=
        (State.getVar_extend_left σ4 (by decide : Γ4.lookup 1 = some Ty.real) _).trans <|
        (State.getVar_extend_left σ3 (by decide : Γ3.lookup 1 = some Ty.real) _).trans hgx2
      have hdn : δ0.getVar hln = 1 :=
        (State.getVar_extend_left σ4 (by decide : Γ4.lookup 2 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ3 (by decide : Γ3.lookup 2 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ2 (by decide : Γ2.lookup 2 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ1 (by decide : Γ1.lookup 2 = some Ty.int) _).trans <|
        State.getVar_extend_self σ0 (by decide) _
      have hdnr : δ0.getVar hlnr = 1 :=
        (State.getVar_extend_left σ4 (by decide : Γ4.lookup 3 = some Ty.real) _).trans <|
        (State.getVar_extend_left σ3 (by decide : Γ3.lookup 3 = some Ty.real) _).trans <|
        (State.getVar_extend_left σ2 (by decide : Γ2.lookup 3 = some Ty.real) _).trans <|
        State.getVar_extend_self σ1 (by decide) _
      have hdc : δ0.getVar hlc = 1 + args.1 :=
        (State.getVar_extend_left σ4 (by decide : Γ4.lookup 4 = some Ty.real) _).trans <|
        (State.getVar_extend_left σ3 (by decide : Γ3.lookup 4 = some Ty.real) _).trans <|
        State.getVar_extend_self σ2 (by decide) _
      have hda : δ0.getVar hla = 1 + args.1 :=
        (State.getVar_extend_left σ4 (by decide : Γ4.lookup 5 = some Ty.real) _).trans <|
        State.getVar_extend_self σ3 (by decide) _
      have hdb : δ0.getVar hlb = (1 + args.1) * (1 + args.1) :=
        State.getVar_extend_self σ4 (by decide) _
      exact ⟨0, hdp, hdx, by simpa using hdn, by simpa using hdnr, by simpa using hdc,
        by simpa using hda, by simpa [sq] using hdb⟩
    have hloop := whileLfp_terminating_invariant (evalTerm ExtInterp.empty b hb)
      (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
        (evalCmd ExtInterp.empty s hs δ)) Inv μ
      (fun δ h ↦ ⟨(hgeval δ h.choose_spec.1).1, (hgeval δ h.choose_spec.1).2.1⟩)
      hstep hzero δ0 hinv0
    change Flat.bot ∉ PlotkinFlat.ext (evalTerm ExtInterp.empty iExpProg.ret hret)
        (evalCmd ExtInterp.empty (.whileLoop b s) (.whileLoop hb hs) δ0) ∧
      ∀ r, Flat.val r ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty iExpProg.ret hret)
        (evalCmd ExtInterp.empty (.whileLoop b s) (.whileLoop hb hs) δ0) → _
    rw [evalCmd_whileLoop ExtInterp.empty hb hs δ0]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨hloop.1, fun δ _ ↦ ?_⟩
      change Flat.bot ∉ evalTerm ExtInterp.empty (.var 5) (.var hla) δ
      rw [evalTerm_var ExtInterp.empty hla]; simp [PlotkinFlat.mem_pure_iff]
    · rw [PlotkinFlat.val_mem_ext_iff] at hr
      rcases hr with ⟨δ, hδ, hr'⟩
      obtain ⟨⟨k, hp', _, _, _, _, ha', hb'⟩, hff⟩ := hloop.2 δ hδ
      have hlt : (δ.getVar hlb : ℝ) - (δ.getVar hla : ℝ) < (2 : ℝ) ^ p :=
        (hgeval δ hp').2.2.2.mp hff
      change Flat.val r ∈ evalTerm ExtInterp.empty (.var 5) (.var hla) δ at hr'
      rw [evalTerm_var ExtInterp.empty hla, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hr'
      subst hr'
      have hbr := exp_bracket_zero_two hdom.1 hdom.2 (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
      have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
      rw [hcast] at hbr
      rw [ha', hb'] at hlt
      rw [ha', abs_sub_comm, abs_of_nonneg (by linarith [hbr.1])]
      linarith [hbr.2]
  · exact bot_le

end Papers.arxiv_1608_05787
