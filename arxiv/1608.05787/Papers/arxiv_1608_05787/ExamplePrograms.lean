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

public import Papers.arxiv_1608_05787.RoundingAndTrisection
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example Programs in `ERC` (`Section 5.2.1–5.2.3`, Algorithms 1–4)

Formalizes Section 5.2.1–5.2.3 of `arXiv:1608.05787v10` (`lmcs_final.tex` lines 1608–1790):

1. **Algorithm 1 (`HeronSqrt`)**:
   - Literal program `heronSqrtLiteralProg` (`y = 1`, `z = x / y`) realizing `Real.sqrt` on
     `[0, 1]` (`heronSqrtLiteralProg_realizes_unit`), together with the formal observation
     `heronSqrtLiteralProg_eq_one_of_gt_one` / `heronSqrtLiteralProg_fails_at_nine` that for
     `x > 1` (e.g. `x = 9`), `y - z = 1 - x < 0 < 2^p` triggers immediate exit returning `1`.
   - Fixed program `heronSqrtProg` (`y = max(1, x)`) realizing `Real.sqrt` on `[0, ∞)`
     (`heronSqrtProg_realizes`).
2. **Algorithm 2 (`pExp`)**: Taylor tail bound `exp_taylor_tail_bound` (`eqn:Exp2`) and `ERC₀`
   program `pExpProg` realizing `Real.exp` on `[-1, 1]` (`pExpProg_realizes`).
3. **Algorithm 3 (`posExp`) and full-line `fullExpProg`**: `posExpProg` in `ERC({pExp}, ∅)`
   realizing `Real.exp` on `[-1, ∞)` (`posExpProg_realizes`), and `fullExpProg` via continuous
   conditional realizing `Real.exp` on all of `ℝ` (`fullExpProg_realizes`).
4. **Algorithm 4 (`iExp`)**: `[0, 2]` iterative exponential bracket `exp_bracket_zero_two` and
   `ERC₀` program `iExpProg` realizing `Real.exp` on `[0, 2]` (`iExpProg_realizes`).
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 0. Common Real-Program Realizability Helper -/

theorem denoteRealProg_eq_val_of_step {sig : ExtSig} (I : ExtInterp sig)
    (P : RealProgram sig) (hP : P.WellTyped) (args : TupleVal (P.inputs.map Prod.snd)) (y : ℝ)
    (hstep : ∀ p : ℤ,
      Flat.bot ∉ evalRealProgStep I P hP (p, args) ∧
        ∀ r : ℝ, Flat.val r ∈ evalRealProgStep I P hP (p, args) → |r - y| ≤ (2 : ℝ) ^ p) :
    denoteRealProg I P hP args = .val y := by
  rw [denoteRealProg_def, realLimitFlat_eq_val_iff]
  intro p a ha
  cases a with
  | bot => exact absurd ha (hstep p).1
  | val r => exact ⟨r, rfl, (hstep p).2 r ha⟩

/-! ### 1. Algorithm 1 (`HeronSqrt`, Figure `fig:HeronSqrt1`) -/

/-- Shared Heron iteration loop on context `(p = 0, x = 1, y = 2, z = 3)`. -/
def heronLoop : Cmd ExtSig.empty :=
  .whileLoop
    (.binOp .intEq
      (.choose [.binOp .realLt ((Term.var 2).sub (.var 3)) (.unOp .prec (.var 0)),
        .binOp .realLt (.unOp .prec ((Term.var 0).sub (.intLit 1))) ((Term.var 2).sub (.var 3))])
      (.intLit 1))
    (.seq (.assign 2 ((Term.binOp .add (.var 2) (.var 3)).div termTwo))
      (.assign 3 ((Term.var 1).div (.var 2))))

private abbrev heronCtx : Ctx := [(0, .int), (1, .real), (2, .real), (3, .real)]

private lemma heronLoop_wf : CmdWellFormed (sig := ExtSig.empty) heronCtx heronLoop heronCtx := by
  refine .whileLoop (Γ' := heronCtx) (.binOp .intEq (.choose fun b hb ↦ ?_) (.intLit 1))
    (.seq (.assign (HasType.div_real (.binOp .addReal (.var (by decide)) (.var (by decide)))
        (hasType_termTwo _)) (by decide))
      (.assign (HasType.div_real (.var (by decide)) (.var (by decide))) (by decide)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact .binOp .realLt (HasType.sub_real (.var (by decide)) (.var (by decide)))
      (.unOp .prec (.var (by decide)))
  · exact .binOp .realLt (.unOp .prec (HasType.sub_int (.var (by decide)) (.intLit 1)))
      (HasType.sub_real (.var (by decide)) (.var (by decide)))

private lemma heron_step_ineq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y ^ 2) :
    let z := x / y
    let y' := (y + z) / 2
    let z' := x / y'
    0 < y' ∧ x ≤ y' ^ 2 ∧ y' - z' ≤ (y - z) / 2 := by
  intro z y' z'
  have hz_nn : 0 ≤ z := div_nonneg hx hy.le
  have hz_le : z ≤ y := (div_le_iff₀ hy).mpr (by nlinarith)
  have hy'_pos : 0 < y' := by dsimp only [y']; linarith
  have hsq : y' ^ 2 - x = ((y - z) / 2) ^ 2 := by
    dsimp only [y', z]; field_simp [hy.ne']; ring
  have hxy' : x ≤ y' ^ 2 := by nlinarith [sq_nonneg ((y - z) / 2)]
  have hdiff : y' - z' = (y - z) ^ 2 / (2 * (y + z)) := by
    dsimp only [z', y', z]; field_simp [hy.ne', hy'_pos.ne']; ring
  refine ⟨hy'_pos, hxy', ?_⟩
  rw [hdiff, div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

private lemma heronLoop_sound {δ0 : State heronCtx}
    (hx : 0 ≤ (δ0.getVar (by decide : heronCtx.lookup 1 = some Ty.real) : ℝ))
    (hy : 0 < (δ0.getVar (by decide : heronCtx.lookup 2 = some Ty.real) : ℝ))
    (hxy : (δ0.getVar (by decide : heronCtx.lookup 1 = some Ty.real) : ℝ) ≤
      (δ0.getVar (by decide : heronCtx.lookup 2 = some Ty.real) : ℝ) ^ 2)
    (hz : (δ0.getVar (by decide : heronCtx.lookup 3 = some Ty.real) : ℝ) =
      (δ0.getVar (by decide : heronCtx.lookup 1 = some Ty.real) : ℝ) /
      (δ0.getVar (by decide : heronCtx.lookup 2 = some Ty.real) : ℝ)) :
    let hlp : heronCtx.lookup 0 = some Ty.int := by decide
    let hlx : heronCtx.lookup 1 = some Ty.real := by decide
    let hly : heronCtx.lookup 2 = some Ty.real := by decide
    Flat.bot ∉ evalCmd ExtInterp.empty heronLoop heronLoop_wf δ0 ∧
      ∀ δ, Flat.val δ ∈ evalCmd ExtInterp.empty heronLoop heronLoop_wf δ0 →
        |(δ.getVar hly : ℝ) - Real.sqrt (δ0.getVar hlx)| ≤ (2 : ℝ) ^ (δ0.getVar hlp : ℤ) := by
  have hlp : heronCtx.lookup 0 = some Ty.int := by decide
  have hlx : heronCtx.lookup 1 = some Ty.real := by decide
  have hly : heronCtx.lookup 2 = some Ty.real := by decide
  have hlz : heronCtx.lookup 3 = some Ty.real := by decide
  set p₀ : ℤ := δ0.getVar hlp
  set x₀ : ℝ := δ0.getVar hlx
  let b : Term ExtSig.empty :=
    .binOp .intEq
      (.choose [.binOp .realLt ((Term.var 2).sub (.var 3)) (.unOp .prec (.var 0)),
        .binOp .realLt (.unOp .prec ((Term.var 0).sub (.intLit 1))) ((Term.var 2).sub (.var 3))])
      (.intLit 1)
  let s : Cmd ExtSig.empty :=
    .seq (.assign 2 ((Term.binOp .add (.var 2) (.var 3)).div termTwo))
      (.assign 3 ((Term.var 1).div (.var 2)))
  have hb : HasType heronCtx b .kleene := by
    refine .binOp .intEq (.choose fun t ht ↦ ?_) (.intLit 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact .binOp .realLt (HasType.sub_real (.var hly) (.var hlz)) (.unOp .prec (.var hlp))
    · exact .binOp .realLt (.unOp .prec (HasType.sub_int (.var hlp) (.intLit 1)))
        (HasType.sub_real (.var hly) (.var hlz))
  have hs : CmdWellFormed heronCtx s heronCtx :=
    .seq (.assign (HasType.div_real (.binOp .addReal (.var hly) (.var hlz)) (hasType_termTwo _))
        hly)
      (.assign (HasType.div_real (.var hlx) (.var hly)) hlz)
  let Inv : State heronCtx → Prop := fun δ ↦
    δ.getVar hlp = p₀ ∧ δ.getVar hlx = x₀ ∧ 0 < (δ.getVar hly : ℝ) ∧
      x₀ ≤ (δ.getVar hly : ℝ) ^ 2 ∧ (δ.getVar hlz : ℝ) = x₀ / (δ.getVar hly : ℝ)
  have hex : ∀ r : ℝ, ∃ N : ℕ, r < (2 : ℝ) ^ (p₀ - 1 + (N : ℤ)) := fun r ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (p₀ - 1) := zpow_pos (by positivity) _
    obtain ⟨N, hN⟩ := exists_nat_gt (r / (2 : ℝ) ^ (p₀ - 1))
    refine ⟨N, ?_⟩
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    have hle : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
    have h1 : r / (2 : ℝ) ^ (p₀ - 1) < (2 : ℝ) ^ N := hN.trans hle
    have h2 := (div_lt_iff₀ hpos).mp h1
    linarith
  let μ : State heronCtx → ℕ := fun δ ↦
    @Nat.find (fun N ↦ (δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ) < (2 : ℝ) ^ (p₀ - 1 + (N : ℤ)))
      (fun _ ↦ Classical.propDecidable _) (hex ((δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ)))
  have hguard_eval : ∀ δ : State heronCtx, δ.getVar hlp = p₀ →
      Flat.bot ∉ evalTerm ExtInterp.empty b hb δ ∧
      Flat.val .uu ∉ evalTerm ExtInterp.empty b hb δ ∧
      (Flat.val .tt ∈ evalTerm ExtInterp.empty b hb δ ↔
        (2 : ℝ) ^ (p₀ - 1) < (δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ)) ∧
      (Flat.val .ff ∈ evalTerm ExtInterp.empty b hb δ ↔
        (δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ) < (2 : ℝ) ^ p₀) := by
    intro δ hp
    have e0 := evalTerm_realLt ExtInterp.empty (HasType.sub_real (.var hly) (.var hlz))
      (.unOp .prec (.var hlp))
      (evalTerm_sub_real ExtInterp.empty (.var hly) (.var hlz)
        (evalTerm_var ExtInterp.empty hly δ) (evalTerm_var ExtInterp.empty hlz δ))
      (evalTerm_prec ExtInterp.empty (.var hlp) (evalTerm_var ExtInterp.empty hlp δ))
    have e1 := evalTerm_realLt ExtInterp.empty
      (.unOp .prec (HasType.sub_int (.var hlp) (.intLit 1)))
      (HasType.sub_real (.var hly) (.var hlz))
      (evalTerm_prec ExtInterp.empty (HasType.sub_int (.var hlp) (.intLit 1))
        (evalTerm_sub_int ExtInterp.empty (.var hlp) (.intLit 1)
          (evalTerm_var ExtInterp.empty hlp δ) (evalTerm_intLit ExtInterp.empty 1 δ)))
      (evalTerm_sub_real ExtInterp.empty (.var hly) (.var hlz)
        (evalTerm_var ExtInterp.empty hly δ) (evalTerm_var ExtInterp.empty hlz δ))
    rw [hp] at e0 e1
    have hpow_lt : (2 : ℝ) ^ (p₀ - 1) < (2 : ℝ) ^ p₀ := by
      have : p₀ = (p₀ - 1) + 1 := by omega
      conv_rhs => rw [this, zpow_add₀ (by norm_num), zpow_one]
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (p₀ - 1)]
    have htot : ercLt ((δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ)) (iota p₀) = .tt ∨
        ercLt (iota (p₀ - 1)) ((δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ)) = .tt := by
      by_cases hlt : (δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ) < (2 : ℝ) ^ p₀
      · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
      · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by rw [iota_def]; linarith))
    have hc := evalTerm_choose2_eq_one ExtInterp.empty
      (.binOp .realLt (HasType.sub_real (.var hly) (.var hlz)) (.unOp .prec (.var hlp)))
      (.binOp .realLt (.unOp .prec (HasType.sub_int (.var hlp) (.intLit 1)))
        (HasType.sub_real (.var hly) (.var hlz))) (h := hb) e0 e1 htot
    exact ⟨hc.1, hc.2.1, hc.2.2.1.trans (ercLt_eq_tt_iff _ _),
      hc.2.2.2.trans (ercLt_eq_tt_iff _ _)⟩
  have hstep : ∀ δ, Inv δ → Flat.val .tt ∈ evalTerm ExtInterp.empty b hb δ →
      Flat.bot ∉ PlotkinFlat.ext
        (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
        (evalCmd ExtInterp.empty s hs δ) ∧
      ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
        (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
        (evalCmd ExtInterp.empty s hs δ) → Inv δ' ∧ μ δ' < μ δ := by
    intro δ ⟨hp, hx', hy', hxy', hz'⟩ htt
    have hgt : (2 : ℝ) ^ (p₀ - 1) < (δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ) :=
      (hguard_eval δ hp).2.2.1.mp htt
    obtain ⟨hy1, hxy1, hdiff1⟩ := heron_step_ineq hx hy' hxy'
    set y1 : ℝ := ((δ.getVar hly : ℝ) + (δ.getVar hlz : ℝ)) / 2
    set z1 : ℝ := x₀ / y1
    have hy1_eq : y1 = ((δ.getVar hly : ℝ) + x₀ / (δ.getVar hly : ℝ)) / 2 := by
      dsimp only [y1]; rw [hz']
    have hy1_pos : 0 < y1 := by rwa [hy1_eq]
    have hbody : evalCmd ExtInterp.empty s hs δ =
        PlotkinFlat.pure ((δ.setVar hly y1).setVar hlz z1) := by
      have ha1 := evalCmd_assign_pure ExtInterp.empty hly
        (evalTerm_div_real ExtInterp.empty (.binOp .addReal (.var hly) (.var hlz))
          (hasType_termTwo _)
          (evalTerm_add_real ExtInterp.empty (.var hly) (.var hlz)
            (evalTerm_var ExtInterp.empty hly δ) (evalTerm_var ExtInterp.empty hlz δ))
          (evalTerm_termTwo ExtInterp.empty δ) (by norm_num))
      have ha2 : evalCmd ExtInterp.empty (.assign 3 ((Term.var 1).div (.var 2)))
          (.assign (HasType.div_real (.var hlx) (.var hly)) hlz) (δ.setVar hly y1) =
          PlotkinFlat.pure ((δ.setVar hly y1).setVar hlz z1) := by
        have hv1 : evalTerm ExtInterp.empty (.var 1) (.var hlx) (δ.setVar hly y1) =
            PlotkinFlat.pure x₀ := by
          rw [evalTerm_var ExtInterp.empty hlx, State.getVar_setVar_ne _ hly hlx (by decide), hx']
        have hv2 : evalTerm ExtInterp.empty (.var 2) (.var hly) (δ.setVar hly y1) =
            PlotkinFlat.pure y1 := by
          rw [evalTerm_var ExtInterp.empty hly, State.getVar_setVar_self]
        exact evalCmd_assign_pure ExtInterp.empty hlz
          (evalTerm_div_real ExtInterp.empty (.var hlx) (.var hly) hv1 hv2 hy1_pos.ne')
      exact (evalCmd_seq_pure ExtInterp.empty ha1).trans ha2
    rw [hbody, PlotkinFlat.ext_pure, State.restrictEq_refl]
    refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun δ' hδ' ↦ ?_⟩
    have hδeq := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδ')
    subst hδeq
    have hp1 : ((δ.setVar hly y1).setVar hlz z1).getVar hlp = p₀ := by
      rw [State.getVar_setVar_ne _ hlz hlp (by decide),
        State.getVar_setVar_ne _ hly hlp (by decide), hp]
    have hx1 : ((δ.setVar hly y1).setVar hlz z1).getVar hlx = x₀ := by
      rw [State.getVar_setVar_ne _ hlz hlx (by decide),
        State.getVar_setVar_ne _ hly hlx (by decide), hx']
    have hgy1 : ((δ.setVar hly y1).setVar hlz z1).getVar hly = y1 := by
      rw [State.getVar_setVar_ne _ hlz hly (by decide), State.getVar_setVar_self]
    have hgz1 : ((δ.setVar hly y1).setVar hlz z1).getVar hlz = z1 :=
      State.getVar_setVar_self _ hlz _
    refine ⟨⟨hp1, hx1, by rw [hgy1]; exact hy1_pos, by rw [hgy1, hy1_eq]; exact hxy1,
      by rw [hgz1, hgy1]⟩, ?_⟩
    dsimp only [μ]
    rw [hgy1, hgz1]
    set N := @Nat.find (fun N ↦ (δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ) <
        (2 : ℝ) ^ (p₀ - 1 + (N : ℤ)))
      (fun _ ↦ Classical.propDecidable _) (hex ((δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ)))
    have hN : (δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ) < (2 : ℝ) ^ (p₀ - 1 + (N : ℤ)) :=
      @Nat.find_spec (fun N ↦ (δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ) <
          (2 : ℝ) ^ (p₀ - 1 + (N : ℤ)))
        (fun _ ↦ Classical.propDecidable _) (hex ((δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ)))
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, Nat.cast_zero, add_zero] at hN; linarith
    have hpow : (2 : ℝ) ^ (p₀ - 1 + (N : ℤ)) = (2 : ℝ) ^ (p₀ - 1 + ((N - 1 : ℕ) : ℤ)) * 2 := by
      have : p₀ - 1 + (N : ℤ) = (p₀ - 1 + ((N - 1 : ℕ) : ℤ)) + 1 := by omega
      rw [this, zpow_add₀ (by norm_num), zpow_one]
    have hN1 : y1 - z1 < (2 : ℝ) ^ (p₀ - 1 + ((N - 1 : ℕ) : ℤ)) := by
      have hd : y1 - z1 ≤ ((δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ)) / 2 := by
        simpa [y1, z1, hz'] using hdiff1
      linarith
    have hle := @Nat.find_min' (fun N ↦ y1 - z1 < (2 : ℝ) ^ (p₀ - 1 + (N : ℤ)))
      (fun _ ↦ Classical.propDecidable _) (hex (y1 - z1)) (N - 1) hN1
    omega
  have hzero : ∀ δ, Inv δ → μ δ = 0 → Flat.val .tt ∉ evalTerm ExtInterp.empty b hb δ := by
    intro δ ⟨hp, _, _, _, _⟩ hμ htt
    have hgt := (hguard_eval δ hp).2.2.1.mp htt
    have hspec := @Nat.find_spec (fun N ↦ (δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ) <
        (2 : ℝ) ^ (p₀ - 1 + (N : ℤ)))
      (fun _ ↦ Classical.propDecidable _) (hex ((δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ)))
    dsimp only [μ] at hμ; rw [hμ, Nat.cast_zero, add_zero] at hspec; linarith
  have hloop := whileLfp_terminating_invariant (evalTerm ExtInterp.empty b hb)
    (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
      (evalCmd ExtInterp.empty s hs δ)) Inv μ
    (fun δ h ↦ ⟨(hguard_eval δ h.1).1, (hguard_eval δ h.1).2.1⟩) hstep hzero δ0
    ⟨rfl, rfl, hy, hxy, hz⟩
  change Flat.bot ∉ evalCmd ExtInterp.empty (.whileLoop b s) (.whileLoop hb hs) δ0 ∧
    ∀ δ, Flat.val δ ∈ evalCmd ExtInterp.empty (.whileLoop b s) (.whileLoop hb hs) δ0 → _
  rw [evalCmd_whileLoop ExtInterp.empty hb hs δ0]
  refine ⟨hloop.1, fun δ hδ ↦ ?_⟩
  obtain ⟨⟨hp, _, hy', hxy', hz'⟩, hff⟩ := hloop.2 δ hδ
  have hlt : (δ.getVar hly : ℝ) - (δ.getVar hlz : ℝ) < (2 : ℝ) ^ p₀ :=
    (hguard_eval δ hp).2.2.2.mp hff
  have hsqrt_le : Real.sqrt x₀ ≤ (δ.getVar hly : ℝ) := by
    rw [Real.sqrt_le_iff]; exact ⟨hy'.le, hxy'⟩
  have hz_le_sqrt : (δ.getVar hlz : ℝ) ≤ Real.sqrt x₀ := by
    rw [hz', div_le_iff₀ hy']
    have hmul : x₀ = Real.sqrt x₀ * Real.sqrt x₀ := (Real.mul_self_sqrt hx).symm
    nlinarith [Real.sqrt_nonneg x₀]
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Literal **Algorithm 1 (`HeronSqrt`)** as printed in `lmcs_final.tex` lines 1626–1635,
initializing `y = 1` and `z = x / y`. -/
def heronSqrtLiteralProg : RealProgram ExtSig.empty where
  precVar := 0
  inputs := [(1, .real)]
  body :=
    .seq (.letDecl 2 .real termOne) <|
    .seq (.letDecl 3 .real ((Term.var 1).div (.var 2))) heronLoop
  ret := .var 2

theorem heronSqrtLiteralProg_wellTyped : heronSqrtLiteralProg.WellTyped := by
  refine ⟨by simp [inputCtx_def, Ctx.NoDup_def, Ctx.dom_def, heronSqrtLiteralProg], heronCtx, ?_,
    .var (by decide)⟩
  exact .seq (.letDecl (by decide) (hasType_termOne _)) <|
    .seq (.letDecl (by decide) (HasType.div_real (.var (by decide)) (.var (by decide))))
      heronLoop_wf

private lemma getVar_initRealProg_prec (p : ℤ) (args : ℝ × Unit) :
    let Γ0 : Ctx := (0, Ty.int) :: inputCtx [(1, InputTy.real)]
    (stateOfPrecTuple 0 [(1, InputTy.real)] (p, args)).getVar
      (by decide : Γ0.lookup 0 = some Ty.int) = p := by
  intro Γ0
  let σ0 : State Γ0 := stateOfPrecTuple 0 [(1, InputTy.real)] (p, args)
  rw [State.getVar_eq_at σ0 (by decide : Γ0.lookup 0 = some Ty.int)
    (i := ⟨0, by decide⟩) (by decide) rfl]; rfl

private lemma getVar_initRealProg_arg (p : ℤ) (args : ℝ × Unit) :
    let Γ0 : Ctx := (0, Ty.int) :: inputCtx [(1, InputTy.real)]
    (stateOfPrecTuple 0 [(1, InputTy.real)] (p, args)).getVar
      (by decide : Γ0.lookup 1 = some Ty.real) = args.1 := by
  intro Γ0
  let σ0 : State Γ0 := stateOfPrecTuple 0 [(1, InputTy.real)] (p, args)
  rw [State.getVar_eq_at σ0 (by decide : Γ0.lookup 1 = some Ty.real)
    (i := ⟨1, by decide⟩) (by decide) rfl]; rfl

private lemma evalCmd_heronDivInit {p : ℤ} {x y0 : ℝ} (hy0 : y0 ≠ 0) :
    let Γ0 : Ctx := (0, Ty.int) :: inputCtx [(1, InputTy.real)]
    let Γ1 : Ctx := Γ0 ++ [(2, Ty.real)]
    let σ0 : State Γ0 := stateOfPrecTuple 0 [(1, InputTy.real)] (p, (x, ()))
    let σ1 : State Γ1 := σ0.extend (τ := Ty.real) 2 y0
    evalCmd ExtInterp.empty (.letDecl 3 .real ((Term.var 1).div (.var 2)))
      (.letDecl (by decide : (3 : Var) ∉ Γ1.dom)
        (HasType.div_real (.var (by decide : Γ1.lookup 1 = some Ty.real))
          (.var (by decide : Γ1.lookup 2 = some Ty.real)))) σ1 =
      PlotkinFlat.pure (σ1.extend (τ := Ty.real) 3 (x / y0)) := by
  intro Γ0 Γ1 σ0 σ1
  have hgx0 : σ0.getVar (by decide : Γ0.lookup 1 = some Ty.real) = x :=
    getVar_initRealProg_arg p (x, ())
  have hv1 : evalTerm ExtInterp.empty (.var 1) (.var (by decide : Γ1.lookup 1 = some Ty.real))
      σ1 = PlotkinFlat.pure x := by
    rw [evalTerm_var ExtInterp.empty (by decide : Γ1.lookup 1 = some Ty.real),
      State.getVar_extend_left σ0 (by decide), hgx0]
  have hv2 : evalTerm ExtInterp.empty (.var 2) (.var (by decide : Γ1.lookup 2 = some Ty.real))
      σ1 = PlotkinFlat.pure y0 := by
    rw [evalTerm_var ExtInterp.empty (by decide : Γ1.lookup 2 = some Ty.real),
      State.getVar_extend_self σ0 (by decide)]
  exact evalCmd_letDecl_pure ExtInterp.empty (by decide : (3 : Var) ∉ Γ1.dom)
    (evalTerm_div_real ExtInterp.empty _ _ hv1 hv2 hy0)

private lemma heronInit_getVars (p : ℤ) (args : ℝ × Unit) (y0 : ℝ) {δ0 : State heronCtx}
    (hδ : δ0 = ((stateOfPrecTuple 0 [(1, InputTy.real)] (p, args)).extend (τ := Ty.real) 2
      y0).extend (τ := Ty.real) 3 (args.1 / y0)) :
    δ0.getVar (by decide : heronCtx.lookup 0 = some Ty.int) = p ∧
    δ0.getVar (by decide : heronCtx.lookup 1 = some Ty.real) = args.1 ∧
    δ0.getVar (by decide : heronCtx.lookup 2 = some Ty.real) = y0 ∧
    δ0.getVar (by decide : heronCtx.lookup 3 = some Ty.real) = args.1 / y0 := by
  subst hδ
  let Γ0 : Ctx := [(0, Ty.int), (1, Ty.real)]
  let σ0 : State Γ0 := stateOfPrecTuple 0 [(1, InputTy.real)] (p, args)
  let σ1 : State (Γ0 ++ [(2, Ty.real)]) := σ0.extend (τ := Ty.real) 2 y0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (State.getVar_extend_left σ1 (by decide : (Γ0 ++ [(2, Ty.real)]).lookup 0 = some Ty.int)
        _).trans <|
      (State.getVar_extend_left σ0 (by decide : Γ0.lookup 0 = some Ty.int) _).trans
        (getVar_initRealProg_prec p args)
  · exact (State.getVar_extend_left σ1 (by decide : (Γ0 ++ [(2, Ty.real)]).lookup 1 = some Ty.real)
        _).trans <|
      (State.getVar_extend_left σ0 (by decide : Γ0.lookup 1 = some Ty.real) _).trans
        (getVar_initRealProg_arg p args)
  · exact (State.getVar_extend_left σ1 (by decide : (Γ0 ++ [(2, Ty.real)]).lookup 2 = some Ty.real)
        _).trans <|
      State.getVar_extend_self σ0 (by decide) _
  · exact State.getVar_extend_self σ1 (by decide) _

/-- Literal `HeronSqrt` (`y = 1`) realizes `Real.sqrt` on `[0, 1]`. -/
theorem heronSqrtLiteralProg_realizes_unit :
    heronSqrtLiteralProg.Realizes ExtInterp.empty heronSqrtLiteralProg_wellTyped
      (fun (args : ℝ × Unit) ↦
        if 0 ≤ args.1 ∧ args.1 ≤ 1 then .val (Real.sqrt args.1) else .bot) := by
  intro (args : ℝ × Unit); dsimp only
  split_ifs with hdom
  · refine le_of_eq (Eq.symm (denoteRealProg_eq_val_of_step ExtInterp.empty heronSqrtLiteralProg
      heronSqrtLiteralProg_wellTyped args (Real.sqrt args.1) fun p ↦ ?_))
    have hbody : CmdWellFormed ((heronSqrtLiteralProg.precVar, Ty.int) ::
        inputCtx heronSqrtLiteralProg.inputs) heronSqrtLiteralProg.body heronCtx :=
      .seq (.letDecl (by decide) (hasType_termOne _)) <|
        .seq (.letDecl (by decide) (HasType.div_real (.var (by decide)) (.var (by decide))))
          heronLoop_wf
    have hret : HasType heronCtx heronSqrtLiteralProg.ret .real := .var (by decide)
    rw [evalRealProgStep_eq ExtInterp.empty heronSqrtLiteralProg heronSqrtLiteralProg_wellTyped
      hbody hret (p, args)]
    let Γ0 : Ctx := (heronSqrtLiteralProg.precVar, Ty.int) :: inputCtx heronSqrtLiteralProg.inputs
    let Γ1 : Ctx := Γ0 ++ [(2, Ty.real)]
    set σ0 : State Γ0 := stateOfPrecTuple heronSqrtLiteralProg.precVar
      heronSqrtLiteralProg.inputs (p, args)
    set σ1 : State Γ1 := σ0.extend (τ := Ty.real) 2 1
    set δ0 : State heronCtx := σ1.extend (τ := Ty.real) 3 (args.1 / 1)
    have hs1 := evalCmd_letDecl_pure ExtInterp.empty (by decide : (2 : Var) ∉ Γ0.dom)
      (evalTerm_termOne ExtInterp.empty σ0)
    have hs2 : evalCmd ExtInterp.empty (.letDecl 3 .real ((Term.var 1).div (.var 2)))
        (.letDecl (by decide : (3 : Var) ∉ Γ1.dom)
          (HasType.div_real (.var (by decide : Γ1.lookup 1 = some Ty.real))
            (.var (by decide : Γ1.lookup 2 = some Ty.real)))) σ1 = PlotkinFlat.pure δ0 :=
      evalCmd_heronDivInit (p := p) (x := args.1) (y0 := 1) one_ne_zero
    have hpref : evalCmd ExtInterp.empty heronSqrtLiteralProg.body hbody σ0 =
        evalCmd ExtInterp.empty heronLoop heronLoop_wf δ0 :=
      (evalCmd_seq_pure ExtInterp.empty hs1).trans (evalCmd_seq_pure ExtInterp.empty hs2)
    rw [hpref]
    obtain ⟨hdp, hdx, hdy, hdz⟩ := heronInit_getVars p args 1 (δ0 := δ0) rfl
    have hsnd := heronLoop_sound (δ0 := δ0) (by rw [hdx]; exact hdom.1)
      (by rw [hdy]; norm_num) (by rw [hdx, hdy]; nlinarith [hdom.2]) (by rw [hdx, hdy, hdz])
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨hsnd.1, fun δ _ ↦ ?_⟩
      change Flat.bot ∉ evalTerm ExtInterp.empty (.var 2) (.var (by decide)) δ
      rw [evalTerm_var ExtInterp.empty (by decide : heronCtx.lookup 2 = some Ty.real)]
      simp [PlotkinFlat.mem_pure_iff]
    · rw [PlotkinFlat.val_mem_ext_iff] at hr
      rcases hr with ⟨δ, hδ, hr'⟩
      change Flat.val r ∈ evalTerm ExtInterp.empty (.var 2) (.var (by decide)) δ at hr'
      rw [evalTerm_var ExtInterp.empty (by decide : heronCtx.lookup 2 = some Ty.real),
        PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hr'
      subst hr'
      have hres := hsnd.2 δ hδ
      rwa [hdx, hdp] at hres
  · exact bot_le

/-- For every `x > 1`, literal `HeronSqrt` (`y = 1`) exits immediately with `y = 1`, since
`y - z = 1 - x < 0 < 2^p` for all `p : ℤ`, hence denotes `1` rather than `√x`. -/
theorem heronSqrtLiteralProg_eq_one_of_gt_one {x : ℝ} (hx : 1 < x) :
    denoteRealProg ExtInterp.empty heronSqrtLiteralProg heronSqrtLiteralProg_wellTyped (x, ()) =
      .val 1 := by
  refine denoteRealProg_eq_val_of_step ExtInterp.empty heronSqrtLiteralProg
    heronSqrtLiteralProg_wellTyped (x, ()) 1 fun p ↦ ?_
  have hbody : CmdWellFormed ((heronSqrtLiteralProg.precVar, Ty.int) ::
      inputCtx heronSqrtLiteralProg.inputs) heronSqrtLiteralProg.body heronCtx :=
    .seq (.letDecl (by decide) (hasType_termOne _)) <|
      .seq (.letDecl (by decide) (HasType.div_real (.var (by decide)) (.var (by decide))))
        heronLoop_wf
  have hret : HasType heronCtx heronSqrtLiteralProg.ret .real := .var (by decide)
  rw [evalRealProgStep_eq ExtInterp.empty heronSqrtLiteralProg heronSqrtLiteralProg_wellTyped
    hbody hret (p, (x, ()))]
  let Γ0 : Ctx := (heronSqrtLiteralProg.precVar, Ty.int) :: inputCtx heronSqrtLiteralProg.inputs
  let Γ1 : Ctx := Γ0 ++ [(2, Ty.real)]
  set σ0 : State Γ0 := stateOfPrecTuple heronSqrtLiteralProg.precVar
    heronSqrtLiteralProg.inputs (p, (x, ()))
  set σ1 : State Γ1 := σ0.extend (τ := Ty.real) 2 1
  set δ0 : State heronCtx := σ1.extend (τ := Ty.real) 3 (x / 1)
  have hs1 := evalCmd_letDecl_pure ExtInterp.empty (by decide : (2 : Var) ∉ Γ0.dom)
    (evalTerm_termOne ExtInterp.empty σ0)
  have hs2 : evalCmd ExtInterp.empty (.letDecl 3 .real ((Term.var 1).div (.var 2)))
      (.letDecl (by decide : (3 : Var) ∉ Γ1.dom)
        (HasType.div_real (.var (by decide : Γ1.lookup 1 = some Ty.real))
          (.var (by decide : Γ1.lookup 2 = some Ty.real)))) σ1 = PlotkinFlat.pure δ0 :=
    evalCmd_heronDivInit (p := p) (x := x) (y0 := 1) one_ne_zero
  have hpref : evalCmd ExtInterp.empty heronSqrtLiteralProg.body hbody σ0 =
      evalCmd ExtInterp.empty heronLoop heronLoop_wf δ0 :=
    (evalCmd_seq_pure ExtInterp.empty hs1).trans (evalCmd_seq_pure ExtInterp.empty hs2)
  rw [hpref]
  obtain ⟨hdp, _, hdy, hdz⟩ := heronInit_getVars p (x, ()) 1 (δ0 := δ0) rfl
  have hlp : heronCtx.lookup 0 = some Ty.int := by decide
  have hly : heronCtx.lookup 2 = some Ty.real := by decide
  have hlz : heronCtx.lookup 3 = some Ty.real := by decide
  have hb : HasType (sig := ExtSig.empty) heronCtx (.binOp .intEq
      (.choose [.binOp .realLt ((Term.var 2).sub (.var 3)) (.unOp .prec (.var 0)),
        .binOp .realLt (.unOp .prec ((Term.var 0).sub (.intLit 1))) ((Term.var 2).sub (.var 3))])
      (.intLit 1)) .kleene := by
    refine .binOp .intEq (.choose fun t ht ↦ ?_) (.intLit 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact .binOp .realLt (HasType.sub_real (.var hly) (.var hlz)) (.unOp .prec (.var hlp))
    · exact .binOp .realLt (.unOp .prec (HasType.sub_int (.var hlp) (.intLit 1)))
        (HasType.sub_real (.var hly) (.var hlz))
  have e0 := evalTerm_realLt ExtInterp.empty (HasType.sub_real (.var hly) (.var hlz))
    (.unOp .prec (.var hlp))
    (evalTerm_sub_real ExtInterp.empty (.var hly) (.var hlz)
      (evalTerm_var ExtInterp.empty hly δ0) (evalTerm_var ExtInterp.empty hlz δ0))
    (evalTerm_prec ExtInterp.empty (.var hlp) (evalTerm_var ExtInterp.empty hlp δ0))
  have e1 := evalTerm_realLt ExtInterp.empty
    (.unOp .prec (HasType.sub_int (.var hlp) (.intLit 1)))
    (HasType.sub_real (.var hly) (.var hlz))
    (evalTerm_prec ExtInterp.empty (HasType.sub_int (.var hlp) (.intLit 1))
      (evalTerm_sub_int ExtInterp.empty (.var hlp) (.intLit 1)
        (evalTerm_var ExtInterp.empty hlp δ0) (evalTerm_intLit ExtInterp.empty 1 δ0)))
    (evalTerm_sub_real ExtInterp.empty (.var hly) (.var hlz)
      (evalTerm_var ExtInterp.empty hly δ0) (evalTerm_var ExtInterp.empty hlz δ0))
  rw [hdp, hdy, hdz, div_one] at e0 e1
  have hc0 : ercLt (1 - x) (iota p) = .tt :=
    (ercLt_eq_tt_iff _ _).mpr (by rw [iota_def]; linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) p])
  have hc1 : ercLt (iota (p - 1)) (1 - x) ≠ .tt := by
    intro h
    have hlt := (ercLt_eq_tt_iff _ _).mp h
    rw [iota_def] at hlt
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (p - 1)]
  have hch := evalTerm_choose2_eq_one ExtInterp.empty
    (.binOp .realLt (HasType.sub_real (.var hly) (.var hlz)) (.unOp .prec (.var hlp)))
    (.binOp .realLt (.unOp .prec (HasType.sub_int (.var hlp) (.intLit 1)))
      (HasType.sub_real (.var hly) (.var hlz))) (h := hb) e0 e1 (Or.inl hc0)
  have hguard_ff : evalTerm ExtInterp.empty _ hb δ0 = PlotkinFlat.pure .ff := by
    apply PlotkinFlat.ext_set; intro c
    rw [PlotkinFlat.mem_pure_iff]
    cases c with
    | bot => exact iff_of_false hch.1 (by simp)
    | val k =>
      cases k with
      | ff => exact iff_of_true (hch.2.2.2.mpr hc0) rfl
      | tt => exact iff_of_false (by rw [hch.2.2.1]; exact hc1) (by simp)
      | uu => exact iff_of_false hch.2.1 (by simp)
  have hloop_eq : evalCmd ExtInterp.empty heronLoop heronLoop_wf δ0 = PlotkinFlat.pure δ0 :=
    evalCmd_whileLoop_ff ExtInterp.empty
      (.seq (.assign (HasType.div_real (.binOp .addReal (.var hly) (.var hlz))
          (hasType_termTwo _)) hly)
        (.assign (HasType.div_real (.var (by decide)) (.var hly)) hlz))
      hguard_ff
  rw [hloop_eq, PlotkinFlat.ext_pure]
  change Flat.bot ∉ evalTerm ExtInterp.empty (.var 2) (.var hly) δ0 ∧
    ∀ r, Flat.val r ∈ evalTerm ExtInterp.empty (.var 2) (.var hly) δ0 → |r - 1| ≤ (2 : ℝ) ^ p
  rw [evalTerm_var ExtInterp.empty hly, hdy]
  refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun r hr ↦ ?_⟩
  rw [PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hr
  subst hr; simp only [sub_self, abs_zero]; positivity

/-- Concrete witness at `x = 9`: literal `HeronSqrt` returns `1 ≠ 3 = √9`. -/
theorem heronSqrtLiteralProg_fails_at_nine :
    denoteRealProg ExtInterp.empty heronSqrtLiteralProg heronSqrtLiteralProg_wellTyped
        ((9 : ℝ), ()) ≠
      .val (Real.sqrt 9) := by
  rw [heronSqrtLiteralProg_eq_one_of_gt_one (by norm_num : (1 : ℝ) < 9)]
  intro h
  have hsq : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h13 : (1 : ℝ) = 3 := (Flat.val.inj h).trans hsq
  norm_num at h13

/-- Fixed **Algorithm 1 (`HeronSqrt`)** initializing `y = max(1, x)` via continuous conditional,
ensuring `z = x / y ≤ √x ≤ y` on the full stated domain `0 ≤ x`. -/
def heronSqrtProg : RealProgram ExtSig.empty where
  precVar := 0
  inputs := [(1, .real)]
  body :=
    .seq (.letDecl 2 .real (Term.maxReal termOne (.var 1))) <|
    .seq (.letDecl 3 .real ((Term.var 1).div (.var 2))) heronLoop
  ret := .var 2

theorem heronSqrtProg_wellTyped : heronSqrtProg.WellTyped := by
  refine ⟨by simp [inputCtx_def, Ctx.NoDup_def, Ctx.dom_def, heronSqrtProg], heronCtx, ?_,
    .var (by decide)⟩
  exact .seq (.letDecl (by decide) (HasType.maxReal (hasType_termOne _) (.var (by decide)))) <|
    .seq (.letDecl (by decide) (HasType.div_real (.var (by decide)) (.var (by decide))))
      heronLoop_wf

/-- Fixed `HeronSqrt` (`y = max(1, x)`) realizes `Real.sqrt` on the full domain `[0, ∞)`. -/
theorem heronSqrtProg_realizes :
    heronSqrtProg.Realizes ExtInterp.empty heronSqrtProg_wellTyped
      (fun (args : ℝ × Unit) ↦ if 0 ≤ args.1 then .val (Real.sqrt args.1) else .bot) := by
  intro (args : ℝ × Unit); dsimp only
  split_ifs with hx
  · refine le_of_eq (Eq.symm (denoteRealProg_eq_val_of_step ExtInterp.empty heronSqrtProg
      heronSqrtProg_wellTyped args (Real.sqrt args.1) fun p ↦ ?_))
    have hbody : CmdWellFormed ((heronSqrtProg.precVar, Ty.int) :: inputCtx heronSqrtProg.inputs)
        heronSqrtProg.body heronCtx :=
      .seq (.letDecl (by decide) (HasType.maxReal (hasType_termOne _) (.var (by decide)))) <|
        .seq (.letDecl (by decide) (HasType.div_real (.var (by decide)) (.var (by decide))))
          heronLoop_wf
    have hret : HasType heronCtx heronSqrtProg.ret .real := .var (by decide)
    rw [evalRealProgStep_eq ExtInterp.empty heronSqrtProg heronSqrtProg_wellTyped
      hbody hret (p, args)]
    let Γ0 : Ctx := (heronSqrtProg.precVar, Ty.int) :: inputCtx heronSqrtProg.inputs
    let Γ1 : Ctx := Γ0 ++ [(2, Ty.real)]
    set σ0 : State Γ0 := stateOfPrecTuple heronSqrtProg.precVar heronSqrtProg.inputs (p, args)
    set y0 : ℝ := max 1 args.1
    have hy0_pos : 0 < y0 := lt_of_lt_of_le zero_lt_one (le_max_left 1 args.1)
    have hxy0 : args.1 ≤ y0 ^ 2 := by
      have h1 : 1 ≤ y0 := le_max_left 1 args.1
      have h2 : args.1 ≤ y0 := le_max_right 1 args.1
      nlinarith
    set σ1 : State Γ1 := σ0.extend (τ := Ty.real) 2 y0
    set δ0 : State heronCtx := σ1.extend (τ := Ty.real) 3 (args.1 / y0)
    have hs1 : evalCmd ExtInterp.empty (.letDecl 2 .real (Term.maxReal termOne (.var 1)))
        (.letDecl (by decide : (2 : Var) ∉ Γ0.dom)
          (HasType.maxReal (hasType_termOne _) (.var (by decide : Γ0.lookup 1 = some Ty.real))))
        σ0 = PlotkinFlat.pure σ1 := by
      have hgx0 : σ0.getVar (by decide : Γ0.lookup 1 = some Ty.real) = args.1 :=
        getVar_initRealProg_arg p args
      have hv1 : evalTerm ExtInterp.empty (.var 1) (.var (by decide : Γ0.lookup 1 = some Ty.real))
          σ0 = PlotkinFlat.pure args.1 := by
        rw [evalTerm_var ExtInterp.empty (by decide : Γ0.lookup 1 = some Ty.real), hgx0]
      exact evalCmd_letDecl_pure ExtInterp.empty (by decide : (2 : Var) ∉ Γ0.dom)
        (evalTerm_maxReal ExtInterp.empty (hasType_termOne _)
          (.var (by decide : Γ0.lookup 1 = some Ty.real)) (evalTerm_termOne ExtInterp.empty σ0) hv1)
    have hs2 : evalCmd ExtInterp.empty (.letDecl 3 .real ((Term.var 1).div (.var 2)))
        (.letDecl (by decide : (3 : Var) ∉ Γ1.dom)
          (HasType.div_real (.var (by decide : Γ1.lookup 1 = some Ty.real))
            (.var (by decide : Γ1.lookup 2 = some Ty.real)))) σ1 = PlotkinFlat.pure δ0 :=
      evalCmd_heronDivInit (p := p) (x := args.1) (y0 := y0) hy0_pos.ne'
    have hpref : evalCmd ExtInterp.empty heronSqrtProg.body hbody σ0 =
        evalCmd ExtInterp.empty heronLoop heronLoop_wf δ0 :=
      (evalCmd_seq_pure ExtInterp.empty hs1).trans (evalCmd_seq_pure ExtInterp.empty hs2)
    rw [hpref]
    obtain ⟨hdp, hdx, hdy, hdz⟩ := heronInit_getVars p args y0 (δ0 := δ0) rfl
    have hsnd := heronLoop_sound (δ0 := δ0) (by rw [hdx]; exact hx)
      (by rw [hdy]; exact hy0_pos) (by rw [hdx, hdy]; exact hxy0) (by rw [hdx, hdy, hdz])
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨hsnd.1, fun δ _ ↦ ?_⟩
      change Flat.bot ∉ evalTerm ExtInterp.empty (.var 2) (.var (by decide)) δ
      rw [evalTerm_var ExtInterp.empty (by decide : heronCtx.lookup 2 = some Ty.real)]
      simp [PlotkinFlat.mem_pure_iff]
    · rw [PlotkinFlat.val_mem_ext_iff] at hr
      rcases hr with ⟨δ, hδ, hr'⟩
      change Flat.val r ∈ evalTerm ExtInterp.empty (.var 2) (.var (by decide)) δ at hr'
      rw [evalTerm_var ExtInterp.empty (by decide : heronCtx.lookup 2 = some Ty.real),
        PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hr'
      subst hr'
      have hres := hsnd.2 δ hδ
      rwa [hdx, hdp] at hres
  · exact bot_le

/-! ### 2. Algorithm 2 (`pExp`, Figure `fig:Exp1`) and Taylor Tail Bound (`eqn:Exp2`) -/

private lemma two_pow_le_succ_factorial : ∀ n : ℕ, 2 ^ n ≤ (n + 1).factorial
  | 0 => by decide
  | n + 1 => by
    have ih := two_pow_le_succ_factorial n
    rw [pow_succ, Nat.factorial_succ]
    nlinarith

private lemma two_pow_mul_succ_le_factorial_mul (n : ℕ) (hn : 2 ≤ n) :
    2 ^ (n - 2) * (n + 1) ≤ n.factorial * n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : 2 ^ k ≤ (k + 1).factorial := two_pow_le_succ_factorial k
  have h2 : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
  have h3 : k + 2 - 2 = k := by omega
  rw [h3, h2]
  have h4 : k + 3 ≤ (k + 2) * (k + 2) := by nlinarith
  nlinarith [Nat.factorial_pos (k + 1)]

/-- **Equation (`eqn:Exp2`)** (`lmcs_final.tex` line 1663): for `|x| ≤ 1` and `m ≥ 2`,
`|exp x - ∑_{j < m} x^j / j!| ≤ 2^(2 - m)`. -/
theorem exp_taylor_tail_bound {x : ℝ} (hx : |x| ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    |Real.exp x - ∑ j ∈ Finset.range m, x ^ j / (j.factorial : ℝ)| ≤ (2 : ℝ) ^ (2 - (m : ℤ)) := by
  have hb := Real.exp_bound hx (show 0 < m by omega)
  have hxpow : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) * (m : ℝ) := by
    positivity
  have hfrac : ((m.succ : ℝ) / ((m.factorial : ℝ) * (m : ℝ))) ≤ (2 : ℝ) ^ (2 - (m : ℤ)) := by
    have hnat : (2 ^ (m - 2) * (m + 1) : ℕ) ≤ m.factorial * m :=
      two_pow_mul_succ_le_factorial_mul m hm
    have hreal : (2 : ℝ) ^ (m - 2) * ((m.succ : ℝ)) ≤ (m.factorial : ℝ) * (m : ℝ) := by
      exact_mod_cast hnat
    have hpow_eq : (2 : ℝ) ^ (2 - (m : ℤ)) = ((2 : ℝ) ^ (m - 2))⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      congr 1; omega
    rw [hpow_eq, div_le_iff₀ hfac_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  calc
    |Real.exp x - ∑ j ∈ Finset.range m, x ^ j / (j.factorial : ℝ)| ≤
        |x| ^ m * ((m.succ : ℝ) / ((m.factorial : ℝ) * (m : ℝ))) := hb
    _ ≤ 1 * ((m.succ : ℝ) / ((m.factorial : ℝ) * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hxpow (by positivity)
    _ ≤ (2 : ℝ) ^ (2 - (m : ℤ)) := by simpa using hfrac

/-- **Algorithm 2 (`pExp`, Figure `fig:Exp1`)**: `ERC₀` real program realizing `Real.exp` on
`[-1, 1]` (`lmcs_final.tex` lines 1676–1698). -/
def pExpProg : RealProgram ExtSig.empty where
  precVar := 0
  inputs := [(1, .real)]
  body :=
    .seq (.letDecl 2 .int (.intLit 1)) <|     -- j
    .seq (.letDecl 3 .real termOne) <|        -- j_r
    .seq (.letDecl 4 .real termOne) <|        -- f
    .seq (.letDecl 5 .real termOne) <|        -- y
    .seq (.letDecl 6 .real (.var 1)) <|       -- z
    .whileLoop (.binOp .intLe (.var 2) (.binOp .add (.unOp .neg (.var 0)) (.intLit 1)))
      (.seq (.assign 5 (.binOp .add (.var 5) ((Term.var 6).div (.var 4)))) <|
       .seq (.assign 2 (.binOp .add (.var 2) (.intLit 1))) <|
       .seq (.assign 3 (.binOp .add (.var 3) termOne)) <|
       .seq (.assign 6 (.binOp .realMul (.var 6) (.var 1)))
         (.assign 4 (.binOp .realMul (.var 4) (.var 3))))
  ret := .var 5

private abbrev pExpCtx : Ctx :=
  [(0, .int), (1, .real), (2, .int), (3, .real), (4, .real), (5, .real), (6, .real)]

private lemma pExpLoop_wf :
    CmdWellFormed (sig := ExtSig.empty) pExpCtx
      (.whileLoop (.binOp .intLe (.var 2) (.binOp .add (.unOp .neg (.var 0)) (.intLit 1)))
        (.seq (.assign 5 (.binOp .add (.var 5) ((Term.var 6).div (.var 4)))) <|
         .seq (.assign 2 (.binOp .add (.var 2) (.intLit 1))) <|
         .seq (.assign 3 (.binOp .add (.var 3) termOne)) <|
         .seq (.assign 6 (.binOp .realMul (.var 6) (.var 1)))
           (.assign 4 (.binOp .realMul (.var 4) (.var 3))))) pExpCtx :=
  .whileLoop (Γ' := pExpCtx)
    (.binOp .intLe (.var (by decide)) (.binOp .addInt (.unOp .negInt (.var (by decide)))
      (.intLit 1)))
    (.seq (.assign (.binOp .addReal (.var (by decide))
        (HasType.div_real (.var (by decide)) (.var (by decide)))) (by decide)) <|
     .seq (.assign (.binOp .addInt (.var (by decide)) (.intLit 1)) (by decide)) <|
     .seq (.assign (.binOp .addReal (.var (by decide)) (hasType_termOne _)) (by decide)) <|
     .seq (.assign (.binOp .realMul (.var (by decide)) (.var (by decide))) (by decide))
       (.assign (.binOp .realMul (.var (by decide)) (.var (by decide))) (by decide)))

theorem pExpProg_wellTyped : pExpProg.WellTyped := by
  refine ⟨by simp [inputCtx_def, Ctx.NoDup_def, Ctx.dom_def, pExpProg], pExpCtx, ?_,
    .var (by decide)⟩
  exact .seq (.letDecl (by decide) (.intLit 1)) <|
    .seq (.letDecl (by decide) (hasType_termOne _)) <|
    .seq (.letDecl (by decide) (hasType_termOne _)) <|
    .seq (.letDecl (by decide) (hasType_termOne _)) <|
    .seq (.letDecl (by decide) (.var (by decide))) pExpLoop_wf

/-- **Algorithm 2 correctness**: `pExpProg` realizes `Real.exp` on `[-1, 1]`. -/
theorem pExpProg_realizes :
    pExpProg.Realizes ExtInterp.empty pExpProg_wellTyped
      (fun (args : ℝ × Unit) ↦
        if -1 ≤ args.1 ∧ args.1 ≤ 1 then .val (Real.exp args.1) else .bot) := by
  intro (args : ℝ × Unit); dsimp only
  split_ifs with hdom
  · have hx_abs : |args.1| ≤ 1 := abs_le.mpr hdom
    refine le_of_eq (Eq.symm (denoteRealProg_eq_val_of_step ExtInterp.empty pExpProg
      pExpProg_wellTyped args (Real.exp args.1) fun p ↦ ?_))
    have hbody : CmdWellFormed ((pExpProg.precVar, Ty.int) :: inputCtx pExpProg.inputs)
        pExpProg.body pExpCtx :=
      .seq (.letDecl (by decide) (.intLit 1)) <|
      .seq (.letDecl (by decide) (hasType_termOne _)) <|
      .seq (.letDecl (by decide) (hasType_termOne _)) <|
      .seq (.letDecl (by decide) (hasType_termOne _)) <|
      .seq (.letDecl (by decide) (.var (by decide))) pExpLoop_wf
    have hret : HasType pExpCtx pExpProg.ret .real := .var (by decide)
    rw [evalRealProgStep_eq ExtInterp.empty pExpProg pExpProg_wellTyped hbody hret (p, args)]
    let Γ0 : Ctx := (pExpProg.precVar, Ty.int) :: inputCtx pExpProg.inputs
    let Γ1 : Ctx := Γ0 ++ [(2, Ty.int)]
    let Γ2 : Ctx := Γ1 ++ [(3, Ty.real)]
    let Γ3 : Ctx := Γ2 ++ [(4, Ty.real)]
    let Γ4 : Ctx := Γ3 ++ [(5, Ty.real)]
    set σ0 : State Γ0 := stateOfPrecTuple pExpProg.precVar pExpProg.inputs (p, args)
    set σ1 : State Γ1 := σ0.extend (τ := Ty.int) 2 1
    set σ2 : State Γ2 := σ1.extend (τ := Ty.real) 3 1
    set σ3 : State Γ3 := σ2.extend (τ := Ty.real) 4 1
    set σ4 : State Γ4 := σ3.extend (τ := Ty.real) 5 1
    set δ0 : State pExpCtx := σ4.extend (τ := Ty.real) 6 args.1
    have hgp0 : σ0.getVar (by decide : Γ0.lookup 0 = some Ty.int) = p :=
      getVar_initRealProg_prec p args
    have hgx0 : σ0.getVar (by decide : Γ0.lookup 1 = some Ty.real) = args.1 :=
      getVar_initRealProg_arg p args
    have hgx4 : σ4.getVar (by decide : Γ4.lookup 1 = some Ty.real) = args.1 :=
      (State.getVar_extend_left σ3 (by decide : Γ3.lookup 1 = some Ty.real) _).trans <|
      (State.getVar_extend_left σ2 (by decide : Γ2.lookup 1 = some Ty.real) _).trans <|
      (State.getVar_extend_left σ1 (by decide : Γ1.lookup 1 = some Ty.real) _).trans <|
      (State.getVar_extend_left σ0 (by decide : Γ0.lookup 1 = some Ty.real) _).trans hgx0
    have hs1 := evalCmd_letDecl_pure ExtInterp.empty (by decide : (2 : Var) ∉ Γ0.dom)
      (evalTerm_intLit ExtInterp.empty 1 σ0)
    have hs2 := evalCmd_letDecl_pure ExtInterp.empty (by decide : (3 : Var) ∉ Γ1.dom)
      (evalTerm_termOne ExtInterp.empty σ1)
    have hs3 := evalCmd_letDecl_pure ExtInterp.empty (by decide : (4 : Var) ∉ Γ2.dom)
      (evalTerm_termOne ExtInterp.empty σ2)
    have hs4 := evalCmd_letDecl_pure ExtInterp.empty (by decide : (5 : Var) ∉ Γ3.dom)
      (evalTerm_termOne ExtInterp.empty σ3)
    have hs5 : evalCmd ExtInterp.empty (.letDecl 6 .real (.var 1))
        (.letDecl (by decide : (6 : Var) ∉ Γ4.dom)
          (.var (by decide : Γ4.lookup 1 = some Ty.real))) σ4 = PlotkinFlat.pure δ0 :=
      evalCmd_letDecl_pure ExtInterp.empty (by decide : (6 : Var) ∉ Γ4.dom)
        (by rw [evalTerm_var ExtInterp.empty (by decide : Γ4.lookup 1 = some Ty.real), hgx4])
    have hpref : evalCmd ExtInterp.empty pExpProg.body hbody σ0 =
        evalCmd ExtInterp.empty _ pExpLoop_wf δ0 :=
      (evalCmd_seq_pure ExtInterp.empty hs1).trans <|
      (evalCmd_seq_pure ExtInterp.empty hs2).trans <|
      (evalCmd_seq_pure ExtInterp.empty hs3).trans <|
      (evalCmd_seq_pure ExtInterp.empty hs4).trans <|
      evalCmd_seq_pure ExtInterp.empty hs5
    rw [hpref]
    -- Deterministic loop invariant
    have hlp : pExpCtx.lookup 0 = some Ty.int := by decide
    have hlx : pExpCtx.lookup 1 = some Ty.real := by decide
    have hlj : pExpCtx.lookup 2 = some Ty.int := by decide
    have hljr : pExpCtx.lookup 3 = some Ty.real := by decide
    have hlf : pExpCtx.lookup 4 = some Ty.real := by decide
    have hly : pExpCtx.lookup 5 = some Ty.real := by decide
    have hlz : pExpCtx.lookup 6 = some Ty.real := by decide
    let b : Term ExtSig.empty :=
      .binOp .intLe (.var 2) (.binOp .add (.unOp .neg (.var 0)) (.intLit 1))
    let s : Cmd ExtSig.empty :=
      .seq (.assign 5 (.binOp .add (.var 5) ((Term.var 6).div (.var 4)))) <|
      .seq (.assign 2 (.binOp .add (.var 2) (.intLit 1))) <|
      .seq (.assign 3 (.binOp .add (.var 3) termOne)) <|
      .seq (.assign 6 (.binOp .realMul (.var 6) (.var 1)))
        (.assign 4 (.binOp .realMul (.var 4) (.var 3)))
    have hb : HasType pExpCtx b .kleene :=
      .binOp .intLe (.var hlj) (.binOp .addInt (.unOp .negInt (.var hlp)) (.intLit 1))
    have hs : CmdWellFormed pExpCtx s pExpCtx :=
      .seq (.assign (.binOp .addReal (.var hly) (HasType.div_real (.var hlz) (.var hlf))) hly) <|
      .seq (.assign (.binOp .addInt (.var hlj) (.intLit 1)) hlj) <|
      .seq (.assign (.binOp .addReal (.var hljr) (hasType_termOne _)) hljr) <|
      .seq (.assign (.binOp .realMul (.var hlz) (.var hlx)) hlz)
        (.assign (.binOp .realMul (.var hlf) (.var hljr)) hlf)
    let M : ℕ := max 1 ((-p + 2).toNat)
    let Inv : State pExpCtx → Prop := fun δ ↦
      ∃ n : ℕ, 1 ≤ n ∧ δ.getVar hlp = p ∧ δ.getVar hlx = args.1 ∧
        δ.getVar hlj = (n : ℤ) ∧ δ.getVar hljr = (n : ℝ) ∧
        δ.getVar hlf = (n.factorial : ℝ) ∧ δ.getVar hlz = args.1 ^ n ∧
        δ.getVar hly = ∑ i ∈ Finset.range n, args.1 ^ i / (i.factorial : ℝ)
    let μ : State pExpCtx → ℕ := fun δ ↦ M - (δ.getVar hlj : ℤ).toNat
    have hguard : ∀ δ, Inv δ →
        Flat.bot ∉ evalTerm ExtInterp.empty b hb δ ∧
        Flat.val .uu ∉ evalTerm ExtInterp.empty b hb δ := by
      intro δ _
      rw [evalTerm_intLe ExtInterp.empty (.var hlj)
        (.binOp .addInt (.unOp .negInt (.var hlp)) (.intLit 1))
        (evalTerm_var ExtInterp.empty hlj δ)
        (evalTerm_add_int ExtInterp.empty (.unOp .negInt (.var hlp)) (.intLit 1)
          (evalTerm_neg_int ExtInterp.empty (.var hlp) (evalTerm_var ExtInterp.empty hlp δ))
          (evalTerm_intLit ExtInterp.empty 1 δ))]
      by_cases hle : (δ.getVar hlj : ℤ) ≤ -(δ.getVar hlp : ℤ) + 1 <;>
        simp [intLeK_def, hle, PlotkinFlat.mem_pure_iff]
    have hstep : ∀ δ, Inv δ → Flat.val .tt ∈ evalTerm ExtInterp.empty b hb δ →
        Flat.bot ∉ PlotkinFlat.ext
          (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
          (evalCmd ExtInterp.empty s hs δ) ∧
        ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
          (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
          (evalCmd ExtInterp.empty s hs δ) → Inv δ' ∧ μ δ' < μ δ := by
      intro δ ⟨n, hn1, hp', hx', hj', hjr', hf', hz', hy'⟩ htt
      rw [evalTerm_intLe ExtInterp.empty (.var hlj)
        (.binOp .addInt (.unOp .negInt (.var hlp)) (.intLit 1))
        (evalTerm_var ExtInterp.empty hlj δ)
        (evalTerm_add_int ExtInterp.empty (.unOp .negInt (.var hlp)) (.intLit 1)
          (evalTerm_neg_int ExtInterp.empty (.var hlp) (evalTerm_var ExtInterp.empty hlp δ))
          (evalTerm_intLit ExtInterp.empty 1 δ)),
        hp', hj', PlotkinFlat.mem_pure_iff, Flat.val.injEq] at htt
      have hle : (n : ℤ) ≤ -p + 1 := by by_contra h; simp [intLeK_def, h] at htt
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
      set δ1 := δ.setVar hly ((δ.getVar hly : ℝ) + (δ.getVar hlz : ℝ) / (δ.getVar hlf : ℝ))
      set δ2 := δ1.setVar hlj ((n : ℤ) + 1)
      set δ3 := δ2.setVar hljr ((n : ℝ) + 1)
      set δ4 := δ3.setVar hlz (args.1 ^ n * args.1)
      set δ5 := δ4.setVar hlf ((n.factorial : ℝ) * ((n : ℝ) + 1))
      have he1 : evalCmd ExtInterp.empty
          (.assign 5 (.binOp .add (.var 5) ((Term.var 6).div (.var 4))))
          (.assign (.binOp .addReal (.var hly) (HasType.div_real (.var hlz) (.var hlf))) hly) δ =
          PlotkinFlat.pure δ1 :=
        evalCmd_assign_pure ExtInterp.empty hly
          (evalTerm_add_real ExtInterp.empty (.var hly) (HasType.div_real (.var hlz) (.var hlf))
            (evalTerm_var ExtInterp.empty hly δ)
            (evalTerm_div_real ExtInterp.empty (.var hlz) (.var hlf)
              (evalTerm_var ExtInterp.empty hlz δ) (evalTerm_var ExtInterp.empty hlf δ)
              (by rw [hf']; exact hfac_ne)))
      have he2 : evalCmd ExtInterp.empty (.assign 2 (.binOp .add (.var 2) (.intLit 1)))
          (.assign (.binOp .addInt (.var hlj) (.intLit 1)) hlj) δ1 = PlotkinFlat.pure δ2 := by
        have hv : evalTerm ExtInterp.empty (.var 2) (.var hlj) δ1 = PlotkinFlat.pure (n : ℤ) := by
          rw [evalTerm_var ExtInterp.empty hlj, State.getVar_setVar_ne _ hly hlj (by decide), hj']
        exact evalCmd_assign_pure ExtInterp.empty hlj
          (evalTerm_add_int ExtInterp.empty (.var hlj) (.intLit 1) hv
            (evalTerm_intLit ExtInterp.empty 1 δ1))
      have he3 : evalCmd ExtInterp.empty (.assign 3 (.binOp .add (.var 3) termOne))
          (.assign (.binOp .addReal (.var hljr) (hasType_termOne _)) hljr) δ2 =
          PlotkinFlat.pure δ3 := by
        have hv : evalTerm ExtInterp.empty (.var 3) (.var hljr) δ2 = PlotkinFlat.pure (n : ℝ) := by
          rw [evalTerm_var ExtInterp.empty hljr, State.getVar_setVar_ne _ hlj hljr (by decide),
            State.getVar_setVar_ne _ hly hljr (by decide), hjr']
        exact evalCmd_assign_pure ExtInterp.empty hljr
          (evalTerm_add_real ExtInterp.empty (.var hljr) (hasType_termOne _) hv
            (evalTerm_termOne ExtInterp.empty δ2))
      have he4 : evalCmd ExtInterp.empty (.assign 6 (.binOp .realMul (.var 6) (.var 1)))
          (.assign (.binOp .realMul (.var hlz) (.var hlx)) hlz) δ3 = PlotkinFlat.pure δ4 := by
        have hvz : evalTerm ExtInterp.empty (.var 6) (.var hlz) δ3 =
            PlotkinFlat.pure (args.1 ^ n) := by
          rw [evalTerm_var ExtInterp.empty hlz, State.getVar_setVar_ne _ hljr hlz (by decide),
            State.getVar_setVar_ne _ hlj hlz (by decide),
            State.getVar_setVar_ne _ hly hlz (by decide), hz']
        have hvx : evalTerm ExtInterp.empty (.var 1) (.var hlx) δ3 = PlotkinFlat.pure args.1 := by
          rw [evalTerm_var ExtInterp.empty hlx, State.getVar_setVar_ne _ hljr hlx (by decide),
            State.getVar_setVar_ne _ hlj hlx (by decide),
            State.getVar_setVar_ne _ hly hlx (by decide), hx']
        exact evalCmd_assign_pure ExtInterp.empty hlz
          (evalTerm_mul_real ExtInterp.empty (.var hlz) (.var hlx) hvz hvx)
      have he5 : evalCmd ExtInterp.empty (.assign 4 (.binOp .realMul (.var 4) (.var 3)))
          (.assign (.binOp .realMul (.var hlf) (.var hljr)) hlf) δ4 = PlotkinFlat.pure δ5 := by
        have hvf : evalTerm ExtInterp.empty (.var 4) (.var hlf) δ4 =
            PlotkinFlat.pure (n.factorial : ℝ) := by
          rw [evalTerm_var ExtInterp.empty hlf, State.getVar_setVar_ne _ hlz hlf (by decide),
            State.getVar_setVar_ne _ hljr hlf (by decide),
            State.getVar_setVar_ne _ hlj hlf (by decide),
            State.getVar_setVar_ne _ hly hlf (by decide), hf']
        have hvjr : evalTerm ExtInterp.empty (.var 3) (.var hljr) δ4 =
            PlotkinFlat.pure ((n : ℝ) + 1) := by
          rw [evalTerm_var ExtInterp.empty hljr, State.getVar_setVar_ne _ hlz hljr (by decide),
            State.getVar_setVar_self]
        exact evalCmd_assign_pure ExtInterp.empty hlf
          (evalTerm_mul_real ExtInterp.empty (.var hlf) (.var hljr) hvf hvjr)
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
        rw [State.getVar_setVar_ne _ hlf hlp (by decide),
          State.getVar_setVar_ne _ hlz hlp (by decide),
          State.getVar_setVar_ne _ hljr hlp (by decide),
          State.getVar_setVar_ne _ hlj hlp (by decide),
          State.getVar_setVar_ne _ hly hlp (by decide), hp']
      have h5x : δ5.getVar hlx = args.1 := by
        dsimp only [δ5, δ4, δ3, δ2, δ1]
        rw [State.getVar_setVar_ne _ hlf hlx (by decide),
          State.getVar_setVar_ne _ hlz hlx (by decide),
          State.getVar_setVar_ne _ hljr hlx (by decide),
          State.getVar_setVar_ne _ hlj hlx (by decide),
          State.getVar_setVar_ne _ hly hlx (by decide), hx']
      have h5j : δ5.getVar hlj = ((n + 1 : ℕ) : ℤ) := by
        dsimp only [δ5, δ4, δ3, δ2]
        rw [State.getVar_setVar_ne _ hlf hlj (by decide),
          State.getVar_setVar_ne _ hlz hlj (by decide),
          State.getVar_setVar_ne _ hljr hlj (by decide), State.getVar_setVar_self]; push_cast; rfl
      have h5jr : δ5.getVar hljr = ((n + 1 : ℕ) : ℝ) := by
        dsimp only [δ5, δ4, δ3]
        rw [State.getVar_setVar_ne _ hlf hljr (by decide),
          State.getVar_setVar_ne _ hlz hljr (by decide), State.getVar_setVar_self]; push_cast; rfl
      have h5f : δ5.getVar hlf = ((n + 1).factorial : ℝ) := by
        dsimp only [δ5]; rw [State.getVar_setVar_self, Nat.factorial_succ]; push_cast; ring
      have h5z : δ5.getVar hlz = args.1 ^ (n + 1) := by
        dsimp only [δ5, δ4]
        rw [State.getVar_setVar_ne _ hlf hlz (by decide), State.getVar_setVar_self, pow_succ]
      have h5y : δ5.getVar hly = ∑ i ∈ Finset.range (n + 1), args.1 ^ i / (i.factorial : ℝ) := by
        dsimp only [δ5, δ4, δ3, δ2, δ1]
        rw [State.getVar_setVar_ne _ hlf hly (by decide),
          State.getVar_setVar_ne _ hlz hly (by decide),
          State.getVar_setVar_ne _ hljr hly (by decide),
          State.getVar_setVar_ne _ hlj hly (by decide), State.getVar_setVar_self,
          hy', hz', hf', Finset.sum_range_succ]
      refine ⟨⟨n + 1, by omega, h5p, h5x, h5j, h5jr, h5f, h5z, h5y⟩, ?_⟩
      dsimp only [μ]; rw [h5j, hj']; dsimp only [M]; omega
    have hzero : ∀ δ, Inv δ → μ δ = 0 → Flat.val .tt ∉ evalTerm ExtInterp.empty b hb δ := by
      intro δ ⟨n, _, hp', _, hj', _, _, _, _⟩ hμ htt
      rw [evalTerm_intLe ExtInterp.empty (.var hlj)
        (.binOp .addInt (.unOp .negInt (.var hlp)) (.intLit 1))
        (evalTerm_var ExtInterp.empty hlj δ)
        (evalTerm_add_int ExtInterp.empty (.unOp .negInt (.var hlp)) (.intLit 1)
          (evalTerm_neg_int ExtInterp.empty (.var hlp) (evalTerm_var ExtInterp.empty hlp δ))
          (evalTerm_intLit ExtInterp.empty 1 δ)),
        hp', hj', PlotkinFlat.mem_pure_iff, Flat.val.injEq] at htt
      have hle : (n : ℤ) ≤ -p + 1 := by by_contra h; simp [intLeK_def, h] at htt
      dsimp only [μ, M] at hμ; rw [hj'] at hμ; omega
    have hinv0 : Inv δ0 := by
      have hdp : δ0.getVar hlp = p :=
        (State.getVar_extend_left σ4 (by decide : Γ4.lookup 0 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ3 (by decide : Γ3.lookup 0 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ2 (by decide : Γ2.lookup 0 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ1 (by decide : Γ1.lookup 0 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ0 (by decide : Γ0.lookup 0 = some Ty.int) _).trans hgp0
      have hdx : δ0.getVar hlx = args.1 :=
        (State.getVar_extend_left σ4 (by decide : Γ4.lookup 1 = some Ty.real) _).trans hgx4
      have hdj : δ0.getVar hlj = 1 :=
        (State.getVar_extend_left σ4 (by decide : Γ4.lookup 2 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ3 (by decide : Γ3.lookup 2 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ2 (by decide : Γ2.lookup 2 = some Ty.int) _).trans <|
        (State.getVar_extend_left σ1 (by decide : Γ1.lookup 2 = some Ty.int) _).trans <|
        State.getVar_extend_self σ0 (by decide) _
      have hdjr : δ0.getVar hljr = 1 :=
        (State.getVar_extend_left σ4 (by decide : Γ4.lookup 3 = some Ty.real) _).trans <|
        (State.getVar_extend_left σ3 (by decide : Γ3.lookup 3 = some Ty.real) _).trans <|
        (State.getVar_extend_left σ2 (by decide : Γ2.lookup 3 = some Ty.real) _).trans <|
        State.getVar_extend_self σ1 (by decide) _
      have hdf : δ0.getVar hlf = 1 :=
        (State.getVar_extend_left σ4 (by decide : Γ4.lookup 4 = some Ty.real) _).trans <|
        (State.getVar_extend_left σ3 (by decide : Γ3.lookup 4 = some Ty.real) _).trans <|
        State.getVar_extend_self σ2 (by decide) _
      have hdy : δ0.getVar hly = 1 :=
        (State.getVar_extend_left σ4 (by decide : Γ4.lookup 5 = some Ty.real) _).trans <|
        State.getVar_extend_self σ3 (by decide) _
      have hdz : δ0.getVar hlz = args.1 := State.getVar_extend_self σ4 (by decide) _
      exact ⟨1, le_refl 1, hdp, hdx, hdj, by simpa using hdjr, by simpa using hdf,
        by simpa using hdz, by simpa using hdy⟩
    have hloop := whileLfp_terminating_invariant (evalTerm ExtInterp.empty b hb)
      (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
        (evalCmd ExtInterp.empty s hs δ)) Inv μ hguard hstep hzero δ0 hinv0
    change Flat.bot ∉ PlotkinFlat.ext (evalTerm ExtInterp.empty pExpProg.ret hret)
        (evalCmd ExtInterp.empty (.whileLoop b s) (.whileLoop hb hs) δ0) ∧
      ∀ r, Flat.val r ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty pExpProg.ret hret)
        (evalCmd ExtInterp.empty (.whileLoop b s) (.whileLoop hb hs) δ0) → _
    rw [evalCmd_whileLoop ExtInterp.empty hb hs δ0]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨hloop.1, fun δ _ ↦ ?_⟩
      change Flat.bot ∉ evalTerm ExtInterp.empty (.var 5) (.var hly) δ
      rw [evalTerm_var ExtInterp.empty hly]; simp [PlotkinFlat.mem_pure_iff]
    · rw [PlotkinFlat.val_mem_ext_iff] at hr
      rcases hr with ⟨δ, hδ, hr'⟩
      obtain ⟨⟨n, hn1, hp', _, hj', _, _, _, hy'⟩, hff⟩ := hloop.2 δ hδ
      rw [evalTerm_intLe ExtInterp.empty (.var hlj)
        (.binOp .addInt (.unOp .negInt (.var hlp)) (.intLit 1))
        (evalTerm_var ExtInterp.empty hlj δ)
        (evalTerm_add_int ExtInterp.empty (.unOp .negInt (.var hlp)) (.intLit 1)
          (evalTerm_neg_int ExtInterp.empty (.var hlp) (evalTerm_var ExtInterp.empty hlp δ))
          (evalTerm_intLit ExtInterp.empty 1 δ)),
        hp', hj', PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hff
      have hgt : -p + 1 < (n : ℤ) := by
        by_contra hle; push Not at hle; simp [intLeK_def, hle] at hff
      change Flat.val r ∈ evalTerm ExtInterp.empty (.var 5) (.var hly) δ at hr'
      rw [evalTerm_var ExtInterp.empty hly, hy', PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hr'
      subst hr'
      by_cases hn2 : 2 ≤ n
      · rw [abs_sub_comm]
        have htb := exp_taylor_tail_bound hx_abs hn2
        have hpow_le : (2 : ℝ) ^ (2 - (n : ℤ)) ≤ (2 : ℝ) ^ p :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        exact htb.trans hpow_le
      · have hn_eq : n = 1 := by omega
        subst hn_eq
        have hp_ge1 : (1 : ℤ) ≤ p := by omega
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        have hexp_pos : 0 < Real.exp args.1 := Real.exp_pos args.1
        have hexp_lt3 : Real.exp args.1 < 3 :=
          (Real.exp_le_exp.mpr hdom.2).trans_lt Real.exp_one_lt_three
        have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
          calc
            (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by norm_num
            _ ≤ (2 : ℝ) ^ p := zpow_le_zpow_right₀ (by norm_num) hp_ge1
        rw [abs_le]; constructor <;> linarith
  · exact bot_le


end Papers.arxiv_1608_05787
