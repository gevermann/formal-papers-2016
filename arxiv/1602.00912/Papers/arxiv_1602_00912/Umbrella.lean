module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fareed Arif, "From $\mu$-Calculus to
   Alternating Tree Automata using Parity Games", arXiv:1602.00912,
   https://arxiv.org/abs/1602.00912. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1602_00912.Defs
public import Papers.arxiv_1602_00912.ParityGames
public import Papers.arxiv_1602_00912.Determinacy
public import Papers.arxiv_1602_00912.MuCalculus
public import Papers.arxiv_1602_00912.Encoding
public import Papers.arxiv_1602_00912.EncodingEmbed
public import Papers.arxiv_1602_00912.TranslationMu
public import Papers.arxiv_1602_00912.TranslationNu
public import Papers.arxiv_1602_00912.Translation
public import Papers.arxiv_1602_00912.TranslationIndex
public import Papers.arxiv_1602_00912.SPMCore
public import Papers.arxiv_1602_00912.SmallProgressMeasures
public import Papers.arxiv_1602_00912.SPMSCCSubgame
public import Papers.arxiv_1602_00912.SmallProgressMeasuresBounds
public import Papers.arxiv_1602_00912.TotalizeCompress
public import Papers.arxiv_1602_00912.DiscountedGames
public import Papers.arxiv_1602_00912.UPComplexity
public import Papers.arxiv_1602_00912.ATAWordUP
public import Papers.arxiv_1602_00912.MuPolyTimeReduction
public import Papers.arxiv_1602_00912.MuAlphaRename
public import Papers.arxiv_1602_00912.MuWordUP
public import Papers.arxiv_1602_00912.PitermanDet
public import Papers.arxiv_1602_00912.PitermanProof
public import Papers.arxiv_1602_00912.EmptinessGameDefs
public import Papers.arxiv_1602_00912.EmptinessGameComplete
public import Papers.arxiv_1602_00912.EmptinessSyncSPM
public import Papers.arxiv_1602_00912.EmptinessGame
public import Papers.arxiv_1602_00912.EmptinessGameCodeDefs
public import Papers.arxiv_1602_00912.EmptinessGameCode
public import Papers.arxiv_1602_00912.EmptinessPolyTime
public import Papers.arxiv_1602_00912.EmptinessPitermanPolyTime
public import Papers.arxiv_1602_00912.EmptinessExpTime

/-!
# From $\mu$-Calculus to Alternating Tree Automata using Parity Games

Complete Lean 4 formalization of M. Fareed Arif's paper *From $\mu$-Calculus to Alternating Tree
Automata using Parity Games* (`arXiv:1602.00912`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `TransitionSystem`, `PointedTransitionSystem`, `AlternatingTreeAutomaton`, `ParityGame`,
  `MuFormula`, `MuFormula.alternationDepth`, `MuFormula.NormalForm`, `MuFormula.eval`.
- `encodeFormula`, `encodeFormulaCompact`: subformula alternating parity tree automaton encoding
  and SCC-compressed compact-index variant.
- `solveParityGameSCC`: SCC-decomposed Jurdziński Small Progress Measures solver.
- `emptinessGame`, `emptinessFinGame`: finite parity game for ATA non-emptiness and modal
  $\mu$-calculus satisfiability via Piterman–Safra determinization.
- `ataWordProblem`, `muModelChecking`, `ataNonEmptiness`, `ataEmptiness`, `muSatisfiability`:
  concrete decision languages over injective multi-tape Turing machine bit-string encodings.

## Main results

- `parityGame_positional_determinacy`: memoryless determinacy of bounded-priority parity games.
- `satisfies_iff_accepts_encodeFormula`, `formulaLanguage_eq_automatonLanguage`: exact equivalence
  between modal $\mu$-calculus satisfaction and alternating tree automaton acceptance.
- `encodeFormulaCompact_language_eq`, `index_encodeFormulaCompact_le`,
  `indexNontrivial_encodeFormulaCompact_le`: compact-index repair achieving
  `indexNontrivial ≤ alternationDepth` and `index ≤ max 1 alternationDepth` (with counterexamples
  for the literal priority map).
- `modelChecking_reduction_to_acceptance`, `ata_nonEmpty_iff_wins_emptinessGame`,
  `ata_finite_model_property`, `muFormula_finite_model_property`: Section 6 reductions and finite
  model property.
- `ata_wordProblem_time_bound_of_le`, `muCalculus_modelChecking_time_bound_of_le`: Section 7
  Wilke/Jurdziński time bounds.
- `ataWordProblem_mem_UP_inter_coUP`, `muModelChecking_mem_UP_inter_coUP`: Section 7
  `UP ∩ co-UP` membership theorems.
- `ataNonEmptiness_mem_EXP`, `ataEmptiness_mem_EXP`, `muSatisfiability_mem_EXP`: Section 7
  `EXPTIME` membership theorems.
- `memoryless_winning_restrict_subgame`, `language_encodeFormula_or`,
  `language_encodeFormula_and`, `language_encodeFormula_box`, `language_encodeFormula_diamond`:
  Appendix Lemmas 1–5.
- `witness_main_theorems_nonvacuous`: unconditional non-degenerate joint-hypothesis witnesses
  confirming non-vacuity and nontriviality (both positive and negative instances) across all
  headline theorems.

## References

- M. Fareed Arif, *From $\mu$-Calculus to Alternating Tree Automata using Parity Games*,
  `arXiv:1602.00912` (2016).
-/

public section

namespace Papers.arxiv_1602_00912

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Concrete 2-world alternating cycle Kripke structure: world `0` satisfies atomic proposition `0`
and transitions to world `1`; world `1` satisfies no atomic propositions and transitions back to
world `0`. Thus `k = 2` worlds and `l = 2` edges (`k ≤ l`), with non-subsingleton state space. -/
@[expose] def witnessKripke : FinKripkeInst where
  worlds := [([1], [0]), ([0], [])]
  init := 0
  hinit := by decide
  hedge := by decide

/-- Non-trivial greatest-fixpoint formula `ν p₁. (p₀ ∧ ◇ ◇ p₁)` in normal form with alternation
depth `1`, satisfied at world `0` of `witnessKripke` and falsified at world `1`. -/
@[expose] def witnessFormula : MuFormula ℕ :=
  .nu 1 (.and (.var 0) (.diamond (.diamond (.var 1))))

/-- Unsatisfiable normal-form least-fixpoint formula `μ p₀. p₀` with alternation depth `1`. -/
@[expose] def witnessUnsatFormula : MuFormula ℕ :=
  .mu 0 (.var 0)

theorem witnessFormula_normalForm : witnessFormula.NormalForm := by
  refine ⟨?_, ?_, ?_⟩
  · simp [witnessFormula, MuFormula.wellFormed_nu, MuFormula.wellFormed_and,
      MuFormula.positiveIn_and]
  · intro θ₁ h₁ θ₂ h₂ p hb₁ hb₂
    simp only [witnessFormula, MuFormula.subformulas_nu, MuFormula.subformulas_and,
      MuFormula.subformulas_var, MuFormula.subformulas_diamond, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at hb₁ hb₂ ⊢
  · simp [witnessFormula]

theorem witnessUnsatFormula_normalForm : witnessUnsatFormula.NormalForm := by
  refine ⟨?_, ?_, ?_⟩
  · simp [witnessUnsatFormula, MuFormula.wellFormed_mu]
  · intro θ₁ h₁ θ₂ h₂ p hb₁ hb₂
    simp only [witnessUnsatFormula, MuFormula.subformulas_mu, MuFormula.subformulas_var,
      Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      simp at hb₁ hb₂ ⊢
  · simp [witnessUnsatFormula]

/-- Packaged well-formed `FinMuFormula` for `witnessFormula`. -/
@[expose] def witnessFinFormula : FinMuFormula :=
  ⟨witnessFormula, witnessFormula_normalForm.wellFormed⟩

/-- Packaged well-formed `FinMuFormula` for `witnessUnsatFormula`. -/
@[expose] def witnessFinUnsatFormula : FinMuFormula :=
  ⟨witnessUnsatFormula, witnessUnsatFormula_normalForm.wellFormed⟩

theorem witnessKripke_nondegenerate :
    witnessKripke.worlds.length = 2 ∧
    witnessKripke.toFinTS.numEdges = 2 ∧
    (⟨0, by decide⟩ : Fin witnessKripke.worlds.length) ≠ ⟨1, by decide⟩ ∧
    0 ∈ witnessKripke.toFinTS.toTransitionSystem.label ⟨0, by decide⟩ ∧
    0 ∉ witnessKripke.toFinTS.toTransitionSystem.label ⟨1, by decide⟩ := by
  refine ⟨rfl, by decide, by decide, ?_, ?_⟩
  · change witnessKripke.toFinTS.label ⟨0, by decide⟩ 0 = true; decide
  · change ¬ witnessKripke.toFinTS.label ⟨1, by decide⟩ 0 = true; decide

theorem witnessFormula_satisfies_zero :
    MuFormula.Satisfies witnessKripke.toFinTS.toTransitionSystem
      ⟨0, witnessKripke.hinit⟩ witnessFormula := by
  let K := witnessKripke.toFinTS.toTransitionSystem
  let w0 : Fin witnessKripke.worlds.length := ⟨0, witnessKripke.hinit⟩
  let w1 : Fin witnessKripke.worlds.length := ⟨1, by decide⟩
  have h01 : K.rel w0 w1 := by
    change w1 ∈ witnessKripke.toFinTS.adj w0
    exact List.mem_pmap.mpr ⟨1, List.mem_singleton_self 1, rfl⟩
  have h10 : K.rel w1 w0 := by
    change w0 ∈ witnessKripke.toFinTS.adj w1
    exact List.mem_pmap.mpr ⟨0, List.mem_singleton_self 0, rfl⟩
  have hp0 : 0 ∈ K.label w0 := by
    change witnessKripke.toFinTS.label w0 0 = true; decide
  change w0 ∈ MuFormula.eval K (.nu 1 (.and (.var 0) (.diamond (.diamond (.var 1)))))
  rw [MuFormula.eval_nu]
  refine Set.mem_sUnion.mpr ⟨{w0}, ?_, Set.mem_singleton w0⟩
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  rw [MuFormula.eval_and]
  refine ⟨?_, ?_⟩
  · rw [MuFormula.eval_var, TransitionSystem.mem_propSet_iff,
      TransitionSystem.mem_updateLabel_label]
    simpa using hp0
  · rw [MuFormula.mem_eval_diamond]
    refine ⟨w1, by simpa using h01, ?_⟩
    rw [MuFormula.mem_eval_diamond]
    refine ⟨w0, by simpa using h10, ?_⟩
    rw [MuFormula.eval_var, TransitionSystem.propSet_updateLabel_same]
    exact Set.mem_singleton w0

theorem witnessFormula_not_satisfies_one :
    ¬ MuFormula.Satisfies witnessKripke.toFinTS.toTransitionSystem
      ⟨1, by decide⟩ witnessFormula := by
  let K := witnessKripke.toFinTS.toTransitionSystem
  let w1 : Fin witnessKripke.worlds.length := ⟨1, by decide⟩
  intro hsat
  change w1 ∈ MuFormula.eval K (.nu 1 (.and (.var 0) (.diamond (.diamond (.var 1))))) at hsat
  rw [MuFormula.eval_nu] at hsat
  obtain ⟨S', hpost, hw1⟩ := Set.mem_sUnion.mp hsat
  have hmem := hpost hw1
  rw [MuFormula.eval_and] at hmem
  have h0 := hmem.1
  rw [MuFormula.eval_var, TransitionSystem.mem_propSet_iff,
    TransitionSystem.mem_updateLabel_label] at h0
  have hnot0 : 0 ∉ K.label w1 := by
    change ¬ witnessKripke.toFinTS.label w1 0 = true; decide
  exact hnot0 (by simpa using h0)

theorem witnessUnsatFormula_unsatisfiable (S : Type*) (K : TransitionSystem ℕ S) (s : S) :
    ¬ MuFormula.Satisfies K s witnessUnsatFormula := by
  intro hsat
  change s ∈ MuFormula.eval K (.mu 0 (.var 0)) at hsat
  rw [MuFormula.eval_mu] at hsat
  have hempty : (∅ : Set S) ∈ { S' : Set S |
      MuFormula.eval (K.updateLabel 0 S') (.var 0) ⊆ S' } := by
    intro x hx
    rw [MuFormula.eval_var, TransitionSystem.propSet_updateLabel_same] at hx
    exact hx
  exact Set.mem_sInter.mp hsat ∅ hempty

/-- Joint unconditional non-vacuity and nontriviality witness covering the headline theorems of
Sections 5–7 and the Appendix on the non-degenerate 2-world cycle `witnessKripke` and the
normal-form fixpoint formulas `witnessFormula` (satisfiable, `α = 1`) and `witnessUnsatFormula`
(unsatisfiable, `α = 1`). -/
theorem witness_main_theorems_nonvacuous :
    let K := witnessKripke.toFinTS.toTransitionSystem
    let w0 : Fin 2 := ⟨0, witnessKripke.hinit⟩
    let w1 : Fin 2 := ⟨1, by decide⟩
    -- Section 5–6 equivalence (positive and negative) and compact-index bound
    ((encodeFormula witnessFormula).Accepts K w0 ∧
      ¬ (encodeFormula witnessFormula).Accepts K w1 ∧
      (encodeFormulaCompact witnessFormula).index ≤ witnessFormula.alternationDepth) ∧
    -- Section 6 emptiness game & finite model property (positive and negative)
    (PlayerWinsOn (emptinessGame (muToATA witnessFinFormula).toATA).toGame .zero
        {emptinessInit (muToATA witnessFinFormula).toATA} ∧
      ¬ PlayerWinsOn (emptinessGame (muToATA witnessFinUnsatFormula).toATA).toGame .zero
        {emptinessInit (muToATA witnessFinUnsatFormula).toATA}) ∧
    -- Section 7 `UP ∩ co-UP` languages are nontrivial (both positive and negative instances)
    ((witnessFinFormula, witnessKripke) ∈ muModelChecking ∧
      (witnessFinUnsatFormula, witnessKripke) ∉ muModelChecking ∧
      (muToATA witnessFinFormula, witnessKripke) ∈ ataWordProblem ∧
      (muToATA witnessFinUnsatFormula, witnessKripke) ∉ ataWordProblem) ∧
    -- Section 7 `EXPTIME` languages are nontrivial (both positive and negative instances)
    (witnessFinFormula ∈ muSatisfiability ∧
      witnessFinUnsatFormula ∉ muSatisfiability ∧
      muToATA witnessFinFormula ∈ ataNonEmptiness ∧
      muToATA witnessFinUnsatFormula ∉ ataNonEmptiness ∧
      muToATA witnessFinUnsatFormula ∈ ataEmptiness ∧
      muToATA witnessFinFormula ∉ ataEmptiness) ∧
    -- Section 7 literal Wilke time bound with `k = 2 ≤ l = 2`
    (∃ A : AlternatingTreeAutomaton ℕ (Fin witnessFormula.subformulas.card),
      let res := solveParityGameSCC (acceptanceFinParityGame A witnessKripke.toFinTS)
      res.1 (finProdFinEquiv (A.init, w0)) = true ∧
      res.2 ≤ 180 * witnessKripke.toFinTS.numEdges * witnessFormula.subformulas.card *
        ((2 * witnessFormula.subformulas.card * 2 * witnessFormula.subformulas.card /
          witnessFormula.alternationDepth) ^ (witnessFormula.alternationDepth / 2))) := by
  dsimp only
  have hsat0 := witnessFormula_satisfies_zero
  have hnsat1 := witnessFormula_not_satisfies_one
  have hacc0 : (encodeFormula witnessFormula).Accepts witnessKripke.toFinTS.toTransitionSystem
      ⟨0, witnessKripke.hinit⟩ :=
    (satisfies_iff_accepts_encodeFormula witnessFormula_normalForm _ _).mp hsat0
  have hnacc1 : ¬ (encodeFormula witnessFormula).Accepts witnessKripke.toFinTS.toTransitionSystem
      ⟨1, by decide⟩ := fun h =>
    hnsat1 ((satisfies_iff_accepts_encodeFormula witnessFormula_normalForm _ _).mpr h)
  have hidx_pos : 1 ≤ witnessFormula.alternationDepth := by
    rw [witnessFormula, MuFormula.alternationDepth_nu]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hidx : (encodeFormulaCompact witnessFormula).index ≤ witnessFormula.alternationDepth := by
    have h := index_encodeFormulaCompact_le witnessFormula_normalForm
    exact h.trans (max_le hidx_pos le_rfl)
  have hsat_ex : ∃ (S : Type) (K : TransitionSystem ℕ S) (s : S),
      MuFormula.Satisfies K s witnessFinFormula.1 :=
    ⟨Fin 2, witnessKripke.toFinTS.toTransitionSystem, ⟨0, witnessKripke.hinit⟩, hsat0⟩
  have hunsat_ex : ¬ ∃ (S : Type) (K : TransitionSystem ℕ S) (s : S),
      MuFormula.Satisfies K s witnessFinUnsatFormula.1 := by
    rintro ⟨S, K, s, hs⟩
    exact witnessUnsatFormula_unsatisfiable S K s hs
  have hwin_pos := (muSatisfiability_iff_wins_emptinessGame.{0} witnessFinFormula).mp hsat_ex
  have hwin_neg : ¬ PlayerWinsOn (emptinessGame (muToATA witnessFinUnsatFormula).toATA).toGame
      .zero {emptinessInit (muToATA witnessFinUnsatFormula).toATA} := fun hw =>
    hunsat_ex ((muSatisfiability_iff_wins_emptinessGame.{0} witnessFinUnsatFormula).mpr hw)
  have hmc_pos : (witnessFinFormula, witnessKripke) ∈ muModelChecking := hsat0
  have hmc_neg : (witnessFinUnsatFormula, witnessKripke) ∉ muModelChecking :=
    witnessUnsatFormula_unsatisfiable _ _ _
  have haw_pos : (muToATA witnessFinFormula, witnessKripke) ∈ ataWordProblem :=
    (muToATA_accepts_iff witnessFinFormula _ _).mpr hsat0
  have haw_neg : (muToATA witnessFinUnsatFormula, witnessKripke) ∉ ataWordProblem := fun h =>
    hmc_neg ((muToATA_accepts_iff witnessFinUnsatFormula _ _).mp h)
  have hne_pos : muToATA witnessFinFormula ∈ ataNonEmptiness :=
    ⟨Fin 2, ⟨witnessKripke.toFinTS.toTransitionSystem, ⟨0, witnessKripke.hinit⟩⟩, haw_pos⟩
  have hne_neg : muToATA witnessFinUnsatFormula ∉ ataNonEmptiness := by
    rintro ⟨S, ⟨K, s⟩, hacc⟩
    exact witnessUnsatFormula_unsatisfiable S K s
      ((muToATA_accepts_iff witnessFinUnsatFormula K s).mp hacc)
  have hemp_pos : muToATA witnessFinUnsatFormula ∈ ataEmptiness := fun S ks hmem =>
    hne_neg ⟨S, ks, hmem⟩
  have hemp_neg : muToATA witnessFinFormula ∉ ataEmptiness := fun hemp =>
    hemp (Fin 2) ⟨witnessKripke.toFinTS.toTransitionSystem, ⟨0, witnessKripke.hinit⟩⟩ haw_pos
  obtain ⟨A, hcorr, hbd⟩ := muCalculus_modelChecking_time_bound_of_le witnessFormula_normalForm
    (by omega : 1 ≤ 2) witnessKripke.toFinTS ⟨0, witnessKripke.hinit⟩ (by decide)
  exact ⟨⟨hacc0, hnacc1, hidx⟩, ⟨hwin_pos, hwin_neg⟩,
    ⟨hmc_pos, hmc_neg, haw_pos, haw_neg⟩,
    ⟨hsat_ex, hunsat_ex, hne_pos, hne_neg, hemp_pos, hemp_neg⟩,
    ⟨A, hcorr.mpr hsat0, hbd⟩⟩

end Papers.arxiv_1602_00912
