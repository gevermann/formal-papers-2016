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

public import Papers.arxiv_1602_00912.Translation

/-!
# Alternation Depth vs. Automaton Index and Compact Priority Assignment

Analyzes the relationship between the alternation depth `α(φ)` of a modal $\mu$-calculus formula
and the parity index `index(A(φ))` of its alternating tree automaton (`main.tex:521`):

1. Under the paper's literal total priority function `Ω` (`main.tex:510-518`), we prove the sharp
   upper bound `index(A(φ)) ≤ α(φ) + 1`.
2. We give two compiling counterexamples to the literal equality `α(φ) = index(A(φ))`
   (`main.tex:521`): `μ 0 . 0` (non-fixpoint states carry priority `0`, giving `index = 2 > 1`)
   and a 4-fixpoint normal-form formula of alternation depth `3` whose single SCC contains four
   distinct fixpoint priorities `{0, 1, 2, 3}` (so even fixpoint-only priorities exceed `α(φ)`).
3. We construct the repaired top-down per-SCC priority assignment `encodeFormulaCompact`
   (Wilke 2000), proving `L(A'(φ)) = L(A(φ))`, `indexNontrivial(A'(φ)) ≤ α(φ)`, and
   `index(A'(φ)) ≤ max 1 α(φ)`.

## Main definitions

- `encodeFormulaCompact`: repaired alternating tree automaton with top-down per-SCC priorities.

## Main results

- `index_encodeFormula_le_succ_alternationDepth`: `(encodeFormula φ).index ≤ α(φ) + 1`.
- `index_ne_alternationDepth_counterexample`: disproof of `α(φ) = index(A(φ))` on `μ 0 . 0`.
- `fixpoint_index_gt_alternationDepth_counterexample`: disproof even for fixpoint-only priorities.
- `encodeFormulaCompact_language_eq`: language equivalence of `encodeFormulaCompact φ` and
  `encodeFormula φ`.
- `indexNontrivial_encodeFormulaCompact_le`: nontrivial index `≤ φ.alternationDepth`.
- `index_encodeFormulaCompact_le`: `(encodeFormulaCompact φ).index ≤ max 1 φ.alternationDepth`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

/-! ### Upper Bound and Counterexamples for the Literal Priority Function -/

/-- Under the literal priority function `Ω` (`main.tex:510-518`), every state has priority in
`{0, ..., α(φ)}`, so `index(A(φ)) ≤ α(φ) + 1`. -/
theorem index_encodeFormula_le_succ_alternationDepth {P : Type*} [DecidableEq P]
    (φ : MuFormula P) :
    (encodeFormula φ).index ≤ φ.alternationDepth + 1 := by
  refine AlternatingTreeAutomaton.index_le_of_forall _ fun q => ?_
  have hsub : (encodeFormula φ).priority '' (encodeFormula φ).sccOf q ⊆
      ↑(Finset.range (φ.alternationDepth + 1)) := by
    rintro _ ⟨u, _, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (encodeFormula_priority_bdd φ u)
  calc
    (encodeFormula φ).prioCount ((encodeFormula φ).sccOf q)
        ≤ (↑(Finset.range (φ.alternationDepth + 1)) : Set ℕ).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = φ.alternationDepth + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

/-- **Counterexample 1 to `α(φ) = index(A(φ))`** (`main.tex:521`):
For `φ = μ 0 . 0`, `φ.NormalForm` holds and `α(φ) = 1`, yet the nontrivial SCC
`{⟨μ 0 . 0⟩, ⟨0⟩}` uses two distinct priorities `{0, 1}`, so both `index(A(φ)) = 2` and
`indexNontrivial(A(φ)) = 2`. -/
theorem index_ne_alternationDepth_counterexample :
    let φ : MuFormula ℕ := .mu 0 (.var 0)
    φ.NormalForm ∧
      φ.alternationDepth = 1 ∧
      (encodeFormula φ).index = 2 ∧
      (encodeFormula φ).indexNontrivial = 2 ∧
      (encodeFormula φ).index ≠ φ.alternationDepth := by
  intro φ
  have hnf : φ.NormalForm := by
    refine ⟨⟨trivial, trivial⟩, fun θ₁ h1 θ₂ h2 p hb1 hb2 => ?_,
      by simp [φ]⟩
    simp only [φ, MuFormula.subformulas_mu, MuFormula.subformulas_var, Finset.mem_insert,
      Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp at hb1 hb2 ⊢
  have hal : φ.alternationDepth = 1 := by
    rw [show φ = .mu 0 (.var 0) from rfl, MuFormula.alternationDepth_mu]
    refine le_antisymm (max_le (max_le le_rfl (by simp))
      (Finset.sup_le fun ⟨a, ha⟩ _ => by
        simp only [MuFormula.subformulas_var, Finset.mem_singleton] at ha
        subst ha; exact Nat.zero_le _))
      (le_trans (le_max_left 1 _) (le_max_left _ _))
  let qμ : SubformulaState φ := ⟨φ, MuFormula.self_mem_subformulas φ⟩
  have hqv : MuFormula.var 0 ∈ φ.subformulas := by simp [φ]
  let qv : SubformulaState φ := ⟨.var 0, hqv⟩
  have he1 : (encodeFormula φ).transEdge qμ qv := by
    rw [AlternatingTreeAutomaton.transEdge_iff_mem_succList, encodeFormula_trans]
    have hqμ : qμ = ⟨.mu 0 (.var 0), MuFormula.self_mem_subformulas φ⟩ := rfl
    rw [hqμ, encodeTransition_mu]
    simp [qv]
  have he2 : (encodeFormula φ).transEdge qv qμ := by
    have ht : encodeVarTrans φ 0 = .state qμ :=
      encodeVarTrans_of_binder (by simp [φ]) (by simp [φ])
    rw [AlternatingTreeAutomaton.transEdge_iff_mem_succList, encodeFormula_trans]
    dsimp only [qv]
    rw [encodeTransition_var, ht]
    simp
  have hscc : qv ∈ (encodeFormula φ).sccOf qμ :=
    ⟨Relation.ReflTransGen.single he1, Relation.ReflTransGen.single he2⟩
  have hcyc : Relation.TransGen (encodeFormula φ).transEdge qμ qμ :=
    (Relation.TransGen.single he1).tail he2
  have hpμ : (encodeFormula φ).priority qμ = 1 := by
    rw [encodeFormula_priority]
    have h : (MuFormula.mu 0 (.var 0)).alternationDepth = 1 := hal
    change formulaPriority (.mu 0 (.var 0)) = 1
    rw [formulaPriority_mu, h]
  have hpv : (encodeFormula φ).priority qv = 0 := by
    simp [qv]
  have htwo_sub : ({0, 1} : Set ℕ) ⊆ (encodeFormula φ).priority '' (encodeFormula φ).sccOf qμ := by
    rintro n (rfl | rfl)
    · exact ⟨qv, hscc, hpv⟩
    · exact ⟨qμ, (encodeFormula φ).mem_sccOf_self qμ, hpμ⟩
  have hge2 : 2 ≤ (encodeFormula φ).prioCount ((encodeFormula φ).sccOf qμ) := by
    have hcard : ({0, 1} : Set ℕ).ncard = 2 := by
      rw [Set.ncard_pair (by omega)]
    rw [← hcard]
    exact Set.ncard_le_ncard htwo_sub (Set.toFinite _)
  have hnt_ge : 2 ≤ (encodeFormula φ).indexNontrivial := by
    have hfin : ({ n : ℕ | ∃ q : SubformulaState φ,
        Relation.TransGen (encodeFormula φ).transEdge q q ∧
        n = (encodeFormula φ).prioCount ((encodeFormula φ).sccOf q) } ∪ {0}).Finite := by
      refine Set.Finite.union ?_ (Set.finite_singleton 0)
      exact (Set.finite_range fun q : SubformulaState φ =>
        (encodeFormula φ).prioCount ((encodeFormula φ).sccOf q)).subset (by
        rintro n ⟨q, _, rfl⟩; exact ⟨q, rfl⟩)
    exact hge2.trans (le_csSup hfin.bddAbove (Or.inl ⟨qμ, hcyc, rfl⟩))
  have hidx_le : (encodeFormula φ).index ≤ 2 := by
    have := index_encodeFormula_le_succ_alternationDepth φ; omega
  have hnt_le := (encodeFormula φ).indexNontrivial_le_index
  refine ⟨hnf, hal, by omega, by omega, by omega⟩

/-- **Counterexample 2 to `α(φ) = index(A(φ))`** (fixpoint-only priorities, `main.tex:521`):
The normal-form formula `φ = μ 0 . ((ν 1 . (0 ∧ μ 2 . (1 ∧ 2))) ∧ (ν 3 . (0 ∧ 3)))` has
`α(φ) = 3`, yet all four fixpoint subformulas lie in a single SCC and receive four distinct
priorities `{0, 1, 2, 3}` under `Ω` (`main.tex:510-518`). -/
theorem fixpoint_index_gt_alternationDepth_counterexample :
    let θ₂ : MuFormula ℕ := .mu 2 (.and (.var 1) (.var 2))
    let θ₁ : MuFormula ℕ := .nu 1 (.and (.var 0) θ₂)
    let θ₃ : MuFormula ℕ := .nu 3 (.and (.var 0) (.var 3))
    let φ : MuFormula ℕ := .mu 0 (.and θ₁ θ₃)
    φ.NormalForm ∧
      φ.alternationDepth = 3 ∧
      4 ≤ ((encodeFormula φ).priority ''
        { q : SubformulaState φ | q ∈ (encodeFormula φ).sccOf (encodeFormula φ).init ∧
          q.1.isFixpoint = true }).ncard ∧
      (encodeFormula φ).index = 4 ∧
      (encodeFormula φ).index ≠ φ.alternationDepth := by
  intro θ₂ θ₁ θ₃ φ
  have hnf : φ.NormalForm := by
    refine ⟨by
      simp [φ, θ₁, θ₂, θ₃, MuFormula.wellFormed_mu, MuFormula.wellFormed_nu,
        MuFormula.wellFormed_and, MuFormula.positiveIn_mu, MuFormula.positiveIn_nu,
        MuFormula.positiveIn_and], ?_, ?_⟩
    · intro a ha b hb p hba hbb
      simp only [φ, θ₁, θ₂, θ₃, MuFormula.subformulas_mu, MuFormula.subformulas_nu,
        MuFormula.subformulas_and, MuFormula.subformulas_var, Finset.mem_insert,
        Finset.mem_union, Finset.mem_singleton, or_assoc] at ha hb
      rcases ha with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at hba hbb ⊢ <;>
        omega
    · simp [φ, θ₁, θ₂, θ₃]
  have hal2 : θ₂.alternationDepth = 1 := by
    rw [show θ₂ = .mu 2 (.and (.var 1) (.var 2)) from rfl, MuFormula.alternationDepth_mu]
    refine le_antisymm (max_le (max_le le_rfl (by simp))
      (Finset.sup_le fun ⟨a, ha⟩ _ => by
        simp only [MuFormula.subformulas_and, MuFormula.subformulas_var, Finset.mem_insert,
          Finset.mem_union, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> simp))
      (le_trans (le_max_left 1 _) (le_max_left _ _))
  have hal3 : θ₃.alternationDepth = 1 := by
    rw [show θ₃ = .nu 3 (.and (.var 0) (.var 3)) from rfl, MuFormula.alternationDepth_nu]
    refine le_antisymm (max_le (max_le le_rfl (by simp))
      (Finset.sup_le fun ⟨a, ha⟩ _ => by
        simp only [MuFormula.subformulas_and, MuFormula.subformulas_var, Finset.mem_insert,
          Finset.mem_union, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> simp))
      (le_trans (le_max_left 1 _) (le_max_left _ _))
  have hal1 : θ₁.alternationDepth = 2 := by
    rw [show θ₁ = .nu 1 (.and (.var 0) θ₂) from rfl, MuFormula.alternationDepth_nu]
    refine le_antisymm ?_ ?_
    · refine max_le (max_le (by omega) ?_) (Finset.sup_le fun ⟨a, ha⟩ _ => ?_)
      · simp [hal2]
      · simp only [θ₂, MuFormula.subformulas_and, MuFormula.subformulas_mu,
          MuFormula.subformulas_var, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp
        have : (MuFormula.mu 2 (.and (.var 1) (.var 2))).alternationDepth = 1 := hal2
        omega
    · have hmem : θ₂ ∈ (MuFormula.and (.var 0) θ₂).subformulas := by simp
      have hfr : (1 : ℕ) ∈ θ₂.freeVars := by simp [θ₂]
      have hge := MuFormula.alternationDepth_succ_le_nu hmem hfr
      rw [hal2] at hge
      simpa only [show θ₁ = .nu 1 (.and (.var 0) θ₂) from rfl,
        MuFormula.alternationDepth_nu] using hge
  have halφ : φ.alternationDepth = 3 := by
    rw [show φ = .mu 0 (.and θ₁ θ₃) from rfl, MuFormula.alternationDepth_mu]
    refine le_antisymm ?_ ?_
    · refine max_le (max_le (by omega) ?_) (Finset.sup_le fun ⟨a, ha⟩ _ => ?_)
      · simp [hal1, hal3]
      · simp only [θ₁, θ₂, θ₃, MuFormula.subformulas_and, MuFormula.subformulas_nu,
          MuFormula.subformulas_mu, MuFormula.subformulas_var, Finset.mem_insert,
          Finset.mem_union, Finset.mem_singleton, or_assoc] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · have h1 : (MuFormula.nu 1 (.and (.var 0) θ₂)).alternationDepth = 2 := hal1
          simp [θ₂, h1]
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · have h3 : (MuFormula.nu 3 (.and (.var 0) (.var 3))).alternationDepth = 1 := hal3
          simp [h3]
        · simp
        · simp
        · simp
    · have hmem : θ₁ ∈ (MuFormula.and θ₁ θ₃).subformulas := by simp
      have hfr : (0 : ℕ) ∈ θ₁.freeVars := by simp [θ₁]
      have hge := MuFormula.alternationDepth_succ_le_mu hmem hfr
      rw [hal1] at hge
      simpa only [show φ = .mu 0 (.and θ₁ θ₃) from rfl,
        MuFormula.alternationDepth_mu] using hge
  let qφ : SubformulaState φ := ⟨φ, MuFormula.self_mem_subformulas φ⟩
  have hq13 : MuFormula.and θ₁ θ₃ ∈ φ.subformulas := by simp [φ]
  have hq1 : θ₁ ∈ φ.subformulas := by simp [φ]
  have hq02 : MuFormula.and (.var 0) θ₂ ∈ φ.subformulas := by simp [φ, θ₁]
  have hqv0 : MuFormula.var 0 ∈ φ.subformulas := by simp [φ, θ₁]
  have hq2 : θ₂ ∈ φ.subformulas := by simp [φ, θ₁]
  have hq12 : MuFormula.and (.var 1) (.var 2) ∈ φ.subformulas := by simp [φ, θ₁, θ₂]
  have hqv1 : MuFormula.var 1 ∈ φ.subformulas := by simp [φ, θ₁, θ₂]
  have hq3 : θ₃ ∈ φ.subformulas := by simp [φ]
  have hq03 : MuFormula.and (.var 0) (.var 3) ∈ φ.subformulas := by simp [φ, θ₃]
  let q13 : SubformulaState φ := ⟨.and θ₁ θ₃, hq13⟩
  let q1 : SubformulaState φ := ⟨θ₁, hq1⟩
  let q02 : SubformulaState φ := ⟨.and (.var 0) θ₂, hq02⟩
  let qv0 : SubformulaState φ := ⟨.var 0, hqv0⟩
  let q2 : SubformulaState φ := ⟨θ₂, hq2⟩
  let q12 : SubformulaState φ := ⟨.and (.var 1) (.var 2), hq12⟩
  let qv1 : SubformulaState φ := ⟨.var 1, hqv1⟩
  let q3 : SubformulaState φ := ⟨θ₃, hq3⟩
  let q03 : SubformulaState φ := ⟨.and (.var 0) (.var 3), hq03⟩
  have hedge : ∀ (a b : SubformulaState φ), b ∈ ((encodeFormula φ).trans a).succList →
      (encodeFormula φ).transEdge a b := fun _ _ h => h
  have h_φ_13 : (encodeFormula φ).transEdge qφ q13 := hedge _ _ (by
    have hqφ_eq : qφ = ⟨.mu 0 (.and θ₁ θ₃), MuFormula.self_mem_subformulas φ⟩ := rfl
    rw [encodeFormula_trans, hqφ_eq, encodeTransition_mu]; simp [q13])
  have h_13_1 : (encodeFormula φ).transEdge q13 q1 := hedge _ _ (by
    rw [encodeFormula_trans]; dsimp only [q13]; rw [encodeTransition_and]; simp [q1])
  have h_13_3 : (encodeFormula φ).transEdge q13 q3 := hedge _ _ (by
    rw [encodeFormula_trans]; dsimp only [q13]; rw [encodeTransition_and]; simp [q3])
  have h_1_02 : (encodeFormula φ).transEdge q1 q02 := hedge _ _ (by
    have hq1_eq : q1 = ⟨.nu 1 (.and (.var 0) θ₂), hq1⟩ := rfl
    rw [encodeFormula_trans, hq1_eq, encodeTransition_nu]; simp [q02])
  have h_02_v0 : (encodeFormula φ).transEdge q02 qv0 := hedge _ _ (by
    simp [q02, qv0])
  have h_02_2 : (encodeFormula φ).transEdge q02 q2 := hedge _ _ (by
    simp [q02, q2])
  have h_2_12 : (encodeFormula φ).transEdge q2 q12 := hedge _ _ (by
    have hq2_eq : q2 = ⟨.mu 2 (.and (.var 1) (.var 2)), hq2⟩ := rfl
    rw [encodeFormula_trans, hq2_eq, encodeTransition_mu]; simp [q12])
  have h_12_v1 : (encodeFormula φ).transEdge q12 qv1 := hedge _ _ (by
    simp [q12, qv1])
  have h_3_03 : (encodeFormula φ).transEdge q3 q03 := hedge _ _ (by
    have hq3_eq : q3 = ⟨.nu 3 (.and (.var 0) (.var 3)), hq3⟩ := rfl
    rw [encodeFormula_trans, hq3_eq, encodeTransition_nu]; simp [q03])
  have h_03_v0 : (encodeFormula φ).transEdge q03 qv0 := hedge _ _ (by
    simp [q03, qv0])
  have h_v0_φ : (encodeFormula φ).transEdge qv0 qφ := hedge _ _ (by
    have ht : encodeVarTrans φ 0 = .state qφ :=
      encodeVarTrans_of_binder (by simp [φ, θ₁, θ₂, θ₃]) (by simp [φ, θ₁, θ₂, θ₃])
    simp [qv0, ht])
  have h_v1_1 : (encodeFormula φ).transEdge qv1 q1 := hedge _ _ (by
    have ht : encodeVarTrans φ 1 = .state q1 :=
      encodeVarTrans_of_binder (by simp [φ, θ₁, θ₂, θ₃]) (by simp [φ, θ₁, θ₂, θ₃])
    simp [qv1, ht])
  have h1_scc : q1 ∈ (encodeFormula φ).sccOf qφ :=
    ⟨(Relation.ReflTransGen.single h_φ_13).tail h_13_1,
     ((Relation.ReflTransGen.single h_1_02).tail h_02_v0).tail h_v0_φ⟩
  have h2_scc : q2 ∈ (encodeFormula φ).sccOf qφ :=
    ⟨(h1_scc.1.tail h_1_02).tail h_02_2,
     (((Relation.ReflTransGen.single h_2_12).tail h_12_v1).tail h_v1_1).trans h1_scc.2⟩
  have h3_scc : q3 ∈ (encodeFormula φ).sccOf qφ :=
    ⟨(Relation.ReflTransGen.single h_φ_13).tail h_13_3,
     ((Relation.ReflTransGen.single h_3_03).tail h_03_v0).tail h_v0_φ⟩
  have hpφ : (encodeFormula φ).priority qφ = 3 := by
    rw [encodeFormula_priority]
    have h : (MuFormula.mu 0 (.and θ₁ θ₃)).alternationDepth = 3 := halφ
    change formulaPriority (.mu 0 (.and θ₁ θ₃)) = 3
    rw [formulaPriority_mu, h]
  have hp1 : (encodeFormula φ).priority q1 = 2 := by
    simp [q1, hal1, θ₁]
  have hp2 : (encodeFormula φ).priority q2 = 1 := by
    simp [q2, hal2, θ₂]
  have hp3 : (encodeFormula φ).priority q3 = 0 := by
    simp [q3, hal3, θ₃]
  let Sfix : Set (SubformulaState φ) :=
    { q | q ∈ (encodeFormula φ).sccOf (encodeFormula φ).init ∧ q.1.isFixpoint = true }
  have h4sub : ({0, 1, 2, 3} : Set ℕ) ⊆ (encodeFormula φ).priority '' Sfix := by
    rintro n (rfl | rfl | rfl | rfl)
    · exact ⟨q3, ⟨h3_scc, by simp [q3, θ₃]⟩, hp3⟩
    · exact ⟨q2, ⟨h2_scc, by simp [q2, θ₂]⟩, hp2⟩
    · exact ⟨q1, ⟨h1_scc, by simp [q1, θ₁]⟩, hp1⟩
    · exact ⟨qφ, ⟨(encodeFormula φ).mem_sccOf_self qφ,
        by simp [qφ, φ]⟩, hpφ⟩
  have h4card : ({0, 1, 2, 3} : Set ℕ).ncard = 4 := by
    have : ({0, 1, 2, 3} : Set ℕ) = ↑({0, 1, 2, 3} : Finset ℕ) := by simp
    rw [this, Set.ncard_coe_finset]; decide
  have hfix_ge : 4 ≤ ((encodeFormula φ).priority '' Sfix).ncard := by
    rw [← h4card]
    exact Set.ncard_le_ncard h4sub (Set.toFinite _)
  have hidx_ge : 4 ≤ (encodeFormula φ).index := by
    calc
      4 ≤ ((encodeFormula φ).priority '' Sfix).ncard := hfix_ge
      _ ≤ (encodeFormula φ).prioCount ((encodeFormula φ).sccOf (encodeFormula φ).init) :=
        Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (Set.toFinite _)
      _ ≤ (encodeFormula φ).index := (encodeFormula φ).prioCount_le_index _
  have hidx_le : (encodeFormula φ).index ≤ 4 := by
    have := index_encodeFormula_le_succ_alternationDepth φ; omega
  exact ⟨hnf, halφ, hfix_ge, by omega, by omega⟩

/-! ### Repaired Top-Down Per-SCC Priority Assignment (Wilke 2000) -/

/-- Restricted dependency order on fixpoint subformulas of `φ`: `a ≺_dep b` iff `a` is a proper
fixpoint subformula of `b` and `a` reaches `b` in `G(A(φ))` using only states in `b.1.subformulas`.
-/
def DepLt {P : Type*} [DecidableEq P] (φ : MuFormula P) (a b : SubformulaState φ) : Prop :=
  a.1.isFixpoint = true ∧ b.1.isFixpoint = true ∧
    a.1 ∈ b.1.subformulas ∧ a.1 ≠ b.1 ∧
    Relation.ReflTransGen
      (fun u v => (encodeFormula φ).transEdge u v ∧
        u.1 ∈ b.1.subformulas ∧ v.1 ∈ b.1.subformulas) a b

private theorem size_lt_of_mem_subformulas_ne {P : Type*} [DecidableEq P] {a b : MuFormula P}
    (h : a ∈ b.subformulas) (hne : a ≠ b) : a.size < b.size := by
  induction b with
  | bot | top | var _ | negVar _ =>
    simp only [MuFormula.subformulas_bot, MuFormula.subformulas_top, MuFormula.subformulas_var,
      MuFormula.subformulas_negVar, Finset.mem_singleton] at h; exact absurd h hne
  | or b₁ b₂ ih1 ih2 | and b₁ b₂ ih1 ih2 =>
    simp only [MuFormula.subformulas_or, MuFormula.subformulas_and, Finset.mem_insert,
      Finset.mem_union] at h
    rcases h with rfl | h1 | h2
    · exact absurd rfl hne
    · have := MuFormula.size_le_of_mem_subformulas h1; simp; omega
    · have := MuFormula.size_le_of_mem_subformulas h2; simp; omega
  | box b' _ | diamond b' _ | mu _ b' _ | nu _ b' _ =>
    simp only [MuFormula.subformulas_box, MuFormula.subformulas_diamond, MuFormula.subformulas_mu,
      MuFormula.subformulas_nu, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact absurd rfl hne
    · have := MuFormula.size_le_of_mem_subformulas h'; simp; omega

private theorem reflTransGen_mono {α : Type*} {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hrs _ _ hstep)

private theorem reflTransGen_trans_transGen {α : Type*} {r : α → α → Prop} {a b c : α}
    (h1 : Relation.ReflTransGen r a b) (h2 : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact h2
  | head h _ ih => exact Relation.TransGen.head h ih

private theorem depLt_trans {P : Type*} [DecidableEq P] {φ : MuFormula P}
    {a b c : SubformulaState φ} (hab : DepLt φ a b) (hbc : DepLt φ b c) :
    DepLt φ a c := by
  have hsub : b.1.subformulas ⊆ c.1.subformulas := MuFormula.subformulas_subset_of_mem hbc.2.2.1
  have ha_in_c : a.1 ∈ c.1.subformulas := hsub hab.2.2.1
  have ha_ne_c : a.1 ≠ c.1 := by
    have h1 := size_lt_of_mem_subformulas_ne hab.2.2.1 hab.2.2.2.1
    have h2 := size_lt_of_mem_subformulas_ne hbc.2.2.1 hbc.2.2.2.1
    intro heq; rw [heq] at h1; omega
  have hpath1 : Relation.ReflTransGen
      (fun u v => (encodeFormula φ).transEdge u v ∧
        u.1 ∈ c.1.subformulas ∧ v.1 ∈ c.1.subformulas) a b :=
    reflTransGen_mono (fun _ _ ⟨he, hu, hv⟩ => ⟨he, hsub hu, hsub hv⟩) hab.2.2.2.2
  exact ⟨hab.1, hbc.2.1, ha_in_c, ha_ne_c, hpath1.trans hbc.2.2.2.2⟩

private theorem edge_within_subformula {P : Type*} [DecidableEq P] {φ : MuFormula P}
    (hnf : φ.NormalForm) {θ : MuFormula P} (hθ : θ ∈ φ.subformulas)
    {u v : SubformulaState φ} (hu : u.1 ∈ θ.subformulas) (hv : v.1 ∈ θ.subformulas)
    (he : (encodeFormula φ).transEdge u v) :
    (encodeFormula θ).transEdge ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  rcases u with ⟨u₀, hu₀⟩
  rcases v with ⟨v₀, hv₀⟩
  change (⟨v₀, hv₀⟩ : SubformulaState φ) ∈ ((encodeFormula φ).trans ⟨u₀, hu₀⟩).succList at he
  change (⟨v₀, hv⟩ : SubformulaState θ) ∈ ((encodeFormula θ).trans ⟨u₀, hu⟩).succList
  cases u₀ with
  | bot | top | negVar _ =>
    simp at he
  | or a b | and a b =>
    simp only [encodeFormula_trans, encodeTransition_or, encodeTransition_and,
      TransitionCond.succList_or, TransitionCond.succList_and, List.mem_cons,
      List.not_mem_nil, or_false, Subtype.mk.injEq] at he ⊢
    exact he
  | box a | diamond a | mu _ a | nu _ a =>
    simp only [encodeFormula_trans, encodeTransition_box, encodeTransition_diamond,
      encodeTransition_mu, encodeTransition_nu, TransitionCond.succList_box,
      TransitionCond.succList_diamond, TransitionCond.succList_state, List.mem_cons,
      List.not_mem_nil, or_false, Subtype.mk.injEq] at he ⊢
    exact he
  | var x =>
    change (⟨v₀, hv₀⟩ : SubformulaState φ) ∈ (encodeVarTrans φ x).succList at he
    by_cases hxf : x ∈ φ.freeVars
    · rw [encodeVarTrans_of_free hxf] at he; simp at he
    · cases hbφ : MuFormula.findBinder x φ with
      | none =>
        rw [encodeVarTrans_of_none hxf hbφ] at he; simp at he
      | some η =>
        rw [encodeVarTrans_of_binder hxf hbφ] at he
        simp only [TransitionCond.succList_state, List.mem_cons, List.not_mem_nil, or_false,
          Subtype.mk.injEq] at he
        subst he
        obtain ⟨hη_mem, hη_b⟩ := MuFormula.findBinder_spec hbφ
        have hxθ_bd : x ∈ θ.boundVars :=
          MuFormula.mem_boundVars_iff_exists_binder.mpr ⟨v₀, hv, hη_b⟩
        have hnfθ : θ.NormalForm := hnf.of_mem_subformulas hθ
        have hxθ_nf : x ∉ θ.freeVars := Finset.disjoint_right.mp hnfθ.disjointFreeBound hxθ_bd
        have hbθ : MuFormula.findBinder x θ = some v₀ :=
          MuFormula.findBinder_eq_some_of_normalForm hnfθ hv hη_b
        change (⟨v₀, hv⟩ : SubformulaState θ) ∈ (encodeVarTrans θ x).succList
        rw [encodeVarTrans_of_binder hxθ_nf hbθ]
        simp

private theorem alternationDepth_lt_of_depLt {P : Type*} [DecidableEq P] {φ : MuFormula P}
    (hnf : φ.NormalForm) {a b : SubformulaState φ} (hab : DepLt φ a b)
    (hopp : a.1.isMu ≠ b.1.isMu) :
    a.1.alternationDepth + 1 ≤ b.1.alternationDepth := by
  have hreach : Relation.ReflTransGen (encodeFormula b.1).transEdge
      ⟨a.1, hab.2.2.1⟩ ⟨b.1, MuFormula.self_mem_subformulas b.1⟩ := by
    have hgen : ∀ u : SubformulaState φ,
        Relation.ReflTransGen
          (fun x y => (encodeFormula φ).transEdge x y ∧
            x.1 ∈ b.1.subformulas ∧ y.1 ∈ b.1.subformulas) u b →
        ∀ hu : u.1 ∈ b.1.subformulas,
          Relation.ReflTransGen (encodeFormula b.1).transEdge
            ⟨u.1, hu⟩ ⟨b.1, MuFormula.self_mem_subformulas b.1⟩ := by
      intro u hru
      induction hru using Relation.ReflTransGen.head_induction_on with
      | refl => intro _; exact .refl
      | head hstep _ ih =>
        intro hu
        exact Relation.ReflTransGen.head
          (edge_within_subformula hnf b.2 hstep.2.1 hstep.2.2 hstep.1) (ih hstep.2.2)
    exact hgen a hab.2.2.2.2 hab.2.2.1
  have hnf_b : b.1.NormalForm := hnf.of_mem_subformulas b.2
  have ha_fix := hab.1
  have hb_fix := hab.2.1
  rcases hb : b.1 with _ | _ | _ | _ | _ | _ | _ | _ | ⟨p, ψ⟩ | ⟨p, ψ⟩
  · simp [hb] at hb_fix
  · simp [hb] at hb_fix
  · simp [hb] at hb_fix
  · simp [hb] at hb_fix
  · simp [hb] at hb_fix
  · simp [hb] at hb_fix
  · simp [hb] at hb_fix
  · simp [hb] at hb_fix
  · have ha_nu : a.1.isNu = true := by
      simp only [MuFormula.isFixpoint_eq_or, Bool.or_eq_true] at ha_fix
      have hne : a.1.isMu ≠ true := by simpa [hb] using hopp
      exact ha_fix.resolve_left hne
    have hnf_mu : (MuFormula.mu p ψ).NormalForm := hb ▸ hnf_b
    have hreach' : Relation.ReflTransGen (encodeFormula (.mu p ψ)).transEdge
        ⟨a.1, hb ▸ hab.2.2.1⟩ ⟨.mu p ψ, MuFormula.self_mem_subformulas _⟩ := by
      rcases b with ⟨b₀, hb₀⟩; simp only at hb; subst hb; exact hreach
    exact alternationDepth_nu_lt_of_reaches_mu hnf_mu _ ⟨a.1, hb ▸ hab.2.2.1⟩ le_rfl hreach' ha_nu
  · have ha_mu : a.1.isMu = true := by
      have hne : a.1.isMu ≠ false := by simpa [hb] using hopp
      exact Bool.eq_true_of_not_eq_false hne
    have hnf_nu : (MuFormula.nu p ψ).NormalForm := hb ▸ hnf_b
    have hreach' : Relation.ReflTransGen (encodeFormula (.nu p ψ)).transEdge
        ⟨a.1, hb ▸ hab.2.2.1⟩ ⟨.nu p ψ, MuFormula.self_mem_subformulas _⟩ := by
      rcases b with ⟨b₀, hb₀⟩; simp only at hb; subst hb; exact hreach
    exact alternationDepth_mu_lt_of_reaches_nu hnf_nu _ ⟨a.1, hb ▸ hab.2.2.1⟩ le_rfl hreach' ha_mu

private theorem transEdge_size_lt_or_fixpoint {P : Type*} [DecidableEq P] {φ : MuFormula P}
    {u v : SubformulaState φ} (he : (encodeFormula φ).transEdge u v) :
    v.1.size < u.1.size ∨ v.1.isFixpoint = true := by
  rcases u with ⟨u₀, hu₀⟩
  rcases v with ⟨v₀, hv₀⟩
  change (⟨v₀, hv₀⟩ : SubformulaState φ) ∈ ((encodeFormula φ).trans ⟨u₀, hu₀⟩).succList at he
  cases u₀ with
  | bot | top | negVar _ =>
    simp at he
  | or a b | and a b =>
    simp only [encodeFormula_trans, encodeTransition_or, encodeTransition_and,
      TransitionCond.succList_or, TransitionCond.succList_and, List.mem_cons,
      List.not_mem_nil, or_false, Subtype.mk.injEq] at he
    rcases he with rfl | rfl <;>
      exact Or.inl (by simp only [MuFormula.size_or, MuFormula.size_and]; omega)
  | box a | diamond a | mu _ a | nu _ a =>
    simp only [encodeFormula_trans, encodeTransition_box, encodeTransition_diamond,
      encodeTransition_mu, encodeTransition_nu, TransitionCond.succList_box,
      TransitionCond.succList_diamond, TransitionCond.succList_state, List.mem_cons,
      List.not_mem_nil, or_false, Subtype.mk.injEq] at he
    subst he; exact Or.inl (by simp)
  | var x =>
    change (⟨v₀, hv₀⟩ : SubformulaState φ) ∈ (encodeVarTrans φ x).succList at he
    by_cases hxf : x ∈ φ.freeVars
    · rw [encodeVarTrans_of_free hxf] at he; simp at he
    · cases hb : MuFormula.findBinder x φ with
      | none => rw [encodeVarTrans_of_none hxf hb] at he; simp at he
      | some η =>
        rw [encodeVarTrans_of_binder hxf hb] at he
        simp only [TransitionCond.succList_state, List.mem_cons, List.not_mem_nil, or_false,
          Subtype.mk.injEq] at he
        subst he
        have hbd := (MuFormula.findBinder_spec hb).2
        cases v₀ <;> simp at hbd
        · exact Or.inr (by simp)
        · exact Or.inr (by simp)

/-- Any nonempty strongly connected set `U` of states in `G(A(φ))` containing at least one directed
edge inside `U` has a unique maximal-size state `q* ∈ U`, which is a fixpoint such that every
`q ∈ U` lies in `q*.1.subformulas`. -/
private theorem exists_max_fixpoint_of_scc_set {P : Type*} [DecidableEq P] {φ : MuFormula P}
    (hnf : φ.NormalForm) {U : Set (SubformulaState φ)} (hne : U.Nonempty)
    (hconn : ∀ a ∈ U, ∀ b ∈ U,
      Relation.ReflTransGen (fun u v => (encodeFormula φ).transEdge u v ∧ u ∈ U ∧ v ∈ U) a b)
    (hcyc : ∃ a ∈ U, ∃ b ∈ U, (encodeFormula φ).transEdge a b) :
    ∃ qstar ∈ U, qstar.1.isFixpoint = true ∧
      (∀ q ∈ U, q.1 ∈ qstar.1.subformulas) ∧
      (∀ q ∈ U, q.1.isFixpoint = true → q ≠ qstar → DepLt φ q qstar) := by
  classical
  have hUfin : U.Finite := Set.toFinite U
  obtain ⟨qstar, hqsU, hqsmax⟩ :=
    Set.exists_max_image U (fun q => q.1.size) hUfin hne
  have hreach_in : ∀ q ∈ U, q.1 ∈ qstar.1.subformulas := by
    intro q hqU
    have hpath := hconn qstar hqsU q hqU
    have hgen : ∀ u,
        Relation.ReflTransGen (fun a b => (encodeFormula φ).transEdge a b ∧ a ∈ U ∧ b ∈ U)
          qstar u → u.1 ∈ qstar.1.subformulas := by
      intro u hru
      induction hru with
      | refl => exact MuFormula.self_mem_subformulas _
      | @tail x y _ hstep ih =>
        by_contra hbnot
        obtain ⟨_, _, _, _, _, _, hsz, _⟩ :=
          exit_edge_of_encodeFormula hnf qstar.2 ih hbnot hstep.1
        have hle := hqsmax y hstep.2.2
        omega
    exact hgen q hpath
  have hqs_fix : qstar.1.isFixpoint = true := by
    obtain ⟨a, haU, b, hbU, hab⟩ := hcyc
    have hpath : Relation.TransGen (fun u v => (encodeFormula φ).transEdge u v ∧ u ∈ U ∧ v ∈ U)
        qstar qstar :=
      reflTransGen_trans_transGen (hconn qstar hqsU a haU)
        (Relation.TransGen.head' ⟨hab, haU, hbU⟩ (hconn b hbU qstar hqsU))
    obtain ⟨u, _, hstep⟩ := Relation.TransGen.tail'_iff.mp hpath
    rcases transEdge_size_lt_or_fixpoint hstep.1 with hlt | hfix
    · have hle := hqsmax u hstep.2.1; omega
    · exact hfix
  refine ⟨qstar, hqsU, hqs_fix, hreach_in, fun q hqU hqfix hqne => ?_⟩
  refine ⟨hqfix, hqs_fix, hreach_in q hqU, fun heq => hqne (Subtype.ext heq), ?_⟩
  exact reflTransGen_mono
    (fun u v ⟨he, hu, hv⟩ => ⟨he, hreach_in u hu, hreach_in v hv⟩) (hconn q hqU qstar hqsU)

/-- Valid strictly alternating `DepLt`-chain of length `k` inside `C` starting at `q`. -/
def IsAltDepChain {P : Type*} [DecidableEq P] (φ : MuFormula P) (C : Set (SubformulaState φ))
    (q : SubformulaState φ) (k : ℕ) : Prop :=
  ∃ c : Fin (k + 1) → SubformulaState φ,
    c 0 = q ∧
    (∀ i, c i ∈ C) ∧
    (∀ i, (c i).1.isFixpoint = true) ∧
    (∀ i : Fin k, DepLt φ (c i.castSucc) (c i.succ) ∧ (c i.castSucc).1.isMu ≠ (c i.succ).1.isMu)

private theorem isAltDepChain_length_lt {P : Type*} [DecidableEq P] {φ : MuFormula P}
    (hnf : φ.NormalForm) {C : Set (SubformulaState φ)} {q : SubformulaState φ} {k : ℕ}
    (hc : IsAltDepChain φ C q k) : k + 1 ≤ φ.alternationDepth := by
  obtain ⟨c, _, _, hfix, hstep⟩ := hc
  have hge : ∀ i : Fin (k + 1), i.1 + 1 ≤ (c i).1.alternationDepth := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact MuFormula.alternationDepth_pos_of_isFixpoint (hfix ⟨0, hi⟩)
    | succ m ihm =>
      have hm := ihm (by omega)
      have hst := hstep ⟨m, by omega⟩
      have hlt := alternationDepth_lt_of_depLt hnf hst.1 hst.2
      exact Nat.le_trans (Nat.add_le_add_right hm 1) hlt
  have hlast := hge ⟨k, Nat.lt_succ_self k⟩
  exact hlast.trans (MuFormula.alternationDepth_le_of_mem_subformulas (c ⟨k, Nat.lt_succ_self k⟩).2)

/-- Top-down alternating dependency depth of a fixpoint state `q` within its SCC `C`. -/
noncomputable def topDownDepth {P : Type*} [DecidableEq P] (φ : MuFormula P)
    (C : Set (SubformulaState φ)) (q : SubformulaState φ) : ℕ :=
  sSup { k : ℕ | IsAltDepChain φ C q k }

private theorem topDownDepth_lt_alternationDepth {P : Type*} [DecidableEq P] {φ : MuFormula P}
    (hnf : φ.NormalForm) {C : Set (SubformulaState φ)} {q : SubformulaState φ}
    (hqC : q ∈ C) (hqfix : q.1.isFixpoint = true) :
    topDownDepth φ C q + 1 ≤ φ.alternationDepth := by
  have hne : { k : ℕ | IsAltDepChain φ C q k }.Nonempty :=
    ⟨0, fun _ => q, rfl, fun _ => hqC, fun _ => hqfix, fun i => Fin.elim0 i⟩
  have hmem : topDownDepth φ C q ∈ { k : ℕ | IsAltDepChain φ C q k } :=
    Nat.sSup_mem hne ⟨φ.alternationDepth,
      fun _ hk => Nat.le_of_succ_le (isAltDepChain_length_lt hnf hk)⟩
  exact isAltDepChain_length_lt hnf hmem

private theorem topDownDepth_le_of_depLt {P : Type*} [DecidableEq P] {φ : MuFormula P}
    (hnf : φ.NormalForm) {C : Set (SubformulaState φ)} {a b : SubformulaState φ}
    (haC : a ∈ C) (hbC : b ∈ C) (hab : DepLt φ a b) :
    topDownDepth φ C b ≤ topDownDepth φ C a := by
  have hne : { k : ℕ | IsAltDepChain φ C b k }.Nonempty :=
    ⟨0, fun _ => b, rfl, fun _ => hbC, fun _ => hab.2.1, fun i => Fin.elim0 i⟩
  have hbddA : BddAbove { k : ℕ | IsAltDepChain φ C a k } :=
    ⟨φ.alternationDepth, fun _ hk => Nat.le_of_succ_le (isAltDepChain_length_lt hnf hk)⟩
  have hbddB : BddAbove { k : ℕ | IsAltDepChain φ C b k } :=
    ⟨φ.alternationDepth, fun _ hk => Nat.le_of_succ_le (isAltDepChain_length_lt hnf hk)⟩
  have hk_mem : IsAltDepChain φ C b (topDownDepth φ C b) := Nat.sSup_mem hne hbddB
  generalize hk : topDownDepth φ C b = k at hk_mem ⊢
  obtain ⟨c, hc0, hcC, hcfix, hcstep⟩ := hk_mem
  by_cases hsame : a.1.isMu = b.1.isMu
  · cases k with
    | zero => exact Nat.zero_le _
    | succ m =>
      let c' : Fin (m + 2) → SubformulaState φ := fun i =>
        if i.1 = 0 then a else c i
      have hchain : IsAltDepChain φ C a (m + 1) := by
        refine ⟨c', by simp [c'], fun i => ?_, fun i => ?_, fun i => ?_⟩
        · dsimp [c']; split_ifs
          · exact haC
          · exact hcC _
        · dsimp [c']; split_ifs
          · exact hab.1
          · exact hcfix _
        · rcases i with ⟨idx, hidx⟩
          cases idx with
          | zero =>
            have h0 : c' (⟨0, hidx⟩ : Fin (m + 1)).castSucc = a := by simp [c']
            have h1 : c' (⟨0, hidx⟩ : Fin (m + 1)).succ = c (⟨0, hidx⟩ : Fin (m + 1)).succ := by
              simp [c']
            rw [h0, h1]
            have hst0 := hcstep ⟨0, hidx⟩
            have hc0' : c (⟨0, hidx⟩ : Fin (m + 1)).castSucc = b := hc0
            rw [hc0'] at hst0
            exact ⟨depLt_trans hab hst0.1, by rw [hsame]; exact hst0.2⟩
          | succ r =>
            have h0 : c' (⟨r + 1, hidx⟩ : Fin (m + 1)).castSucc =
                c (⟨r + 1, hidx⟩ : Fin (m + 1)).castSucc := by simp [c']
            have h1 : c' (⟨r + 1, hidx⟩ : Fin (m + 1)).succ =
                c (⟨r + 1, hidx⟩ : Fin (m + 1)).succ := by simp [c']
            rw [h0, h1]
            exact hcstep ⟨r + 1, hidx⟩
      exact le_csSup hbddA hchain
  · let c' : Fin (k + 2) → SubformulaState φ := fun i =>
      if h0 : i.1 = 0 then a else c ⟨i.1 - 1, by omega⟩
    have hchain : IsAltDepChain φ C a (k + 1) := by
      refine ⟨c', by simp [c'], fun i => ?_, fun i => ?_, fun i => ?_⟩
      · dsimp [c']; split_ifs
        · exact haC
        · exact hcC _
      · dsimp [c']; split_ifs
        · exact hab.1
        · exact hcfix _
      · rcases i with ⟨idx, hidx⟩
        cases idx with
        | zero =>
          have h0 : c' (⟨0, hidx⟩ : Fin (k + 1)).castSucc = a := by simp [c']
          have h1 : c' (⟨0, hidx⟩ : Fin (k + 1)).succ = c 0 := by simp [c']
          rw [h0, h1, hc0]; exact ⟨hab, hsame⟩
        | succ r =>
          have h0 : c' (⟨r + 1, hidx⟩ : Fin (k + 1)).castSucc =
              c (⟨r, by omega⟩ : Fin k).castSucc := by simp [c']
          have h1 : c' (⟨r + 1, hidx⟩ : Fin (k + 1)).succ =
              c (⟨r, by omega⟩ : Fin k).succ := by simp [c']
          rw [h0, h1]
          exact hcstep ⟨r, by omega⟩
    exact Nat.le_of_succ_le (le_csSup hbddA hchain)

private theorem even_topDownDepth_iff {P : Type*} [DecidableEq P] {φ : MuFormula P}
    (hnf : φ.NormalForm) {C : Set (SubformulaState φ)} {qstar q : SubformulaState φ}
    (hqsC : qstar ∈ C) (hqsfix : qstar.1.isFixpoint = true)
    (hdep_qs : ∀ u ∈ C, u.1.isFixpoint = true → u ≠ qstar → DepLt φ u qstar)
    (hqC : q ∈ C) (hqfix : q.1.isFixpoint = true) :
    Even (topDownDepth φ C q) ↔ q.1.isMu = qstar.1.isMu := by
  have hne : { k : ℕ | IsAltDepChain φ C q k }.Nonempty :=
    ⟨0, fun _ => q, rfl, fun _ => hqC, fun _ => hqfix, fun i => Fin.elim0 i⟩
  have hbdd : BddAbove { k : ℕ | IsAltDepChain φ C q k } :=
    ⟨φ.alternationDepth, fun _ hk => Nat.le_of_succ_le (isAltDepChain_length_lt hnf hk)⟩
  set k := topDownDepth φ C q with hk_def
  have hk_mem : IsAltDepChain φ C q k := Nat.sSup_mem hne hbdd
  obtain ⟨c, hc0, hcC, hcfix, hcstep⟩ := hk_mem
  have hparity : ∀ (i : ℕ) (hi : i < k + 1),
      (c ⟨i, hi⟩).1.isMu = if Even i then q.1.isMu else !q.1.isMu := by
    intro i
    induction i with
    | zero => intro hi; change (c 0).1.isMu = _; simp [hc0]
    | succ m ihm =>
      intro hi
      have hm := ihm (by omega)
      have hne_mu : (c ⟨m, by omega⟩).1.isMu ≠ (c ⟨m + 1, hi⟩).1.isMu :=
        (hcstep ⟨m, by omega⟩).2
      have hne_eq : (c ⟨m + 1, hi⟩).1.isMu = !(c ⟨m, by omega⟩).1.isMu := by
        cases h1 : (c ⟨m, by omega⟩).1.isMu <;> cases h2 : (c ⟨m + 1, hi⟩).1.isMu <;>
          simp [h1, h2] at hne_mu ⊢
      rw [hne_eq, hm]
      by_cases he : Even m
      · have hnot : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
        simp [he, hnot]
      · have he' : Even (m + 1) := by rwa [Nat.even_add_one]
        simp [he, he']
  have hlast_eq : (c ⟨k, Nat.lt_succ_self k⟩).1.isMu = qstar.1.isMu := by
    by_contra hne_mu
    have hne_qs : c ⟨k, Nat.lt_succ_self k⟩ ≠ qstar := fun h => hne_mu (by rw [h])
    have hdep := hdep_qs (c ⟨k, Nat.lt_succ_self k⟩) (hcC _) (hcfix _) hne_qs
    let c' : Fin (k + 2) → SubformulaState φ := fun i =>
      if h : i.1 < k + 1 then c ⟨i.1, h⟩ else qstar
    have hchain : IsAltDepChain φ C q (k + 1) := by
      refine ⟨c', by simp [c', hc0], fun i => ?_, fun i => ?_, fun i => ?_⟩
      · dsimp [c']; split_ifs
        · exact hcC _
        · exact hqsC
      · dsimp [c']; split_ifs
        · exact hcfix _
        · exact hqsfix
      · rcases i with ⟨idx, hidx⟩
        by_cases hi : idx < k
        · have h0 : c' (⟨idx, hidx⟩ : Fin (k + 1)).castSucc =
              c (⟨idx, hi⟩ : Fin k).castSucc := by
            have hlt : idx < k + 1 := by omega
            simp only [c', Fin.castSucc_mk, hlt, ↓reduceDIte]
          have h1 : c' (⟨idx, hidx⟩ : Fin (k + 1)).succ =
              c (⟨idx, hi⟩ : Fin k).succ := by
            have hlt : idx + 1 < k + 1 := by omega
            simp only [c', Fin.succ_mk, hlt, ↓reduceDIte]
          rw [h0, h1]; exact hcstep ⟨idx, hi⟩
        · have hieq : idx = k := by omega
          subst hieq
          have h0 : c' (⟨k, hidx⟩ : Fin (k + 1)).castSucc = c ⟨k, Nat.lt_succ_self k⟩ := by
            simp only [c', Fin.castSucc_mk, Nat.lt_succ_self, ↓reduceDIte]
          have h1 : c' (⟨k, hidx⟩ : Fin (k + 1)).succ = qstar := by
            have hnot : ¬ k + 1 < k + 1 := by omega
            simp only [c', Fin.succ_mk, hnot, ↓reduceDIte]
          rw [h0, h1]; exact ⟨hdep, hne_mu⟩
    have hle : k + 1 ≤ k := le_csSup hbdd hchain
    omega
  have hl := hparity k (Nat.lt_succ_self k)
  rw [hlast_eq] at hl
  by_cases he : Even k
  · simp only [he, ↓reduceIte] at hl
    simp only [he, true_iff]
    exact hl.symm
  · simp only [he, ↓reduceIte] at hl
    simp only [he, false_iff]
    intro heq
    rw [heq] at hl
    cases qstar.1.isMu <;> simp at hl

/-- Maximum top-down depth of a fixpoint in an SCC `C`. -/
noncomputable def maxTopDownDepth {P : Type*} [DecidableEq P] (φ : MuFormula P)
    (C : Set (SubformulaState φ)) : ℕ :=
  sSup ({ d : ℕ | ∃ q ∈ C, q.1.isFixpoint = true ∧ d = topDownDepth φ C q } ∪ {0})

/-- Repaired top-down priority function for `encodeFormulaCompact` (Wilke 2000).
For every state `q` in a nontrivial SCC `C` (with unique maximal-size fixpoint `q*`):
- Let `topPrio = 2 * φ.alternationDepth + 1` if `q*.1.isMu`, else `2 * φ.alternationDepth`.
- Fixpoints `q ∈ C` receive `topPrio - topDownDepth φ C q`.
- Non-fixpoints `q ∈ C` receive `topPrio - maxTopDownDepth φ C`.
States in trivial SCCs receive priority `0`. -/
noncomputable def compactPriority {P : Type*} [DecidableEq P] (φ : MuFormula P)
    (q : SubformulaState φ) : ℕ := by
  classical
  let C := (encodeFormula φ).sccOf q
  exact if _hnt : ∃ a ∈ C, ∃ b ∈ C, (encodeFormula φ).transEdge a b then
    let qstar := Classical.choose (Set.exists_max_image C (fun u => u.1.size) (Set.toFinite C)
      ⟨q, (encodeFormula φ).mem_sccOf_self q⟩)
    let topPrio := if qstar.1.isMu = true then 2 * φ.alternationDepth + 1
      else 2 * φ.alternationDepth
    if q.1.isFixpoint = true then topPrio - topDownDepth φ C q
    else topPrio - maxTopDownDepth φ C
  else 0

/-- Repaired alternating tree automaton `encodeFormulaCompact φ` with the same states, initial
state, and transitions as `encodeFormula φ`, and top-down per-SCC priorities `compactPriority φ`.
-/
noncomputable def encodeFormulaCompact {P : Type*} [DecidableEq P] (φ : MuFormula P) :
    AlternatingTreeAutomaton P (SubformulaState φ) where
  init := (encodeFormula φ).init
  trans := (encodeFormula φ).trans
  priority := compactPriority φ

private theorem sccOf_eq_of_mem {P Q : Type*} {A : AlternatingTreeAutomaton P Q}
    {q₁ q₂ : Q} (h : q₂ ∈ A.sccOf q₁) : A.sccOf q₂ = A.sccOf q₁ := by
  ext x
  exact ⟨fun hx => A.sameSCC_trans h hx, fun hx => A.sameSCC_trans (A.sameSCC_symm h) hx⟩

private theorem sccOf_conn {P Q : Type*} {A : AlternatingTreeAutomaton P Q} {q : Q} :
    ∀ a ∈ A.sccOf q, ∀ b ∈ A.sccOf q,
      Relation.ReflTransGen (fun u v => A.transEdge u v ∧ u ∈ A.sccOf q ∧ v ∈ A.sccOf q) a b := by
  intro a ha b hb
  have hab : Relation.ReflTransGen A.transEdge a b := (A.sameSCC_trans (A.sameSCC_symm ha) hb).1
  have hgen : ∀ u, Relation.ReflTransGen A.transEdge u b → u ∈ A.sccOf q →
      Relation.ReflTransGen (fun x y => A.transEdge x y ∧ x ∈ A.sccOf q ∧ y ∈ A.sccOf q) u b := by
    intro u hru
    induction hru using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact .refl
    | head he htail ih =>
      rename_i x y
      intro hx
      have hy : y ∈ A.sccOf q :=
        ⟨ha.1.trans ((A.sameSCC_trans (A.sameSCC_symm ha) hx).1.tail he),
         htail.trans hb.2⟩
      exact Relation.ReflTransGen.head ⟨he, hx, hy⟩ (ih hy)
  exact hgen a hab ha

private theorem max_state_unique_in_scc {P : Type*} [DecidableEq P] {φ : MuFormula P}
    {C : Set (SubformulaState φ)}
    {q1 q2 : SubformulaState φ} (h1 : q1 ∈ C) (h2 : q2 ∈ C)
    (hall1 : ∀ u ∈ C, u.1 ∈ q1.1.subformulas)
    (hmax2 : ∀ u ∈ C, u.1.size ≤ q2.1.size) : q2 = q1 := by
  have hmem : q2.1 ∈ q1.1.subformulas := hall1 q2 h2
  have hle1 : q2.1.size ≤ q1.1.size := MuFormula.size_le_of_mem_subformulas hmem
  have hle2 : q1.1.size ≤ q2.1.size := hmax2 q1 h1
  by_contra hne
  have hlt := size_lt_of_mem_subformulas_ne hmem (fun h => hne (Subtype.ext h))
  omega

private theorem compactPriority_nontrivial_spec {P : Type*} [DecidableEq P] {φ : MuFormula P}
    (hnf : φ.NormalForm) {q₀ : SubformulaState φ}
    (hnt : ∃ a ∈ (encodeFormula φ).sccOf q₀, ∃ b ∈ (encodeFormula φ).sccOf q₀,
      (encodeFormula φ).transEdge a b) :
    ∃ qstar ∈ (encodeFormula φ).sccOf q₀,
      qstar.1.isFixpoint = true ∧
      (∀ u ∈ (encodeFormula φ).sccOf q₀, u.1 ∈ qstar.1.subformulas) ∧
      (∀ u ∈ (encodeFormula φ).sccOf q₀, u.1.isFixpoint = true → u ≠ qstar → DepLt φ u qstar) ∧
      let C := (encodeFormula φ).sccOf q₀
      let topPrio := if qstar.1.isMu = true then 2 * φ.alternationDepth + 1
        else 2 * φ.alternationDepth
      maxTopDownDepth φ C + 1 ≤ φ.alternationDepth ∧
      (∀ u ∈ C, compactPriority φ u =
        if u.1.isFixpoint = true then topPrio - topDownDepth φ C u
        else topPrio - maxTopDownDepth φ C) := by
  classical
  set C := (encodeFormula φ).sccOf q₀
  obtain ⟨qstar, hqsC, hqsfix, hall, hdep⟩ :=
    exists_max_fixpoint_of_scc_set hnf ⟨q₀, (encodeFormula φ).mem_sccOf_self q₀⟩ sccOf_conn hnt
  have hmax_le : maxTopDownDepth φ C + 1 ≤ φ.alternationDepth := by
    have hpos : 1 ≤ φ.alternationDepth :=
      (Nat.succ_le_of_lt (MuFormula.alternationDepth_pos_of_isFixpoint hqsfix)).trans
        (MuFormula.alternationDepth_le_of_mem_subformulas qstar.2)
    have hle : maxTopDownDepth φ C ≤ φ.alternationDepth - 1 := by
      refine csSup_le (Set.nonempty_of_mem (Or.inr rfl)) ?_
      rintro d (⟨u, huC, hufix, rfl⟩ | rfl)
      · have := topDownDepth_lt_alternationDepth hnf huC hufix; omega
      · exact Nat.zero_le _
    omega
  refine ⟨qstar, hqsC, hqsfix, hall, hdep, hmax_le, ?_⟩
  intro u huC
  have hCu : (encodeFormula φ).sccOf u = C := sccOf_eq_of_mem huC
  simp only [compactPriority, hCu, hnt, ↓reduceDIte]
  set qchoose := Classical.choose (Set.exists_max_image C (fun w => w.1.size) (Set.toFinite C)
    ⟨u, hCu ▸ (encodeFormula φ).mem_sccOf_self u⟩)
  have hchoose_spec := Classical.choose_spec (Set.exists_max_image C (fun w => w.1.size)
    (Set.toFinite C) ⟨u, hCu ▸ (encodeFormula φ).mem_sccOf_self u⟩)
  have hqeq : qchoose = qstar :=
    max_state_unique_in_scc hqsC hchoose_spec.1 hall hchoose_spec.2
  rw [hqeq]

/-- **Repaired nontrivial index bound** (`main.tex:521`, Wilke 2000):
Under `encodeFormulaCompact`, every nontrivial SCC uses at most `α(φ)` distinct priorities. -/
theorem indexNontrivial_encodeFormulaCompact_le {P : Type*} [DecidableEq P]
    {φ : MuFormula P} (hnf : φ.NormalForm) :
    (encodeFormulaCompact φ).indexNontrivial ≤ φ.alternationDepth := by
  refine csSup_le (Set.nonempty_of_mem (Or.inr rfl)) ?_
  rintro n (⟨q, hcyc, rfl⟩ | rfl)
  · have hnt : ∃ a ∈ (encodeFormula φ).sccOf q, ∃ b ∈ (encodeFormula φ).sccOf q,
        (encodeFormula φ).transEdge a b := by
      obtain ⟨b, hab, hbq⟩ := Relation.TransGen.head'_iff.mp hcyc
      have hbC : b ∈ (encodeFormula φ).sccOf q := ⟨Relation.ReflTransGen.single hab, hbq⟩
      exact ⟨q, (encodeFormula φ).mem_sccOf_self q, b, hbC, hab⟩
    obtain ⟨qstar, _, _, _, _, hmax_le, hprio_eq⟩ := compactPriority_nontrivial_spec hnf hnt
    set C := (encodeFormula φ).sccOf q
    set topPrio := if qstar.1.isMu = true then 2 * φ.alternationDepth + 1
      else 2 * φ.alternationDepth
    have htop_ge : maxTopDownDepth φ C ≤ topPrio := by
      dsimp only [topPrio]; split_ifs <;> omega
    have hsub : (encodeFormulaCompact φ).priority '' C ⊆
        ↑(Finset.Icc (topPrio - maxTopDownDepth φ C) topPrio) := by
      rintro _ ⟨u, huC, rfl⟩
      change compactPriority φ u ∈ _
      rw [hprio_eq u huC]
      simp only [Finset.coe_Icc, Set.mem_Icc]
      split_ifs with hufix
      · have hbdd : BddAbove ({ d : ℕ | ∃ w ∈ C, w.1.isFixpoint = true ∧
            d = topDownDepth φ C w } ∪ {0}) :=
          ⟨φ.alternationDepth, by
            rintro d (⟨w, hwC, hwfix, rfl⟩ | rfl)
            · exact Nat.le_of_succ_le (topDownDepth_lt_alternationDepth hnf hwC hwfix)
            · exact Nat.zero_le _⟩
        have hle : topDownDepth φ C u ≤ maxTopDownDepth φ C :=
          le_csSup hbdd (Or.inl ⟨u, huC, hufix, rfl⟩)
        exact ⟨Nat.sub_le_sub_left hle topPrio, Nat.sub_le _ _⟩
      · exact ⟨le_rfl, Nat.sub_le _ _⟩
    have hcard : (Finset.Icc (topPrio - maxTopDownDepth φ C) topPrio).card ≤
        φ.alternationDepth := by
      rw [Nat.card_Icc]; omega
    calc
      (encodeFormulaCompact φ).prioCount ((encodeFormulaCompact φ).sccOf q)
          = ((encodeFormulaCompact φ).priority '' C).ncard := rfl
      _ ≤ (↑(Finset.Icc (topPrio - maxTopDownDepth φ C) topPrio) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Icc (topPrio - maxTopDownDepth φ C) topPrio).card := Set.ncard_coe_finset _
      _ ≤ φ.alternationDepth := hcard
  · exact Nat.zero_le _

/-- **Repaired total index bound** (`main.tex:521`, Wilke 2000):
Under `encodeFormulaCompact`, every SCC (trivial or nontrivial) uses at most `max 1 α(φ)` distinct
priorities. -/
theorem index_encodeFormulaCompact_le {P : Type*} [DecidableEq P]
    {φ : MuFormula P} (hnf : φ.NormalForm) :
    (encodeFormulaCompact φ).index ≤ max 1 φ.alternationDepth := by
  refine AlternatingTreeAutomaton.index_le_of_forall _ fun q => ?_
  by_cases hnt : ∃ a ∈ (encodeFormula φ).sccOf q, ∃ b ∈ (encodeFormula φ).sccOf q,
      (encodeFormula φ).transEdge a b
  · obtain ⟨a, haC, b, hbC, hab⟩ := hnt
    have hcyc : Relation.TransGen (encodeFormulaCompact φ).transEdge q q :=
      reflTransGen_trans_transGen haC.1 (Relation.TransGen.head' hab hbC.2)
    have hfin : ({ n : ℕ | ∃ u : SubformulaState φ,
        Relation.TransGen (encodeFormulaCompact φ).transEdge u u ∧
        n = (encodeFormulaCompact φ).prioCount ((encodeFormulaCompact φ).sccOf u) } ∪
        {0}).Finite := by
      refine Set.Finite.union ?_ (Set.finite_singleton 0)
      exact (Set.finite_range fun u : SubformulaState φ =>
        (encodeFormulaCompact φ).prioCount ((encodeFormulaCompact φ).sccOf u)).subset (by
        rintro n ⟨u, _, rfl⟩; exact ⟨u, rfl⟩)
    have hle : (encodeFormulaCompact φ).prioCount ((encodeFormulaCompact φ).sccOf q) ≤
        (encodeFormulaCompact φ).indexNontrivial :=
      le_csSup hfin.bddAbove (Or.inl ⟨q, hcyc, rfl⟩)
    exact (hle.trans (indexNontrivial_encodeFormulaCompact_le hnf)).trans (le_max_right _ _)
  · have hsing : (encodeFormulaCompact φ).sccOf q = {q} := by
      ext u
      constructor
      · intro hu
        change (encodeFormula φ).SameSCC q u at hu
        by_contra hne
        obtain ⟨b, hqb, hbu⟩ := Relation.ReflTransGen.cases_head hu.1 |>.resolve_left (Ne.symm hne)
        have hbC : b ∈ (encodeFormula φ).sccOf q :=
          ⟨Relation.ReflTransGen.single hqb, hbu.trans hu.2⟩
        exact hnt ⟨q, (encodeFormula φ).mem_sccOf_self q, b, hbC, hqb⟩
      · rintro rfl; exact (encodeFormulaCompact φ).mem_sccOf_self u
    change ((encodeFormulaCompact φ).priority '' (encodeFormulaCompact φ).sccOf q).ncard ≤ _
    rw [hsing, Set.image_singleton, Set.ncard_singleton]
    exact le_max_left _ _

/-- **Language equivalence of the repaired compact automaton** (`main.tex:521`, Wilke 2000):
`encodeFormulaCompact φ` accepts the exact same pointed transition systems as `encodeFormula φ`. -/
theorem encodeFormulaCompact_language_eq {P : Type*} [DecidableEq P]
    {φ : MuFormula P} (hnf : φ.NormalForm) (S : Type*) :
    (encodeFormulaCompact φ).language S = (encodeFormula φ).language S := by
  ext ⟨K, s⟩
  simp only [AlternatingTreeAutomaton.mem_language_iff, AlternatingTreeAutomaton.accepts_iff]
  let G := (encodeFormula φ).acceptanceGame K
  let Gc := (encodeFormulaCompact φ).acceptanceGame K
  have hprio_bdd : ∀ v, G.priority v ≤ φ.alternationDepth :=
    fun v => encodeFormula_priority_bdd φ v.1
  have hprioc_bdd : ∀ v, Gc.priority v ≤ 2 * φ.alternationDepth + 1 := by
    intro v
    change compactPriority φ v.1 ≤ _
    dsimp only [compactPriority]
    split_ifs <;> omega
  have hinf_iff : ∀ (seq : ωSequence (SubformulaState φ × S)),
      (∀ i, G.arena.edge (seq i) (seq (i + 1))) →
      (seq ∈ MaxParityWin Gc.priority ↔ seq ∈ MaxParityWin G.priority) := by
    intro seq hstep
    have hstepQ : ∀ i, (encodeFormula φ).transEdge (seq i).1 (seq (i + 1)).1 := fun i => by
      have he := hstep i
      change (encodeFormula φ).acceptanceEdge K (seq i) (seq (i + 1)) at he
      rcases (encodeFormula_acceptanceEdge_iff φ K _ _ _ _).mp he with ⟨_, hm, _⟩ | ⟨_, hm, _⟩
      · exact hm
      · exact hm
    have hreachQ : ∀ a b, a ≤ b →
        Relation.ReflTransGen (encodeFormula φ).transEdge (seq a).1 (seq b).1 := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact .refl
      | succ k ihk => exact (ihk (by omega)).tail (hstepQ (a + k))
    let InfQ : Set (SubformulaState φ) := { q | ∃ᶠ i in atTop, (seq i).1 = q }
    have hInf_ne : InfQ.Nonempty := by
      have hfin : (Set.univ : Set (SubformulaState φ)).Finite := Set.finite_univ
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hall_ev : ∀ q : SubformulaState φ, ∀ᶠ i in atTop, (seq i).1 ≠ q := by
        intro q
        have hq : q ∉ InfQ := by rw [hempty]; exact Set.notMem_empty q
        simpa only [InfQ, Set.mem_ofPred_eq, Filter.not_frequently] using hq
      have hall_fin : ∀ᶠ i in atTop, ∀ q : SubformulaState φ, (seq i).1 ≠ q :=
        Filter.eventually_all.mpr hall_ev
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall_fin
      exact hN N le_rfl (seq N).1 rfl
    have hev_in_Inf : ∀ᶠ i in atTop, (seq i).1 ∈ InfQ := by
      have hfin : ∀ q : SubformulaState φ, q ∉ InfQ → ∀ᶠ i in atTop, (seq i).1 ≠ q := by
        intro q hq
        simpa only [InfQ, Set.mem_ofPred_eq, Filter.not_frequently] using hq
      have hall : ∀ᶠ i in atTop, ∀ q : SubformulaState φ, q ∉ InfQ → (seq i).1 ≠ q :=
        Filter.eventually_all.mpr fun q => by
          by_cases hq : q ∈ InfQ
          · exact Filter.Eventually.of_forall fun _ h => absurd hq h
          · exact (hfin q hq).mono fun _ h _ => h
      exact hall.mono fun i hi => by
        by_contra hnot; exact hi (seq i).1 hnot rfl
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_in_Inf
    have hconn_Inf : ∀ a ∈ InfQ, ∀ b ∈ InfQ,
        Relation.ReflTransGen
          (fun u v => (encodeFormula φ).transEdge u v ∧ u ∈ InfQ ∧ v ∈ InfQ) a b := by
      intro a ha b hb
      obtain ⟨i, hiN, hia⟩ := Filter.frequently_atTop.mp ha N
      obtain ⟨j, hij, hjb⟩ := Filter.frequently_atTop.mp hb i
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      have hwalk : ∀ k, Relation.ReflTransGen
          (fun u v => (encodeFormula φ).transEdge u v ∧ u ∈ InfQ ∧ v ∈ InfQ)
          (seq i).1 (seq (i + k)).1 := by
        intro k
        induction k with
        | zero => exact .refl
        | succ m ihm =>
          exact ihm.tail ⟨hstepQ (i + m), hN (i + m) (by omega), hN (i + m + 1) (by omega)⟩
      have hgoal := hwalk d
      rwa [hia, hjb] at hgoal
    have hcyc_Inf : ∃ a ∈ InfQ, ∃ b ∈ InfQ, (encodeFormula φ).transEdge a b :=
      ⟨(seq N).1, hN N le_rfl, (seq (N + 1)).1, hN (N + 1) (by omega), hstepQ N⟩
    obtain ⟨qmax, hqmInf, hqmfix, hall_Inf, hdep_Inf⟩ :=
      exists_max_fixpoint_of_scc_set hnf hInf_ne hconn_Inf hcyc_Inf
    have hInf_sub_scc : InfQ ⊆ (encodeFormula φ).sccOf qmax := fun u hu =>
      ⟨reflTransGen_mono (fun _ _ h => h.1) (hconn_Inf qmax hqmInf u hu),
       reflTransGen_mono (fun _ _ h => h.1) (hconn_Inf u hu qmax hqmInf)⟩
    have hnt_qm : ∃ a ∈ (encodeFormula φ).sccOf qmax, ∃ b ∈ (encodeFormula φ).sccOf qmax,
        (encodeFormula φ).transEdge a b := by
      obtain ⟨a, ha, b, hb, hab⟩ := hcyc_Inf
      exact ⟨a, hInf_sub_scc ha, b, hInf_sub_scc hb, hab⟩
    obtain ⟨qstar, hqsC, hqsfix, _, hdep_qs, hmax_le, hprio_eq⟩ :=
      compactPriority_nontrivial_spec hnf hnt_qm
    set C := (encodeFormula φ).sccOf qmax
    set topPrio := if qstar.1.isMu = true then 2 * φ.alternationDepth + 1
      else 2 * φ.alternationDepth
    have hqm_le_G : ∀ u ∈ InfQ, formulaPriority u.1 ≤ formulaPriority qmax.1 := by
      intro u hu
      have hru_qm : Relation.ReflTransGen (encodeFormula qmax.1).transEdge
          ⟨u.1, hall_Inf u hu⟩ ⟨qmax.1, MuFormula.self_mem_subformulas qmax.1⟩ := by
        have hpath := hconn_Inf u hu qmax hqmInf
        have hgen : ∀ a, Relation.ReflTransGen
            (fun x y => (encodeFormula φ).transEdge x y ∧ x ∈ InfQ ∧ y ∈ InfQ) a qmax →
            ∀ ha : a ∈ InfQ, Relation.ReflTransGen (encodeFormula qmax.1).transEdge
              ⟨a.1, hall_Inf a ha⟩ ⟨qmax.1, MuFormula.self_mem_subformulas qmax.1⟩ := by
          intro a hra
          induction hra using Relation.ReflTransGen.head_induction_on with
          | refl => intro _; exact .refl
          | head hst _ ih =>
            intro ha
            exact Relation.ReflTransGen.head
              (edge_within_subformula hnf qmax.2 (hall_Inf _ hst.2.1) (hall_Inf _ hst.2.2) hst.1)
              (ih hst.2.2)
        exact hgen u hpath hu
      have hnf_qm : qmax.1.NormalForm := hnf.of_mem_subformulas qmax.2
      rcases hq : qmax.1 with _ | _ | _ | _ | _ | _ | _ | _ | ⟨p, ψ⟩ | ⟨p, ψ⟩
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · have hru' : Relation.ReflTransGen (encodeFormula (.mu p ψ)).transEdge
            ⟨u.1, hq ▸ hall_Inf u hu⟩ ⟨.mu p ψ, MuFormula.self_mem_subformulas _⟩ := by
          rcases qmax with ⟨qm₀, hqm₀⟩; simp only at hq; subst hq; exact hru_qm
        exact formulaPriority_le_of_reaches_mu (hq ▸ hnf_qm) ⟨u.1, hq ▸ hall_Inf u hu⟩ hru'
      · have hru' : Relation.ReflTransGen (encodeFormula (.nu p ψ)).transEdge
            ⟨u.1, hq ▸ hall_Inf u hu⟩ ⟨.nu p ψ, MuFormula.self_mem_subformulas _⟩ := by
          rcases qmax with ⟨qm₀, hqm₀⟩; simp only at hq; subst hq; exact hru_qm
        exact formulaPriority_le_of_reaches_nu (hq ▸ hnf_qm) ⟨u.1, hq ▸ hall_Inf u hu⟩ hru'
    have hqm_le_Gc : ∀ u ∈ InfQ, compactPriority φ u ≤ compactPriority φ qmax := by
      intro u hu
      rw [hprio_eq u (hInf_sub_scc hu), hprio_eq qmax ((encodeFormula φ).mem_sccOf_self qmax)]
      simp only [hqmfix, ↓reduceIte]
      split_ifs with hufix
      · by_cases huq : u = qmax
        · rw [huq]
        · exact Nat.sub_le_sub_left
            (topDownDepth_le_of_depLt hnf (hInf_sub_scc hu) ((encodeFormula φ).mem_sccOf_self qmax)
              (hdep_Inf u hu hufix huq)) topPrio
      · have hbdd : BddAbove ({ d : ℕ | ∃ w ∈ C, w.1.isFixpoint = true ∧
            d = topDownDepth φ C w } ∪ {0}) :=
          ⟨φ.alternationDepth, by
            rintro d (⟨w, hwC, hwfix, rfl⟩ | rfl)
            · exact Nat.le_of_succ_le (topDownDepth_lt_alternationDepth hnf hwC hwfix)
            · exact Nat.zero_le _⟩
        have hle : topDownDepth φ C qmax ≤ maxTopDownDepth φ C :=
          le_csSup hbdd (Or.inl ⟨qmax, (encodeFormula φ).mem_sccOf_self qmax, hqmfix, rfl⟩)
        exact Nat.sub_le_sub_left hle topPrio
    have heven_G : Even (formulaPriority qmax.1) ↔ qmax.1.isNu = true := by
      rcases hq : qmax.1 with _ | _ | _ | _ | _ | _ | _ | _ | ⟨p, ψ⟩ | ⟨p, ψ⟩
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp [hq] at hqmfix
      · simp only [MuFormula.isNu_mu, Bool.false_eq_true, iff_false]
        exact Nat.not_even_iff_odd.mpr (odd_formulaPriority_mu p ψ)
      · simp only [MuFormula.isNu_nu, iff_true]
        exact even_formulaPriority_nu p ψ
    have heven_Gc : Even (compactPriority φ qmax) ↔ qmax.1.isNu = true := by
      rw [hprio_eq qmax ((encodeFormula φ).mem_sccOf_self qmax)]
      simp only [hqmfix, ↓reduceIte]
      have hd_le : topDownDepth φ C qmax ≤ topPrio := by
        have hlt : topDownDepth φ C qmax + 1 ≤ φ.alternationDepth :=
          topDownDepth_lt_alternationDepth hnf ((encodeFormula φ).mem_sccOf_self qmax) hqmfix
        dsimp only [topPrio]; split_ifs <;> omega
      have hev_td := even_topDownDepth_iff hnf hqsC hqsfix hdep_qs
        ((encodeFormula φ).mem_sccOf_self qmax) hqmfix
      have hqm_nu_iff : qmax.1.isNu = true ↔ qmax.1.isMu = false := by
        rcases hq : qmax.1 with _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;>
          simp [hq] at hqmfix ⊢
      rw [Nat.even_sub hd_le, hqm_nu_iff]
      dsimp only [topPrio]
      cases hqs_mu : qstar.1.isMu <;> cases hqm_mu : qmax.1.isMu
      · simp only [Bool.false_eq_true, ↓reduceIte, iff_true]
        exact ⟨fun _ => hev_td.mpr (by rw [hqm_mu, hqs_mu]), fun _ => even_two_mul _⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, iff_false]
        intro hiff
        have hev_d := hiff.mp (even_two_mul _)
        have := hev_td.mp hev_d
        rw [hqm_mu, hqs_mu] at this; cases this
      · simp only [↓reduceIte, iff_true]
        have hnot_top : ¬ Even (2 * φ.alternationDepth + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr (even_two_mul _)
        have hnot_d : ¬ Even (topDownDepth φ C qmax) := fun h => by
          have := hev_td.mp h; rw [hqm_mu, hqs_mu] at this; cases this
        exact ⟨fun h => absurd h hnot_top, fun h => absurd h hnot_d⟩
      · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
        intro hiff
        have hnot_top : ¬ Even (2 * φ.alternationDepth + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr (even_two_mul _)
        exact hnot_top (hiff.mpr (hev_td.mpr (by rw [hqm_mu, hqs_mu])))
    have hwin_G : seq ∈ MaxParityWin G.priority ↔ qmax.1.isNu = true := by
      by_cases hnu : qmax.1.isNu = true
      · simp only [hnu, iff_true]
        exact (mem_maxParityWin_iff_of_bdd hprio_bdd seq).mpr
          ⟨formulaPriority qmax.1, heven_G.mpr hnu,
           hqmInf.mono fun i hi => by change formulaPriority (seq i).1.1 = _; rw [hi],
           hev_in_Inf.mono fun i hi => hqm_le_G (seq i).1 hi⟩
      · simp only [Bool.eq_false_iff.mpr hnu, Bool.false_eq_true, iff_false]
        exact (not_mem_maxParityWin_iff_of_bdd hprio_bdd seq).mpr
          ⟨formulaPriority qmax.1, Nat.not_even_iff_odd.mp (fun h => hnu (heven_G.mp h)),
           hqmInf.mono fun i hi => by change formulaPriority (seq i).1.1 = _; rw [hi],
           hev_in_Inf.mono fun i hi => hqm_le_G (seq i).1 hi⟩
    have hwin_Gc : seq ∈ MaxParityWin Gc.priority ↔ qmax.1.isNu = true := by
      by_cases hnu : qmax.1.isNu = true
      · simp only [hnu, iff_true]
        exact (mem_maxParityWin_iff_of_bdd hprioc_bdd seq).mpr
          ⟨compactPriority φ qmax, heven_Gc.mpr hnu,
           hqmInf.mono fun i hi => by change compactPriority φ (seq i).1 = _; rw [hi],
           hev_in_Inf.mono fun i hi => hqm_le_Gc (seq i).1 hi⟩
      · simp only [Bool.eq_false_iff.mpr hnu, Bool.false_eq_true, iff_false]
        exact (not_mem_maxParityWin_iff_of_bdd hprioc_bdd seq).mpr
          ⟨compactPriority φ qmax, Nat.not_even_iff_odd.mp (fun h => hnu (heven_Gc.mp h)),
           hqmInf.mono fun i hi => by change compactPriority φ (seq i).1 = _; rw [hi],
           hev_in_Inf.mono fun i hi => hqm_le_Gc (seq i).1 hi⟩
    exact hwin_Gc.trans hwin_G.symm
  constructor
  · rintro ⟨f, hfS, hfW⟩
    refine ⟨f, hfS, fun π hst hc => ?_⟩
    cases π with
    | finite verts hne hstep hdead => exact hfW (Play.finite verts hne hstep hdead) hst hc
    | infinite seq hstep =>
      exact (hinf_iff seq hstep).mp (hfW (Play.infinite seq hstep) hst hc)
  · rintro ⟨f, hfS, hfW⟩
    refine ⟨f, hfS, fun π hst hc => ?_⟩
    cases π with
    | finite verts hne hstep hdead => exact hfW (Play.finite verts hne hstep hdead) hst hc
    | infinite seq hstep =>
      exact (hinf_iff seq hstep).mpr (hfW (Play.infinite seq hstep) hst hc)

end Papers.arxiv_1602_00912
