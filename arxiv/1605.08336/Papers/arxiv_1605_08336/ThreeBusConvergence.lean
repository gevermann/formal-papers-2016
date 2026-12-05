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

public import Papers.arxiv_1605_08336.ThreeBusModel

/-!
# Three-Bus AC Factor Graph: Finite-Time Canonical BP Convergence

This module proves finite-time stabilization and exact WLS convergence of canonical
information-form Gaussian belief propagation on the loopy 3-bus AC factor graph of Section IV
(`arXiv:1605.08336v1`, `smartgrid.tex:295–500`), without any oracle mean or positive-variance
assumptions:

* `threeBusInit`: Section IV Steps 1–8 canonical initialization.
* `threeBus_infoBp_isFixedPoint`: finite-time stabilization for all `k ≥ 6` from any
  initialization `init`, with strictly positive marginal precisions at all 6 variables.
* `threeBus_infoBp_exact_wls`, `threeBus_infoBp_isMinOn_wls`: exact WLS normal equations and
  global minimization for `k ≥ 6` from any initialization `init`.
* `threeBus_infoBp_exact_wls_of_threeBusInit`: exact WLS convergence in `k ≥ 3` synchronous inner
  steps starting from `threeBusInit`.
* `threeBus_infoBp_exact_wls_ofNonlinearModel`: exactness stated directly on
  `LinearGaussianFactorGraph.ofNonlinearModel (threeBusMeas p)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_1605_08336

open scoped BigOperators
open Matrix

/-! ### 1. Section IV Steps 1–8 Canonical Initialization -/

/-- Section IV Steps 1–8 canonical Gaussian BP initialization at operating point `(θ, V)`:
local factors `0..3` send their direct/slack residual messages, indirect factors `4, 5` start
uninformative, variables forward local factor messages along remaining edges, and `.inr 1, .inr 2`
start uninformative (`ξ_{V₂} → ∞`, `ξ_{V₃} → ∞`) before the green initialization factor `f_{r_{V₂}}`
is removed after step 8. -/
def threeBusInit (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    InfoBPMessages ThreeBusVar ThreeBusFactor where
  varToFactor m a :=
    match m, a with
    | .inl 0, 4 => { prec := p.v_θ₁⁻¹, info := 0 }
    | .inr 0, 4 => { prec := p.v_V₁⁻¹, info := (p.z_V₁ - V 0) / p.v_V₁ }
    | .inl 1, 4 => { prec := p.v_θ₂⁻¹, info := (p.z_θ₂ - θ 1) / p.v_θ₂ }
    | .inl 1, 5 => { prec := p.v_θ₂⁻¹, info := (p.z_θ₂ - θ 1) / p.v_θ₂ }
    | .inl 2, 5 => { prec := p.v_θ₃⁻¹, info := (p.z_θ₃ - θ 2) / p.v_θ₃ }
    | _, _ => InfoGaussianMsg.uninformative
  factorToVar a _ :=
    match a with
    | 0 => { prec := p.v_θ₁⁻¹, info := 0 }
    | 1 => { prec := p.v_V₁⁻¹, info := (p.z_V₁ - V 0) / p.v_V₁ }
    | 2 => { prec := p.v_θ₂⁻¹, info := (p.z_θ₂ - θ 1) / p.v_θ₂ }
    | 3 => { prec := p.v_θ₃⁻¹, info := (p.z_θ₃ - θ 2) / p.v_θ₃ }
    | 4 => InfoGaussianMsg.uninformative
    | 5 => InfoGaussianMsg.uninformative

private lemma threeBus_varNeighbors_inl_zero (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).varNeighbors (.inl 0) = {0, 4} := by
  ext a; fin_cases a <;> dsimp <;> simp

private lemma threeBus_varNeighbors_inr_zero (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).varNeighbors (.inr 0) = {1, 4} := by
  ext a; fin_cases a <;> dsimp <;> simp

private lemma threeBus_varNeighbors_inl_two (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).varNeighbors (.inl 2) = {3, 5} := by
  ext a; fin_cases a <;> dsimp <;> simp

private lemma threeBus_varNeighbors_inr_one (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).varNeighbors (.inr 1) = {4, 5} := by
  ext a; fin_cases a <;> dsimp <;> simp

private lemma threeBus_factorNeighbors_zero (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).factorNeighbors 0 = {.inl 0} := by
  ext m; rcases m with i | i <;> fin_cases i <;> dsimp <;> simp

private lemma threeBus_factorNeighbors_one (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).factorNeighbors 1 = {.inr 0} := by
  ext m; rcases m with i | i <;> fin_cases i <;> dsimp <;> simp

private lemma threeBus_factorNeighbors_two (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).factorNeighbors 2 = {.inl 1} := by
  ext m; rcases m with i | i <;> fin_cases i <;> dsimp <;> simp

private lemma threeBus_factorNeighbors_three (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).factorNeighbors 3 = {.inl 2} := by
  ext m; rcases m with i | i <;> fin_cases i <;> dsimp <;> simp

private lemma infoBpIterate_shift {V F : Type*} [Fintype V] [DecidableEq V]
    [Fintype F] [DecidableEq F] (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (init : InfoBPMessages V F) (n : ℕ) :
    infoBpIterate FG init (n + 1) = infoBpIterate FG (infoBpStep FG init) n := by
  induction n with
  | zero => simp [infoBpIterate_succ, infoBpIterate_zero]
  | succ n ih => rw [infoBpIterate_succ, ih, ← infoBpIterate_succ]

private lemma infoBpIterate_add {V F : Type*} [Fintype V] [DecidableEq V]
    [Fintype F] [DecidableEq F] (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (init : InfoBPMessages V F) (m n : ℕ) :
    infoBpIterate FG init (m + n) = infoBpIterate FG (infoBpIterate FG init m) n := by
  induction n with
  | zero => simp [infoBpIterate_zero]
  | succ n ih => rw [← add_assoc, infoBpIterate_succ, ih, infoBpIterate_succ]

private lemma infoBpIterate_succ_eq_step {V F : Type*} [Fintype V] [DecidableEq V]
    [Fintype F] [DecidableEq F] (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (init : InfoBPMessages V F) (k' : ℕ) :
    infoBpIterate FG init k'.succ = infoBpStep FG (infoBpIterate FG init k') := by
  rw [Nat.succ_eq_add_one, infoBpIterate_succ]

/-! ### 2. Six-Stage Stabilization of `threeBusFactorGraph` -/

private lemma threeBus_infoBp_stage1 (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (init₁ init₂ : InfoBPMessages ThreeBusVar ThreeBusFactor) {k : ℕ} (hk : 1 ≤ k) :
    let FG := threeBusFactorGraph p θ V
    let M₁ := infoBpIterate FG init₁ k
    let M₂ := infoBpIterate FG init₂ k
    M₁.factorToVar 0 (.inl 0) = M₂.factorToVar 0 (.inl 0) ∧
      0 < (M₁.factorToVar 0 (.inl 0)).prec ∧
    M₁.factorToVar 1 (.inr 0) = M₂.factorToVar 1 (.inr 0) ∧
      0 < (M₁.factorToVar 1 (.inr 0)).prec ∧
    M₁.factorToVar 2 (.inl 1) = M₂.factorToVar 2 (.inl 1) ∧
      0 < (M₁.factorToVar 2 (.inl 1)).prec ∧
    M₁.factorToVar 3 (.inl 2) = M₂.factorToVar 3 (.inl 2) ∧
      0 < (M₁.factorToVar 3 (.inl 2)).prec ∧
    M₁.varToFactor (.inr 2) 5 = InfoGaussianMsg.uninformative := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro FG M₁ M₂
  have hfn0 : (FG.factorNeighbors 0).erase (.inl 0) = ∅ := by
    rw [threeBus_factorNeighbors_zero]; simp
  have hfn1 : (FG.factorNeighbors 1).erase (.inr 0) = ∅ := by
    rw [threeBus_factorNeighbors_one]; simp
  have hfn2 : (FG.factorNeighbors 2).erase (.inl 1) = ∅ := by
    rw [threeBus_factorNeighbors_two]; simp
  have hfn3 : (FG.factorNeighbors 3).erase (.inl 2) = ∅ := by
    rw [threeBus_factorNeighbors_three]; simp
  have hvn5 : (FG.varNeighbors (.inr 2)).erase 5 = ∅ := by
    rw [threeBusFactorGraph_varNeighbors_inr_two]; simp
  have hcongr : ∀ a m, (FG.factorNeighbors a).erase m = ∅ →
      infoFactorToVarUpdate FG (infoBpIterate FG init₁ k').varToFactor a m =
        infoFactorToVarUpdate FG (infoBpIterate FG init₂ k').varToFactor a m :=
    fun a m her ↦ infoFactorToVarUpdate_congr FG fun _ hb ↦ by
      rw [her] at hb; exact absurd hb (Finset.notMem_empty _)
  have hpos_of_empty : ∀ a m, FG.J a m ≠ 0 → (FG.factorNeighbors a).erase m = ∅ →
      0 < (infoFactorToVarUpdate FG (infoBpIterate FG init₁ k').varToFactor a m).prec :=
    fun a m hJa her ↦ (infoFactorToVarUpdate_prec_pos_iff FG _ a m).mpr
      ⟨hJa, fun _ hb ↦ by rw [her] at hb; exact absurd hb (Finset.notMem_empty _)⟩
  dsimp only [M₁, M₂]
  simp only [infoBpIterate_succ_eq_step, infoBpStep_factorToVar, infoBpStep_varToFactor]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcongr 0 (.inl 0) hfn0
  · exact hpos_of_empty 0 (.inl 0) (by simp [FG]) hfn0
  · exact hcongr 1 (.inr 0) hfn1
  · exact hpos_of_empty 1 (.inr 0) (by simp [FG]) hfn1
  · exact hcongr 2 (.inl 1) hfn2
  · exact hpos_of_empty 2 (.inl 1) (by simp [FG]) hfn2
  · exact hcongr 3 (.inl 2) hfn3
  · exact hpos_of_empty 3 (.inl 2) (by simp [FG]) hfn3
  · ext <;> simp [infoVarToFactorUpdate_prec, infoVarToFactorUpdate_info, hvn5]

private lemma threeBus_infoBp_stage2 (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hV₂₃ : threeBusJacobian p θ V 5 (.inr 2) ≠ 0)
    (init₁ init₂ : InfoBPMessages ThreeBusVar ThreeBusFactor) {k : ℕ} (hk : 2 ≤ k) :
    let FG := threeBusFactorGraph p θ V
    let M₁ := infoBpIterate FG init₁ k
    let M₂ := infoBpIterate FG init₂ k
    M₁.varToFactor (.inl 0) 4 = M₂.varToFactor (.inl 0) 4 ∧
      0 < (M₁.varToFactor (.inl 0) 4).prec ∧
    M₁.varToFactor (.inr 0) 4 = M₂.varToFactor (.inr 0) 4 ∧
      0 < (M₁.varToFactor (.inr 0) 4).prec ∧
    M₁.varToFactor (.inl 2) 5 = M₂.varToFactor (.inl 2) 5 ∧
      0 < (M₁.varToFactor (.inl 2) 5).prec ∧
    M₁.factorToVar 5 (.inl 1) = InfoGaussianMsg.uninformative ∧
    M₁.factorToVar 5 (.inl 2) = InfoGaussianMsg.uninformative ∧
    M₁.factorToVar 5 (.inr 1) = InfoGaussianMsg.uninformative := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hk' : 1 ≤ k' := by omega
  obtain ⟨hf0, hp0, hf1, hp1, _, _, hf3, hp3, hv5⟩ :=
    threeBus_infoBp_stage1 p θ V init₁ init₂ hk'
  intro FG M₁ M₂
  have hv04 : (FG.varNeighbors (.inl 0)).erase 4 = {0} := by
    rw [threeBus_varNeighbors_inl_zero]; decide
  have hv04_r : (FG.varNeighbors (.inr 0)).erase 4 = {1} := by
    rw [threeBus_varNeighbors_inr_zero]; decide
  have hv25 : (FG.varNeighbors (.inl 2)).erase 5 = {3} := by
    rw [threeBus_varNeighbors_inl_two]; decide
  have huninf : ∀ m : ThreeBusVar, m ≠ .inr 2 →
      infoFactorToVarUpdate FG (infoBpIterate FG init₁ k').varToFactor 5 m =
        InfoGaussianMsg.uninformative := by
    intro m hm
    refine infoFactorToVarUpdate_eq_uninformative FG _ 5 m ?_
    intro ⟨_, hall⟩
    have hmem : (.inr 2 : ThreeBusVar) ∈ (FG.factorNeighbors 5).erase m :=
      Finset.mem_erase.mpr ⟨Ne.symm hm, by rw [FG.mem_factorNeighbors]; simp [FG]⟩
    have hlt := hall (.inr 2) hmem (by simpa [FG] using hV₂₃)
    rw [hv5, InfoGaussianMsg.uninformative_prec] at hlt
    exact lt_irrefl _ hlt
  dsimp only [M₁, M₂]
  simp only [infoBpIterate_succ_eq_step, infoBpStep_varToFactor, infoBpStep_factorToVar]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
      rw [hv04, Finset.mem_singleton] at hc; subst hc; exact hf0
  · simpa [FG, infoVarToFactorUpdate_prec, hv04] using hp0
  · exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
      rw [hv04_r, Finset.mem_singleton] at hc; subst hc; exact hf1
  · simpa [FG, infoVarToFactorUpdate_prec, hv04_r] using hp1
  · exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
      rw [hv25, Finset.mem_singleton] at hc; subst hc; exact hf3
  · simpa [FG, infoVarToFactorUpdate_prec, hv25] using hp3
  · exact huninf (.inl 1) (by decide)
  · exact huninf (.inl 2) (by decide)
  · exact huninf (.inr 1) (by decide)

private lemma threeBus_infoBp_stage3 (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hV₂₃ : threeBusJacobian p θ V 5 (.inr 2) ≠ 0)
    (init₁ init₂ : InfoBPMessages ThreeBusVar ThreeBusFactor) {k : ℕ} (hk : 3 ≤ k) :
    let FG := threeBusFactorGraph p θ V
    let M₁ := infoBpIterate FG init₁ k
    let M₂ := infoBpIterate FG init₂ k
    M₁.varToFactor (.inl 1) 4 = M₂.varToFactor (.inl 1) 4 ∧
      0 < (M₁.varToFactor (.inl 1) 4).prec ∧
    M₁.varToFactor (.inr 1) 4 = InfoGaussianMsg.uninformative ∧
    M₁.varToFactor (.inl 2) 3 = InfoGaussianMsg.uninformative := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hk1 : 1 ≤ k' := by omega
  have hk2 : 2 ≤ k' := by omega
  obtain ⟨_, _, _, _, hf2, hp2, _, _, _⟩ := threeBus_infoBp_stage1 p θ V init₁ init₂ hk1
  obtain ⟨_, _, _, _, _, _, h5_1, h5_2, h5_r1⟩ :=
    threeBus_infoBp_stage2 p θ V hV₂₃ init₁ init₂ hk2
  obtain ⟨_, _, _, _, _, _, h5_1', _, _⟩ :=
    threeBus_infoBp_stage2 p θ V hV₂₃ init₂ init₁ hk2
  intro FG M₁ M₂
  have hv14 : (FG.varNeighbors (.inl 1)).erase 4 = {2, 5} := by
    rw [threeBusFactorGraph_varNeighbors_inl_one]; decide
  have hvr14 : (FG.varNeighbors (.inr 1)).erase 4 = {5} := by
    rw [threeBus_varNeighbors_inr_one]; decide
  have hv23 : (FG.varNeighbors (.inl 2)).erase 3 = {5} := by
    rw [threeBus_varNeighbors_inl_two]; decide
  dsimp only [M₁, M₂]
  simp only [infoBpIterate_succ_eq_step, infoBpStep_varToFactor]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine infoVarToFactorUpdate_congr FG fun c hc ↦ ?_
    rw [hv14] at hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact hf2
    · rw [Finset.mem_singleton.mp hc', h5_1, h5_1']
  · simp only [FG, infoVarToFactorUpdate_prec, hv14,
      Finset.sum_pair (by decide : (2 : Fin 6) ≠ 5), h5_1, InfoGaussianMsg.uninformative_prec,
      add_zero]
    exact hp2
  · ext <;> simp [FG, infoVarToFactorUpdate_prec, infoVarToFactorUpdate_info, hvr14, h5_r1]
  · ext <;> simp [FG, infoVarToFactorUpdate_prec, infoVarToFactorUpdate_info, hv23, h5_2]

private lemma threeBus_infoBp_stage4 (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hJ : ∀ m a, threeBusAdj m a → threeBusJacobian p θ V a m ≠ 0)
    (init₁ init₂ : InfoBPMessages ThreeBusVar ThreeBusFactor) {k : ℕ} (hk : 4 ≤ k) :
    let FG := threeBusFactorGraph p θ V
    let M₁ := infoBpIterate FG init₁ k
    let M₂ := infoBpIterate FG init₂ k
    M₁.factorToVar 4 (.inl 0) = InfoGaussianMsg.uninformative ∧
    M₁.factorToVar 4 (.inl 1) = InfoGaussianMsg.uninformative ∧
    M₁.factorToVar 4 (.inr 0) = InfoGaussianMsg.uninformative ∧
    M₁.factorToVar 4 (.inr 1) = M₂.factorToVar 4 (.inr 1) ∧
      0 < (M₁.factorToVar 4 (.inr 1)).prec := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hk2 : 2 ≤ k' := by omega
  have hk3 : 3 ≤ k' := by omega
  have hV₂₃ : threeBusJacobian p θ V 5 (.inr 2) ≠ 0 := hJ (.inr 2) 5 (by simp)
  obtain ⟨hv04, hp04, hvr04, hpr04, _, _, _, _, _⟩ :=
    threeBus_infoBp_stage2 p θ V hV₂₃ init₁ init₂ hk2
  obtain ⟨hv14, hp14, hvr14, _⟩ := threeBus_infoBp_stage3 p θ V hV₂₃ init₁ init₂ hk3
  intro FG M₁ M₂
  have huninf : ∀ m : ThreeBusVar, m ≠ .inr 1 →
      infoFactorToVarUpdate FG (infoBpIterate FG init₁ k').varToFactor 4 m =
        InfoGaussianMsg.uninformative := by
    intro m hm
    refine infoFactorToVarUpdate_eq_uninformative FG _ 4 m ?_
    intro ⟨_, hall⟩
    have hmem : (.inr 1 : ThreeBusVar) ∈ (FG.factorNeighbors 4).erase m :=
      Finset.mem_erase.mpr ⟨Ne.symm hm, by rw [FG.mem_factorNeighbors]; simp [FG]⟩
    have hlt := hall (.inr 1) hmem (by simpa [FG] using hJ (.inr 1) 4 (by simp))
    rw [hvr14, InfoGaussianMsg.uninformative_prec] at hlt
    exact lt_irrefl _ hlt
  have her : (FG.factorNeighbors 4).erase (.inr 1) = {.inl 0, .inl 1, .inr 0} := by
    rw [threeBusFactorGraph_factorNeighbors_four]; decide
  have hall1 : ∀ b ∈ (FG.factorNeighbors 4).erase (.inr 1),
      (infoBpIterate FG init₁ k').varToFactor b 4 =
        (infoBpIterate FG init₂ k').varToFactor b 4 := by
    intro b hb
    rw [her] at hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hv04
    · rcases Finset.mem_insert.mp hb' with rfl | hb''
      · exact hv14
      · rw [Finset.mem_singleton.mp hb'']; exact hvr04
  have hpos1 : ∀ b ∈ (FG.factorNeighbors 4).erase (.inr 1),
      FG.J 4 b ≠ 0 → 0 < ((infoBpIterate FG init₁ k').varToFactor b 4).prec := by
    intro b hb _
    rw [her] at hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hp04
    · rcases Finset.mem_insert.mp hb' with rfl | hb''
      · exact hp14
      · rw [Finset.mem_singleton.mp hb'']; exact hpr04
  dsimp only [M₁, M₂]
  simp only [infoBpIterate_succ_eq_step, infoBpStep_factorToVar]
  refine ⟨huninf (.inl 0) (by decide), huninf (.inl 1) (by decide),
    huninf (.inr 0) (by decide), infoFactorToVarUpdate_congr FG hall1, ?_⟩
  exact (infoFactorToVarUpdate_prec_pos_iff FG _ 4 (.inr 1)).mpr
    ⟨by simpa [FG] using hJ (.inr 1) 4 (by simp), hpos1⟩

private lemma threeBus_infoBp_stage5 (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hJ : ∀ m a, threeBusAdj m a → threeBusJacobian p θ V a m ≠ 0)
    (init₁ init₂ : InfoBPMessages ThreeBusVar ThreeBusFactor) {k : ℕ} (hk : 5 ≤ k) :
    let FG := threeBusFactorGraph p θ V
    let M₁ := infoBpIterate FG init₁ k
    let M₂ := infoBpIterate FG init₂ k
    M₁.varToFactor (.inl 0) 0 = InfoGaussianMsg.uninformative ∧
    M₁.varToFactor (.inr 0) 1 = InfoGaussianMsg.uninformative ∧
    M₁.varToFactor (.inl 1) 2 = InfoGaussianMsg.uninformative ∧
    M₁.varToFactor (.inl 1) 5 = M₂.varToFactor (.inl 1) 5 ∧
      0 < (M₁.varToFactor (.inl 1) 5).prec ∧
    M₁.varToFactor (.inr 1) 5 = M₂.varToFactor (.inr 1) 5 ∧
      0 < (M₁.varToFactor (.inr 1) 5).prec := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hk1 : 1 ≤ k' := by omega
  have hk4 : 4 ≤ k' := by omega
  obtain ⟨_, _, _, _, hf2, hp2, _, _, _⟩ := threeBus_infoBp_stage1 p θ V init₁ init₂ hk1
  obtain ⟨h4_0, h4_1, h4_r0, h4_r1, hp4_r1⟩ := threeBus_infoBp_stage4 p θ V hJ init₁ init₂ hk4
  obtain ⟨_, h4_1', _, _, _⟩ := threeBus_infoBp_stage4 p θ V hJ init₂ init₁ hk4
  intro FG M₁ M₂
  have hv00 : (FG.varNeighbors (.inl 0)).erase 0 = {4} := by
    rw [threeBus_varNeighbors_inl_zero]; decide
  have hvr01 : (FG.varNeighbors (.inr 0)).erase 1 = {4} := by
    rw [threeBus_varNeighbors_inr_zero]; decide
  have hv12 : (FG.varNeighbors (.inl 1)).erase 2 = {4, 5} := by
    rw [threeBusFactorGraph_varNeighbors_inl_one]; decide
  have hv15 : (FG.varNeighbors (.inl 1)).erase 5 = {2, 4} := by
    rw [threeBusFactorGraph_varNeighbors_inl_one]; decide
  have hvr15 : (FG.varNeighbors (.inr 1)).erase 5 = {4} := by
    rw [threeBus_varNeighbors_inr_one]; decide
  have hV₂₃ : threeBusJacobian p θ V 5 (.inr 2) ≠ 0 := hJ (.inr 2) 5 (by simp)
  obtain ⟨_, _, _, _, _, _, h5_1, _, _⟩ :=
    threeBus_infoBp_stage2 p θ V hV₂₃ init₁ init₂ (by omega : 2 ≤ k')
  dsimp only [M₁, M₂]
  simp only [infoBpIterate_succ_eq_step, infoBpStep_varToFactor]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [FG, infoVarToFactorUpdate_prec, infoVarToFactorUpdate_info, hv00, h4_0]
  · ext <;> simp [FG, infoVarToFactorUpdate_prec, infoVarToFactorUpdate_info, hvr01, h4_r0]
  · ext <;> simp [FG, infoVarToFactorUpdate_prec, infoVarToFactorUpdate_info, hv12,
      Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5), h4_1, h5_1]
  · refine infoVarToFactorUpdate_congr FG fun c hc ↦ ?_
    rw [hv15] at hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact hf2
    · rw [Finset.mem_singleton.mp hc', h4_1, h4_1']
  · simp only [FG, infoVarToFactorUpdate_prec, hv15,
      Finset.sum_pair (by decide : (2 : Fin 6) ≠ 4), h4_1, InfoGaussianMsg.uninformative_prec,
      add_zero]
    exact hp2
  · exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
      rw [hvr15, Finset.mem_singleton] at hc; subst hc; exact h4_r1
  · simpa [FG, infoVarToFactorUpdate_prec, hvr15] using hp4_r1

/-- **Full-Graph Finite-Time Stabilization (`k ≥ 6`)**: on the loopy 3-bus AC factor graph,
for any nonzero edge Jacobian condition `hJ`, all directed messages on edges stabilize after `k ≥ 6`
synchronous canonical BP iterations to a unique valid fixed point with strictly positive marginal
precisions, independent of initialization `init`. -/
theorem threeBus_infoBp_isFixedPoint (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hJ : ∀ m a, threeBusAdj m a → threeBusJacobian p θ V a m ≠ 0)
    (init init' : InfoBPMessages ThreeBusVar ThreeBusFactor) {k : ℕ} (hk : 6 ≤ k) :
    let FG := threeBusFactorGraph p θ V
    let M := infoBpIterate FG init k
    (∀ m a, FG.adj m a → M.varToFactor m a = (infoBpIterate FG init' k).varToFactor m a) ∧
    (∀ a m, FG.adj m a → M.factorToVar a m = (infoBpIterate FG init' k).factorToVar a m) ∧
    M.IsValid FG ∧
    (∀ m a, FG.adj m a → M.varToFactor m a = infoVarToFactorUpdate FG M.factorToVar m a) ∧
    (∀ a m, FG.adj m a → M.factorToVar a m = infoFactorToVarUpdate FG M.varToFactor a m) ∧
    (∀ m : ThreeBusVar, 0 < (infoMarginal FG M.factorToVar m).prec) := by
  have hag : ∀ (init₁ init₂ : InfoBPMessages ThreeBusVar ThreeBusFactor) (n : ℕ), 6 ≤ n →
      (∀ m a, threeBusAdj m a →
        (infoBpIterate (threeBusFactorGraph p θ V) init₁ n).varToFactor m a =
          (infoBpIterate (threeBusFactorGraph p θ V) init₂ n).varToFactor m a) ∧
      (∀ a m, threeBusAdj m a →
        (infoBpIterate (threeBusFactorGraph p θ V) init₁ n).factorToVar a m =
          (infoBpIterate (threeBusFactorGraph p θ V) init₂ n).factorToVar a m) ∧
      (∀ m : ThreeBusVar,
        0 < (infoMarginal (threeBusFactorGraph p θ V)
          (infoBpIterate (threeBusFactorGraph p θ V) init₁ n).factorToVar m).prec) := by
    intro init₁ init₂ n hn
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_eq_add_one] at hn ⊢
    have hV₂₃ : threeBusJacobian p θ V 5 (.inr 2) ≠ 0 := hJ (.inr 2) 5 (by simp)
    obtain ⟨hf0, hp0, hf1, hp1, hf2, hp2, hf3, hp3, _⟩ :=
      threeBus_infoBp_stage1 p θ V init₁ init₂ (by omega : 1 ≤ n' + 1)
    obtain ⟨hv04, _, hvr04, _, hv2_5, _, h5_1, h5_2, h5_r1⟩ :=
      threeBus_infoBp_stage2 p θ V hV₂₃ init₁ init₂ (by omega : 2 ≤ n' + 1)
    obtain ⟨_, _, _, _, _, _, h5_1', h5_2', h5_r1'⟩ :=
      threeBus_infoBp_stage2 p θ V hV₂₃ init₂ init₁ (by omega : 2 ≤ n' + 1)
    obtain ⟨hv14, _, hvr14, hv23⟩ :=
      threeBus_infoBp_stage3 p θ V hV₂₃ init₁ init₂ (by omega : 3 ≤ n' + 1)
    obtain ⟨_, _, hvr14', hv23'⟩ :=
      threeBus_infoBp_stage3 p θ V hV₂₃ init₂ init₁ (by omega : 3 ≤ n' + 1)
    obtain ⟨h4_0, h4_1, h4_r0, h4_r1, hp4_r1⟩ :=
      threeBus_infoBp_stage4 p θ V hJ init₁ init₂ (by omega : 4 ≤ n' + 1)
    obtain ⟨h4_0', h4_1', h4_r0', _, _⟩ :=
      threeBus_infoBp_stage4 p θ V hJ init₂ init₁ (by omega : 4 ≤ n' + 1)
    obtain ⟨hv00, hvr01, hv12, hv15, _, hvr15, _⟩ :=
      threeBus_infoBp_stage5 p θ V hJ init₁ init₂ (by omega : 5 ≤ n' + 1)
    obtain ⟨hv00', hvr01', hv12', _, _, _, _⟩ :=
      threeBus_infoBp_stage5 p θ V hJ init₂ init₁ (by omega : 5 ≤ n' + 1)
    obtain ⟨_, _, _, hv15_eq, hv15_p, hvr15_eq, hvr15_p⟩ :=
      threeBus_infoBp_stage5 p θ V hJ init₁ init₂ (by omega : 5 ≤ n')
    obtain ⟨_, _, _, _, hv25_eq, hv2_5_p, _, _, _⟩ :=
      threeBus_infoBp_stage2 p θ V hV₂₃ init₁ init₂ (by omega : 2 ≤ n')
    have her5 : ((threeBusFactorGraph p θ V).factorNeighbors 5).erase (.inr 2) =
        {.inl 1, .inl 2, .inr 1} := by
      rw [threeBusFactorGraph_factorNeighbors_five]; decide
    have h5_r2_eq :
        (infoBpIterate (threeBusFactorGraph p θ V) init₁ (n' + 1)).factorToVar 5 (.inr 2) =
          (infoBpIterate (threeBusFactorGraph p θ V) init₂ (n' + 1)).factorToVar 5 (.inr 2) := by
      rw [infoBpIterate_succ, infoBpStep_factorToVar, infoBpIterate_succ, infoBpStep_factorToVar]
      refine infoFactorToVarUpdate_congr (threeBusFactorGraph p θ V) fun b hb ↦ ?_
      rw [her5] at hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hv15_eq
      · rcases Finset.mem_insert.mp hb' with rfl | hb''
        · exact hv25_eq
        · rw [Finset.mem_singleton.mp hb'']; exact hvr15_eq
    have hp5_r2 :
        0 < ((infoBpIterate (threeBusFactorGraph p θ V) init₁
          (n' + 1)).factorToVar 5 (.inr 2)).prec := by
      rw [infoBpIterate_succ, infoBpStep_factorToVar]
      refine (infoFactorToVarUpdate_prec_pos_iff (threeBusFactorGraph p θ V) _ 5 (.inr 2)).mpr
        ⟨by simpa using hV₂₃, fun b hb _ ↦ ?_⟩
      rw [her5] at hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hv15_p
      · rcases Finset.mem_insert.mp hb' with rfl | hb''
        · exact hv2_5_p
        · rw [Finset.mem_singleton.mp hb'']; exact hvr15_p
    refine ⟨?_, ?_, ?_⟩
    · intro m a ha
      fin_cases a <;> rcases m with i | i <;> fin_cases i <;> dsimp at ha ⊢ <;> simp at ha
      · rw [hv00, hv00']
      · rw [hvr01, hvr01']
      · rw [hv12, hv12']
      · rw [hv23, hv23']
      · exact hv04
      · exact hv14
      · exact hvr04
      · rw [hvr14, hvr14']
      · exact hv15
      · exact hv2_5
      · exact hvr15
      · exact (threeBus_infoBp_stage1 p θ V init₁ init₂
          (by omega : 1 ≤ n' + 1)).2.2.2.2.2.2.2.2.trans
          (threeBus_infoBp_stage1 p θ V init₂ init₁
            (by omega : 1 ≤ n' + 1)).2.2.2.2.2.2.2.2.symm
    · intro a m ha
      fin_cases a <;> rcases m with i | i <;> fin_cases i <;> dsimp at ha ⊢ <;> simp at ha
      · exact hf0
      · exact hf1
      · exact hf2
      · exact hf3
      · rw [h4_0, h4_0']
      · rw [h4_1, h4_1']
      · rw [h4_r0, h4_r0']
      · exact h4_r1
      · rw [h5_1, h5_1']
      · rw [h5_2, h5_2']
      · rw [h5_r1, h5_r1']
      · exact h5_r2_eq
    · intro m
      rw [infoMarginal_prec]
      rcases m with i | i <;> fin_cases i <;> dsimp
      · rw [threeBus_varNeighbors_inl_zero, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 4),
          h4_0, InfoGaussianMsg.uninformative_prec, add_zero]
        exact hp0
      · rw [threeBusFactorGraph_varNeighbors_inl_one,
          Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({4, 5} : Finset ThreeBusFactor)),
          Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5), h4_1, h5_1,
          InfoGaussianMsg.uninformative_prec, add_zero, add_zero]
        exact hp2
      · rw [threeBus_varNeighbors_inl_two, Finset.sum_pair (by decide : (3 : Fin 6) ≠ 5),
          h5_2, InfoGaussianMsg.uninformative_prec, add_zero]
        exact hp3
      · rw [threeBus_varNeighbors_inr_zero, Finset.sum_pair (by decide : (1 : Fin 6) ≠ 4),
          h4_r0, InfoGaussianMsg.uninformative_prec, add_zero]
        exact hp1
      · rw [threeBus_varNeighbors_inr_one, Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5),
          h5_r1, InfoGaussianMsg.uninformative_prec, add_zero]
        exact hp4_r1
      · rw [threeBusFactorGraph_varNeighbors_inr_two, Finset.sum_singleton]
        exact hp5_r2
  let initᵤ : InfoBPMessages ThreeBusVar ThreeBusFactor :=
    { varToFactor := fun _ _ ↦ InfoGaussianMsg.uninformative
      factorToVar := fun _ _ ↦ InfoGaussianMsg.uninformative }
  have hvalidᵤ : initᵤ.IsValid (threeBusFactorGraph p θ V) := by
    rw [InfoBPMessages.isValid_def]
    intro _ _ _
    exact ⟨InfoGaussianMsg.isValid_uninformative, InfoGaussianMsg.isValid_uninformative⟩
  have hk_eq := hag init init' k hk
  have hu_eq := hag init initᵤ k hk
  have hs_eq := hag init (infoBpStep (threeBusFactorGraph p θ V) init) k hk
  refine ⟨fun m a ha ↦ hk_eq.1 m a (by simpa using ha),
    fun a m ha ↦ hk_eq.2.1 a m (by simpa using ha), ?_, ?_, ?_, hk_eq.2.2⟩
  · rw [InfoBPMessages.isValid_def]
    intro m a ha
    have ha' : threeBusAdj m a := by simpa using ha
    have hv := (InfoBPMessages.isValid_def _ _).mp
      (infoBpIterate_isValid (threeBusFactorGraph p θ V) hvalidᵤ k) m a ha
    rw [hu_eq.1 m a ha', hu_eq.2.1 a m ha']
    exact hv
  · intro m a ha
    have ha' : threeBusAdj m a := by simpa using ha
    exact (hs_eq.1 m a ha').trans
      (by rw [← infoBpIterate_shift (threeBusFactorGraph p θ V) init k,
        infoBpIterate_succ, infoBpStep_varToFactor])
  · intro a m ha
    have ha' : threeBusAdj m a := by simpa using ha
    exact (hs_eq.2.1 a m ha').trans
      (by rw [← infoBpIterate_shift (threeBusFactorGraph p θ V) init k,
        infoBpIterate_succ, infoBpStep_factorToVar])

/-! ### 3. Main Full-AC 3-Bus WLS Exactness Theorems (`k ≥ 6`, `k ≥ 3` from `threeBusInit`) -/

/-- **Exact Finite-Time Convergence on the Full 3-Bus AC Factor Graph (`k ≥ 6`)**: at any
operating point `(θ, V)` with nonzero active edge Jacobian entries `hJ`, from **any** canonical
initialization `init`, after `k ≥ 6` synchronous canonical BP iterations, the marginal means
solve the exact 3-bus Gauss-Newton weighted normal equations (Eq. (4.1)). -/
theorem threeBus_infoBp_exact_wls (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hJ : ∀ m a, threeBusAdj m a → threeBusJacobian p θ V a m ≠ 0)
    (init : InfoBPMessages ThreeBusVar ThreeBusFactor) {k : ℕ} (hk : 6 ≤ k) :
    SatisfiesNormalEq (threeBusFactorGraph p θ V).J (threeBusFactorGraph p θ V).v
      (threeBusFactorGraph p θ V).r
      (infoMarginalMean (threeBusFactorGraph p θ V)
        (infoBpIterate (threeBusFactorGraph p θ V) init k)) := by
  obtain ⟨_, _, hvalid, hfix_v2f, hfix_f2v, hmar⟩ :=
    threeBus_infoBp_isFixedPoint p θ V hJ init init hk
  exact infoBpFixedPoint_solves_normalEq (threeBusFactorGraph p θ V)
    (by simpa using hJ) hvalid hmar hfix_v2f hfix_f2v

/-- Global minimization of the 3-bus linearized WLS objective after `k ≥ 6` canonical BP steps. -/
theorem threeBus_infoBp_isMinOn_wls (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hJ : ∀ m a, threeBusAdj m a → threeBusJacobian p θ V a m ≠ 0)
    (init : InfoBPMessages ThreeBusVar ThreeBusFactor) {k : ℕ} (hk : 6 ≤ k) :
    IsMinOn (wlsObjective (threeBusFactorGraph p θ V).r (threeBusFactorGraph p θ V).v
        (threeBusFactorGraph p θ V).J)
      Set.univ
      (infoMarginalMean (threeBusFactorGraph p θ V)
        (infoBpIterate (threeBusFactorGraph p θ V) init k)) :=
  (isMinOn_univ_wlsObjective_iff_satisfiesNormalEq (threeBusFactorGraph p θ V).hv
    (threeBusFactorGraph p θ V).J _).mpr
    (threeBus_infoBp_exact_wls p θ V hJ init hk)

private lemma infoBp_congr_fg {V F : Type*} [Fintype V] [DecidableEq V]
    [Fintype F] [DecidableEq F] {FG₁ FG₂ : LinearGaussianFactorGraph V F}
    [d₁ : DecidableRel FG₁.adj] [d₂ : DecidableRel FG₂.adj]
    (h : FG₁ = FG₂) (init : InfoBPMessages V F) (k : ℕ) :
    SatisfiesNormalEq FG₁.J FG₁.v FG₁.r (infoMarginalMean FG₁ (infoBpIterate FG₁ init k)) ↔
      SatisfiesNormalEq FG₂.J FG₂.v FG₂.r (infoMarginalMean FG₂ (infoBpIterate FG₂ init k)) := by
  subst h
  obtain rfl := Subsingleton.elim d₁ d₂
  rfl

/-- Exactness stated directly on `LinearGaussianFactorGraph.ofNonlinearModel (threeBusMeas p)`
bridging Section II MAP subproblem (Eqs. (1), (6), (8), (15)) and Section IV BP convergence. -/
theorem threeBus_infoBp_exact_wls_ofNonlinearModel (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hJ : ∀ m a, threeBusAdj m a → threeBusJacobian p θ V a m ≠ 0)
    (init : InfoBPMessages ThreeBusVar ThreeBusFactor) {k : ℕ} (hk : 6 ≤ k) :
    let FG := LinearGaussianFactorGraph.ofNonlinearModel (threeBusMeas p)
      (threeBusMeasZ p (θ 0)) (threeBusVariances p) (threeBusVariances_pos p)
      threeBusAdj (fun x a m h t ↦ threeBusMeas_local p x a m h t) (Sum.elim θ V)
    SatisfiesNormalEq FG.J FG.v FG.r (infoMarginalMean FG (infoBpIterate FG init k)) := by
  intro FG
  have hfg : FG = threeBusFactorGraph p θ V :=
    (threeBusFactorGraph_eq_ofNonlinearModel p θ V).symm
  exact (infoBp_congr_fg hfg init k).mpr (threeBus_infoBp_exact_wls p θ V hJ init hk)

private lemma threeBusInit_factorToVar_local (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (init : InfoBPMessages ThreeBusVar ThreeBusFactor) :
    let FG := threeBusFactorGraph p θ V
    let M₁ := infoBpIterate FG init 1
    M₁.factorToVar 0 (.inl 0) = (threeBusInit p θ V).factorToVar 0 (.inl 0) ∧
    M₁.factorToVar 1 (.inr 0) = (threeBusInit p θ V).factorToVar 1 (.inr 0) ∧
    M₁.factorToVar 2 (.inl 1) = (threeBusInit p θ V).factorToVar 2 (.inl 1) ∧
    M₁.factorToVar 3 (.inl 2) = (threeBusInit p θ V).factorToVar 3 (.inl 2) := by
  intro FG M₁
  have hM₁ : M₁ = infoBpStep FG init := by
    dsimp only [M₁]; rw [infoBpIterate_succ, infoBpIterate_zero]
  have hunit : ∀ (a : ThreeBusFactor) (m : ThreeBusVar),
      (FG.factorNeighbors a).erase m = ∅ → FG.J a m = 1 →
      infoFactorToVarUpdate FG init.varToFactor a m =
        { prec := (FG.v a)⁻¹, info := FG.r a / FG.v a } := by
    intro a m her hJa
    have hpos_v : ∀ b ∈ (FG.factorNeighbors a).erase m,
        FG.J a b ≠ 0 → 0 < (init.varToFactor b a).prec := fun b hb _ ↦ by
      rw [her] at hb; exact absurd hb (Finset.notMem_empty _)
    rw [infoFactorToVarUpdate_eq_of_pos FG init.varToFactor a m (by rw [hJa]; exact one_ne_zero)
      hpos_v]
    simp [her, hJa]
  rw [hM₁]
  simp only [infoBpStep_factorToVar]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have her : (FG.factorNeighbors 0).erase (.inl 0) = ∅ := by
      rw [threeBus_factorNeighbors_zero]; simp
    simpa [FG, threeBusInit] using hunit 0 (.inl 0) her (by simp [FG])
  · have her : (FG.factorNeighbors 1).erase (.inr 0) = ∅ := by
      rw [threeBus_factorNeighbors_one]; simp
    have h := hunit 1 (.inr 0) her (by simp [FG])
    simpa [FG, threeBusInit, voltageMagMeas_apply] using h
  · have her : (FG.factorNeighbors 2).erase (.inl 1) = ∅ := by
      rw [threeBus_factorNeighbors_two]; simp
    have h := hunit 2 (.inl 1) her (by simp [FG])
    simpa [FG, threeBusInit, voltageAngleMeas_apply] using h
  · have her : (FG.factorNeighbors 3).erase (.inl 2) = ∅ := by
      rw [threeBus_factorNeighbors_three]; simp
    have h := hunit 3 (.inl 2) her (by simp [FG])
    simpa [FG, threeBusInit, voltageAngleMeas_apply] using h

private lemma infoBpIterate_congr_of_adj {V F : Type*} [Fintype V] [DecidableEq V]
    [Fintype F] [DecidableEq F] (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (M₁ M₂ : InfoBPMessages V F)
    (hv2f : ∀ m a, FG.adj m a → M₁.varToFactor m a = M₂.varToFactor m a)
    (hf2v : ∀ a m, FG.adj m a → M₁.factorToVar a m = M₂.factorToVar a m) (n : ℕ) :
    (∀ m a, FG.adj m a →
      (infoBpIterate FG M₁ n).varToFactor m a = (infoBpIterate FG M₂ n).varToFactor m a) ∧
    (∀ a m, FG.adj m a →
      (infoBpIterate FG M₁ n).factorToVar a m = (infoBpIterate FG M₂ n).factorToVar a m) := by
  induction n with
  | zero => simp only [infoBpIterate_zero]; exact ⟨hv2f, hf2v⟩
  | succ n ih =>
    refine ⟨fun m a _ ↦ ?_, fun a m _ ↦ ?_⟩
    · rw [infoBpIterate_succ, infoBpStep_varToFactor, infoBpIterate_succ, infoBpStep_varToFactor]
      exact infoVarToFactorUpdate_congr FG fun c hc ↦
        ih.2 c m ((FG.mem_varNeighbors).mp (Finset.mem_of_mem_erase hc))
    · rw [infoBpIterate_succ, infoBpStep_factorToVar, infoBpIterate_succ, infoBpStep_factorToVar]
      exact infoFactorToVarUpdate_congr FG fun b hb ↦
        ih.1 b a ((FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hb))

/-- **Three-Step Convergence from Section IV Initialization (`threeBusInit`)**: starting from
`threeBusInit p θ V` (Steps 1–8), synchronous canonical Gaussian BP reaches the exact fixed point
and solves the 3-bus WLS normal equations in `k ≥ 3` inner iterations (`k = 3` matching Steps 9–13
of Section IV). -/
theorem threeBus_infoBp_exact_wls_of_threeBusInit (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hJ : ∀ m a, threeBusAdj m a → threeBusJacobian p θ V a m ≠ 0)
    {k : ℕ} (hk : 3 ≤ k) :
    SatisfiesNormalEq (threeBusFactorGraph p θ V).J (threeBusFactorGraph p θ V).v
      (threeBusFactorGraph p θ V).r
      (infoMarginalMean (threeBusFactorGraph p θ V)
        (infoBpIterate (threeBusFactorGraph p θ V) (threeBusInit p θ V) k)) := by
  set FG := threeBusFactorGraph p θ V
  set init := threeBusInit p θ V
  have hV₂₃ : threeBusJacobian p θ V 5 (.inr 2) ≠ 0 := hJ (.inr 2) 5 (by simp)
  obtain ⟨h0_l, h1_l, h2_l, h3_l⟩ := threeBusInit_factorToVar_local p θ V init
  have hs1_eq : ∀ {m : ℕ}, 1 ≤ m →
      (infoBpIterate FG init m).factorToVar 0 (.inl 0) = init.factorToVar 0 (.inl 0) ∧
      (infoBpIterate FG init m).factorToVar 1 (.inr 0) = init.factorToVar 1 (.inr 0) ∧
      (infoBpIterate FG init m).factorToVar 2 (.inl 1) = init.factorToVar 2 (.inl 1) ∧
      (infoBpIterate FG init m).factorToVar 3 (.inl 2) = init.factorToVar 3 (.inl 2) ∧
      (infoBpIterate FG init m).varToFactor (.inr 2) 5 = InfoGaussianMsg.uninformative := by
    intro m hm
    obtain ⟨_, _, _, _, _, _, _, _, hv⟩ :=
      threeBus_infoBp_stage1 p θ V init init (by omega : 1 ≤ m)
    have h0' := (threeBus_infoBp_stage1 p θ V init (infoBpIterate FG init (m - 1))
      (by omega : 1 ≤ 1)).1
    have h1' := (threeBus_infoBp_stage1 p θ V init (infoBpIterate FG init (m - 1))
      (by omega : 1 ≤ 1)).2.2.1
    have h2' := (threeBus_infoBp_stage1 p θ V init (infoBpIterate FG init (m - 1))
      (by omega : 1 ≤ 1)).2.2.2.2.1
    have h3' := (threeBus_infoBp_stage1 p θ V init (infoBpIterate FG init (m - 1))
      (by omega : 1 ≤ 1)).2.2.2.2.2.2.1
    have hstep_m :
        infoBpIterate FG (infoBpIterate FG init (m - 1)) 1 = infoBpIterate FG init m := by
      rw [← infoBpIterate_add, Nat.sub_add_cancel hm]
    rw [hstep_m] at h0' h1' h2' h3'
    exact ⟨h0'.symm.trans h0_l, h1'.symm.trans h1_l, h2'.symm.trans h2_l, h3'.symm.trans h3_l, hv⟩
  have hn1_s2 :
      (infoBpIterate FG init 1).varToFactor (.inl 0) 4 =
        (infoBpIterate FG init 4).varToFactor (.inl 0) 4 ∧
      (infoBpIterate FG init 1).varToFactor (.inr 0) 4 =
        (infoBpIterate FG init 4).varToFactor (.inr 0) 4 ∧
      (infoBpIterate FG init 1).varToFactor (.inl 2) 5 =
        (infoBpIterate FG init 4).varToFactor (.inl 2) 5 ∧
      (infoBpIterate FG init 1).factorToVar 5 (.inl 1) =
        (infoBpIterate FG init 4).factorToVar 5 (.inl 1) ∧
      (infoBpIterate FG init 1).factorToVar 5 (.inl 2) =
        (infoBpIterate FG init 4).factorToVar 5 (.inl 2) ∧
      (infoBpIterate FG init 1).factorToVar 5 (.inr 1) =
        (infoBpIterate FG init 4).factorToVar 5 (.inr 1) := by
    obtain ⟨hf0_3, hf1_3, hf2_3, hf3_3, _⟩ := hs1_eq (by omega : 1 ≤ 3)
    obtain ⟨_, _, _, _, _, _, h5_1, h5_2, h5_r1⟩ :=
      threeBus_infoBp_stage2 p θ V hV₂₃ init init (by omega : 2 ≤ 4)
    have huninf : ∀ m : ThreeBusVar, m ≠ .inr 2 →
        infoFactorToVarUpdate FG init.varToFactor 5 m = InfoGaussianMsg.uninformative := by
      intro m hm
      refine infoFactorToVarUpdate_eq_uninformative FG _ 5 m ?_
      intro ⟨_, hall⟩
      have hmem : (.inr 2 : ThreeBusVar) ∈ (FG.factorNeighbors 5).erase m :=
        Finset.mem_erase.mpr ⟨Ne.symm hm, by rw [FG.mem_factorNeighbors]; simp [FG]⟩
      have hlt := hall (.inr 2) hmem (by simpa [FG] using hV₂₃)
      simp [init, threeBusInit] at hlt
    have hv04 : (FG.varNeighbors (.inl 0)).erase 4 = {0} := by
      rw [threeBus_varNeighbors_inl_zero]; decide
    have hvr04 : (FG.varNeighbors (.inr 0)).erase 4 = {1} := by
      rw [threeBus_varNeighbors_inr_zero]; decide
    have hv25 : (FG.varNeighbors (.inl 2)).erase 5 = {3} := by
      rw [threeBus_varNeighbors_inl_two]; decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [infoBpIterate_succ FG init 0, infoBpStep_varToFactor, infoBpIterate_zero,
        infoBpIterate_succ FG init 3, infoBpStep_varToFactor]
      exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
        rw [hv04, Finset.mem_singleton] at hc; subst hc; exact hf0_3.symm
    · rw [infoBpIterate_succ FG init 0, infoBpStep_varToFactor, infoBpIterate_zero,
        infoBpIterate_succ FG init 3, infoBpStep_varToFactor]
      exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
        rw [hvr04, Finset.mem_singleton] at hc; subst hc; exact hf1_3.symm
    · rw [infoBpIterate_succ FG init 0, infoBpStep_varToFactor, infoBpIterate_zero,
        infoBpIterate_succ FG init 3, infoBpStep_varToFactor]
      exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
        rw [hv25, Finset.mem_singleton] at hc; subst hc; exact hf3_3.symm
    · rw [infoBpIterate_succ FG init 0, infoBpStep_factorToVar, infoBpIterate_zero,
        huninf (.inl 1) (by decide), h5_1]
    · rw [infoBpIterate_succ FG init 0, infoBpStep_factorToVar, infoBpIterate_zero,
        huninf (.inl 2) (by decide), h5_2]
    · rw [infoBpIterate_succ FG init 0, infoBpStep_factorToVar, infoBpIterate_zero,
        huninf (.inr 1) (by decide), h5_r1]
  have hn1_s3 :
      (infoBpIterate FG init 1).varToFactor (.inl 1) 4 =
        (infoBpIterate FG init 4).varToFactor (.inl 1) 4 ∧
      (infoBpIterate FG init 1).varToFactor (.inr 1) 4 =
        (infoBpIterate FG init 4).varToFactor (.inr 1) 4 ∧
      (infoBpIterate FG init 1).varToFactor (.inl 2) 3 =
        (infoBpIterate FG init 4).varToFactor (.inl 2) 3 := by
    obtain ⟨_, _, hf2_3, _, _⟩ := hs1_eq (by omega : 1 ≤ 3)
    obtain ⟨_, _, _, _, _, _, h5_1_3, h5_2_3, h5_r1_3⟩ :=
      threeBus_infoBp_stage2 p θ V hV₂₃ init init (by omega : 2 ≤ 3)
    have hv14 : (FG.varNeighbors (.inl 1)).erase 4 = {2, 5} := by
      rw [threeBusFactorGraph_varNeighbors_inl_one]; decide
    have hvr14 : (FG.varNeighbors (.inr 1)).erase 4 = {5} := by
      rw [threeBus_varNeighbors_inr_one]; decide
    have hv23 : (FG.varNeighbors (.inl 2)).erase 3 = {5} := by
      rw [threeBus_varNeighbors_inl_two]; decide
    refine ⟨?_, ?_, ?_⟩
    · rw [infoBpIterate_succ FG init 0, infoBpStep_varToFactor, infoBpIterate_zero,
        infoBpIterate_succ FG init 3, infoBpStep_varToFactor]
      refine infoVarToFactorUpdate_congr FG fun c hc ↦ ?_
      rw [hv14] at hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact hf2_3.symm
      · rw [Finset.mem_singleton.mp hc', h5_1_3]; simp [init, threeBusInit]
    · rw [infoBpIterate_succ FG init 0, infoBpStep_varToFactor, infoBpIterate_zero,
        infoBpIterate_succ FG init 3, infoBpStep_varToFactor]
      refine infoVarToFactorUpdate_congr FG fun c hc ↦ ?_
      rw [hvr14, Finset.mem_singleton] at hc; subst hc; rw [h5_r1_3]; simp [init, threeBusInit]
    · rw [infoBpIterate_succ FG init 0, infoBpStep_varToFactor, infoBpIterate_zero,
        infoBpIterate_succ FG init 3, infoBpStep_varToFactor]
      refine infoVarToFactorUpdate_congr FG fun c hc ↦ ?_
      rw [hv23, Finset.mem_singleton] at hc; subst hc; rw [h5_2_3]; simp [init, threeBusInit]
  have hn1_s4 : ∀ m : ThreeBusVar,
      (infoBpIterate FG init 1).factorToVar 4 m = (infoBpIterate FG init 4).factorToVar 4 m := by
    intro m
    have hv04 : (FG.varNeighbors (.inl 0)).erase 4 = {0} := by
      rw [threeBus_varNeighbors_inl_zero]; decide
    have hvr04 : (FG.varNeighbors (.inr 0)).erase 4 = {1} := by
      rw [threeBus_varNeighbors_inr_zero]; decide
    have hv14 : (FG.varNeighbors (.inl 1)).erase 4 = {2, 5} := by
      rw [threeBusFactorGraph_varNeighbors_inl_one]; decide
    obtain ⟨_, _, _, _, _, _, h5_1_2, _, _⟩ :=
      threeBus_infoBp_stage2 p θ V hV₂₃ init init (by omega : 2 ≤ 2)
    obtain ⟨_, _, hf2_2, _, _⟩ := hs1_eq (by omega : 1 ≤ 2)
    have hvr14_3 := (threeBus_infoBp_stage3 p θ V hV₂₃ init init (by omega : 3 ≤ 3)).2.2.1
    have hm04 :
        init.varToFactor (.inl 0) 4 = (infoBpIterate FG init 3).varToFactor (.inl 0) 4 := by
      rw [infoBpIterate_succ FG init 2, infoBpStep_varToFactor]
      ext
      · rw [infoVarToFactorUpdate_prec, hv04, Finset.sum_singleton,
          (hs1_eq (by omega : 1 ≤ 2)).1]
        rfl
      · rw [infoVarToFactorUpdate_info, hv04, Finset.sum_singleton,
          (hs1_eq (by omega : 1 ≤ 2)).1]
        rfl
    have hmr04 :
        init.varToFactor (.inr 0) 4 = (infoBpIterate FG init 3).varToFactor (.inr 0) 4 := by
      rw [infoBpIterate_succ FG init 2, infoBpStep_varToFactor]
      ext
      · rw [infoVarToFactorUpdate_prec, hvr04, Finset.sum_singleton,
          (hs1_eq (by omega : 1 ≤ 2)).2.1]
        rfl
      · rw [infoVarToFactorUpdate_info, hvr04, Finset.sum_singleton,
          (hs1_eq (by omega : 1 ≤ 2)).2.1]
        rfl
    have hm14 :
        init.varToFactor (.inl 1) 4 = (infoBpIterate FG init 3).varToFactor (.inl 1) 4 := by
      rw [infoBpIterate_succ FG init 2, infoBpStep_varToFactor]
      ext
      · rw [infoVarToFactorUpdate_prec, hv14, Finset.sum_pair (by decide : (2 : Fin 6) ≠ 5),
          hf2_2, h5_1_2, InfoGaussianMsg.uninformative_prec, add_zero]
        rfl
      · rw [infoVarToFactorUpdate_info, hv14, Finset.sum_pair (by decide : (2 : Fin 6) ≠ 5),
          hf2_2, h5_1_2, InfoGaussianMsg.uninformative_info, add_zero]
        rfl
    have hmr14 :
        init.varToFactor (.inr 1) 4 = (infoBpIterate FG init 3).varToFactor (.inr 1) 4 := by
      rw [hvr14_3]; simp [init, threeBusInit]
    rw [infoBpIterate_succ FG init 0, infoBpStep_factorToVar, infoBpIterate_zero,
      infoBpIterate_succ FG init 3, infoBpStep_factorToVar]
    refine infoFactorToVarUpdate_congr FG fun b hb ↦ ?_
    have hb4 := Finset.mem_of_mem_erase hb
    rw [threeBusFactorGraph_factorNeighbors_four] at hb4
    rcases Finset.mem_insert.mp hb4 with rfl | hb'
    · exact hm04
    · rcases Finset.mem_insert.mp hb' with rfl | hb''
      · exact hm14
      · rcases Finset.mem_insert.mp hb'' with rfl | hb'''
        · exact hmr04
        · rw [Finset.mem_singleton.mp hb''']; exact hmr14
  have hn2_eq :
      (infoBpIterate FG init 2).varToFactor (.inl 0) 0 =
        (infoBpIterate FG init 5).varToFactor (.inl 0) 0 ∧
      (infoBpIterate FG init 2).varToFactor (.inr 0) 1 =
        (infoBpIterate FG init 5).varToFactor (.inr 0) 1 ∧
      (infoBpIterate FG init 2).varToFactor (.inl 1) 2 =
        (infoBpIterate FG init 5).varToFactor (.inl 1) 2 ∧
      (infoBpIterate FG init 2).varToFactor (.inl 1) 5 =
        (infoBpIterate FG init 5).varToFactor (.inl 1) 5 ∧
      (infoBpIterate FG init 2).varToFactor (.inr 1) 5 =
        (infoBpIterate FG init 5).varToFactor (.inr 1) 5 ∧
      (infoBpIterate FG init 2).varToFactor (.inl 2) 5 =
        (infoBpIterate FG init 5).varToFactor (.inl 2) 5 ∧
      (infoBpIterate FG init 2).varToFactor (.inr 2) 5 =
        (infoBpIterate FG init 5).varToFactor (.inr 2) 5 ∧
      (infoBpIterate FG init 2).factorToVar 4 (.inl 0) =
        (infoBpIterate FG init 5).factorToVar 4 (.inl 0) ∧
      (infoBpIterate FG init 2).factorToVar 4 (.inl 1) =
        (infoBpIterate FG init 5).factorToVar 4 (.inl 1) ∧
      (infoBpIterate FG init 2).factorToVar 4 (.inr 0) =
        (infoBpIterate FG init 5).factorToVar 4 (.inr 0) ∧
      (infoBpIterate FG init 2).factorToVar 4 (.inr 1) =
        (infoBpIterate FG init 5).factorToVar 4 (.inr 1) := by
    have h5_1_1 := hn1_s2.2.2.2.1
    obtain ⟨hf0_1, hf1_1, hf2_1, hf3_1, _⟩ := hs1_eq (by omega : 1 ≤ 1)
    obtain ⟨hf0_4, hf1_4, hf2_4, hf3_4, _⟩ := hs1_eq (by omega : 1 ≤ 4)
    have h4step : ∀ m : ThreeBusVar,
        (infoBpIterate FG init 2).factorToVar 4 m = (infoBpIterate FG init 5).factorToVar 4 m := by
      intro m
      rw [infoBpIterate_succ FG init 1, infoBpStep_factorToVar,
        infoBpIterate_succ FG init 4, infoBpStep_factorToVar]
      refine infoFactorToVarUpdate_congr FG fun b hb ↦ ?_
      have hb4 := Finset.mem_of_mem_erase hb
      rw [threeBusFactorGraph_factorNeighbors_four] at hb4
      rcases Finset.mem_insert.mp hb4 with rfl | hb'
      · exact hn1_s2.1
      · rcases Finset.mem_insert.mp hb' with rfl | hb''
        · exact hn1_s3.1
        · rcases Finset.mem_insert.mp hb'' with rfl | hb'''
          · exact hn1_s2.2.1
          · rw [Finset.mem_singleton.mp hb''']; exact hn1_s3.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h4step _, h4step _, h4step _, h4step _⟩
    · rw [infoBpIterate_succ FG init 1, infoBpStep_varToFactor,
        infoBpIterate_succ FG init 4, infoBpStep_varToFactor]
      exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
        rw [threeBus_varNeighbors_inl_zero,
          (by decide : ({0, 4} : Finset ThreeBusFactor).erase 0 = {4}),
          Finset.mem_singleton] at hc
        subst hc; exact hn1_s4 (.inl 0)
    · rw [infoBpIterate_succ FG init 1, infoBpStep_varToFactor,
        infoBpIterate_succ FG init 4, infoBpStep_varToFactor]
      exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
        rw [threeBus_varNeighbors_inr_zero,
          (by decide : ({1, 4} : Finset ThreeBusFactor).erase 1 = {4}),
          Finset.mem_singleton] at hc
        subst hc; exact hn1_s4 (.inr 0)
    · rw [infoBpIterate_succ FG init 1, infoBpStep_varToFactor,
        infoBpIterate_succ FG init 4, infoBpStep_varToFactor]
      refine infoVarToFactorUpdate_congr FG fun c hc ↦ ?_
      rw [threeBusFactorGraph_varNeighbors_inl_one,
        (by decide : ({2, 4, 5} : Finset ThreeBusFactor).erase 2 = {4, 5})] at hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact hn1_s4 (.inl 1)
      · rw [Finset.mem_singleton.mp hc']; exact h5_1_1
    · rw [infoBpIterate_succ FG init 1, infoBpStep_varToFactor,
        infoBpIterate_succ FG init 4, infoBpStep_varToFactor]
      refine infoVarToFactorUpdate_congr FG fun c hc ↦ ?_
      rw [threeBusFactorGraph_varNeighbors_inl_one,
        (by decide : ({2, 4, 5} : Finset ThreeBusFactor).erase 5 = {2, 4})] at hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact hf2_1.trans hf2_4.symm
      · rw [Finset.mem_singleton.mp hc']; exact hn1_s4 (.inl 1)
    · rw [infoBpIterate_succ FG init 1, infoBpStep_varToFactor,
        infoBpIterate_succ FG init 4, infoBpStep_varToFactor]
      exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
        rw [threeBus_varNeighbors_inr_one,
          (by decide : ({4, 5} : Finset ThreeBusFactor).erase 5 = {4}),
          Finset.mem_singleton] at hc
        subst hc; exact hn1_s4 (.inr 1)
    · rw [infoBpIterate_succ FG init 1, infoBpStep_varToFactor,
        infoBpIterate_succ FG init 4, infoBpStep_varToFactor]
      exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
        rw [threeBus_varNeighbors_inl_two,
          (by decide : ({3, 5} : Finset ThreeBusFactor).erase 5 = {3}),
          Finset.mem_singleton] at hc
        subst hc; exact hf3_1.trans hf3_4.symm
    · rw [(hs1_eq (by omega : 1 ≤ 2)).2.2.2.2, (hs1_eq (by omega : 1 ≤ 5)).2.2.2.2]
  have hn3_eq :
      (∀ m a, FG.adj m a →
        (infoBpIterate FG init 3).varToFactor m a = (infoBpIterate FG init 6).varToFactor m a) ∧
      (∀ a m, FG.adj m a →
        (infoBpIterate FG init 3).factorToVar a m = (infoBpIterate FG init 6).factorToVar a m) := by
    obtain ⟨_, _, _, hv15, hvr15, hv25, _, h4_0, h4_1, h4_r0, h4_r1⟩ := hn2_eq
    have h14_v2f_eq :
        (infoBpIterate FG init 2).varToFactor (.inl 1) 4 =
          (infoBpIterate FG init 5).varToFactor (.inl 1) 4 := by
      rw [infoBpIterate_succ FG init 1, infoBpStep_varToFactor,
        infoBpIterate_succ FG init 4, infoBpStep_varToFactor]
      refine infoVarToFactorUpdate_congr FG fun c hc ↦ ?_
      rw [threeBusFactorGraph_varNeighbors_inl_one,
        (by decide : ({2, 4, 5} : Finset ThreeBusFactor).erase 4 = {2, 5})] at hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact (hs1_eq (by omega : 1 ≤ 1)).2.2.1.trans (hs1_eq (by omega : 1 ≤ 4)).2.2.1.symm
      · rw [Finset.mem_singleton.mp hc']; exact hn1_s2.2.2.2.1
    have hr14_v2f_eq :
        (infoBpIterate FG init 2).varToFactor (.inr 1) 4 =
          (infoBpIterate FG init 5).varToFactor (.inr 1) 4 := by
      rw [infoBpIterate_succ FG init 1, infoBpStep_varToFactor,
        infoBpIterate_succ FG init 4, infoBpStep_varToFactor]
      exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
        rw [threeBus_varNeighbors_inr_one,
          (by decide : ({4, 5} : Finset ThreeBusFactor).erase 4 = {5}),
          Finset.mem_singleton] at hc
        subst hc; exact hn1_s2.2.2.2.2.2
    have h4_eq : ∀ m : ThreeBusVar,
        (infoBpIterate FG init 3).factorToVar 4 m = (infoBpIterate FG init 6).factorToVar 4 m := by
      intro m
      rw [infoBpIterate_succ FG init 2, infoBpStep_factorToVar,
        infoBpIterate_succ FG init 5, infoBpStep_factorToVar]
      refine infoFactorToVarUpdate_congr FG fun b hb ↦ ?_
      have hb4 := Finset.mem_of_mem_erase hb
      rw [threeBusFactorGraph_factorNeighbors_four] at hb4
      have h04_eq : (infoBpIterate FG init 2).varToFactor (.inl 0) 4 =
          (infoBpIterate FG init 5).varToFactor (.inl 0) 4 := by
        simpa [← infoBpIterate_add] using
          (threeBus_infoBp_stage2 p θ V hV₂₃ init (infoBpIterate FG init 3)
            (by omega : 2 ≤ 2)).1
      have hr04_eq : (infoBpIterate FG init 2).varToFactor (.inr 0) 4 =
          (infoBpIterate FG init 5).varToFactor (.inr 0) 4 := by
        simpa [← infoBpIterate_add] using
          (threeBus_infoBp_stage2 p θ V hV₂₃ init (infoBpIterate FG init 3)
            (by omega : 2 ≤ 2)).2.2.1
      rcases Finset.mem_insert.mp hb4 with rfl | hb'
      · exact h04_eq
      · rcases Finset.mem_insert.mp hb' with rfl | hb''
        · exact h14_v2f_eq
        · rcases Finset.mem_insert.mp hb'' with rfl | hb'''
          · exact hr04_eq
          · rw [Finset.mem_singleton.mp hb''']; exact hr14_v2f_eq
    have h5_r2_eq :
        (infoBpIterate FG init 3).factorToVar 5 (.inr 2) =
          (infoBpIterate FG init 6).factorToVar 5 (.inr 2) := by
      rw [infoBpIterate_succ FG init 2, infoBpStep_factorToVar,
        infoBpIterate_succ FG init 5, infoBpStep_factorToVar]
      refine infoFactorToVarUpdate_congr FG fun b hb ↦ ?_
      have hb5 := Finset.mem_of_mem_erase hb
      rw [threeBusFactorGraph_factorNeighbors_five] at hb5
      rcases Finset.mem_insert.mp hb5 with rfl | hb'
      · exact hv15
      · rcases Finset.mem_insert.mp hb' with rfl | hb''
        · exact hv25
        · rcases Finset.mem_insert.mp hb'' with rfl | hb'''
          · exact hvr15
          · rw [Finset.mem_singleton.mp hb'''] at hb
            exact absurd rfl (Finset.ne_of_mem_erase hb)
    have h33 : (3 + 3 : ℕ) = 6 := rfl
    have hst1 := threeBus_infoBp_stage1 p θ V init (infoBpIterate FG init 3) (by omega : 1 ≤ 3)
    dsimp only at hst1
    rw [← infoBpIterate_add, h33] at hst1
    obtain ⟨hf0, _, hf1, _, hf2, _, hf3, _, hv25_3⟩ := hst1
    have hst1' := threeBus_infoBp_stage1 p θ V (infoBpIterate FG init 3) init (by omega : 1 ≤ 3)
    dsimp only at hst1'
    rw [← infoBpIterate_add, h33] at hst1'
    have hv25_6 :
        (infoBpIterate FG init 6).varToFactor (.inr 2) 5 = InfoGaussianMsg.uninformative :=
      hst1'.2.2.2.2.2.2.2.2
    have hst2 :=
      threeBus_infoBp_stage2 p θ V hV₂₃ init (infoBpIterate FG init 3) (by omega : 2 ≤ 3)
    dsimp only at hst2
    rw [← infoBpIterate_add, h33] at hst2
    obtain ⟨hv04_3, _, hvr04_3, _, hv25_in3, _, h5_1_3, h5_2_3, h5_r1_3⟩ := hst2
    have hst2' :=
      threeBus_infoBp_stage2 p θ V hV₂₃ (infoBpIterate FG init 3) init (by omega : 2 ≤ 3)
    dsimp only at hst2'
    rw [← infoBpIterate_add, h33] at hst2'
    obtain ⟨_, _, _, _, _, _, h5_1_6, h5_2_6, h5_r1_6⟩ := hst2'
    have hst3 :=
      threeBus_infoBp_stage3 p θ V hV₂₃ init (infoBpIterate FG init 3) (by omega : 3 ≤ 3)
    dsimp only at hst3
    rw [← infoBpIterate_add, h33] at hst3
    obtain ⟨hv14_3, _, hvr14_3, hv23_3⟩ := hst3
    have hst3' :=
      threeBus_infoBp_stage3 p θ V hV₂₃ (infoBpIterate FG init 3) init (by omega : 3 ≤ 3)
    dsimp only at hst3'
    rw [← infoBpIterate_add, h33] at hst3'
    obtain ⟨_, _, hvr14_6, hv23_6⟩ := hst3'
    obtain ⟨_, _, _, _, _, _, h5_1_2, _, _⟩ :=
      threeBus_infoBp_stage2 p θ V hV₂₃ init init (by omega : 2 ≤ 2)
    obtain ⟨_, _, _, _, _, _, h5_1_5, _, _⟩ :=
      threeBus_infoBp_stage2 p θ V hV₂₃ init init (by omega : 2 ≤ 5)
    refine ⟨?_, ?_⟩
    · intro m a ha
      fin_cases a <;> rcases m with i | i <;> fin_cases i <;> dsimp at ha ⊢ <;> simp [FG] at ha
      · rw [infoBpIterate_succ FG init 2, infoBpStep_varToFactor,
          infoBpIterate_succ FG init 5, infoBpStep_varToFactor]
        exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
          rw [threeBus_varNeighbors_inl_zero,
            (by decide : ({0, 4} : Finset ThreeBusFactor).erase 0 = {4}),
            Finset.mem_singleton] at hc
          subst hc; exact h4_0
      · rw [infoBpIterate_succ FG init 2, infoBpStep_varToFactor,
          infoBpIterate_succ FG init 5, infoBpStep_varToFactor]
        exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
          rw [threeBus_varNeighbors_inr_zero,
            (by decide : ({1, 4} : Finset ThreeBusFactor).erase 1 = {4}),
            Finset.mem_singleton] at hc
          subst hc; exact h4_r0
      · rw [infoBpIterate_succ FG init 2, infoBpStep_varToFactor,
          infoBpIterate_succ FG init 5, infoBpStep_varToFactor]
        refine infoVarToFactorUpdate_congr FG fun c hc ↦ ?_
        rw [threeBusFactorGraph_varNeighbors_inl_one,
          (by decide : ({2, 4, 5} : Finset ThreeBusFactor).erase 2 = {4, 5})] at hc
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact h4_1
        · rw [Finset.mem_singleton.mp hc']; exact h5_1_2.trans h5_1_5.symm
      · rw [hv23_3, hv23_6]
      · exact hv04_3
      · exact hv14_3
      · exact hvr04_3
      · rw [hvr14_3, hvr14_6]
      · rw [infoBpIterate_succ FG init 2, infoBpStep_varToFactor,
          infoBpIterate_succ FG init 5, infoBpStep_varToFactor]
        refine infoVarToFactorUpdate_congr FG fun c hc ↦ ?_
        rw [threeBusFactorGraph_varNeighbors_inl_one,
          (by decide : ({2, 4, 5} : Finset ThreeBusFactor).erase 5 = {2, 4})] at hc
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact (hs1_eq (by omega : 1 ≤ 2)).2.2.1.trans
            (hs1_eq (by omega : 1 ≤ 5)).2.2.1.symm
        · rw [Finset.mem_singleton.mp hc']; exact h4_1
      · exact hv25_in3
      · rw [infoBpIterate_succ FG init 2, infoBpStep_varToFactor,
          infoBpIterate_succ FG init 5, infoBpStep_varToFactor]
        exact infoVarToFactorUpdate_congr FG fun c hc ↦ by
          rw [threeBus_varNeighbors_inr_one,
            (by decide : ({4, 5} : Finset ThreeBusFactor).erase 5 = {4}),
            Finset.mem_singleton] at hc
          subst hc; exact h4_r1
      · rw [hv25_3, hv25_6]
    · intro a m ha
      fin_cases a <;> rcases m with i | i <;> fin_cases i <;> dsimp at ha ⊢ <;> simp [FG] at ha
      · exact hf0
      · exact hf1
      · exact hf2
      · exact hf3
      · exact h4_eq (.inl 0)
      · exact h4_eq (.inl 1)
      · exact h4_eq (.inr 0)
      · exact h4_eq (.inr 1)
      · rw [h5_1_3, h5_1_6]
      · rw [h5_2_3, h5_2_6]
      · rw [h5_r1_3, h5_r1_6]
      · exact h5_r2_eq
  have hdiff := infoBpIterate_congr_of_adj FG (infoBpIterate FG init 3) (infoBpIterate FG init 6)
    hn3_eq.1 hn3_eq.2 (k - 3)
  have hmarg : ∀ m : ThreeBusVar,
      infoMarginal FG (infoBpIterate FG init k).factorToVar m =
        infoMarginal FG (infoBpIterate FG init (6 + (k - 3))).factorToVar m := by
    intro m
    have hk_eq : infoBpIterate FG init k = infoBpIterate FG (infoBpIterate FG init 3) (k - 3) := by
      rw [← infoBpIterate_add, Nat.add_sub_of_le hk]
    have h6_eq : infoBpIterate FG init (6 + (k - 3)) =
        infoBpIterate FG (infoBpIterate FG init 6) (k - 3) :=
      infoBpIterate_add FG init 6 (k - 3)
    rw [hk_eq, h6_eq]
    ext <;> simp only [infoMarginal_prec, infoMarginal_info]
    · refine Finset.sum_congr rfl fun c hc ↦ congrArg InfoGaussianMsg.prec ?_
      exact hdiff.2 c m ((FG.mem_varNeighbors).mp hc)
    · refine Finset.sum_congr rfl fun c hc ↦ congrArg InfoGaussianMsg.info ?_
      exact hdiff.2 c m ((FG.mem_varNeighbors).mp hc)
  have hmean : infoMarginalMean FG (infoBpIterate FG init k) =
      infoMarginalMean FG (infoBpIterate FG init (6 + (k - 3))) := by
    ext m
    simp only [infoMarginalMean_apply, hmarg m]
  rw [hmean]
  exact threeBus_infoBp_exact_wls p θ V hJ init (by omega : 6 ≤ 6 + (k - 3))

/-- Global minimization of the 3-bus linearized WLS objective after `k ≥ 3` synchronous canonical
BP steps starting from `threeBusInit`. -/
theorem threeBus_infoBp_isMinOn_wls_of_threeBusInit (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hJ : ∀ m a, threeBusAdj m a → threeBusJacobian p θ V a m ≠ 0)
    {k : ℕ} (hk : 3 ≤ k) :
    IsMinOn (wlsObjective (threeBusFactorGraph p θ V).r (threeBusFactorGraph p θ V).v
        (threeBusFactorGraph p θ V).J)
      Set.univ
      (infoMarginalMean (threeBusFactorGraph p θ V)
        (infoBpIterate (threeBusFactorGraph p θ V) (threeBusInit p θ V) k)) :=
  (isMinOn_univ_wlsObjective_iff_satisfiesNormalEq (threeBusFactorGraph p θ V).hv
    (threeBusFactorGraph p θ V).J _).mpr
    (threeBus_infoBp_exact_wls_of_threeBusInit p θ V hJ hk)

end Papers.arxiv_1605_08336
