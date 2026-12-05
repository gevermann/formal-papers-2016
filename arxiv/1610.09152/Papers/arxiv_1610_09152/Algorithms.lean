module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Fracastoro, Sophie Marie Fosson,
   Enrico Magli, "Steerable Discrete Cosine Transform", arXiv:1610.09152 (v2),
   https://arxiv.org/abs/1610.09152, DOI: https://doi.org/10.1109/TIP.2016.2623489. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1610_09152.RateDistortion

/-!
# SDCT-AM and SDCT-BT Algorithms and Convergence Analysis

Formalization of Section 4 (`predef.tex` lines 355–516) of Fracastoro, Fosson, and Magli,
*Steerable Discrete Cosine Transform* (`arXiv:1610.09152v2`):

- **Section 4.1 (`SDCT-AM`, Algorithm 1 & Theorem 2)**:
  - `finsetArgmin` / `sdctAmAngleUpdate` / `sdctAmSweepAux` / `sdctAmStep` / `sdctAmIter`:
    alternating minimization between the exact quantized coefficient update and the backward
    coordinate-wise rotation-angle sweep $j = p - 1, \dots, 0$ (Algorithm 1).
  - `sdctAmIter_rdLagrangian_antitone` / `sdctAm_stabilizes_at_partial_optimum` (Theorem 2,
    `predef.tex:440-442`): monotone descent, finite-time stabilization of $J(c(t), \theta(t))$,
    and partial optimality at the stabilized point.
  - `sdctAm_dominates_dct2D` (`predef.tex:452`): initializing `SDCT-AM` at $\theta(0) = 0$
    yields rate-distortion performance at least as good as classical 2D-DCT at every step.

- **Section 4.2 (`SDCT-BT`, Algorithm 2, Figures 7–8)**:
  - `AngleDecisionTree` / `AngleDecisionTree.nodeCount_eq`: binary decision tree signaling
    $s$ active subbands with $2s - 1$ nodes (`predef.tex:470-473`, Figure 8).
  - `btSignalingBits_lt_amSignalingBits` / `errata_btSignaling_p_eq_two_counterexample`:
    strict signaling-rate advantage $2s - 1 < s \lceil \log_2 p \rceil$ for all $p \ge 3$
    ($n \ge 3$) and $s \ge 1$, together with the boundary counterexample at $p = 2$ (see
    `README.md`, `## Formalization Notes`).
  - `sdctBtObjective` / `sdctBtLevelSweep` / `sdctBtRun` / `sdctBtRun_spec`: greedy
    level-by-level binary subband splitting over $\lfloor \log_2 p \rfloor$ levels
    (Algorithm 2, Figure 7) with monotone descent and finite termination.

## Source correspondence

- `predef.tex` lines 355–516 (Section 4, Algorithms 1–2,
  Theorem 2, Figures 7–8).
-/

public section

namespace Papers.arxiv_1610_09152

open Matrix

section SDCTAM

/-- Deterministic minimizer of `f : ℝ → ℝ` over a nonempty finite codebook `Q : Finset ℝ`. -/
noncomputable def finsetArgmin (Q : Finset ℝ) (hQ : Q.Nonempty) (f : ℝ → ℝ) : ℝ :=
  Classical.choose (Finset.exists_min_image Q f hQ)

/-- `finsetArgmin Q hQ f ∈ Q`. -/
theorem finsetArgmin_mem (Q : Finset ℝ) (hQ : Q.Nonempty) (f : ℝ → ℝ) :
    finsetArgmin Q hQ f ∈ Q :=
  (Classical.choose_spec (Finset.exists_min_image Q f hQ)).1

/-- `finsetArgmin Q hQ f` attains the minimum of `f` on `Q`. -/
theorem finsetArgmin_le (Q : Finset ℝ) (hQ : Q.Nonempty) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Q) :
    f (finsetArgmin Q hQ f) ≤ f x :=
  (Classical.choose_spec (Finset.exists_min_image Q f hQ)).2 x hx

/-- Coordinate-wise angle update in `SDCT-AM` (`predef.tex:413`, Algorithm 1 line 5):
selects a minimizer in `Q_θ` of `J(c, Function.update θ j x)`, keeping `θ j` on ties. -/
noncomputable def sdctAmAngleUpdate (n q_θ : ℕ) (α lam : ℝ) (img c : Fin n × Fin n → ℝ)
    (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) (j : Fin (numRotPairs n))
    (θ : Fin (numRotPairs n) → ℝ) : ℝ :=
  let obj : ℝ → ℝ := fun x ↦ rdLagrangian n q_θ α lam img c (Function.update θ j x)
  let xOpt := finsetArgmin Q_θ hQθ obj
  if obj xOpt < obj (θ j) then xOpt else θ j

/-- `sdctAmAngleUpdate` stays inside `Q_θ` whenever `θ j ∈ Q_θ`. -/
theorem sdctAmAngleUpdate_mem (n q_θ : ℕ) (α lam : ℝ) (img c : Fin n × Fin n → ℝ)
    (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) (j : Fin (numRotPairs n))
    {θ : Fin (numRotPairs n) → ℝ} (hθj : θ j ∈ Q_θ) :
    sdctAmAngleUpdate n q_θ α lam img c Q_θ hQθ j θ ∈ Q_θ := by
  dsimp only [sdctAmAngleUpdate]
  split_ifs
  · exact finsetArgmin_mem Q_θ hQθ _
  · exact hθj

/-- `sdctAmAngleUpdate` minimizes `J(c, Function.update θ j x)` over `x ∈ Q_θ`. -/
theorem sdctAmAngleUpdate_le (n q_θ : ℕ) (α lam : ℝ) (img c : Fin n × Fin n → ℝ)
    (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) (j : Fin (numRotPairs n))
    (θ : Fin (numRotPairs n) → ℝ) {x : ℝ} (hx : x ∈ Q_θ) :
    rdLagrangian n q_θ α lam img c
        (Function.update θ j (sdctAmAngleUpdate n q_θ α lam img c Q_θ hQθ j θ)) ≤
      rdLagrangian n q_θ α lam img c (Function.update θ j x) := by
  dsimp only [sdctAmAngleUpdate]
  have hmin := finsetArgmin_le Q_θ hQθ
    (fun y ↦ rdLagrangian n q_θ α lam img c (Function.update θ j y)) hx
  split_ifs with hlt
  · exact hmin
  · exact (not_lt.mp hlt).trans hmin

/-- `sdctAmAngleUpdate` never increases `J(c, θ)`. -/
theorem sdctAmAngleUpdate_le_self (n q_θ : ℕ) (α lam : ℝ) (img c : Fin n × Fin n → ℝ)
    (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) (j : Fin (numRotPairs n))
    {θ : Fin (numRotPairs n) → ℝ} (hθj : θ j ∈ Q_θ) :
    rdLagrangian n q_θ α lam img c
        (Function.update θ j (sdctAmAngleUpdate n q_θ α lam img c Q_θ hQθ j θ)) ≤
      rdLagrangian n q_θ α lam img c θ := by
  have h := sdctAmAngleUpdate_le n q_θ α lam img c Q_θ hQθ j θ hθj
  rwa [Function.update_eq_self] at h

/-- Backward coordinate sweep over `j = k - 1, k - 2, ..., 0` (`predef.tex:428-430`). -/
noncomputable def sdctAmSweepAux (n q_θ : ℕ) (α lam : ℝ) (img c : Fin n × Fin n → ℝ)
    (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) :
    (k : ℕ) → k ≤ numRotPairs n → (Fin (numRotPairs n) → ℝ) → (Fin (numRotPairs n) → ℝ)
  | 0, _, θ => θ
  | k + 1, hk, θ =>
      let j : Fin (numRotPairs n) := ⟨k, hk⟩
      let θ' := Function.update θ j (sdctAmAngleUpdate n q_θ α lam img c Q_θ hQθ j θ)
      sdctAmSweepAux n q_θ α lam img c Q_θ hQθ k (Nat.le_of_succ_le hk) θ'

/-- `sdctAmSweepAux` preserves codebook membership `∀ r, θ r ∈ Q_θ`. -/
theorem sdctAmSweepAux_mem (n q_θ : ℕ) (α lam : ℝ) (img c : Fin n × Fin n → ℝ)
    (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) :
    ∀ (k : ℕ) (hk : k ≤ numRotPairs n) {θ : Fin (numRotPairs n) → ℝ},
      (∀ r, θ r ∈ Q_θ) → ∀ r, sdctAmSweepAux n q_θ α lam img c Q_θ hQθ k hk θ r ∈ Q_θ
  | 0, _, _, hθ, r => hθ r
  | k + 1, hk, θ, hθ, r => by
      dsimp only [sdctAmSweepAux]
      refine sdctAmSweepAux_mem n q_θ α lam img c Q_θ hQθ k (Nat.le_of_succ_le hk) ?_ r
      intro s
      by_cases hs : s = ⟨k, hk⟩
      · subst hs
        rw [Function.update_self]
        exact sdctAmAngleUpdate_mem n q_θ α lam img c Q_θ hQθ _ (hθ _)
      · rw [Function.update_of_ne hs]
        exact hθ s

/-- `sdctAmSweepAux` is monotonically non-increasing in `J(c, ·)`. -/
theorem sdctAmSweepAux_le (n q_θ : ℕ) (α lam : ℝ) (img c : Fin n × Fin n → ℝ)
    (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) :
    ∀ (k : ℕ) (hk : k ≤ numRotPairs n) {θ : Fin (numRotPairs n) → ℝ},
      (∀ r, θ r ∈ Q_θ) →
      rdLagrangian n q_θ α lam img c (sdctAmSweepAux n q_θ α lam img c Q_θ hQθ k hk θ) ≤
        rdLagrangian n q_θ α lam img c θ
  | 0, _, _, _ => le_rfl
  | k + 1, hk, θ, hθ => by
      dsimp only [sdctAmSweepAux]
      have hθ' : ∀ s, Function.update θ ⟨k, hk⟩
          (sdctAmAngleUpdate n q_θ α lam img c Q_θ hQθ ⟨k, hk⟩ θ) s ∈ Q_θ := by
        intro s
        by_cases hs : s = ⟨k, hk⟩
        · subst hs
          rw [Function.update_self]
          exact sdctAmAngleUpdate_mem n q_θ α lam img c Q_θ hQθ _ (hθ _)
        · rw [Function.update_of_ne hs]
          exact hθ s
      exact (sdctAmSweepAux_le n q_θ α lam img c Q_θ hQθ k (Nat.le_of_succ_le hk) hθ').trans
        (sdctAmAngleUpdate_le_self n q_θ α lam img c Q_θ hQθ ⟨k, hk⟩ (hθ ⟨k, hk⟩))

/-- If `sdctAmSweepAux` achieves the exact same objective value `J(c, θ') = J(c, θ)`, then every
coordinate update had no strict improvement and `θ' = θ`. -/
theorem sdctAmSweepAux_eq_of_obj_eq (n q_θ : ℕ) (α lam : ℝ) (img c : Fin n × Fin n → ℝ)
    (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) :
    ∀ (k : ℕ) (hk : k ≤ numRotPairs n) {θ : Fin (numRotPairs n) → ℝ},
      (∀ r, θ r ∈ Q_θ) →
      rdLagrangian n q_θ α lam img c (sdctAmSweepAux n q_θ α lam img c Q_θ hQθ k hk θ) =
        rdLagrangian n q_θ α lam img c θ →
      sdctAmSweepAux n q_θ α lam img c Q_θ hQθ k hk θ = θ
  | 0, _, _, _, _ => rfl
  | k + 1, hk, θ, hθ, heq => by
      dsimp only [sdctAmSweepAux] at heq ⊢
      let j : Fin (numRotPairs n) := ⟨k, hk⟩
      let θ' := Function.update θ j (sdctAmAngleUpdate n q_θ α lam img c Q_θ hQθ j θ)
      have hθ' : ∀ s, θ' s ∈ Q_θ := by
        intro s
        by_cases hs : s = j
        · subst hs; simp only [θ', Function.update_self]
          exact sdctAmAngleUpdate_mem n q_θ α lam img c Q_θ hQθ _ (hθ _)
        · simp only [θ', Function.update_of_ne hs]; exact hθ s
      have hle1 := sdctAmSweepAux_le n q_θ α lam img c Q_θ hQθ k (Nat.le_of_succ_le hk) hθ'
      have hle2 := sdctAmAngleUpdate_le_self n q_θ α lam img c Q_θ hQθ j (hθ j)
      have heq_step : rdLagrangian n q_θ α lam img c θ' = rdLagrangian n q_θ α lam img c θ := by
        linarith
      have hθ'_eq : θ' = θ := by
        dsimp only [θ', sdctAmAngleUpdate] at heq_step ⊢
        split_ifs at heq_step ⊢ with hlt
        · rw [heq_step, Function.update_eq_self] at hlt
          exact False.elim (lt_irrefl _ hlt)
        · exact Function.update_eq_self j θ
      have heq_rem :
          rdLagrangian n q_θ α lam img c (sdctAmSweepAux n q_θ α lam img c Q_θ hQθ k
            (Nat.le_of_succ_le hk) θ') = rdLagrangian n q_θ α lam img c θ' := by
        rw [heq, heq_step]
      exact (sdctAmSweepAux_eq_of_obj_eq n q_θ α lam img c Q_θ hQθ k
        (Nat.le_of_succ_le hk) hθ' heq_rem).trans hθ'_eq

/-- One iteration of `SDCT-AM` (Algorithm 1, `predef.tex:426-430`):
first updates `c(t) = argmin_{c ∈ Q_c^{n²}} J(c, θ(t - 1))`, then sweeps
`j = p - 1, ..., 0` to update `θ_j(t)`. -/
noncomputable def sdctAmStep (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty)
    (state : (Fin n × Fin n → ℝ) × (Fin (numRotPairs n) → ℝ)) :
    (Fin n × Fin n → ℝ) × (Fin (numRotPairs n) → ℝ) :=
  let c' := exactQuantCoeffUpdate n α lam quant img state.2
  let θ' := sdctAmSweepAux n q_θ α lam img c' Q_θ hQθ (numRotPairs n) le_rfl state.2
  (c', θ')

/-- `t`-th iterate `(c(t), θ(t))` of `SDCT-AM` starting from `(c₀, θ₀)`. -/
noncomputable def sdctAmIter (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty)
    (c₀ : Fin n × Fin n → ℝ) (θ₀ : Fin (numRotPairs n) → ℝ) (t : ℕ) :
    (Fin n × Fin n → ℝ) × (Fin (numRotPairs n) → ℝ) :=
  Nat.iterate (sdctAmStep n q_θ α lam quant img Q_θ hQθ) t (c₀, θ₀)

/-- Every iterate `(c(t), θ(t))` of `SDCT-AM` remains inside `Q_c^{n²} × Q_θ^p`. -/
theorem sdctAmIter_mem (n q_θ : ℕ) (α lam : ℝ) {Q_c : Set ℝ} (h0 : (0 : ℝ) ∈ Q_c)
    {quant : ℝ → ℝ} (hquant_mem : ∀ x, quant x ∈ Q_c)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty)
    {c₀ : Fin n × Fin n → ℝ} {θ₀ : Fin (numRotPairs n) → ℝ}
    (hc₀ : ∀ i, c₀ i ∈ Q_c) (hθ₀ : ∀ r, θ₀ r ∈ Q_θ) :
    ∀ t : ℕ,
      (∀ i, (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t).1 i ∈ Q_c) ∧
      (∀ r, (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t).2 r ∈ Q_θ)
  | 0 => ⟨hc₀, hθ₀⟩
  | t + 1 => by
      obtain ⟨_, hθt⟩ := sdctAmIter_mem n q_θ α lam h0 hquant_mem img Q_θ hQθ hc₀ hθ₀ t
      rw [sdctAmIter, Function.iterate_succ_apply']
      dsimp only [sdctAmStep]
      refine ⟨fun i ↦ exactQuantCoeffUpdate_mem h0 hquant_mem img _ i, ?_⟩
      exact sdctAmSweepAux_mem n q_θ α lam img _ Q_θ hQθ (numRotPairs n) le_rfl hθt

/-- Monotone descent of `SDCT-AM` (`predef.tex:445`):
`J(c(t + 1), θ(t + 1)) ≤ J(c(t), θ(t))` for every `t`. -/
theorem sdctAmIter_rdLagrangian_step_le (n q_θ : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {Q_c : Set ℝ} (h0 : (0 : ℝ) ∈ Q_c) {quant : ℝ → ℝ} (hquant_mem : ∀ x, quant x ∈ Q_c)
    (hquant_near : ∀ x : ℝ, ∀ q ∈ Q_c, |quant x - x| ≤ |q - x|)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty)
    {c₀ : Fin n × Fin n → ℝ} {θ₀ : Fin (numRotPairs n) → ℝ}
    (hc₀ : ∀ i, c₀ i ∈ Q_c) (hθ₀ : ∀ r, θ₀ r ∈ Q_θ) (t : ℕ) :
    rdLagrangian n q_θ α lam img
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ (t + 1)).1
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ (t + 1)).2 ≤
      rdLagrangian n q_θ α lam img
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t).1
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t).2 := by
  obtain ⟨hct, hθt⟩ := sdctAmIter_mem n q_θ α lam h0 hquant_mem img Q_θ hQθ hc₀ hθ₀ t
  rw [sdctAmIter, Function.iterate_succ_apply']
  dsimp only [sdctAmStep]
  have h1 := sdctAmSweepAux_le n q_θ α lam img
    (exactQuantCoeffUpdate n α lam quant img (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t).2)
    Q_θ hQθ (numRotPairs n) le_rfl hθt
  have h2 := exactQuantCoeffUpdate_minimizes_rdLagrangian n q_θ hα hlam hquant_near img
    (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t).2
    (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t).1 hct
  exact h1.trans h2

/-- Antitonicity `J(c(t₂), θ(t₂)) ≤ J(c(t₁), θ(t₁))` for `t₁ ≤ t₂`. -/
theorem sdctAmIter_rdLagrangian_antitone (n q_θ : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {Q_c : Set ℝ} (h0 : (0 : ℝ) ∈ Q_c) {quant : ℝ → ℝ} (hquant_mem : ∀ x, quant x ∈ Q_c)
    (hquant_near : ∀ x : ℝ, ∀ q ∈ Q_c, |quant x - x| ≤ |q - x|)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty)
    {c₀ : Fin n × Fin n → ℝ} {θ₀ : Fin (numRotPairs n) → ℝ}
    (hc₀ : ∀ i, c₀ i ∈ Q_c) (hθ₀ : ∀ r, θ₀ r ∈ Q_θ) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    rdLagrangian n q_θ α lam img
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₂).1
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₂).2 ≤
      rdLagrangian n q_θ α lam img
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).1
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).2 := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
      exact (sdctAmIter_rdLagrangian_step_le n q_θ hα hlam h0 hquant_mem hquant_near img Q_θ
        hQθ hc₀ hθ₀ m).trans ih

/-- Partial optimality predicate (`predef.tex:358, 441`): `(c, θ) ∈ Q_c^{n²} × Q_θ^p` cannot be
strictly improved by updating the transform coefficient block `c ∈ Q_c^{n²}` or by updating
any single rotation angle `θ_j ∈ Q_θ`. -/
def IsPartialOptimum (n q_θ : ℕ) (α lam : ℝ) (img : Fin n × Fin n → ℝ)
    (Q_c : Set ℝ) (Q_θ : Finset ℝ)
    (c : Fin n × Fin n → ℝ) (θ : Fin (numRotPairs n) → ℝ) : Prop :=
  (∀ i, c i ∈ Q_c) ∧ (∀ r, θ r ∈ Q_θ) ∧
  (∀ c' : Fin n × Fin n → ℝ, (∀ i, c' i ∈ Q_c) →
    rdLagrangian n q_θ α lam img c θ ≤ rdLagrangian n q_θ α lam img c' θ) ∧
  (∀ (j : Fin (numRotPairs n)) (x : ℝ), x ∈ Q_θ →
    rdLagrangian n q_θ α lam img c θ ≤ rdLagrangian n q_θ α lam img c (Function.update θ j x))

/-- **Theorem 2 (`predef.tex:440-442`)**: There exists a time `t₀` at which `SDCT-AM` stabilizes:
`J(c(t), θ(t)) = J(c(t₀), θ(t₀))` for all `t ≥ t₀`, and `(c(t₀), θ(t₀))` is a partial optimum
of `J`. -/
theorem sdctAm_stabilizes_at_partial_optimum (n q_θ : ℕ) {α lam : ℝ} (hα : 0 ≤ α)
    (hlam : 0 ≤ lam) {Q_c : Finset ℝ} (h0 : (0 : ℝ) ∈ Q_c) {quant : ℝ → ℝ}
    (hquant_mem : ∀ x, quant x ∈ Q_c)
    (hquant_near : ∀ x : ℝ, ∀ q ∈ (Q_c : Set ℝ), |quant x - x| ≤ |q - x|)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty)
    {c₀ : Fin n × Fin n → ℝ} {θ₀ : Fin (numRotPairs n) → ℝ}
    (hc₀ : ∀ i, c₀ i ∈ Q_c) (hθ₀ : ∀ r, θ₀ r ∈ Q_θ) :
    ∃ t₀ : ℕ,
      (∀ t : ℕ, t₀ ≤ t →
        rdLagrangian n q_θ α lam img
            (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t).1
            (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t).2 =
          rdLagrangian n q_θ α lam img
            (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀).1
            (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀).2) ∧
      IsPartialOptimum n q_θ α lam img (Q_c : Set ℝ) Q_θ
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀).1
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀).2 := by
  classical
  have hQc_sub : Nonempty Q_c := ⟨⟨0, h0⟩⟩
  have hQθ_sub : Nonempty Q_θ := hQθ.to_subtype
  let J : ℕ → ℝ := fun t ↦
    rdLagrangian n q_θ α lam img
      (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t).1
      (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t).2
  let vals : Finset ℝ :=
    Finset.univ.image fun p : (Fin n × Fin n → Q_c) × (Fin (numRotPairs n) → Q_θ) ↦
      rdLagrangian n q_θ α lam img (fun i ↦ (p.1 i).1) (fun r ↦ (p.2 r).1)
  have hJ_mem : ∀ t : ℕ, J t ∈ vals := by
    intro t
    obtain ⟨hct, hθt⟩ := sdctAmIter_mem n q_θ α lam h0 hquant_mem img Q_θ hQθ hc₀ hθ₀ t
    exact Finset.mem_image.mpr
      ⟨(⟨fun i ↦ ⟨_, hct i⟩, fun r ↦ ⟨_, hθt r⟩⟩), Finset.mem_univ _, rfl⟩
  let rank : ℕ → ℕ := fun t ↦ (vals.filter fun v ↦ v < J t).card
  have hex_one_step : ∃ t₁ : ℕ, J (t₁ + 1) = J t₁ := by
    suffices h : ∀ k : ℕ, ∀ t : ℕ, rank t = k → ∃ t₁ : ℕ, J (t₁ + 1) = J t₁ from
      h (rank 0) 0 rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro t hrk
        have hle := sdctAmIter_rdLagrangian_step_le n q_θ hα hlam h0 hquant_mem hquant_near
          img Q_θ hQθ hc₀ hθ₀ t
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact ⟨t, heq⟩
        · have hsub : (vals.filter fun v ↦ v < J (t + 1)) ⊂ (vals.filter fun v ↦ v < J t) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun v hv ↦ ?_, fun heq_set ↦ ?_⟩
            · simp only [Finset.mem_filter] at hv ⊢
              exact ⟨hv.1, hv.2.trans hlt⟩
            · have hmem_rhs : J (t + 1) ∈ vals.filter fun v ↦ v < J t :=
                Finset.mem_filter.mpr ⟨hJ_mem (t + 1), hlt⟩
              rw [← heq_set] at hmem_rhs
              exact lt_irrefl _ (Finset.mem_filter.mp hmem_rhs).2
          have hcard_lt : rank (t + 1) < k := by
            rw [← hrk]
            exact Finset.card_lt_card hsub
          exact ih (rank (t + 1)) hcard_lt (t + 1) rfl
  obtain ⟨t₁, ht₁⟩ := hex_one_step
  let t₀ := t₁ + 1
  have hθ_eq :
      (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀).2 =
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).2 := by
    obtain ⟨hct₁, hθt₁⟩ := sdctAmIter_mem n q_θ α lam h0 hquant_mem img Q_θ hQθ hc₀ hθ₀ t₁
    have hcoeff_le := exactQuantCoeffUpdate_minimizes_rdLagrangian n q_θ hα hlam hquant_near img
      (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).2
      (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).1 hct₁
    have hsweep_le := sdctAmSweepAux_le n q_θ α lam img
      (exactQuantCoeffUpdate n α lam quant img
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).2)
      Q_θ hQθ (numRotPairs n) le_rfl hθt₁
    have hsweep_eq :
        rdLagrangian n q_θ α lam img
            (exactQuantCoeffUpdate n α lam quant img
              (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).2)
            (sdctAmSweepAux n q_θ α lam img
              (exactQuantCoeffUpdate n α lam quant img
                (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).2)
              Q_θ hQθ (numRotPairs n) le_rfl
              (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).2) =
          rdLagrangian n q_θ α lam img
            (exactQuantCoeffUpdate n α lam quant img
              (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).2)
            (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).2 := by
      dsimp only [J, t₀] at ht₁
      rw [sdctAmIter, Function.iterate_succ_apply', ← sdctAmIter] at ht₁
      dsimp only [sdctAmStep] at ht₁ ⊢
      linarith
    dsimp only [t₀]
    rw [sdctAmIter, Function.iterate_succ_apply', ← sdctAmIter]
    dsimp only [sdctAmStep]
    exact sdctAmSweepAux_eq_of_obj_eq n q_θ α lam img _ Q_θ hQθ (numRotPairs n) le_rfl
      hθt₁ hsweep_eq
  have hstate_fix :
      sdctAmStep n q_θ α lam quant img Q_θ hQθ
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀) =
      sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀ := by
    have ht₀_unfold :
        sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀ =
          sdctAmStep n q_θ α lam quant img Q_θ hQθ
            (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁) := by
      dsimp only [t₀]
      rw [sdctAmIter, Function.iterate_succ_apply', ← sdctAmIter]
    calc
      sdctAmStep n q_θ α lam quant img Q_θ hQθ
          (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀)
          = (exactQuantCoeffUpdate n α lam quant img
                (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀).2,
              sdctAmSweepAux n q_θ α lam img
                (exactQuantCoeffUpdate n α lam quant img
                  (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀).2)
                Q_θ hQθ (numRotPairs n) le_rfl
                (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀).2) := rfl
      _ = (exactQuantCoeffUpdate n α lam quant img
                (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).2,
              sdctAmSweepAux n q_θ α lam img
                (exactQuantCoeffUpdate n α lam quant img
                  (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).2)
                Q_θ hQθ (numRotPairs n) le_rfl
                (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₁).2) := by
            rw [hθ_eq]
      _ = sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀ := ht₀_unfold.symm
  have hiter_fix : ∀ d : ℕ,
      sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ (t₀ + d) =
        sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← Nat.add_assoc, sdctAmIter, Function.iterate_succ_apply', ← sdctAmIter, ih,
          hstate_fix]
  refine ⟨t₀, ?_, ?_⟩
  · intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [hiter_fix d]
  · obtain ⟨hct₀, hθt₀⟩ := sdctAmIter_mem n q_θ α lam h0 hquant_mem img Q_θ hQθ hc₀ hθ₀ t₀
    have hc_eq :
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀).1 =
          exactQuantCoeffUpdate n α lam quant img
            (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀).2 := by
      have h1 := congrArg Prod.fst hstate_fix
      exact h1.symm
    refine ⟨hct₀, hθt₀, ?_, ?_⟩
    · intro c' hc'
      rw [hc_eq]
      exact exactQuantCoeffUpdate_minimizes_rdLagrangian n q_θ hα hlam hquant_near img _ c' hc'
    · intro j x hx
      let cStar := (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀).1
      let θStar := (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ θ₀ t₀).2
      have hstep_j :
          sdctAmAngleUpdate n q_θ α lam img cStar Q_θ hQθ j θStar = θStar j := by
        by_contra hne
        let changed : Finset (Fin (numRotPairs n)) :=
          Finset.univ.filter fun r ↦
            sdctAmAngleUpdate n q_θ α lam img cStar Q_θ hQθ r θStar ≠ θStar r
        have hj_mem : j ∈ changed := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        let mMax := changed.max' ⟨j, hj_mem⟩
        have hmMax_mem : mMax ∈ changed := Finset.max'_mem changed ⟨j, hj_mem⟩
        have hmMax_ne :
            sdctAmAngleUpdate n q_θ α lam img cStar Q_θ hQθ mMax θStar ≠ θStar mMax :=
          (Finset.mem_filter.mp hmMax_mem).2
        have hlt_mMax :
            rdLagrangian n q_θ α lam img cStar
                (Function.update θStar mMax
                  (sdctAmAngleUpdate n q_θ α lam img cStar Q_θ hQθ mMax θStar)) <
              rdLagrangian n q_θ α lam img cStar θStar := by
          dsimp only [sdctAmAngleUpdate] at hmMax_ne ⊢
          split_ifs at hmMax_ne ⊢ with hlt'
          · rw [Function.update_eq_self] at hlt'
            exact hlt'
          · exact False.elim (hmMax_ne rfl)
        have habove_fix : ∀ (k : ℕ) (hk : k ≤ numRotPairs n), mMax.val + 1 ≤ k →
            sdctAmSweepAux n q_θ α lam img cStar Q_θ hQθ k hk θStar =
              sdctAmSweepAux n q_θ α lam img cStar Q_θ hQθ (mMax.val + 1) mMax.isLt θStar := by
          intro k
          induction k with
          | zero => intro _ hle; omega
          | succ k ih =>
              intro hk hle
              by_cases heq_k : mMax.val = k
              · subst heq_k; rfl
              · have hle_k : mMax.val + 1 ≤ k := by omega
                have hnot_mem : (⟨k, hk⟩ : Fin (numRotPairs n)) ∉ changed := by
                  intro hmem
                  have hle_max := Finset.le_max' changed ⟨k, hk⟩ hmem
                  change k ≤ mMax.val at hle_max
                  omega
                have hfix_k :
                    sdctAmAngleUpdate n q_θ α lam img cStar Q_θ hQθ ⟨k, hk⟩ θStar =
                      θStar ⟨k, hk⟩ := by
                  by_contra hne_k
                  exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_k⟩)
                dsimp only [sdctAmSweepAux]
                rw [hfix_k, Function.update_eq_self]
                exact ih (Nat.le_of_succ_le hk) hle_k
        have hsweep_eq_top :
            sdctAmSweepAux n q_θ α lam img cStar Q_θ hQθ (numRotPairs n) le_rfl θStar = θStar := by
          have h2 := congrArg Prod.snd hstate_fix
          dsimp only [sdctAmStep, cStar, θStar] at h2 ⊢
          rw [← hc_eq] at h2
          exact h2
        have hsweep_eq_mMax :
            sdctAmSweepAux n q_θ α lam img cStar Q_θ hQθ (mMax.val + 1) mMax.isLt θStar =
              θStar := by
          rw [← habove_fix (numRotPairs n) le_rfl mMax.isLt, hsweep_eq_top]
        have hθ' : ∀ s, Function.update θStar mMax
            (sdctAmAngleUpdate n q_θ α lam img cStar Q_θ hQθ mMax θStar) s ∈ Q_θ := by
          intro s
          by_cases hs : s = mMax
          · subst hs; rw [Function.update_self]
            exact sdctAmAngleUpdate_mem n q_θ α lam img cStar Q_θ hQθ _ (hθt₀ _)
          · rw [Function.update_of_ne hs]; exact hθt₀ s
        have hlt_sweep :
            rdLagrangian n q_θ α lam img cStar
                (sdctAmSweepAux n q_θ α lam img cStar Q_θ hQθ (mMax.val + 1) mMax.isLt θStar) <
              rdLagrangian n q_θ α lam img cStar θStar := by
          dsimp only [sdctAmSweepAux]
          exact (sdctAmSweepAux_le n q_θ α lam img cStar Q_θ hQθ mMax.val
            (Nat.le_of_succ_le mMax.isLt) hθ').trans_lt hlt_mMax
        rw [hsweep_eq_mMax] at hlt_sweep
        exact lt_irrefl _ hlt_sweep
      have hcoord_min := sdctAmAngleUpdate_le n q_θ α lam img cStar Q_θ hQθ j θStar hx
      rw [hstep_j, Function.update_eq_self] at hcoord_min
      exact hcoord_min

/-- Rate-distortion dominance of `SDCT-AM` over classical 2D-DCT (`predef.tex:452`):
initializing at `θ₀ = 0` and `c₀ = exactQuantCoeffUpdate n α lam quant img 0`, every iterate
(and in particular the stabilized partial optimum) satisfies `J(c(t), θ(t)) ≤ J_DCT(c₀)`. -/
theorem sdctAm_dominates_dct2D (n q_θ : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {Q_c : Set ℝ} (h0 : (0 : ℝ) ∈ Q_c) {quant : ℝ → ℝ} (hquant_mem : ∀ x, quant x ∈ Q_c)
    (hquant_near : ∀ x : ℝ, ∀ q ∈ Q_c, |quant x - x| ≤ |q - x|)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty)
    (h0θ : (0 : ℝ) ∈ Q_θ) (t : ℕ) :
    let c₀ := exactQuantCoeffUpdate n α lam quant img 0
    rdLagrangian n q_θ α lam img
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ 0 t).1
        (sdctAmIter n q_θ α lam quant img Q_θ hQθ c₀ 0 t).2 ≤
      sqL2Norm (img - dct2DMatrix n *ᵥ c₀) + lam * coeffRate n α c₀ := by
  intro c₀
  have hle := sdctAmIter_rdLagrangian_antitone n q_θ hα hlam h0 hquant_mem hquant_near img Q_θ hQθ
    (c₀ := c₀) (θ₀ := 0)
    (fun i ↦ exactQuantCoeffUpdate_mem h0 hquant_mem img 0 i) (fun _ ↦ h0θ) (Nat.zero_le t)
  rw [← rdLagrangian_zero_angles n q_θ α lam img c₀]
  exact hle

end SDCTAM

section SDCTBT

/-- Binary decision tree encoding the subband partition in `SDCT-BT` (`predef.tex:470-473`,
Figure 8): internal `split` nodes carry label `0` (branching into two child subbands) and `leaf`
nodes carry label `1` (active subbands). -/
inductive AngleDecisionTree : Type
  | leaf : AngleDecisionTree
  | split : AngleDecisionTree → AngleDecisionTree → AngleDecisionTree
  deriving DecidableEq

/-- Number of active subbands `s` (leaves labeled `1`) in an `AngleDecisionTree`. -/
def AngleDecisionTree.leafCount : AngleDecisionTree → ℕ
  | .leaf => 1
  | .split l r => l.leafCount + r.leafCount

/-- Total number of nodes (bits signaled in preorder/breadth-first traversal) in an
`AngleDecisionTree` (`predef.tex:473`, Figure 8). -/
def AngleDecisionTree.nodeCount : AngleDecisionTree → ℕ
  | .leaf => 1
  | .split l r => 1 + l.nodeCount + r.nodeCount

/-- Every `AngleDecisionTree` has at least `1` active subband leaf. -/
theorem AngleDecisionTree.leafCount_pos (t : AngleDecisionTree) : 1 ≤ t.leafCount := by
  induction t with
  | leaf => exact le_rfl
  | split l r ihl ihr => simp only [leafCount]; omega

/-- Binary decision tree signaling identity (`predef.tex:473`): if the number of active subbands
is `s = t.leafCount`, then the total number of nodes in the decision tree is `2 * s - 1`. -/
theorem AngleDecisionTree.nodeCount_eq (t : AngleDecisionTree) :
    t.nodeCount = 2 * t.leafCount - 1 := by
  induction t with
  | leaf => rfl
  | split l r ihl ihr =>
      have hl := l.leafCount_pos
      have hr := r.leafCount_pos
      simp only [nodeCount, leafCount]
      omega

/-- Number of bits required by `SDCT-BT` to signal `s` subbands (`predef.tex:473`). -/
def btSignalingBits (s : ℕ) : ℕ := 2 * s - 1

/-- Number of bits required by `SDCT-AM` to signal `s` subbands among `p` pairs
(`predef.tex:473, 524`). -/
def amSignalingBits (p s : ℕ) : ℕ := s * Nat.clog 2 p

/-- For `n ≥ 3`, the number of rotation pairs satisfies `p = n(n - 1)/2 ≥ 3`. -/
theorem numRotPairs_ge_three {n : ℕ} (hn : 3 ≤ n) : 3 ≤ numRotPairs n := by
  have h2 := two_mul_numRotPairs n
  have hn1 : 2 ≤ n - 1 := by omega
  nlinarith

/-- Strict signaling-bit advantage of `SDCT-BT` over `SDCT-AM` (`predef.tex:473`):
`2s - 1 < s ⌈log₂ p⌉` for all `p ≥ 3` (equivalently all block sizes `n ≥ 3`) and all `s ≥ 1`. -/
theorem btSignalingBits_lt_amSignalingBits {p s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) :
    btSignalingBits s < amSignalingBits p s := by
  have hclog3 : Nat.clog 2 3 = 2 := by decide
  have hclog : 2 ≤ Nat.clog 2 p := hclog3 ▸ Nat.clog_mono_right 2 hp
  have hmul : 2 * s ≤ s * Nat.clog 2 p := by
    calc
      2 * s = s * 2 := Nat.mul_comm 2 s
      _ ≤ s * Nat.clog 2 p := Nat.mul_le_mul_left s hclog
  unfold btSignalingBits amSignalingBits
  omega

/-- Counterexample at `p = 2` (see `README.md`, `## Formalization Notes`): `predef.tex:473` asserts
`2s - 1 < s ⌈log₂ p⌉` for all `p ≥ 2`, which fails at `p = 2` because `⌈log₂ 2⌉ = 1`, giving
`2s - 1 = s ⌈log₂ 2⌉` for `s = 1` and `2s - 1 > s ⌈log₂ 2⌉` for `s = 2`. -/
theorem errata_btSignaling_p_eq_two_counterexample :
    btSignalingBits 1 = amSignalingBits 2 1 ∧
      amSignalingBits 2 2 < btSignalingBits 2 := by
  decide

/-- Rate-distortion objective `J(θ)` used by `SDCT-BT` (`predef.tex:463-466, 515`), coupling
`c = exactQuantCoeffUpdate n α lam quant img θ` and charging `2s - 1 + s ⌈log₂ q_θ⌉` bits
for a tree with `s` subband leaves. -/
noncomputable def sdctBtObjective (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (numSubbands : ℕ) (θ : Fin (numRotPairs n) → ℝ) : ℝ :=
  let c := exactQuantCoeffUpdate n α lam quant img θ
  distortion n img c θ +
    lam * (coeffRate n α c +
      ((btSignalingBits numSubbands : ℝ) + (numSubbands : ℝ) * (Nat.clog 2 q_θ : ℝ)))

/-- Assigns constant angle `ω` to all rotation indices in the half-open interval `[lo, hi)`. -/
def assignIntervalAngle {p : ℕ} (θ : Fin p → ℝ) (lo hi : ℕ) (ω : ℝ) : Fin p → ℝ :=
  fun i ↦ if lo ≤ i.val ∧ i.val < hi then ω else θ i

/-- `assignIntervalAngle` preserves membership in `Q_θ`. -/
theorem assignIntervalAngle_mem {p : ℕ} {Q_θ : Finset ℝ} {θ : Fin p → ℝ}
    (hθ : ∀ r, θ r ∈ Q_θ) (lo hi : ℕ) {ω : ℝ} (hω : ω ∈ Q_θ) (r : Fin p) :
    assignIntervalAngle θ lo hi ω r ∈ Q_θ := by
  dsimp only [assignIntervalAngle]
  split_ifs
  · exact hω
  · exact hθ r

/-- Candidate split of subband `[lo, hi)` into `[lo, mid)` and `[mid, hi)` where
`mid = lo + (hi - lo) / 2` (`predef.tex:468, 497-501`, Figure 7), sequentially optimizing `ω₁ ∈ Q_θ`
on `[lo, mid)` and `ω₂ ∈ Q_θ` on `[mid, hi)`. -/
noncomputable def sdctBtCandidateAngle (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty)
    (newNumSubbands : ℕ) (θ : Fin (numRotPairs n) → ℝ) (lo hi : ℕ) :
    Fin (numRotPairs n) → ℝ :=
  let mid := lo + (hi - lo) / 2
  let ω₁ := finsetArgmin Q_θ hQθ
    (fun x ↦ sdctBtObjective n q_θ α lam quant img newNumSubbands (assignIntervalAngle θ lo mid x))
  let θ₁ := assignIntervalAngle θ lo mid ω₁
  let ω₂ := finsetArgmin Q_θ hQθ
    (fun x ↦ sdctBtObjective n q_θ α lam quant img newNumSubbands (assignIntervalAngle θ₁ mid hi x))
  assignIntervalAngle θ₁ mid hi ω₂

/-- `sdctBtCandidateAngle` stays inside `Q_θ^p`. -/
theorem sdctBtCandidateAngle_mem (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty)
    (newNumSubbands : ℕ) {θ : Fin (numRotPairs n) → ℝ} (hθ : ∀ r, θ r ∈ Q_θ)
    (lo hi : ℕ) (r : Fin (numRotPairs n)) :
    sdctBtCandidateAngle n q_θ α lam quant img Q_θ hQθ newNumSubbands θ lo hi r ∈ Q_θ := by
  dsimp only [sdctBtCandidateAngle]
  refine assignIntervalAngle_mem ?_ _ hi (finsetArgmin_mem Q_θ hQθ _) r
  intro s
  exact assignIntervalAngle_mem hθ lo _ (finsetArgmin_mem Q_θ hQθ _) s

/-- Replace the first occurrence of `target` in `l` with `repl`. -/
def replaceInterval (l : List (ℕ × ℕ)) (target : ℕ × ℕ) (repl : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  match l with
  | [] => []
  | x :: xs => if x = target then repl ++ xs else x :: replaceInterval xs target repl

/-- Replacing an element `target ∈ l` by two sub-intervals increases list length by `1`. -/
theorem replaceInterval_length_pair {l : List (ℕ × ℕ)} {target a b : ℕ × ℕ} (ht : target ∈ l) :
    (replaceInterval l target [a, b]).length = l.length + 1 := by
  induction l with
  | nil => simp at ht
  | cons x xs ih =>
      simp only [replaceInterval]
      split_ifs with hxt
      · simp
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | hmem
        · exact False.elim (hxt rfl)
        · simp [ih hmem]

/-- Expand one leaf of an `AngleDecisionTree` into `split leaf leaf` (adding 1 subband leaf
and 2 signaling nodes, `predef.tex:515`). -/
def AngleDecisionTree.expandOneLeaf : AngleDecisionTree → AngleDecisionTree
  | .leaf => .split .leaf .leaf
  | .split l r => .split l.expandOneLeaf r

/-- `expandOneLeaf` increases `leafCount` by `1`. -/
theorem AngleDecisionTree.leafCount_expandOneLeaf (t : AngleDecisionTree) :
    t.expandOneLeaf.leafCount = t.leafCount + 1 := by
  induction t with
  | leaf => rfl
  | split l r ihl _ =>
      simp only [expandOneLeaf, leafCount]
      omega

/-- `expandOneLeaf` increases `nodeCount` by `2` (`predef.tex:515`). -/
theorem AngleDecisionTree.nodeCount_expandOneLeaf (t : AngleDecisionTree) :
    t.expandOneLeaf.nodeCount = t.nodeCount + 2 := by
  have h1 := t.nodeCount_eq
  have h2 := t.expandOneLeaf.nodeCount_eq
  have h3 := t.leafCount_expandOneLeaf
  have hp := t.leafCount_pos
  omega

/-- State of `SDCT-BT` (Algorithm 2): binary decision tree `tree`, active subband
intervals `intervals`, and current quantized rotation angle vector `θ`. -/
structure SdctBtState (n : ℕ) where
  /-- Current binary decision tree encoding the subband hierarchy. -/
  tree : AngleDecisionTree
  /-- Current list of active subband half-open index intervals `[lo, hi)`. -/
  intervals : List (ℕ × ℕ)
  /-- Current quantized rotation angle vector in `ℝ^p`. -/
  θ : Fin (numRotPairs n) → ℝ

/-- Initial `SDCT-BT` state at `k = 0` (`predef.tex:494`): one root leaf covering `[0, p)` with
uniform initial rotation angle `θ₀`. -/
def sdctBtInit (n : ℕ) (θ₀ : ℝ) : SdctBtState n where
  tree := .leaf
  intervals := [(0, numRotPairs n)]
  θ := fun _ ↦ θ₀

/-- Greedy level sweep of `SDCT-BT` (`predef.tex:496-507`): tests each subband `(lo, hi)` in
`todo` for splitting into `(lo, mid)` and `(mid, hi)`, accepting the split iff `(lo, hi)` is
active, `2 ≤ hi - lo`, and the split strictly decreases `sdctBtObjective`. -/
noncomputable def sdctBtLevelSweep (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) :
    List (ℕ × ℕ) → SdctBtState n → SdctBtState n
  | [], st => st
  | (lo, hi) :: rest, st =>
      if _hmem : (lo, hi) ∈ st.intervals ∧ 2 ≤ hi - lo then
        let newCount := st.intervals.length + 1
        let θCand := sdctBtCandidateAngle n q_θ α lam quant img Q_θ hQθ newCount st.θ lo hi
        if sdctBtObjective n q_θ α lam quant img newCount θCand <
            sdctBtObjective n q_θ α lam quant img st.intervals.length st.θ then
          let mid := lo + (hi - lo) / 2
          let st' : SdctBtState n :=
            { tree := st.tree.expandOneLeaf
              intervals := replaceInterval st.intervals (lo, hi) [(lo, mid), (mid, hi)]
              θ := θCand }
          sdctBtLevelSweep n q_θ α lam quant img Q_θ hQθ rest st'
        else
          sdctBtLevelSweep n q_θ α lam quant img Q_θ hQθ rest st
      else
        sdctBtLevelSweep n q_θ α lam quant img Q_θ hQθ rest st

/-- `sdctBtLevelSweep` preserves the invariant `st.tree.leafCount = st.intervals.length`. -/
theorem sdctBtLevelSweep_tree_leafCount (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) :
    ∀ (todo : List (ℕ × ℕ)) (st : SdctBtState n),
      st.tree.leafCount = st.intervals.length →
      (sdctBtLevelSweep n q_θ α lam quant img Q_θ hQθ todo st).tree.leafCount =
        (sdctBtLevelSweep n q_θ α lam quant img Q_θ hQθ todo st).intervals.length
  | [], _, hinv => hinv
  | (lo, hi) :: rest, st, hinv => by
      dsimp only [sdctBtLevelSweep]
      split_ifs with hmem hlt
      · refine sdctBtLevelSweep_tree_leafCount n q_θ α lam quant img Q_θ hQθ rest _ ?_
        dsimp only
        rw [AngleDecisionTree.leafCount_expandOneLeaf, replaceInterval_length_pair hmem.1, hinv]
      · exact sdctBtLevelSweep_tree_leafCount n q_θ α lam quant img Q_θ hQθ rest st hinv
      · exact sdctBtLevelSweep_tree_leafCount n q_θ α lam quant img Q_θ hQθ rest st hinv

/-- `sdctBtLevelSweep` preserves angle codebook membership `∀ r, st.θ r ∈ Q_θ`. -/
theorem sdctBtLevelSweep_mem (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) :
    ∀ (todo : List (ℕ × ℕ)) (st : SdctBtState n),
      (∀ r, st.θ r ∈ Q_θ) →
      ∀ r, (sdctBtLevelSweep n q_θ α lam quant img Q_θ hQθ todo st).θ r ∈ Q_θ
  | [], _, hθ, r => hθ r
  | (lo, hi) :: rest, st, hθ, r => by
      dsimp only [sdctBtLevelSweep]
      split_ifs with _hmem _hlt
      · exact sdctBtLevelSweep_mem n q_θ α lam quant img Q_θ hQθ rest _
          (sdctBtCandidateAngle_mem n q_θ α lam quant img Q_θ hQθ _ hθ lo hi) r
      · exact sdctBtLevelSweep_mem n q_θ α lam quant img Q_θ hQθ rest st hθ r
      · exact sdctBtLevelSweep_mem n q_θ α lam quant img Q_θ hQθ rest st hθ r

/-- `sdctBtLevelSweep` never increases `sdctBtObjective`. -/
theorem sdctBtLevelSweep_objective_le (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) :
    ∀ (todo : List (ℕ × ℕ)) (st : SdctBtState n),
      sdctBtObjective n q_θ α lam quant img
          (sdctBtLevelSweep n q_θ α lam quant img Q_θ hQθ todo st).intervals.length
          (sdctBtLevelSweep n q_θ α lam quant img Q_θ hQθ todo st).θ ≤
        sdctBtObjective n q_θ α lam quant img st.intervals.length st.θ
  | [], _ => le_rfl
  | (lo, hi) :: rest, st => by
      dsimp only [sdctBtLevelSweep]
      split_ifs with hmem hlt
      · let mid := lo + (hi - lo) / 2
        let st' : SdctBtState n :=
          { tree := st.tree.expandOneLeaf
            intervals := replaceInterval st.intervals (lo, hi) [(lo, mid), (mid, hi)]
            θ := sdctBtCandidateAngle n q_θ α lam quant img Q_θ hQθ
              (st.intervals.length + 1) st.θ lo hi }
        have hlen' : st'.intervals.length = st.intervals.length + 1 :=
          replaceInterval_length_pair hmem.1
        have hstep :
            sdctBtObjective n q_θ α lam quant img st'.intervals.length st'.θ ≤
              sdctBtObjective n q_θ α lam quant img st.intervals.length st.θ := by
          rw [hlen']
          exact hlt.le
        exact (sdctBtLevelSweep_objective_le n q_θ α lam quant img Q_θ hQθ rest st').trans hstep
      · exact sdctBtLevelSweep_objective_le n q_θ α lam quant img Q_θ hQθ rest st
      · exact sdctBtLevelSweep_objective_le n q_θ α lam quant img Q_θ hQθ rest st

/-- Full `SDCT-BT` algorithm (Algorithm 2, `predef.tex:494-511`): runs `k` levels
(up to `⌊log₂ p⌋ = Nat.log 2 (numRotPairs n)`) of greedy binary subband splitting, stopping early
when a level performs no split. -/
noncomputable def sdctBtRunLevels (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) :
    ℕ → SdctBtState n → SdctBtState n
  | 0, st => st
  | k + 1, st =>
      let st' := sdctBtLevelSweep n q_θ α lam quant img Q_θ hQθ st.intervals st
      if st'.intervals = st.intervals then
        st'
      else
        sdctBtRunLevels n q_θ α lam quant img Q_θ hQθ k st'

/-- `SDCT-BT` execution over `⌊log₂ p⌋` levels starting from `sdctBtInit n θ₀`
(`predef.tex:494-495`). -/
noncomputable def sdctBtRun (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) (θ₀ : ℝ) :
    SdctBtState n :=
  sdctBtRunLevels n q_θ α lam quant img Q_θ hQθ
    (Nat.log 2 (numRotPairs n)) (sdctBtInit n θ₀)

/-- `sdctBtRunLevels` preserves `st.tree.leafCount = st.intervals.length` and `∀ r, st.θ r ∈ Q_θ`,
and never increases `sdctBtObjective`. -/
theorem sdctBtRunLevels_spec (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty) :
    ∀ (k : ℕ) (st : SdctBtState n),
      st.tree.leafCount = st.intervals.length →
      (∀ r, st.θ r ∈ Q_θ) →
      (sdctBtRunLevels n q_θ α lam quant img Q_θ hQθ k st).tree.leafCount =
        (sdctBtRunLevels n q_θ α lam quant img Q_θ hQθ k st).intervals.length ∧
      (∀ r, (sdctBtRunLevels n q_θ α lam quant img Q_θ hQθ k st).θ r ∈ Q_θ) ∧
      sdctBtObjective n q_θ α lam quant img
          (sdctBtRunLevels n q_θ α lam quant img Q_θ hQθ k st).intervals.length
          (sdctBtRunLevels n q_θ α lam quant img Q_θ hQθ k st).θ ≤
        sdctBtObjective n q_θ α lam quant img st.intervals.length st.θ
  | 0, _, hinv, hθ => ⟨hinv, hθ, le_rfl⟩
  | k + 1, st, hinv, hθ => by
      dsimp only [sdctBtRunLevels]
      let st' := sdctBtLevelSweep n q_θ α lam quant img Q_θ hQθ st.intervals st
      have hinv' :=
        sdctBtLevelSweep_tree_leafCount n q_θ α lam quant img Q_θ hQθ st.intervals st hinv
      have hθ' := sdctBtLevelSweep_mem n q_θ α lam quant img Q_θ hQθ st.intervals st hθ
      have hle' := sdctBtLevelSweep_objective_le n q_θ α lam quant img Q_θ hQθ st.intervals st
      split_ifs with heq
      · exact ⟨hinv', hθ', hle'⟩
      · obtain ⟨hinv'', hθ'', hle''⟩ :=
          sdctBtRunLevels_spec n q_θ α lam quant img Q_θ hQθ k st' hinv' hθ'
        exact ⟨hinv'', hθ'', hle''.trans hle'⟩

/-- Main guarantee for `SDCT-BT` (Algorithm 2): starting from any initial angle
`θ₀ ∈ Q_θ`, `sdctBtRun` terminates in at most `⌊log₂ p⌋` levels at a valid binary decision
tree (`st.tree.nodeCount = 2 * st.intervals.length - 1`), preserves `st.θ r ∈ Q_θ`, and
achieves objective cost at most the initial 1-subband cost `sdctBtObjective ... 1 (fun _ ↦ θ₀)`. -/
theorem sdctBtRun_spec (n q_θ : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (Q_θ : Finset ℝ) (hQθ : Q_θ.Nonempty)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Q_θ) :
    let st := sdctBtRun n q_θ α lam quant img Q_θ hQθ θ₀
    st.tree.leafCount = st.intervals.length ∧
    st.tree.nodeCount = 2 * st.intervals.length - 1 ∧
    (∀ r, st.θ r ∈ Q_θ) ∧
    sdctBtObjective n q_θ α lam quant img st.intervals.length st.θ ≤
      sdctBtObjective n q_θ α lam quant img 1 (fun _ ↦ θ₀) := by
  intro st
  obtain ⟨hinv, hθ, hle⟩ :=
    sdctBtRunLevels_spec n q_θ α lam quant img Q_θ hQθ
      (Nat.log 2 (numRotPairs n)) (sdctBtInit n θ₀) rfl (fun _ ↦ hθ₀)
  refine ⟨hinv, ?_, hθ, hle⟩
  dsimp only [st, sdctBtRun]
  rw [AngleDecisionTree.nodeCount_eq, hinv]

end SDCTBT

end Papers.arxiv_1610_09152
