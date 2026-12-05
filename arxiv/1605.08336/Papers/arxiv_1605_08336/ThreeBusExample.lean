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

public import Papers.arxiv_1605_08336.ThreeBusConvergence

/-!
# Three-Bus AC Example: Virtual Factor Node, Decoupled Tree, Steps 9–12, and Witnesses

This module completes the formalization of Section IV ("Toy Example", `smartgrid.tex:295–500`) of
Cosovic and Vukobratovic, *Distributed Gauss-Newton Method for AC State Estimation: A Belief
Propagation Approach* (`arXiv:1605.08336v1`):

1. **Virtual factor node (`f_{r_{V₃}}`) and Section IV Footnote 1 irrelevance**:
   `threeBusWithVirtualGraph`, `threeBusVirtualIterate`, `threeBus_virtualFactor_irrelevant`, and
   `threeBusVirtual_exact_wls_of_threeBusInit`.
2. **Decoupled 3-bus angle tree exactness**: `threeBusAngleFactorGraph_mulVec_injective`,
   `threeBusAngle_tree_infoBp_exact_wls`, `threeBusAngle_tree_infoBp_isMinOn_wls`,
   `threeBusAngle_tree_bp_exact_wls`, and `threeBusAngle_tree_bp_isMinOn_wls`.
3. **Closed-form Section IV Steps 9–12 update identities and Step 9 missing-sign repair**:
   `threeBus_factorToVar_P12_theta2`, `threeBus_varToFactor_theta2_P12`,
   `threeBus_marginal_theta2`, `threeBus_outerUpdate_theta2`, `toy7UnnegatedMean`, and
   `toy7_unnegated_ne_repaired`.
4. **Concrete flat-start non-vacuity witnesses (`sampleThreeBus`)**:
   `injective_sampleThreeBusJacobian_flatStart`, `posDef_sampleThreeBusGramMatrix_flatStart`,
   `exists_unique_wls_sampleThreeBus_flatStart`, `exists_infoBp_exact_sampleThreeBus_flatStart`,
   and `exists_tree_bp_exact_sampleThreeBusAngle_flatStart`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_1605_08336

open scoped BigOperators
open Matrix

/-! ### 1. Virtual Factor Node (`f_{r_{V₃}}`) and Section IV Footnote 1 Exact Irrelevance -/

/-- Bipartite incidence relation for the 3-bus graph augmented with `f_{r_{V₃}}` (`none`). -/
def threeBusWithVirtualAdj (m : ThreeBusVar) : Option ThreeBusFactor → Prop
  | some a => threeBusAdj m a
  | none => m = .inr 2

/-- Constructive decidability instance for `threeBusWithVirtualAdj`. -/
instance instDecidableRelThreeBusWithVirtualAdj :
    DecidableRel threeBusWithVirtualAdj := fun m a ↦
  match a with
  | some b => inferInstanceAs (Decidable (threeBusAdj m b))
  | none => inferInstanceAs (Decidable (m = .inr 2))

@[simp]
theorem threeBusWithVirtualAdj_some (m : ThreeBusVar) (a : ThreeBusFactor) :
    threeBusWithVirtualAdj m (some a) ↔ threeBusAdj m a := by
  unfold threeBusWithVirtualAdj; rfl

@[simp]
theorem threeBusWithVirtualAdj_none (m : ThreeBusVar) :
    threeBusWithVirtualAdj m none ↔ m = .inr 2 := by
  unfold threeBusWithVirtualAdj; rfl

/-- Three-bus AC linear-Gaussian factor graph augmented with virtual factor `none` (`f_{r_{V₃}}`)
having residual `0` (`r_{V₃} = 0`) and finite nominal variance `vVirt > 0`. -/
def threeBusWithVirtualGraph (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt) :
    LinearGaussianFactorGraph ThreeBusVar (Option ThreeBusFactor) where
  adj := threeBusWithVirtualAdj
  r
    | some a => threeBusResiduals p θ V a
    | none => 0
  v
    | some a => threeBusVariances p a
    | none => vVirt
  hv
    | some a => threeBusVariances_pos p a
    | none => hvVirt
  J := Matrix.of fun a m ↦
    match a with
    | some b => threeBusJacobian p θ V b m
    | none => if m = .inr 2 then 1 else 0
  J_support m a hadj := by
    cases a with
    | some b =>
      rw [threeBusWithVirtualAdj_some] at hadj
      exact threeBusJacobian_support p θ V m b hadj
    | none =>
      have hm : m ≠ .inr 2 := fun h ↦ hadj ((threeBusWithVirtualAdj_none m).mpr h)
      simp [Matrix.of_apply, hm]

@[simp]
theorem threeBusWithVirtualGraph_adj (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt) :
    (threeBusWithVirtualGraph p θ V vVirt hvVirt).adj = threeBusWithVirtualAdj := by
  unfold threeBusWithVirtualGraph; rfl

@[simp]
theorem threeBusWithVirtualGraph_J_some (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt) (b : ThreeBusFactor) (m : ThreeBusVar) :
    (threeBusWithVirtualGraph p θ V vVirt hvVirt).J (some b) m =
      threeBusJacobian p θ V b m := by
  unfold threeBusWithVirtualGraph; rfl

@[simp]
theorem threeBusWithVirtualGraph_r_some (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt) (b : ThreeBusFactor) :
    (threeBusWithVirtualGraph p θ V vVirt hvVirt).r (some b) =
      threeBusResiduals p θ V b := by
  unfold threeBusWithVirtualGraph; rfl

@[simp]
theorem threeBusWithVirtualGraph_v_some (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt) (b : ThreeBusFactor) :
    (threeBusWithVirtualGraph p θ V vVirt hvVirt).v (some b) =
      threeBusVariances p b := by
  unfold threeBusWithVirtualGraph; rfl

instance instDecidableRelThreeBusWithVirtualGraphAdj (p : ThreeBusNetwork)
    (θ V : Fin 3 → ℝ) (vVirt : ℝ) (hvVirt : 0 < vVirt) :
    DecidableRel (threeBusWithVirtualGraph p θ V vVirt hvVirt).adj := fun m a ↦
  decidable_of_iff (threeBusWithVirtualAdj m a) (by rw [threeBusWithVirtualGraph_adj])

/-- One canonical BP step on the augmented 3-bus graph where virtual factor `none` (`f_{r_{V₃}}`)
repeats `InfoGaussianMsg.uninformative` (`ξ_{V₃} → ∞`) per Footnote 1 (`smartgrid.tex:499`). -/
def threeBusVirtualStep (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt)
    (msg : InfoBPMessages ThreeBusVar (Option ThreeBusFactor)) :
    InfoBPMessages ThreeBusVar (Option ThreeBusFactor) :=
  let FG' := threeBusWithVirtualGraph p θ V vVirt hvVirt
  { varToFactor := infoVarToFactorUpdate FG' msg.factorToVar
    factorToVar := fun a m ↦ match a with
      | some b => infoFactorToVarUpdate FG' msg.varToFactor (some b) m
      | none => InfoGaussianMsg.uninformative }

@[simp]
theorem threeBusVirtualStep_varToFactor (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt)
    (msg : InfoBPMessages ThreeBusVar (Option ThreeBusFactor)) :
    (threeBusVirtualStep p θ V vVirt hvVirt msg).varToFactor =
      infoVarToFactorUpdate (threeBusWithVirtualGraph p θ V vVirt hvVirt) msg.factorToVar := by
  unfold threeBusVirtualStep; rfl

@[simp]
theorem threeBusVirtualStep_factorToVar_some (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt)
    (msg : InfoBPMessages ThreeBusVar (Option ThreeBusFactor))
    (b : ThreeBusFactor) (m : ThreeBusVar) :
    (threeBusVirtualStep p θ V vVirt hvVirt msg).factorToVar (some b) m =
      infoFactorToVarUpdate (threeBusWithVirtualGraph p θ V vVirt hvVirt)
        msg.varToFactor (some b) m := by
  unfold threeBusVirtualStep; rfl

@[simp]
theorem threeBusVirtualStep_factorToVar_none (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt)
    (msg : InfoBPMessages ThreeBusVar (Option ThreeBusFactor)) (m : ThreeBusVar) :
    (threeBusVirtualStep p θ V vVirt hvVirt msg).factorToVar none m =
      InfoGaussianMsg.uninformative := by
  unfold threeBusVirtualStep; rfl

/-- `k`-step synchronous trajectory on the virtual-factor-augmented 3-bus graph. -/
def threeBusVirtualIterate (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt)
    (init : InfoBPMessages ThreeBusVar (Option ThreeBusFactor)) :
    ℕ → InfoBPMessages ThreeBusVar (Option ThreeBusFactor)
  | 0 => init
  | k + 1 =>
    threeBusVirtualStep p θ V vVirt hvVirt
      (threeBusVirtualIterate p θ V vVirt hvVirt init k)

@[simp]
theorem threeBusVirtualIterate_zero (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt)
    (init : InfoBPMessages ThreeBusVar (Option ThreeBusFactor)) :
    threeBusVirtualIterate p θ V vVirt hvVirt init 0 = init := by
  unfold threeBusVirtualIterate; rfl

@[simp]
theorem threeBusVirtualIterate_succ (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt)
    (init : InfoBPMessages ThreeBusVar (Option ThreeBusFactor)) (k : ℕ) :
    threeBusVirtualIterate p θ V vVirt hvVirt init (k + 1) =
      threeBusVirtualStep p θ V vVirt hvVirt
        (threeBusVirtualIterate p θ V vVirt hvVirt init k) := by
  rw [threeBusVirtualIterate]

private lemma threeBusWithVirtualGraph_varNeighbors_ne (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt) {m : ThreeBusVar} (hm : m ≠ .inr 2) :
    (threeBusWithVirtualGraph p θ V vVirt hvVirt).varNeighbors m =
      ((threeBusFactorGraph p θ V).varNeighbors m).map Function.Embedding.some := by
  ext a
  rw [LinearGaussianFactorGraph.mem_varNeighbors, Finset.mem_map]
  cases a with
  | none => simp [hm]
  | some b => simp

private lemma threeBusWithVirtualGraph_varNeighbors_inr_two (p : ThreeBusNetwork)
    (θ V : Fin 3 → ℝ) (vVirt : ℝ) (hvVirt : 0 < vVirt) :
    (threeBusWithVirtualGraph p θ V vVirt hvVirt).varNeighbors (.inr 2) = {some 5, none} := by
  ext a
  cases a with
  | none => simp
  | some b => fin_cases b <;> dsimp <;> simp

private lemma threeBusWithVirtualGraph_factorNeighbors_some (p : ThreeBusNetwork)
    (θ V : Fin 3 → ℝ) (vVirt : ℝ) (hvVirt : 0 < vVirt) (b : ThreeBusFactor) :
    (threeBusWithVirtualGraph p θ V vVirt hvVirt).factorNeighbors (some b) =
      (threeBusFactorGraph p θ V).factorNeighbors b := by
  ext m; simp

/-- **Section IV, Footnote 1 (Virtual Factor Node Irrelevance)**: when the blue virtual factor
`f_{r_{V₃}}` repeats `InfoGaussianMsg.uninformative` (`ξ_{V₃} → ∞`), every step of
`threeBusVirtualIterate` coincides identically with `infoBpIterate (threeBusFactorGraph p θ V)` on
all original edges, and the marginal belief at every variable coincides identically whether or not
`f_{r_{V₃}}` is excluded from marginal calculation. -/
theorem threeBus_virtualFactor_irrelevant (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt)
    (init : InfoBPMessages ThreeBusVar ThreeBusFactor)
    (init' : InfoBPMessages ThreeBusVar (Option ThreeBusFactor))
    (hinit_v2f : ∀ m a, init.varToFactor m a = init'.varToFactor m (some a))
    (hinit_f2v : ∀ a m, init.factorToVar a m = init'.factorToVar (some a) m)
    (hinit_none : init'.factorToVar none (.inr 2) = InfoGaussianMsg.uninformative) (k : ℕ) :
    (∀ m a, (infoBpIterate (threeBusFactorGraph p θ V) init k).varToFactor m a =
      (threeBusVirtualIterate p θ V vVirt hvVirt init' k).varToFactor m (some a)) ∧
    (∀ a m, (infoBpIterate (threeBusFactorGraph p θ V) init k).factorToVar a m =
      (threeBusVirtualIterate p θ V vVirt hvVirt init' k).factorToVar (some a) m) ∧
    ((threeBusVirtualIterate p θ V vVirt hvVirt init' k).factorToVar none (.inr 2) =
      InfoGaussianMsg.uninformative) ∧
    (∀ m, infoMarginal (threeBusFactorGraph p θ V)
        (infoBpIterate (threeBusFactorGraph p θ V) init k).factorToVar m =
      infoMarginal (threeBusWithVirtualGraph p θ V vVirt hvVirt)
        (threeBusVirtualIterate p θ V vVirt hvVirt init' k).factorToVar m) ∧
    (∀ m, infoMarginal (threeBusFactorGraph p θ V)
        (infoBpIterate (threeBusFactorGraph p θ V) init k).factorToVar m =
      { prec := ∑ c ∈
          ((threeBusWithVirtualGraph p θ V vVirt hvVirt).varNeighbors m).erase none,
          ((threeBusVirtualIterate p θ V vVirt hvVirt init' k).factorToVar c m).prec
        info := ∑ c ∈
          ((threeBusWithVirtualGraph p θ V vVirt hvVirt).varNeighbors m).erase none,
          ((threeBusVirtualIterate p θ V vVirt hvVirt init' k).factorToVar c m).info }) := by
  set FG := threeBusFactorGraph p θ V
  set FG' := threeBusWithVirtualGraph p θ V vVirt hvVirt
  have htraj : ∀ n : ℕ,
      (∀ m a, (infoBpIterate FG init n).varToFactor m a =
        (threeBusVirtualIterate p θ V vVirt hvVirt init' n).varToFactor m (some a)) ∧
      (∀ a m, (infoBpIterate FG init n).factorToVar a m =
        (threeBusVirtualIterate p θ V vVirt hvVirt init' n).factorToVar (some a) m) ∧
      ((threeBusVirtualIterate p θ V vVirt hvVirt init' n).factorToVar none (.inr 2) =
        InfoGaussianMsg.uninformative) := by
    intro n
    induction n with
    | zero =>
      simp only [infoBpIterate_zero, threeBusVirtualIterate_zero]
      exact ⟨hinit_v2f, hinit_f2v, hinit_none⟩
    | succ n ih =>
      obtain ⟨ih_v2f, ih_f2v, ih_none⟩ := ih
      set M := infoBpIterate FG init n
      set M' := threeBusVirtualIterate p θ V vVirt hvVirt init' n
      refine ⟨fun m a ↦ ?_, fun a m ↦ ?_, ?_⟩
      · rw [infoBpIterate_succ, infoBpStep_varToFactor, threeBusVirtualIterate_succ,
          threeBusVirtualStep_varToFactor]
        change infoVarToFactorUpdate FG M.factorToVar m a =
          infoVarToFactorUpdate FG' M'.factorToVar m (some a)
        by_cases hm : m = .inr 2
        · subst hm
          have ha5 : a = 5 ∨ a ≠ 5 := em (a = 5)
          have hvn : FG.varNeighbors (.inr 2) = {5} :=
            threeBusFactorGraph_varNeighbors_inr_two p θ V
          have hvn' : FG'.varNeighbors (.inr 2) = {some 5, none} :=
            threeBusWithVirtualGraph_varNeighbors_inr_two p θ V vVirt hvVirt
          rcases ha5 with rfl | hne
          · have her : (FG.varNeighbors (.inr 2)).erase 5 = ∅ := by rw [hvn]; simp
            have her' : (FG'.varNeighbors (.inr 2)).erase (some 5) = {none} := by
              rw [hvn']; decide
            ext
            · rw [infoVarToFactorUpdate_prec, infoVarToFactorUpdate_prec, her, her',
                Finset.sum_empty, Finset.sum_singleton, ih_none,
                InfoGaussianMsg.uninformative_prec]
            · rw [infoVarToFactorUpdate_info, infoVarToFactorUpdate_info, her, her',
                Finset.sum_empty, Finset.sum_singleton, ih_none,
                InfoGaussianMsg.uninformative_info]
          · have her : (FG.varNeighbors (.inr 2)).erase a = {5} := by
              rw [hvn, Finset.erase_eq_of_notMem (by simpa using hne)]
            have hsome_ne : some a ≠ some 5 := fun h ↦ hne (Option.some.inj h)
            have hnone_ne : some a ≠ (none : Option ThreeBusFactor) := by simp
            have her' : (FG'.varNeighbors (.inr 2)).erase (some a) = {some 5, none} := by
              rw [hvn', Finset.erase_eq_of_notMem]
              simp [hsome_ne, hnone_ne]
            have hpair : (some (5 : ThreeBusFactor)) ≠ none := by simp
            ext
            · rw [infoVarToFactorUpdate_prec, infoVarToFactorUpdate_prec, her, her',
                Finset.sum_singleton, Finset.sum_pair hpair, ih_f2v 5 (.inr 2), ih_none,
                InfoGaussianMsg.uninformative_prec, add_zero]
            · rw [infoVarToFactorUpdate_info, infoVarToFactorUpdate_info, her, her',
                Finset.sum_singleton, Finset.sum_pair hpair, ih_f2v 5 (.inr 2), ih_none,
                InfoGaussianMsg.uninformative_info, add_zero]
        · have hvn' : FG'.varNeighbors m = (FG.varNeighbors m).map Function.Embedding.some :=
            threeBusWithVirtualGraph_varNeighbors_ne p θ V vVirt hvVirt hm
          have her' : (FG'.varNeighbors m).erase (some a) =
              ((FG.varNeighbors m).erase a).map Function.Embedding.some := by
            ext x; cases x <;> simp [hvn']
          ext
          · rw [infoVarToFactorUpdate_prec, infoVarToFactorUpdate_prec, her', Finset.sum_map]
            exact Finset.sum_congr rfl fun c _ ↦ by
              simp only [Function.Embedding.some_apply]
              exact congrArg InfoGaussianMsg.prec (ih_f2v c m)
          · rw [infoVarToFactorUpdate_info, infoVarToFactorUpdate_info, her', Finset.sum_map]
            exact Finset.sum_congr rfl fun c _ ↦ by
              simp only [Function.Embedding.some_apply]
              exact congrArg InfoGaussianMsg.info (ih_f2v c m)
      · rw [infoBpIterate_succ, infoBpStep_factorToVar, threeBusVirtualIterate_succ,
          threeBusVirtualStep_factorToVar_some]
        change infoFactorToVarUpdate FG M.varToFactor a m =
          infoFactorToVarUpdate FG' M'.varToFactor (some a) m
        have hfn' : FG'.factorNeighbors (some a) = FG.factorNeighbors a :=
          threeBusWithVirtualGraph_factorNeighbors_some p θ V vVirt hvVirt a
        have hJeq : ∀ x, FG'.J (some a) x = FG.J a x := fun x ↦ by
          dsimp only [FG, FG']
          rw [threeBusFactorGraph_J, threeBusWithVirtualGraph_J_some]
        have hiff :
            (FG.J a m ≠ 0 ∧
              ∀ b ∈ (FG.factorNeighbors a).erase m,
                FG.J a b ≠ 0 → 0 < (M.varToFactor b a).prec) ↔
            (FG'.J (some a) m ≠ 0 ∧
              ∀ b ∈ (FG'.factorNeighbors (some a)).erase m,
                FG'.J (some a) b ≠ 0 → 0 < (M'.varToFactor b (some a)).prec) := by
          simp only [hfn', hJeq]
          constructor <;> rintro ⟨hJm, hb⟩ <;> refine ⟨hJm, fun b hmem hJb ↦ ?_⟩
          · rw [← ih_v2f b a]; exact hb b hmem hJb
          · rw [ih_v2f b a]; exact hb b hmem hJb
        by_cases hc : FG.J a m ≠ 0 ∧
            ∀ b ∈ (FG.factorNeighbors a).erase m, FG.J a b ≠ 0 → 0 < (M.varToFactor b a).prec
        · have hc' := hiff.mp hc
          have hsum_v :
              ∑ b ∈ (FG.factorNeighbors a).erase m, FG.J a b ^ 2 * (M.varToFactor b a).prec⁻¹ =
                ∑ b ∈ (FG'.factorNeighbors (some a)).erase m,
                  FG'.J (some a) b ^ 2 * (M'.varToFactor b (some a)).prec⁻¹ := by
            rw [hfn']
            exact Finset.sum_congr rfl fun b _ ↦ by rw [hJeq b, ih_v2f b a]
          have hsum_m :
              ∑ b ∈ (FG.factorNeighbors a).erase m,
                  FG.J a b * ((M.varToFactor b a).info / (M.varToFactor b a).prec) =
                ∑ b ∈ (FG'.factorNeighbors (some a)).erase m,
                  FG'.J (some a) b *
                    ((M'.varToFactor b (some a)).info / (M'.varToFactor b (some a)).prec) := by
            rw [hfn']
            exact Finset.sum_congr rfl fun b _ ↦ by rw [hJeq b, ih_v2f b a]
          have hvar_eq :
              (FG.J a m ^ 2)⁻¹ *
                (FG.v a + ∑ b ∈ (FG.factorNeighbors a).erase m,
                  FG.J a b ^ 2 * (M.varToFactor b a).prec⁻¹) =
              (FG'.J (some a) m ^ 2)⁻¹ *
                (FG'.v (some a) + ∑ b ∈ (FG'.factorNeighbors (some a)).erase m,
                  FG'.J (some a) b ^ 2 * (M'.varToFactor b (some a)).prec⁻¹) := by
            rw [hJeq m, hsum_v]
            have hv : FG'.v (some a) = FG.v a := by
              dsimp only [FG, FG']
              rw [threeBusFactorGraph_v, threeBusWithVirtualGraph_v_some]
            rw [hv]
          have hmean_eq :
              (FG.J a m)⁻¹ *
                (FG.r a - ∑ b ∈ (FG.factorNeighbors a).erase m,
                  FG.J a b * ((M.varToFactor b a).info / (M.varToFactor b a).prec)) =
              (FG'.J (some a) m)⁻¹ *
                (FG'.r (some a) - ∑ b ∈ (FG'.factorNeighbors (some a)).erase m,
                  FG'.J (some a) b *
                    ((M'.varToFactor b (some a)).info / (M'.varToFactor b (some a)).prec)) := by
            rw [hJeq m, hsum_m]
            have hr : FG'.r (some a) = FG.r a := by
              dsimp only [FG, FG']
              rw [threeBusFactorGraph_r, threeBusWithVirtualGraph_r_some]
            rw [hr]
          rw [infoFactorToVarUpdate_eq_of_pos FG M.varToFactor a m hc.1 hc.2,
            infoFactorToVarUpdate_eq_of_pos FG' M'.varToFactor (some a) m hc'.1 hc'.2]
          ext
          · exact congrArg Inv.inv hvar_eq
          · exact congrArg₂ (· / ·) hmean_eq hvar_eq
        · have hc' : ¬ (FG'.J (some a) m ≠ 0 ∧
              ∀ b ∈ (FG'.factorNeighbors (some a)).erase m,
                FG'.J (some a) b ≠ 0 → 0 < (M'.varToFactor b (some a)).prec) :=
            fun h ↦ hc (hiff.mpr h)
          rw [infoFactorToVarUpdate_eq_uninformative FG M.varToFactor a m hc,
            infoFactorToVarUpdate_eq_uninformative FG' M'.varToFactor (some a) m hc']
      · rw [threeBusVirtualIterate_succ, threeBusVirtualStep_factorToVar_none]
  obtain ⟨hv2f_k, hf2v_k, hnone_k⟩ := htraj k
  refine ⟨hv2f_k, hf2v_k, hnone_k, fun m ↦ ?_, fun m ↦ ?_⟩
  · change infoMarginal FG (infoBpIterate FG init k).factorToVar m =
      infoMarginal FG' (threeBusVirtualIterate p θ V vVirt hvVirt init' k).factorToVar m
    by_cases hm : m = .inr 2
    · subst hm
      have hvn : FG.varNeighbors (.inr 2) = {5} :=
        threeBusFactorGraph_varNeighbors_inr_two p θ V
      have hvn' : FG'.varNeighbors (.inr 2) = {some 5, none} :=
        threeBusWithVirtualGraph_varNeighbors_inr_two p θ V vVirt hvVirt
      have hpair : (some (5 : ThreeBusFactor)) ≠ none := by simp
      ext
      · rw [infoMarginal_prec, infoMarginal_prec, hvn, hvn', Finset.sum_singleton,
          Finset.sum_pair hpair, hf2v_k 5 (.inr 2), hnone_k,
          InfoGaussianMsg.uninformative_prec, add_zero]
      · rw [infoMarginal_info, infoMarginal_info, hvn, hvn', Finset.sum_singleton,
          Finset.sum_pair hpair, hf2v_k 5 (.inr 2), hnone_k,
          InfoGaussianMsg.uninformative_info, add_zero]
    · have hvn' : FG'.varNeighbors m = (FG.varNeighbors m).map Function.Embedding.some :=
        threeBusWithVirtualGraph_varNeighbors_ne p θ V vVirt hvVirt hm
      ext
      · rw [infoMarginal_prec, infoMarginal_prec, hvn', Finset.sum_map]
        exact Finset.sum_congr rfl fun c _ ↦ by
          simp only [Function.Embedding.some_apply]
          exact congrArg InfoGaussianMsg.prec (hf2v_k c m)
      · rw [infoMarginal_info, infoMarginal_info, hvn', Finset.sum_map]
        exact Finset.sum_congr rfl fun c _ ↦ by
          simp only [Function.Embedding.some_apply]
          exact congrArg InfoGaussianMsg.info (hf2v_k c m)
  · change infoMarginal FG (infoBpIterate FG init k).factorToVar m =
      { prec := ∑ c ∈ (FG'.varNeighbors m).erase none,
          ((threeBusVirtualIterate p θ V vVirt hvVirt init' k).factorToVar c m).prec
        info := ∑ c ∈ (FG'.varNeighbors m).erase none,
          ((threeBusVirtualIterate p θ V vVirt hvVirt init' k).factorToVar c m).info }
    by_cases hm : m = .inr 2
    · subst hm
      have hvn : FG.varNeighbors (.inr 2) = {5} :=
        threeBusFactorGraph_varNeighbors_inr_two p θ V
      have hvn' : (FG'.varNeighbors (.inr 2)).erase none = {some 5} := by
        rw [threeBusWithVirtualGraph_varNeighbors_inr_two p θ V vVirt hvVirt]; decide
      ext <;> dsimp only
      · rw [infoMarginal_prec, hvn, hvn', Finset.sum_singleton, Finset.sum_singleton,
          hf2v_k 5 (.inr 2)]
      · rw [infoMarginal_info, hvn, hvn', Finset.sum_singleton, Finset.sum_singleton,
          hf2v_k 5 (.inr 2)]
    · have hnone_not : none ∉ FG'.varNeighbors m := by
        rw [LinearGaussianFactorGraph.mem_varNeighbors, threeBusWithVirtualGraph_adj,
          threeBusWithVirtualAdj_none]
        exact hm
      have her' : (FG'.varNeighbors m).erase none =
          (FG.varNeighbors m).map Function.Embedding.some := by
        rw [Finset.erase_eq_of_notMem hnone_not,
          threeBusWithVirtualGraph_varNeighbors_ne p θ V vVirt hvVirt hm]
      ext <;> dsimp only
      · rw [infoMarginal_prec, her', Finset.sum_map]
        exact Finset.sum_congr rfl fun c _ ↦ by
          simp only [Function.Embedding.some_apply]
          exact congrArg InfoGaussianMsg.prec (hf2v_k c m)
      · rw [infoMarginal_info, her', Finset.sum_map]
        exact Finset.sum_congr rfl fun c _ ↦ by
          simp only [Function.Embedding.some_apply]
          exact congrArg InfoGaussianMsg.info (hf2v_k c m)

/-- Virtual-factor-augmented exact WLS convergence in `k ≥ 3` steps from Section IV initialization
`threeBusInit` (Section IV, Footnote 1). -/
theorem threeBusVirtual_exact_wls_of_threeBusInit (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (vVirt : ℝ) (hvVirt : 0 < vVirt)
    (hJ : ∀ m a, threeBusAdj m a → threeBusJacobian p θ V a m ≠ 0)
    (init' : InfoBPMessages ThreeBusVar (Option ThreeBusFactor))
    (hinit_v2f : ∀ m a, (threeBusInit p θ V).varToFactor m a = init'.varToFactor m (some a))
    (hinit_f2v : ∀ a m, (threeBusInit p θ V).factorToVar a m = init'.factorToVar (some a) m)
    (hinit_none : init'.factorToVar none (.inr 2) = InfoGaussianMsg.uninformative)
    {k : ℕ} (hk : 3 ≤ k) :
    SatisfiesNormalEq (threeBusFactorGraph p θ V).J (threeBusFactorGraph p θ V).v
      (threeBusFactorGraph p θ V).r
      (infoMarginalMean (threeBusWithVirtualGraph p θ V vVirt hvVirt)
        (threeBusVirtualIterate p θ V vVirt hvVirt init' k)) := by
  have hm_eq := (threeBus_virtualFactor_irrelevant p θ V vVirt hvVirt (threeBusInit p θ V) init'
    hinit_v2f hinit_f2v hinit_none k).2.2.2.1
  have hmean :
      infoMarginalMean (threeBusWithVirtualGraph p θ V vVirt hvVirt)
        (threeBusVirtualIterate p θ V vVirt hvVirt init' k) =
      infoMarginalMean (threeBusFactorGraph p θ V)
        (infoBpIterate (threeBusFactorGraph p θ V) (threeBusInit p θ V) k) := by
    ext m
    simp only [infoMarginalMean_apply, hm_eq m]
  rw [hmean]
  exact threeBus_infoBp_exact_wls_of_threeBusInit p θ V hJ hk

/-! ### 2. Decoupled Three-Bus Angle Tree Exactness -/

/-- Unconditional full column rank (`Function.Injective J.mulVec`) of the decoupled 3-bus angle
factor graph from the slack and direct angle measurements (`0, 2, 3`). -/
theorem threeBusAngleFactorGraph_mulVec_injective (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    Function.Injective (threeBusAngleFactorGraph p θ V).J.mulVec := by
  intro dx₁ dx₂ heq
  have h0 := congrFun heq 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    threeBusAngleFactorGraph_J, threeBusAngleFactorEmbed_0,
    threeBusJacobian_zero_inl_zero] at h0
  rw [threeBusJacobian_support p θ V (.inl 1) 0 (by simp),
    threeBusJacobian_support p θ V (.inl 2) 0 (by simp)] at h0
  have hd0 : dx₁ 0 = dx₂ 0 := by linarith
  have h1 := congrFun heq 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    threeBusAngleFactorGraph_J, threeBusAngleFactorEmbed_1,
    threeBusJacobian_two_inl_one] at h1
  rw [threeBusJacobian_support p θ V (.inl 0) 2 (by simp),
    threeBusJacobian_support p θ V (.inl 2) 2 (by simp)] at h1
  have hd1 : dx₁ 1 = dx₂ 1 := by linarith
  have h2 := congrFun heq 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    threeBusAngleFactorGraph_J, threeBusAngleFactorEmbed_2,
    threeBusJacobian_three_inl_two] at h2
  rw [threeBusJacobian_support p θ V (.inl 0) 3 (by simp),
    threeBusJacobian_support p θ V (.inl 1) 3 (by simp)] at h2
  have hd2 : dx₁ 2 = dx₂ 2 := by linarith
  ext i
  fin_cases i
  · exact hd0
  · exact hd1
  · exact hd2

/-- **Exact WLS Convergence on the Decoupled 3-Bus Angle Tree (Canonical Form)**: for any
initialization `init` and any nonzero active angle edge Jacobians, `k ≥ 8` canonical BP iterations
solve the decoupled 3-bus angle WLS normal equations. -/
theorem threeBusAngle_tree_infoBp_exact_wls (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hJ : ∀ m a, threeBusAngleAdj m a → (threeBusAngleFactorGraph p θ V).J a m ≠ 0)
    (init : InfoBPMessages (Fin 3) (Fin 5)) {k : ℕ} (hk : 8 ≤ k) :
    SatisfiesNormalEq (threeBusAngleFactorGraph p θ V).J (threeBusAngleFactorGraph p θ V).v
      (threeBusAngleFactorGraph p θ V).r
      (infoMarginalMean (threeBusAngleFactorGraph p θ V)
        (infoBpIterate (threeBusAngleFactorGraph p θ V) init k)) :=
  tree_infoBp_exact_wls (threeBusAngleFactorGraph p θ V)
    (isTree_threeBusAngleFactorGraph p θ V) (by simpa using hJ)
    (threeBusAngleFactorGraph_mulVec_injective p θ V) init (by simpa using hk)

/-- Global minimization of the decoupled 3-bus angle WLS objective under canonical BP (`k ≥ 8`). -/
theorem threeBusAngle_tree_infoBp_isMinOn_wls (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hJ : ∀ m a, threeBusAngleAdj m a → (threeBusAngleFactorGraph p θ V).J a m ≠ 0)
    (init : InfoBPMessages (Fin 3) (Fin 5)) {k : ℕ} (hk : 8 ≤ k) :
    IsMinOn (wlsObjective (threeBusAngleFactorGraph p θ V).r
        (threeBusAngleFactorGraph p θ V).v (threeBusAngleFactorGraph p θ V).J)
      Set.univ
      (infoMarginalMean (threeBusAngleFactorGraph p θ V)
        (infoBpIterate (threeBusAngleFactorGraph p θ V) init k)) :=
  tree_infoBp_isMinOn_wls (threeBusAngleFactorGraph p θ V)
    (isTree_threeBusAngleFactorGraph p θ V) (by simpa using hJ)
    (threeBusAngleFactorGraph_mulVec_injective p θ V) init (by simpa using hk)

/-- **Exact WLS Convergence on the Decoupled 3-Bus Angle Tree (Variance Form)**: because every edge
of `threeBusAngleFactorGraph` is incident to a degree-`≥ 2` variable (`threeBusAngle_deg2`),
`k ≥ 8` variance-form BP iterations also solve the decoupled angle WLS normal equations. -/
theorem threeBusAngle_tree_bp_exact_wls (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hJ : ∀ m a, threeBusAngleAdj m a → (threeBusAngleFactorGraph p θ V).J a m ≠ 0)
    (init : GaussianBPMessages (Fin 3) (Fin 5)) {k : ℕ} (hk : 8 ≤ k) :
    SatisfiesNormalEq (threeBusAngleFactorGraph p θ V).J (threeBusAngleFactorGraph p θ V).v
      (threeBusAngleFactorGraph p θ V).r
      (bpMarginalMean (threeBusAngleFactorGraph p θ V)
        (bpIterate (threeBusAngleFactorGraph p θ V) init k)) :=
  tree_bp_exact_wls (threeBusAngleFactorGraph p θ V)
    (isTree_threeBusAngleFactorGraph p θ V) (by simpa using hJ)
    (threeBusAngle_deg2 p θ V) init (by simpa using hk)

/-- Global minimization of the decoupled 3-bus angle WLS objective under variance-form BP. -/
theorem threeBusAngle_tree_bp_isMinOn_wls (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (hJ : ∀ m a, threeBusAngleAdj m a → (threeBusAngleFactorGraph p θ V).J a m ≠ 0)
    (init : GaussianBPMessages (Fin 3) (Fin 5)) {k : ℕ} (hk : 8 ≤ k) :
    IsMinOn (wlsObjective (threeBusAngleFactorGraph p θ V).r
        (threeBusAngleFactorGraph p θ V).v (threeBusAngleFactorGraph p θ V).J)
      Set.univ
      (bpMarginalMean (threeBusAngleFactorGraph p θ V)
        (bpIterate (threeBusAngleFactorGraph p θ V) init k)) :=
  tree_bp_isMinOn_wls (threeBusAngleFactorGraph p θ V)
    (isTree_threeBusAngleFactorGraph p θ V) (by simpa using hJ)
    (threeBusAngle_deg2 p θ V) init (by simpa using hk)

/-! ### 3. Closed-Form Update Identities (Steps 9–12) and Step 9 Missing-Sign Counterexample -/

/-- Closed-form factor-to-variable update from `f_{r_{P₁₂}}` (`4`) to `Δθ₂` (`.inl 1`)
corresponding to the repaired Section IV Step 9 display (`smartgrid.tex:411–438`). -/
theorem threeBus_factorToVar_P12_theta2 (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (v2f : ThreeBusVar → ThreeBusFactor → GaussianMsg) :
    let FG := threeBusFactorGraph p θ V
    (factorToVarUpdate FG v2f 4 (.inl 1)).mean =
      (FG.J 4 (.inl 1))⁻¹ *
        (FG.r 4 - FG.J 4 (.inl 0) * (v2f (.inl 0) 4).mean -
          FG.J 4 (.inr 0) * (v2f (.inr 0) 4).mean -
          FG.J 4 (.inr 1) * (v2f (.inr 1) 4).mean) ∧
    (factorToVarUpdate FG v2f 4 (.inl 1)).var =
      (FG.J 4 (.inl 1) ^ 2)⁻¹ *
        (FG.v 4 + FG.J 4 (.inl 0) ^ 2 * (v2f (.inl 0) 4).var +
          FG.J 4 (.inr 0) ^ 2 * (v2f (.inr 0) 4).var +
          FG.J 4 (.inr 1) ^ 2 * (v2f (.inr 1) 4).var) := by
  intro FG
  have her : (FG.factorNeighbors 4).erase (.inl 1) = {.inl 0, .inr 0, .inr 1} := by
    rw [threeBusFactorGraph_factorNeighbors_four]; decide
  constructor
  · rw [factorToVarUpdate_mean, factorToVarMean_def, her,
      Finset.sum_insert (by decide : (.inl 0 : ThreeBusVar) ∉ ({.inr 0, .inr 1} : Finset _)),
      Finset.sum_pair (by decide : (.inr 0 : ThreeBusVar) ≠ .inr 1)]
    ring
  · rw [factorToVarUpdate_var, factorToVarVariance_def, her,
      Finset.sum_insert (by decide : (.inl 0 : ThreeBusVar) ∉ ({.inr 0, .inr 1} : Finset _)),
      Finset.sum_pair (by decide : (.inr 0 : ThreeBusVar) ≠ .inr 1)]
    ring

/-- Closed-form variable-to-factor update from `Δθ₂` (`.inl 1`) to `f_{r_{P₁₂}}` (`4`)
corresponding to the Section IV Step 10 display (`smartgrid.tex:450–462`). -/
theorem threeBus_varToFactor_theta2_P12 (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (f2v : ThreeBusFactor → ThreeBusVar → GaussianMsg) :
    let FG := threeBusFactorGraph p θ V
    (varToFactorUpdate FG f2v (.inl 1) 4).var⁻¹ =
      (f2v 2 (.inl 1)).var⁻¹ + (f2v 5 (.inl 1)).var⁻¹ ∧
    (varToFactorUpdate FG f2v (.inl 1) 4).mean =
      ((f2v 2 (.inl 1)).mean / (f2v 2 (.inl 1)).var +
        (f2v 5 (.inl 1)).mean / (f2v 5 (.inl 1)).var) *
          (varToFactorUpdate FG f2v (.inl 1) 4).var := by
  intro FG
  have her : (FG.varNeighbors (.inl 1)).erase 4 = {2, 5} := by
    rw [threeBusFactorGraph_varNeighbors_inl_one]; decide
  constructor
  · rw [varToFactorUpdate_var, aggVariance_def, her,
      Finset.sum_pair (by decide : (2 : Fin 6) ≠ 5), inv_inv]
  · rw [varToFactorUpdate_mean, aggMean_def, varToFactorUpdate_var, her,
      Finset.sum_pair (by decide : (2 : Fin 6) ≠ 5)]

/-- Closed-form marginal precision and mean at `Δθ₂` (`.inl 1`) corresponding to the Section IV
Step 11 display (`smartgrid.tex:477–490`). -/
theorem threeBus_marginal_theta2 (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (f2v : ThreeBusFactor → ThreeBusVar → GaussianMsg) :
    let FG := threeBusFactorGraph p θ V
    (marginalInference FG f2v (.inl 1)).var⁻¹ =
      (f2v 2 (.inl 1)).var⁻¹ + (f2v 4 (.inl 1)).var⁻¹ + (f2v 5 (.inl 1)).var⁻¹ ∧
    (marginalInference FG f2v (.inl 1)).mean =
      ((f2v 2 (.inl 1)).mean / (f2v 2 (.inl 1)).var +
        (f2v 4 (.inl 1)).mean / (f2v 4 (.inl 1)).var +
        (f2v 5 (.inl 1)).mean / (f2v 5 (.inl 1)).var) *
          (marginalInference FG f2v (.inl 1)).var := by
  intro FG
  have hvn := threeBusFactorGraph_varNeighbors_inl_one p θ V
  constructor
  · rw [marginalInference_var, aggVariance_def, hvn,
      Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({4, 5} : Finset ThreeBusFactor)),
      Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5), inv_inv]
    ring
  · rw [marginalInference_mean, aggMean_def, marginalInference_var, hvn,
      Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({4, 5} : Finset ThreeBusFactor)),
      Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5)]
    ring

/-- Outer Gauss-Newton state update at `θ₂` (Section IV Step 12, `smartgrid.tex:494–496`), in both
variance and canonical information forms. -/
theorem threeBus_outerUpdate_theta2 (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (msg : GaussianBPMessages ThreeBusVar ThreeBusFactor)
    (imsg : InfoBPMessages ThreeBusVar ThreeBusFactor) :
    let FG := threeBusFactorGraph p θ V
    gaussNewtonOuterStep (Sum.elim θ V) (bpMarginalMean FG msg) (.inl 1) =
      θ 1 + (marginalInference FG msg.factorToVar (.inl 1)).mean ∧
    gaussNewtonOuterStep (Sum.elim θ V) (infoMarginalMean FG imsg) (.inl 1) =
      θ 1 + (infoMarginal FG imsg.factorToVar (.inl 1)).mean := by
  refine ⟨?_, ?_⟩
  · simp [gaussNewtonOuterStep_apply, bpMarginalMean_apply]
  · simp [gaussNewtonOuterStep_apply, infoMarginalMean_apply, InfoGaussianMsg.mean_def]

/-- Literal source formula for Section IV Step 9 (`smartgrid.tex:418`) where a missing subtraction
sign before `C_{P₁₂, ΔV₂} · r_{ΔV₂ → f_{r_{P₁₂}}}` causes adjacent products to multiply. -/
def toy7UnnegatedMean (FG : LinearGaussianFactorGraph ThreeBusVar ThreeBusFactor)
    (v2f : ThreeBusVar → ThreeBusFactor → GaussianMsg) : ℝ :=
  (FG.J 4 (.inl 1))⁻¹ *
    (FG.r 4 - FG.J 4 (.inl 0) * (v2f (.inl 0) 4).mean -
      FG.J 4 (.inr 0) * (v2f (.inr 0) 4).mean * (FG.J 4 (.inr 1) * (v2f (.inr 1) 4).mean))

/-- **Section IV Step 9 Discrepancy Counterexample**: on a valid 3-bus network and incoming
messages, the literal formula `toy7UnnegatedMean` at `smartgrid.tex:418` evaluates to `0`, whereas
the repaired Eq. (14) update `threeBus_factorToVar_P12_theta2` evaluates to `-1`. -/
theorem toy7_unnegated_ne_repaired :
    ∃ (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
      (v2f : ThreeBusVar → ThreeBusFactor → GaussianMsg),
      toy7UnnegatedMean (threeBusFactorGraph p θ V) v2f = 0 ∧
      (factorToVarUpdate (threeBusFactorGraph p θ V) v2f 4 (.inl 1)).mean = -1 ∧
      toy7UnnegatedMean (threeBusFactorGraph p θ V) v2f ≠
        (factorToVarUpdate (threeBusFactorGraph p θ V) v2f 4 (.inl 1)).mean := by
  let p : ThreeBusNetwork :=
    { g₁₂ := 1, b₁₂ := -1, g_s₁ := 0, g₂₃ := 1, b₂₃ := -1, g_s₂ := 0
      z_V₁ := 1, z_θ₂ := 0, z_θ₃ := 0, z_P₁₂ := 0, z_P₂₃ := 1
      v_θ₁ := 1, v_V₁ := 1, v_θ₂ := 1, v_θ₃ := 1, v_P₁₂ := 1, v_P₂₃ := 1
      hv_θ₁ := zero_lt_one, hv_V₁ := zero_lt_one, hv_θ₂ := zero_lt_one
      hv_θ₃ := zero_lt_one, hv_P₁₂ := zero_lt_one, hv_P₂₃ := zero_lt_one }
  let θ : Fin 3 → ℝ := fun _ ↦ 0
  let V : Fin 3 → ℝ := fun _ ↦ 1
  let v2f : ThreeBusVar → ThreeBusFactor → GaussianMsg := fun m _ ↦
    match m with
    | .inr 1 => { mean := 1, var := 1 }
    | _ => { mean := 0, var := 1 }
  have hrep := (threeBus_factorToVar_P12_theta2 p θ V v2f).1
  have hJ41 : (threeBusFactorGraph p θ V).J 4 (.inl 1) = -1 := by
    simp [p, θ, V]
  have hJ40 : (threeBusFactorGraph p θ V).J 4 (.inl 0) = 1 := by
    simp [p, θ, V]
  have hJ4r0 : (threeBusFactorGraph p θ V).J 4 (.inr 0) = 1 := by
    simp [p, θ, V]; norm_num
  have hJ4r1 : (threeBusFactorGraph p θ V).J 4 (.inr 1) = -1 := by
    simp [p, θ, V]
  have hr4 : (threeBusFactorGraph p θ V).r 4 = 0 := by
    simp [p, θ, V, activePowerFlow_apply]
  have hun : toy7UnnegatedMean (threeBusFactorGraph p θ V) v2f = 0 := by
    simp [toy7UnnegatedMean, hJ41, hr4, hJ40, hJ4r0, hJ4r1, v2f]
  have hrp : (factorToVarUpdate (threeBusFactorGraph p θ V) v2f 4 (.inl 1)).mean = -1 := by
    rw [hrep, hJ41, hr4, hJ40, hJ4r0, hJ4r1]
    norm_num [v2f]
  refine ⟨p, θ, V, v2f, hun, hrp, ?_⟩
  rw [hun, hrp]
  norm_num

/-! ### 4. Concrete Flat-Start Non-Vacuity Witnesses (`sampleThreeBus`) -/

/-- Concrete observable 3-bus radial network instance with `g = 1, b = -1, g_s = 0` on both
branches, unit measurement variances, flat-consistent `(z_V₁, z_θ₂, z_θ₃, z_P₁₂) = (1, 0, 0, 0)`
and nontrivial power flow measurement `z_P₂₃ = 1`. -/
def sampleThreeBus : ThreeBusNetwork where
  g₁₂ := 1
  b₁₂ := -1
  g_s₁ := 0
  g₂₃ := 1
  b₂₃ := -1
  g_s₂ := 0
  z_V₁ := 1
  z_θ₂ := 0
  z_θ₃ := 0
  z_P₁₂ := 0
  z_P₂₃ := 1
  v_θ₁ := 1
  v_V₁ := 1
  v_θ₂ := 1
  v_θ₃ := 1
  v_P₁₂ := 1
  v_P₂₃ := 1
  hv_θ₁ := zero_lt_one
  hv_V₁ := zero_lt_one
  hv_θ₂ := zero_lt_one
  hv_θ₃ := zero_lt_one
  hv_P₁₂ := zero_lt_one
  hv_P₂₃ := zero_lt_one

private lemma sampleThreeBus_J_entries :
    let θ : Fin 3 → ℝ := fun _ ↦ 0
    let V : Fin 3 → ℝ := fun _ ↦ 1
    threeBusJacobian sampleThreeBus θ V 0 (.inl 0) = 1 ∧
    threeBusJacobian sampleThreeBus θ V 1 (.inr 0) = 1 ∧
    threeBusJacobian sampleThreeBus θ V 2 (.inl 1) = 1 ∧
    threeBusJacobian sampleThreeBus θ V 3 (.inl 2) = 1 ∧
    threeBusJacobian sampleThreeBus θ V 4 (.inl 0) = 1 ∧
    threeBusJacobian sampleThreeBus θ V 4 (.inl 1) = -1 ∧
    threeBusJacobian sampleThreeBus θ V 4 (.inr 0) = 1 ∧
    threeBusJacobian sampleThreeBus θ V 4 (.inr 1) = -1 ∧
    threeBusJacobian sampleThreeBus θ V 5 (.inl 1) = 1 ∧
    threeBusJacobian sampleThreeBus θ V 5 (.inl 2) = -1 ∧
    threeBusJacobian sampleThreeBus θ V 5 (.inr 1) = 1 ∧
    threeBusJacobian sampleThreeBus θ V 5 (.inr 2) = -1 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [sampleThreeBus]
  all_goals norm_num

private lemma sampleThreeBus_edge_ne_zero :
    ∀ m a, threeBusAdj m a →
      threeBusJacobian sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1) a m ≠ 0 := by
  obtain ⟨e0, e1, e2, e3, e40, e41, e42, e43, e51, e52, e53, e54⟩ := sampleThreeBus_J_entries
  intro m a ha
  fin_cases a <;> rcases m with i | i <;> fin_cases i <;> dsimp at ha ⊢ <;> simp at ha
  · simp [e0]
  · simp [e1]
  · simp [e2]
  · simp [e3]
  · simp [e40]
  · simp [e41]
  · simp [e42]
  · simp [e43]
  · simp [e51]
  · simp [e52]
  · simp [e53]
  · simp [e54]

private lemma sampleThreeBus_mulVec_eval (dx : ThreeBusVar → ℝ) :
    let J := threeBusJacobian sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)
    J.mulVec dx 0 = dx (.inl 0) ∧
    J.mulVec dx 1 = dx (.inr 0) ∧
    J.mulVec dx 2 = dx (.inl 1) ∧
    J.mulVec dx 3 = dx (.inl 2) ∧
    J.mulVec dx 4 = dx (.inl 0) - dx (.inl 1) + dx (.inr 0) - dx (.inr 1) ∧
    J.mulVec dx 5 = dx (.inl 1) - dx (.inl 2) + dx (.inr 1) - dx (.inr 2) := by
  obtain ⟨e0, e1, e2, e3, e40, e41, e42, e43, e51, e52, e53, e54⟩ := sampleThreeBus_J_entries
  dsimp
  have hsum : ∀ a : ThreeBusFactor,
      (threeBusJacobian sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)).mulVec dx a =
        ∑ m : ThreeBusVar, threeBusJacobian sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1) a m * dx m :=
    fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum 0, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [e0,
      threeBusJacobian_support sampleThreeBus _ _ (.inl 1) 0 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inl 2) 0 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 0) 0 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 1) 0 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 2) 0 (by simp)]
    ring
  · rw [hsum 1, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [e1,
      threeBusJacobian_support sampleThreeBus _ _ (.inl 0) 1 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inl 1) 1 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inl 2) 1 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 1) 1 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 2) 1 (by simp)]
    ring
  · rw [hsum 2, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [e2,
      threeBusJacobian_support sampleThreeBus _ _ (.inl 0) 2 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inl 2) 2 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 0) 2 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 1) 2 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 2) 2 (by simp)]
    ring
  · rw [hsum 3, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [e3,
      threeBusJacobian_support sampleThreeBus _ _ (.inl 0) 3 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inl 1) 3 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 0) 3 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 1) 3 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 2) 3 (by simp)]
    ring
  · rw [hsum 4, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [e40, e41, e42, e43,
      threeBusJacobian_support sampleThreeBus _ _ (.inl 2) 4 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 2) 4 (by simp)]
    ring
  · rw [hsum 5, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [e51, e52, e53, e54,
      threeBusJacobian_support sampleThreeBus _ _ (.inl 0) 5 (by simp),
      threeBusJacobian_support sampleThreeBus _ _ (.inr 0) 5 (by simp)]
    ring

/-- Full column rank (`Function.Injective J.mulVec`) of `sampleThreeBus` at flat start. -/
theorem injective_sampleThreeBusJacobian_flatStart :
    Function.Injective (threeBusJacobian sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)).mulVec := by
  intro dx₁ dx₂ heq
  obtain ⟨h1_0, h1_1, h1_2, h1_3, h1_4, h1_5⟩ := sampleThreeBus_mulVec_eval dx₁
  obtain ⟨h2_0, h2_1, h2_2, h2_3, h2_4, h2_5⟩ := sampleThreeBus_mulVec_eval dx₂
  have r0 : dx₁ (.inl 0) = dx₂ (.inl 0) := by rw [← h1_0, ← h2_0, heq]
  have r1 : dx₁ (.inr 0) = dx₂ (.inr 0) := by rw [← h1_1, ← h2_1, heq]
  have r2 : dx₁ (.inl 1) = dx₂ (.inl 1) := by rw [← h1_2, ← h2_2, heq]
  have r3 : dx₁ (.inl 2) = dx₂ (.inl 2) := by rw [← h1_3, ← h2_3, heq]
  have r4 : dx₁ (.inr 1) = dx₂ (.inr 1) := by
    have h4 := congrFun heq 4
    linarith [h1_4, h2_4, h4, r0, r1, r2]
  have r5 : dx₁ (.inr 2) = dx₂ (.inr 2) := by
    have h5 := congrFun heq 5
    linarith [h1_5, h2_5, h5, r2, r3, r4]
  ext m
  rcases m with i | i <;> fin_cases i
  · exact r0
  · exact r2
  · exact r3
  · exact r1
  · exact r4
  · exact r5

/-- Strict positive definiteness of the weighted Gauss-Newton gain matrix `Jᵀ * W * J` for
`sampleThreeBus` at flat start. -/
theorem posDef_sampleThreeBusGramMatrix_flatStart :
    let FG := threeBusFactorGraph sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)
    (FG.Jᵀ * precisionWeightMatrix FG.v * FG.J).PosDef :=
  posDef_weightedGramMatrix (threeBusFactorGraph sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)).hv
    (by rw [threeBusFactorGraph_J]; exact injective_sampleThreeBusJacobian_flatStart)

private lemma sampleThreeBus_residuals_flatStart :
    let r := threeBusResiduals sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)
    r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 0 ∧ r 3 = 0 ∧ r 4 = 0 ∧ r 5 = 1 := by
  dsimp
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sampleThreeBus, voltageMagMeas_apply]
  · simp [sampleThreeBus, voltageAngleMeas_apply]
  · simp [sampleThreeBus, voltageAngleMeas_apply]
  · simp [sampleThreeBus, activePowerFlow_apply]
  · simp [sampleThreeBus, activePowerFlow_apply]

private lemma sampleThreeBus_dx₀_satisfiesNormalEq :
    let FG := threeBusFactorGraph sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)
    let dx₀ : ThreeBusVar → ℝ := fun | .inr 2 => -1 | _ => 0
    SatisfiesNormalEq FG.J FG.v FG.r dx₀ := by
  intro FG dx₀
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := sampleThreeBus_mulVec_eval dx₀
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := sampleThreeBus_residuals_flatStart
  have hJeq : FG.J.mulVec dx₀ = FG.r := by
    ext a
    dsimp only [FG]
    rw [threeBusFactorGraph_J, threeBusFactorGraph_r]
    fin_cases a
    · change (threeBusJacobian sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)).mulVec dx₀ 0 =
        threeBusResiduals sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1) 0
      rw [m0, r0]
    · change (threeBusJacobian sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)).mulVec dx₀ 1 =
        threeBusResiduals sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1) 1
      rw [m1, r1]; norm_num [dx₀]
    · change (threeBusJacobian sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)).mulVec dx₀ 2 =
        threeBusResiduals sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1) 2
      rw [m2, r2]
    · change (threeBusJacobian sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)).mulVec dx₀ 3 =
        threeBusResiduals sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1) 3
      rw [m3, r3]
    · change (threeBusJacobian sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)).mulVec dx₀ 4 =
        threeBusResiduals sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1) 4
      rw [m4, r4]; norm_num [dx₀]
    · change (threeBusJacobian sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)).mulVec dx₀ 5 =
        threeBusResiduals sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1) 5
      rw [m5, r5]; norm_num [dx₀]
  rw [satisfiesNormalEq_def, ← Matrix.mulVec_mulVec, hJeq]

/-- Existence and uniqueness of the non-trivial WLS normal-equation solution (`ΔV₃ = -1 ≠ 0`) for
`sampleThreeBus` at flat start. -/
theorem exists_unique_wls_sampleThreeBus_flatStart :
    let FG := threeBusFactorGraph sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)
    ∃! dx : ThreeBusVar → ℝ, SatisfiesNormalEq FG.J FG.v FG.r dx :=
  unique_normalEq_of_injective
    (threeBusFactorGraph sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)).hv
    (by rw [threeBusFactorGraph_J]; exact injective_sampleThreeBusJacobian_flatStart)
    (threeBusFactorGraph sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)).r

/-- Non-vacuity witness on the full loopy 3-bus AC factor graph at flat start (`threeBusFlatStart`):
all edge Jacobians are nonzero, `Jᵀ W J` is positive definite, and canonical BP converges in
`k ≥ 6` steps from any `init` (and `k ≥ 3` steps from `threeBusInit`) to the unique non-trivial
WLS minimizer with `ΔV₃ = -1 ≠ 0`. -/
theorem exists_infoBp_exact_sampleThreeBus_flatStart
    (init : InfoBPMessages ThreeBusVar ThreeBusFactor) :
    let FG := threeBusFactorGraph sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)
    Sum.elim (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)) = threeBusFlatStart ∧
    (∀ m a, threeBusAdj m a → FG.J a m ≠ 0) ∧
    Function.Injective FG.J.mulVec ∧
    (∀ {k : ℕ}, 6 ≤ k →
      SatisfiesNormalEq FG.J FG.v FG.r (infoMarginalMean FG (infoBpIterate FG init k)) ∧
      IsMinOn (wlsObjective FG.r FG.v FG.J) Set.univ
        (infoMarginalMean FG (infoBpIterate FG init k)) ∧
      infoMarginalMean FG (infoBpIterate FG init k) (.inr 2) = -1) ∧
    (∀ {k : ℕ}, 3 ≤ k →
      SatisfiesNormalEq FG.J FG.v FG.r
        (infoMarginalMean FG
          (infoBpIterate FG (threeBusInit sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)) k)) ∧
      infoMarginalMean FG
        (infoBpIterate FG (threeBusInit sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)) k)
        (.inr 2) = -1) := by
  intro FG
  have hflat :
      Sum.elim (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)) = threeBusFlatStart := by
    ext v; cases v <;> simp
  have huniq := exists_unique_wls_sampleThreeBus_flatStart
  have hJfg : ∀ m a, threeBusAdj m a → FG.J a m ≠ 0 := fun m a ha ↦ by
    dsimp only [FG]; rw [threeBusFactorGraph_J]
    exact sampleThreeBus_edge_ne_zero m a ha
  have hinjFg : Function.Injective FG.J.mulVec := by
    dsimp only [FG]; rw [threeBusFactorGraph_J]
    exact injective_sampleThreeBusJacobian_flatStart
  refine ⟨hflat, hJfg, hinjFg, fun {k} hk ↦ ?_, fun {k} hk ↦ ?_⟩
  · have hsol := threeBus_infoBp_exact_wls sampleThreeBus _ _ sampleThreeBus_edge_ne_zero init hk
    have hmin := threeBus_infoBp_isMinOn_wls sampleThreeBus _ _ sampleThreeBus_edge_ne_zero init hk
    have heq : infoMarginalMean FG (infoBpIterate FG init k) =
        fun | .inr 2 => (-1 : ℝ) | _ => 0 :=
      huniq.unique hsol sampleThreeBus_dx₀_satisfiesNormalEq
    refine ⟨hsol, hmin, ?_⟩
    rw [heq]; rfl
  · have hsol := threeBus_infoBp_exact_wls_of_threeBusInit sampleThreeBus _ _
      sampleThreeBus_edge_ne_zero hk
    have heq : infoMarginalMean FG
        (infoBpIterate FG (threeBusInit sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)) k) =
        fun | .inr 2 => (-1 : ℝ) | _ => 0 :=
      huniq.unique hsol sampleThreeBus_dx₀_satisfiesNormalEq
    refine ⟨hsol, ?_⟩
    rw [heq]; rfl

/-- Non-vacuity witness for the decoupled 3-bus angle tree (`threeBusAngleFactorGraph`) at flat
start: tree topology, nonzero edge Jacobians, positive-definite gain matrix, and exact WLS
convergence in both canonical (`infoBpIterate`) and variance (`bpIterate`) forms (`k ≥ 8`). -/
theorem exists_tree_bp_exact_sampleThreeBusAngle_flatStart :
    let FGa := threeBusAngleFactorGraph sampleThreeBus (fun _ ↦ 0) (fun _ ↦ 1)
    let initI : InfoBPMessages (Fin 3) (Fin 5) :=
      { varToFactor := fun _ _ ↦ InfoGaussianMsg.uninformative
        factorToVar := fun _ _ ↦ InfoGaussianMsg.uninformative }
    let initV : GaussianBPMessages (Fin 3) (Fin 5) :=
      { varToFactor := fun _ _ ↦ { mean := 0, var := 1 }
        factorToVar := fun _ _ ↦ { mean := 0, var := 1 } }
    FGa.bipartiteGraph.IsTree ∧
    (∀ m a, threeBusAngleAdj m a → FGa.J a m ≠ 0) ∧
    (FGa.Jᵀ * precisionWeightMatrix FGa.v * FGa.J).PosDef ∧
    SatisfiesNormalEq FGa.J FGa.v FGa.r (infoMarginalMean FGa (infoBpIterate FGa initI 8)) ∧
    SatisfiesNormalEq FGa.J FGa.v FGa.r (bpMarginalMean FGa (bpIterate FGa initV 8)) := by
  intro FGa initI initV
  have hJ : ∀ m a, threeBusAngleAdj m a → FGa.J a m ≠ 0 := fun m a ha ↦ by
    dsimp only [FGa]; rw [threeBusAngleFactorGraph_J]
    exact sampleThreeBus_edge_ne_zero (.inl m) (threeBusAngleFactorEmbed a)
      ((threeBusAngleAdj_iff m a).mp ha)
  refine ⟨isTree_threeBusAngleFactorGraph sampleThreeBus _ _, hJ,
    posDef_weightedGramMatrix FGa.hv (threeBusAngleFactorGraph_mulVec_injective sampleThreeBus _ _),
    threeBusAngle_tree_infoBp_exact_wls sampleThreeBus _ _ hJ initI (by omega),
    threeBusAngle_tree_bp_exact_wls sampleThreeBus _ _ hJ initV (by omega)⟩

end Papers.arxiv_1605_08336
