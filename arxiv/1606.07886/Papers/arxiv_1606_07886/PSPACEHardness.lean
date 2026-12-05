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

public import Papers.arxiv_1606_07886.GroundPTSComplexity
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.TM2.WindowSpace

/-!
# PSPACE-Hardness and PSPACE-Completeness of PTS Realizability and Survivability

This module formalizes the polynomial-space Turing-machine simulation of Kanovich et al.
(`arXiv:1606.07886`, Section 5.1 & Appendix C, Corollary 1) and establishes unconditional
`PSPACE`-hardness and `PSPACE`-completeness of both `PTSRealizability` and `PTSSurvivability`.

Given any language `A ∈ PSPACE encIn`, we pass to its complement `Aᶜ ∈ PSPACE encIn`, obtain a
deterministic single-tape finite-window Turing machine `M` via
`Cslib.Complexity.mem_PSPACE_exists_boundedTM0` and `Turing.TM0Window.headRange_reaches`, and
compile its finite-window initial configuration `w₀` into a progressive ground PTS whose predicates
`S(i, q)` and `R(i, γ)` faithfully simulate `M` step-for-step using progressive instantaneous rules
(each rule includes the past/present guards `T ≥ T₁` and `T ≥ T₂` and creates facts at `T + 1`).
Because every reachable PTS configuration has a unique lazy successor, realizability and
survivability coincide on the image of the reduction and both hold if and only if `M` rejects
(i.e. `a ∈ A`).

## Main results

* `Papers.arxiv_1606_07886.PTSRealizability_pspaceHard`,
  `Papers.arxiv_1606_07886.PTSRealizability_pspaceComplete`: `PSPACE`-hardness and
  `PSPACE`-completeness of ground PTS realizability (Corollary 1).
* `Papers.arxiv_1606_07886.PTSSurvivability_pspaceHard`,
  `Papers.arxiv_1606_07886.PTSSurvivability_pspaceComplete`: `PSPACE`-hardness and
  `PSPACE`-completeness of ground PTS survivability (Corollary 1).
-/

public section

namespace Papers.arxiv_1606_07886

open Cslib.Complexity Turing Turing.TM0Window Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

section TapeList

variable {Γ Q : Type}

/-- Flattened finite tape of a `TM0Window.Cfg`, ordered left-to-right from index `0` to
`w.size - 1`. -/
private def tapeList (w : TM0Window.Cfg Γ Q) : List Γ :=
  w.left.reverse ++ w.scanned :: w.right

private theorem tapeList_length (w : TM0Window.Cfg Γ Q) : (tapeList w).length = w.size := by
  simp only [tapeList, TM0Window.Cfg.size, List.length_append, List.length_reverse,
    List.length_cons]
  omega

private theorem tapeList_get_head (w : TM0Window.Cfg Γ Q) :
    (tapeList w)[w.left.length]'(by rw [tapeList_length]; simp [TM0Window.Cfg.size]) =
      w.scanned := by
  simp [tapeList]

private theorem tapeList_write (q' : Q) (b : Γ) (w : TM0Window.Cfg Γ Q) :
    tapeList (⟨q', b, w.left, w.right⟩ : TM0Window.Cfg Γ Q) =
      (tapeList w).set w.left.length b := by
  simp [tapeList, List.set_append_right]

private theorem tapeList_move_left (q₁ q₂ : Q) (b : Γ) (L : List Γ) (a : Γ) (R : List Γ) :
    tapeList (⟨q₁, b, L, a :: R⟩ : TM0Window.Cfg Γ Q) =
      tapeList (⟨q₂, a, b :: L, R⟩ : TM0Window.Cfg Γ Q) := by
  simp [tapeList]

private theorem tapeList_move_right (q₁ q₂ : Q) (b : Γ) (L : List Γ) (a : Γ) (R : List Γ) :
    tapeList (⟨q₁, b, a :: L, R⟩ : TM0Window.Cfg Γ Q) =
      tapeList (⟨q₂, a, L, b :: R⟩ : TM0Window.Cfg Γ Q) := by
  simp [tapeList]

end TapeList

private theorem computableInPolyTime_cfgSize {Γ Q : Type} [Finite Γ] [Finite Q] :
    ComputableInPolyTime (fun w : TM0Window.Cfg Γ Q => w.size)
      (encCfg (Γ := Γ) (Q := Q)) encUnary := by
  have hlenL : ComputableInPolyTime (fun w : TM0Window.Cfg Γ Q => w.left.length)
      (encCfg (Γ := Γ) (Q := Q)) encUnary :=
    (length_list (encFinite Γ)).comp (encCfg_left_polyTime id')
  have hlenR : ComputableInPolyTime (fun w : TM0Window.Cfg Γ Q => w.right.length)
      (encCfg (Γ := Γ) (Q := Q)) encUnary :=
    (length_list (encFinite Γ)).comp (encCfg_right_polyTime id')
  exact unary_add' (unary_add' hlenL hlenR) (const 1)

section WindowSimulation

variable {Γ Q : Type} [Fintype Γ] [Fintype Q]

/-- Predicate index `S(i, q)` encoding head position `i` and control state `q`. -/
private noncomputable def predS (i : ℕ) (q : Q) : ℕ :=
  1 + i * (Fintype.card Q + Fintype.card Γ) + (Fintype.equivFin Q q).val

/-- Predicate index `R(i, γ)` encoding cell `i` holding tape symbol `γ`. -/
private noncomputable def predR (i : ℕ) (γ : Γ) : ℕ :=
  1 + i * (Fintype.card Q + Fintype.card Γ) + Fintype.card Q + (Fintype.equivFin Γ γ).val

private theorem predS_bounds {W i : ℕ} (hi : i < W) (q : Q) :
    1 ≤ predS (Γ := Γ) i q ∧ predS (Γ := Γ) i q ≤ W * (Fintype.card Q + Fintype.card Γ) := by
  have hq := (Fintype.equivFin Q q).isLt
  have hmul : (i + 1) * (Fintype.card Q + Fintype.card Γ) ≤
      W * (Fintype.card Q + Fintype.card Γ) := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at hmul
  unfold predS
  omega

private theorem predR_bounds {W i : ℕ} (hi : i < W) (γ : Γ) :
    1 ≤ predR (Q := Q) i γ ∧ predR (Q := Q) i γ ≤ W * (Fintype.card Q + Fintype.card Γ) := by
  have hγ := (Fintype.equivFin Γ γ).isLt
  have hmul : (i + 1) * (Fintype.card Q + Fintype.card Γ) ≤
      W * (Fintype.card Q + Fintype.card Γ) := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at hmul
  unfold predR
  omega

private theorem predS_inj {i₁ i₂ : ℕ} {q₁ q₂ : Q}
    (h : predS (Γ := Γ) i₁ q₁ = predS (Γ := Γ) i₂ q₂) : i₁ = i₂ ∧ q₁ = q₂ := by
  unfold predS at h
  set s := Fintype.card Q + Fintype.card Γ
  have hq1 : (Fintype.equivFin Q q₁).val < s :=
    lt_of_lt_of_le (Fintype.equivFin Q q₁).isLt (by omega)
  have hq2 : (Fintype.equivFin Q q₂).val < s :=
    lt_of_lt_of_le (Fintype.equivFin Q q₂).isLt (by omega)
  have hsub : i₁ * s + (Fintype.equivFin Q q₁).val =
      i₂ * s + (Fintype.equivFin Q q₂).val := by omega
  have hdiv : i₁ = i₂ := by
    have hs : 0 < s := by omega
    have h1 := congrArg (· / s) hsub
    rw [Nat.mul_comm i₁ s, Nat.mul_comm i₂ s, Nat.mul_add_div hs, Nat.mul_add_div hs,
      Nat.div_eq_of_lt hq1, Nat.div_eq_of_lt hq2] at h1
    omega
  subst hdiv
  exact ⟨rfl, (Fintype.equivFin Q).injective (Fin.ext (by omega))⟩

private theorem predR_inj {i₁ i₂ : ℕ} {γ₁ γ₂ : Γ}
    (h : predR (Q := Q) i₁ γ₁ = predR (Q := Q) i₂ γ₂) : i₁ = i₂ ∧ γ₁ = γ₂ := by
  unfold predR at h
  set s := Fintype.card Q + Fintype.card Γ
  have hr1 : Fintype.card Q + (Fintype.equivFin Γ γ₁).val < s := by
    have := (Fintype.equivFin Γ γ₁).isLt; omega
  have hr2 : Fintype.card Q + (Fintype.equivFin Γ γ₂).val < s := by
    have := (Fintype.equivFin Γ γ₂).isLt; omega
  have hsub : i₁ * s + (Fintype.card Q + (Fintype.equivFin Γ γ₁).val) =
      i₂ * s + (Fintype.card Q + (Fintype.equivFin Γ γ₂).val) := by omega
  have hdiv : i₁ = i₂ := by
    have hs : 0 < s := by omega
    have h1 := congrArg (· / s) hsub
    rw [Nat.mul_comm i₁ s, Nat.mul_comm i₂ s, Nat.mul_add_div hs, Nat.mul_add_div hs,
      Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2] at h1
    omega
  subst hdiv
  exact ⟨rfl, (Fintype.equivFin Γ).injective (Fin.ext (by omega))⟩

private theorem predS_ne_predR (i₁ i₂ : ℕ) (q : Q) (γ : Γ) :
    predS (Γ := Γ) i₁ q ≠ predR (Q := Q) i₂ γ := by
  intro h
  unfold predS predR at h
  set s := Fintype.card Q + Fintype.card Γ
  have hq : (Fintype.equivFin Q q).val < Fintype.card Q := (Fintype.equivFin Q q).isLt
  have hγ : (Fintype.equivFin Γ γ).val < Fintype.card Γ := (Fintype.equivFin Γ γ).isLt
  have hsub : i₁ * s + (Fintype.equivFin Q q).val =
      i₂ * s + (Fintype.card Q + (Fintype.equivFin Γ γ).val) := by omega
  have hmod := congrArg (· % s) hsub
  rw [Nat.mul_comm i₁ s, Nat.mul_comm i₂ s, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (by omega : (Fintype.equivFin Q q).val < s),
    Nat.mod_eq_of_lt (by omega : Fintype.card Q + (Fintype.equivFin Γ γ).val < s)] at hmod
  omega

/-- Single TM rule emitted for cell `i`, state `q`, symbol `γ` in window width `W`. -/
private noncomputable def tmRulesAt [Inhabited Q] (M : TM0.Machine Γ Q) (W i : ℕ) (p : Q × Γ) :
    List GroundRule :=
  match M p.1 p.2 with
  | none => []
  | some (q', .write b) =>
      [{ consumed := [predS (Γ := Γ) i p.1, predR (Q := Q) i p.2]
         preserved := []
         created := [(predS (Γ := Γ) i q', 1), (predR (Q := Q) i b, 1)]
         guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2] }]
  | some (q', .move .left) =>
      if decide (1 ≤ i) then
        [{ consumed := [predS (Γ := Γ) i p.1]
           preserved := [predR (Q := Q) i p.2]
           created := [(predS (Γ := Γ) (i - 1) q', 1)]
           guard := [TimeConstraint.ge 0 1] }]
      else []
  | some (q', .move .right) =>
      if decide (i + 1 < W) then
        [{ consumed := [predS (Γ := Γ) i p.1]
           preserved := [predR (Q := Q) i p.2]
           created := [(predS (Γ := Γ) (i + 1) q', 1)]
           guard := [TimeConstraint.ge 0 1] }]
      else []

/-- Finite list of all `(state, symbol)` pairs for `(Q, Γ)`. -/
private noncomputable def tmPairs : List (Q × Γ) :=
  (Finset.univ : Finset (Q × Γ)).toList

/-- **Appendix C Encoding (`encodeWindowTM`)**: compiles a deterministic single-tape finite-window
Turing machine `M`, halting state `q_halt`, accepting cell symbol `c_true`, and initial window
configuration `w₀` into a progressive ground PTS instance of size polynomial in `w₀.size`. -/
private noncomputable def encodeWindowTM [Inhabited Q] (M : TM0.Machine Γ Q) (q_halt : Q)
    (c_true : Γ) (w₀ : TM0Window.Cfg Γ Q) : GroundPTSInstance :=
  { numPreds := w₀.size * (Fintype.card Q + Fintype.card Γ)
    Dmax := 1
    initTime := 0
    initFacts :=
      (predS (Γ := Γ) w₀.left.length w₀.state, 0) ::
        (tapeList w₀).zipIdx.map fun p => (predR (Q := Q) p.2 p.1, 0)
    rules :=
      (List.range w₀.size).flatMap fun i =>
        (tmPairs (Γ := Γ) (Q := Q)).flatMap fun p => tmRulesAt M w₀.size i p
    crit :=
      if decide (2 ≤ w₀.size) then
        [{ useTime := false
           preds := [predS (Γ := Γ) 1 q_halt, predR (Q := Q) 1 c_true]
           guard := [] }]
      else [] }

private theorem encodeWindowTM_isValid [Inhabited Q] (M : TM0.Machine Γ Q) (q_halt : Q)
    (c_true : Γ) (w₀ : TM0Window.Cfg Γ Q) :
    (encodeWindowTM M q_halt c_true w₀).isValid = true := by
  rw [GroundPTSInstance.isValid_iff]
  unfold encodeWindowTM tmPairs
  simp only [List.mem_cons, List.mem_map, List.mem_flatMap,
    List.mem_range, Finset.mem_toList, Finset.mem_univ, true_and]
  refine ⟨?_, ?_, ?_⟩
  · rintro pt (rfl | ⟨⟨γ, i⟩, hmem, rfl⟩)
    · have hlt : w₀.left.length < w₀.size := by simp [TM0Window.Cfg.size]
      have hb := predS_bounds (Γ := Γ) hlt w₀.state
      exact ⟨hb.1, hb.2, by omega⟩
    · have hi : i < w₀.size := by
        rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, heq⟩
        rw [List.length_zipIdx, tapeList_length] at hk
        have := congrArg Prod.snd heq
        simp only [List.getElem_zipIdx, Nat.zero_add] at this
        omega
      have hb := predR_bounds (Q := Q) hi γ
      exact ⟨hb.1, hb.2, by omega⟩
  · rintro r ⟨i, hi, ⟨q, γ⟩, hr⟩
    unfold tmRulesAt at hr
    cases hM : M q γ with
    | none => simp [hM] at hr
    | some res =>
      rcases res with ⟨q', stmt⟩
      cases stmt with
      | write b =>
        simp only [hM, List.mem_singleton] at hr
        subst hr
        rw [GroundRule.isValid_iff]
        have hS1 := predS_bounds (Γ := Γ) hi q
        have hR1 := predR_bounds (Q := Q) hi γ
        have hS2 := predS_bounds (Γ := Γ) hi q'
        have hR2 := predR_bounds (Q := Q) hi b
        refine ⟨⟨by simp, by simp⟩, by simp, ?_, by simp, ?_, ?_, ?_, ?_⟩
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption
        · intro cd hcd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
          rcases hcd with rfl | rfl
          · exact ⟨hS2.1, hS2.2, le_rfl⟩
          · exact ⟨hR2.1, hR2.2, le_rfl⟩
        · exact ⟨(predS (Γ := Γ) i q', 1), by simp, le_rfl⟩
        · exact ⟨by simp, Or.inr (by simp)⟩
        · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> simp
      | move dir =>
        cases dir with
        | left =>
          simp only [hM] at hr
          by_cases h1 : 1 ≤ i
          · simp only [h1, decide_true, ↓reduceIte, List.mem_singleton] at hr
            subst hr
            rw [GroundRule.isValid_iff]
            have hS1 := predS_bounds (Γ := Γ) hi q
            have hR1 := predR_bounds (Q := Q) hi γ
            have hS2 := predS_bounds (Γ := Γ) (by omega : i - 1 < w₀.size) q'
            refine ⟨⟨by simp, by simp⟩, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hS1
            · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hR1
            · intro cd hcd; simp only [List.mem_singleton] at hcd; subst hcd
              exact ⟨hS2.1, hS2.2, le_rfl⟩
            · exact ⟨(predS (Γ := Γ) (i - 1) q', 1), by simp, le_rfl⟩
            · exact ⟨by simp, Or.inl rfl⟩
            · intro c hc; simp only [List.mem_singleton] at hc; subst hc
              simp
          · simp [h1] at hr
        | right =>
          simp only [hM] at hr
          by_cases h1 : i + 1 < w₀.size
          · simp only [h1, decide_true, ↓reduceIte, List.mem_singleton] at hr
            subst hr
            rw [GroundRule.isValid_iff]
            have hS1 := predS_bounds (Γ := Γ) hi q
            have hR1 := predR_bounds (Q := Q) hi γ
            have hS2 := predS_bounds (Γ := Γ) h1 q'
            refine ⟨⟨by simp, by simp⟩, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hS1
            · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hR1
            · intro cd hcd; simp only [List.mem_singleton] at hcd; subst hcd
              exact ⟨hS2.1, hS2.2, le_rfl⟩
            · exact ⟨(predS (Γ := Γ) (i + 1) q', 1), by simp, le_rfl⟩
            · exact ⟨by simp, Or.inl rfl⟩
            · intro c hc; simp only [List.mem_singleton] at hc; subst hc
              simp
          · simp [h1] at hr
  · intro pat hpat
    by_cases h2 : 2 ≤ w₀.size
    · simp only [h2, decide_true, ↓reduceIte, List.mem_singleton] at hpat
      subst hpat
      have hS := predS_bounds (Γ := Γ) (by omega : 1 < w₀.size) q_halt
      have hR := predR_bounds (Q := Q) (by omega : 1 < w₀.size) c_true
      rw [GroundCritPattern.isValid_iff]
      refine ⟨by simp, ?_, by simp⟩
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hS
      · exact hR
    · simp [h2] at hpat

private theorem computableInPolyTime_predS {β : Type} {encB : β ↪ List Bool}
    {i : β → ℕ} {q : β → Q}
    (hi : ComputableInPolyTime i encB encUnary) (hq : ComputableInPolyTime q encB (encFinite Q)) :
    ComputableInPolyTime (fun x => predS (Γ := Γ) (i x) (q x)) encB encNat := by
  have hqIdx : ComputableInPolyTime (fun q : Q => (Fintype.equivFin Q q).val)
      (encFinite Q) encNat := of_finite _
  unfold predS
  exact binary_add'
    (binary_add' (const 1)
      (binary_mul' (unary_to_binary.comp hi) (const (Fintype.card Q + Fintype.card Γ))))
    (hqIdx.comp hq)

private theorem computableInPolyTime_predR {β : Type} {encB : β ↪ List Bool}
    {i : β → ℕ} {γ : β → Γ}
    (hi : ComputableInPolyTime i encB encUnary) (hγ : ComputableInPolyTime γ encB (encFinite Γ)) :
    ComputableInPolyTime (fun x => predR (Q := Q) (i x) (γ x)) encB encNat := by
  have hγIdx : ComputableInPolyTime (fun γ : Γ => (Fintype.equivFin Γ γ).val)
      (encFinite Γ) encNat := of_finite _
  unfold predR
  exact binary_add'
    (binary_add'
      (binary_add' (const 1)
        (binary_mul' (unary_to_binary.comp hi) (const (Fintype.card Q + Fintype.card Γ))))
      (const (Fintype.card Q)))
    (hγIdx.comp hγ)

private theorem poly_cons {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {h : α → β} {t : α → List β}
    (hh : ComputableInPolyTime h encA encB) (ht : ComputableInPolyTime t encA (encList encB)) :
    ComputableInPolyTime (fun x => h x :: t x) encA (encList encB) :=
  (cons encB).comp (hh.prod ht)

private theorem poly_nil {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} :
    ComputableInPolyTime (fun _ : α => ([] : List β)) encA (encList encB) :=
  const []

private theorem poly_pair_nat_const {α : Type} {encA : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encA encNat) (k : ℕ) :
    ComputableInPolyTime (fun x => (f x, k)) encA (encPair encNat encNat) :=
  hf.prod (const k)

private theorem computableInPolyTime_tmRulesAt [Inhabited Q] (M : TM0.Machine Γ Q) (p : Q × Γ) :
    ComputableInPolyTime
      (fun x : TM0Window.Cfg Γ Q × ℕ => tmRulesAt M x.1.size x.2 p)
      (encPair (encCfg (Γ := Γ) (Q := Q)) encUnary) (encList encGroundRule) := by
  let encW := encCfg (Γ := Γ) (Q := Q)
  have hWi : ComputableInPolyTime (fun x : TM0Window.Cfg Γ Q × ℕ => x.1.size)
      (encPair encW encUnary) encUnary :=
    (computableInPolyTime_cfgSize (Γ := Γ) (Q := Q)).comp (fst encW encUnary)
  have hi : ComputableInPolyTime (fun x : TM0Window.Cfg Γ Q × ℕ => x.2)
      (encPair encW encUnary) encUnary := snd encW encUnary
  have hcons1 {f : TM0Window.Cfg Γ Q × ℕ → GroundRule}
      (hf : ComputableInPolyTime f (encPair encW encUnary) encGroundRule) :
      ComputableInPolyTime (fun x => [f x]) (encPair encW encUnary) (encList encGroundRule) :=
    poly_cons hf poly_nil
  unfold tmRulesAt
  cases M p.1 p.2 with
  | none => exact poly_nil
  | some res =>
    rcases res with ⟨q', stmt⟩
    cases stmt with
    | write b =>
      refine hcons1 (computableInPolyTime_mkGroundRule ?_ poly_nil ?_
        (const [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2]))
      · exact poly_cons (computableInPolyTime_predS (Γ := Γ) hi (const p.1))
          (poly_cons (computableInPolyTime_predR (Q := Q) hi (const p.2)) poly_nil)
      · exact poly_cons (poly_pair_nat_const (computableInPolyTime_predS (Γ := Γ) hi (const q')) 1)
          (poly_cons (poly_pair_nat_const (computableInPolyTime_predR (Q := Q) hi (const b)) 1)
            poly_nil)
    | move dir =>
      cases dir with
      | left =>
        refine (unary_le' (const 1) hi).ite (hcons1 (computableInPolyTime_mkGroundRule ?_ ?_ ?_
          (const [TimeConstraint.ge 0 1]))) poly_nil
        · exact poly_cons (computableInPolyTime_predS (Γ := Γ) hi (const p.1)) poly_nil
        · exact poly_cons (computableInPolyTime_predR (Q := Q) hi (const p.2)) poly_nil
        · exact poly_cons (poly_pair_nat_const
            (computableInPolyTime_predS (Γ := Γ) (unary_sub' hi (const 1)) (const q')) 1) poly_nil
      | right =>
        refine (unary_lt' (unary_add' hi (const 1)) hWi).ite
          (hcons1 (computableInPolyTime_mkGroundRule ?_ ?_ ?_
            (const [TimeConstraint.ge 0 1]))) poly_nil
        · exact poly_cons (computableInPolyTime_predS (Γ := Γ) hi (const p.1)) poly_nil
        · exact poly_cons (computableInPolyTime_predR (Q := Q) hi (const p.2)) poly_nil
        · exact poly_cons (poly_pair_nat_const
            (computableInPolyTime_predS (Γ := Γ) (unary_add' hi (const 1)) (const q')) 1) poly_nil

private theorem computableInPolyTime_encodeWindowTM [Inhabited Q] (M : TM0.Machine Γ Q)
    (q_halt : Q) (c_true : Γ) :
    ComputableInPolyTime (encodeWindowTM M q_halt c_true)
      (encCfg (Γ := Γ) (Q := Q)) encGroundPTSInstance := by
  let encW := encCfg (Γ := Γ) (Q := Q)
  have hW : ComputableInPolyTime (fun w : TM0Window.Cfg Γ Q => w.size) encW encUnary :=
    computableInPolyTime_cfgSize
  have hnp : ComputableInPolyTime
      (fun w : TM0Window.Cfg Γ Q => w.size * (Fintype.card Q + Fintype.card Γ)) encW encNat :=
    binary_mul' (unary_to_binary.comp hW) (const (Fintype.card Q + Fintype.card Γ))
  have hlenL : ComputableInPolyTime (fun w : TM0Window.Cfg Γ Q => w.left.length) encW encUnary :=
    (length_list (encFinite Γ)).comp (encCfg_left_polyTime id')
  have htape : ComputableInPolyTime (tapeList (Γ := Γ) (Q := Q))
      encW (encList (encFinite Γ)) := by
    unfold tapeList
    exact (listAppend (encFinite Γ)).comp
      (((listReverse (encFinite Γ)).comp (encCfg_left_polyTime id')).prod
        (poly_cons (encCfg_scanned_polyTime id') (encCfg_right_polyTime id')))
  have hinitFacts : ComputableInPolyTime
      (fun w : TM0Window.Cfg Γ Q =>
        (predS (Γ := Γ) w.left.length w.state, 0) ::
          (tapeList w).zipIdx.map fun p => (predR (Q := Q) p.2 p.1, 0))
      encW (encList (encPair encNat encNat)) :=
    poly_cons (poly_pair_nat_const
        (computableInPolyTime_predS (Γ := Γ) hlenL (encCfg_state_polyTime id')) 0)
      ((map (poly_pair_nat_const (computableInPolyTime_predR (Q := Q)
          (snd (encFinite Γ) encUnary) (fst (encFinite Γ) encUnary)) 0)).comp
        ((zipIdx (encFinite Γ)).comp htape))
  have hrules : ComputableInPolyTime
      (fun w : TM0Window.Cfg Γ Q =>
        (List.range w.size).flatMap fun i =>
          (tmPairs (Γ := Γ) (Q := Q)).flatMap fun p => tmRulesAt M w.size i p)
      encW (encList encGroundRule) :=
    flatMapWithInput (range.comp hW)
      (flatMapConst (tmPairs (Γ := Γ) (Q := Q)) fun p _ => computableInPolyTime_tmRulesAt M p)
  have hcrit : ComputableInPolyTime
      (fun w : TM0Window.Cfg Γ Q =>
        if decide (2 ≤ w.size) then
          [{ useTime := false
             preds := [predS (Γ := Γ) 1 q_halt, predR (Q := Q) 1 c_true]
             guard := [] }]
        else []) encW (encList encGroundCritPattern) :=
    (unary_le' (const 2) hW).ite
      (const ([{ useTime := false
                 preds := [predS (Γ := Γ) 1 q_halt, predR (Q := Q) 1 c_true]
                 guard := [] }] : List GroundCritPattern))
      poly_nil
  unfold encodeWindowTM
  exact computableInPolyTime_mkGroundPTSInstance hnp (const 1) (const 0) hinitFacts hrules hcrit

/-! ### Exact Deterministic Simulation of `TM0Window.step` by `encodeWindowTM` -/

private noncomputable def tapeMultiset (W : ℕ) (tape : List Γ) (hlen : tape.length = W)
    (ts : Fin W → ℕ) :
    Multiset (TimestampedFact (GroundFact (GroundSig (W * (Fintype.card Q + Fintype.card Γ))))) :=
  Multiset.ofList ((List.finRange W).map fun j =>
    ⟨groundFactMk (W * (Fintype.card Q + Fintype.card Γ))
      ⟨predR (Q := Q) j.val (tape[j.val]'(by omega)),
        Nat.lt_succ_of_le (predR_bounds (Q := Q) j.isLt _).2⟩, ts j⟩)

private noncomputable def headFact (W i : ℕ) (hi : i < W) (q : Q) (t : ℕ) :
    TimestampedFact (GroundFact (GroundSig (W * (Fintype.card Q + Fintype.card Γ)))) :=
  ⟨groundFactMk (W * (Fintype.card Q + Fintype.card Γ))
    ⟨predS (Γ := Γ) i q, Nat.lt_succ_of_le (predS_bounds (Γ := Γ) hi q).2⟩, t⟩

private noncomputable def cellFact (W i : ℕ) (hi : i < W) (γ : Γ) (t : ℕ) :
    TimestampedFact (GroundFact (GroundSig (W * (Fintype.card Q + Fintype.card Γ)))) :=
  ⟨groundFactMk (W * (Fintype.card Q + Fintype.card Γ))
    ⟨predR (Q := Q) i γ, Nat.lt_succ_of_le (predR_bounds (Q := Q) hi γ).2⟩, t⟩

private theorem tapeMultiset_extract (W : ℕ) (tape : List Γ) (hlen : tape.length = W)
    (ts : Fin W → ℕ) (i : Fin W) :
    ∃ rest,
      tapeMultiset (Q := Q) W tape hlen ts =
        {cellFact (Q := Q) W i.val i.isLt (tape[i.val]'(by omega)) (ts i)} + rest ∧
      ∀ (b : Γ) (t' : ℕ),
        tapeMultiset (Q := Q) W (tape.set i.val b) (by simpa using hlen)
          (Function.update ts i t') =
        rest + {cellFact (Q := Q) W i.val i.isLt b t'} := by
  let f : Fin W → TimestampedFact
      (GroundFact (GroundSig (W * (Fintype.card Q + Fintype.card Γ)))) := fun j =>
    cellFact (Q := Q) W j.val j.isLt (tape[j.val]'(by omega)) (ts j)
  have hmem : i ∈ List.finRange W := List.mem_finRange i
  have hnodup : (List.finRange W).Nodup := List.nodup_finRange W
  let l := (List.finRange W).erase i
  have hperm : List.Perm (List.finRange W) (i :: l) := List.perm_cons_erase hmem
  let rest := Multiset.ofList (l.map f)
  refine ⟨rest, ?_, fun b t' => ?_⟩
  · have hcoe : Multiset.ofList ((List.finRange W).map f) =
        {f i} + Multiset.ofList (l.map f) := by
      have hp := Multiset.coe_eq_coe.mpr (hperm.map f)
      rw [hp, List.map_cons]
      change (f i ::ₘ Multiset.ofList (l.map f)) = _
      rw [← Multiset.singleton_add]
    exact hcoe
  · let f' : Fin W → TimestampedFact
        (GroundFact (GroundSig (W * (Fintype.card Q + Fintype.card Γ)))) := fun j =>
      cellFact (Q := Q) W j.val j.isLt
        ((tape.set i.val b)[j.val]'(by simpa using hlen ▸ j.isLt)) (Function.update ts i t' j)
    have hfi' : f' i = cellFact (Q := Q) W i.val i.isLt b t' := by
      simp [f', List.getElem_set_self, Function.update_self]
    have hl_nodup : i ∉ l := by
      have hnd := hperm.nodup_iff.mp hnodup
      exact (List.nodup_cons.mp hnd).1
    have hmap_eq : l.map f' = l.map f := by
      refine List.map_congr_left fun j hj => ?_
      have hne : j ≠ i := fun heq => hl_nodup (heq ▸ hj)
      have hneV : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
      simp [f', f, List.getElem_set_ne hneV, Function.update_of_ne hne]
    have hcoe : Multiset.ofList ((List.finRange W).map f') =
        {f' i} + Multiset.ofList (l.map f') := by
      have hp := Multiset.coe_eq_coe.mpr (hperm.map f')
      rw [hp, List.map_cons]
      change (f' i ::ₘ Multiset.ofList (l.map f')) = _
      rw [← Multiset.singleton_add]
    change Multiset.ofList ((List.finRange W).map f') = rest + _
    rw [hcoe, hfi', hmap_eq]
    exact add_comm _ _

/-- Simulation invariant: PTS configuration `S` encodes window configuration `w` of width `W`
in either ready (`waiting = false`, all timestamps `≤ S.globalTime`) or post-rule waiting
(`waiting = true`, head timestamp `= S.globalTime + 1`, all cell timestamps `≤ S.globalTime + 1`)
phase. -/
private def Represents (W : ℕ)
    (S : Configuration (GroundSig (W * (Fintype.card Q + Fintype.card Γ))))
    (w : TM0Window.Cfg Γ Q) (waiting : Bool) : Prop :=
  ∃ (hw : w.size = W) (tS : ℕ) (ts : Fin W → ℕ),
    S.body =
      {headFact (Γ := Γ) W w.left.length (by rw [← hw]; simp [TM0Window.Cfg.size]) w.state tS} +
        tapeMultiset (Q := Q) W (tapeList w) (by rw [tapeList_length, hw]) ts ∧
    (if waiting then
      tS = S.globalTime + 1 ∧ ∀ j, ts j ≤ S.globalTime + 1
     else
      tS ≤ S.globalTime ∧ ∀ j, ts j ≤ S.globalTime)

private theorem represents_mem_predS {W : ℕ}
    {S : Configuration (GroundSig (W * (Fintype.card Q + Fintype.card Γ)))}
    {w : TM0Window.Cfg Γ Q} {waiting : Bool}
    (hrep : Represents W S w waiting)
    {i : ℕ} {hi : i < W} {q : Q} {t : ℕ}
    (hmem : headFact (Γ := Γ) W i hi q t ∈ S.body) :
    i = w.left.length ∧ q = w.state ∧
      (waiting = false → t ≤ S.globalTime) ∧
      (waiting = true → t = S.globalTime + 1) := by
  rcases hrep with ⟨hw, tS, ts, hbody, hts⟩
  rw [hbody, Multiset.mem_add] at hmem
  rcases hmem with h1 | h2
  · rw [Multiset.mem_singleton] at h1
    have hp : predS (Γ := Γ) i q = predS (Γ := Γ) w.left.length w.state := by
      simpa [headFact] using congrArg (fun x => x.fact.pred.val) h1
    have ht : t = tS := congrArg TimestampedFact.time h1
    obtain ⟨rfl, rfl⟩ := predS_inj hp
    refine ⟨rfl, rfl, fun hf => ?_, fun htr => ?_⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hts; omega
    · simp only [htr, ↓reduceIte] at hts; omega
  · simp only [tapeMultiset, Multiset.mem_coe, List.mem_map] at h2
    rcases h2 with ⟨j, -, heq⟩
    have hp := congrArg (fun x => x.fact.pred.val) heq
    simp only [headFact, groundFactMk_pred] at hp
    exact False.elim (predS_ne_predR i j.val q _ hp.symm)

private theorem represents_mem_predR {W : ℕ}
    {S : Configuration (GroundSig (W * (Fintype.card Q + Fintype.card Γ)))}
    {w : TM0Window.Cfg Γ Q} {waiting : Bool}
    (hrep : Represents W S w waiting)
    {i : ℕ} {hi : i < W} {γ : Γ} {t : ℕ}
    (hmem : cellFact (Q := Q) W i hi γ t ∈ S.body) :
    γ = (tapeList w)[i]'(by rw [tapeList_length]; rcases hrep with ⟨hw, _⟩; omega) ∧
      (waiting = false → t ≤ S.globalTime) := by
  rcases hrep with ⟨hw, tS, ts, hbody, hts⟩
  rw [hbody, Multiset.mem_add] at hmem
  rcases hmem with h1 | h2
  · rw [Multiset.mem_singleton] at h1
    have hp := congrArg (fun x => x.fact.pred.val) h1
    simp only [headFact, cellFact, groundFactMk_pred] at hp
    exact False.elim (predS_ne_predR w.left.length i w.state γ hp.symm)
  · simp only [tapeMultiset, Multiset.mem_coe, List.mem_map] at h2
    rcases h2 with ⟨j, -, heq⟩
    have hp : predR (Q := Q) j.val
        ((tapeList w)[j.val]'(by rw [tapeList_length, hw]; exact j.isLt)) =
        predR (Q := Q) i γ := by
      simpa [cellFact] using congrArg (fun x => x.fact.pred.val) heq
    have ht : ts j = t := congrArg TimestampedFact.time heq
    obtain ⟨hji, hγeq⟩ := predR_inj hp
    have hidx : j = ⟨i, hi⟩ := Fin.ext hji
    subst hidx
    refine ⟨hγeq.symm, fun hf => ?_⟩
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hts
    have := hts.2 ⟨i, hi⟩
    omega

private theorem encodeWindowTM_init_represents [Inhabited Q] (M : TM0.Machine Γ Q) (q_halt : Q)
    (c_true : Γ) (w₀ : TM0Window.Cfg Γ Q) :
    Represents w₀.size (encodeWindowTM M q_halt c_true w₀).toInitConfig w₀ false := by
  refine ⟨rfl, 0, fun _ => 0, ?_, by
    simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩⟩
  have hval := encodeWindowTM_isValid M q_halt c_true w₀
  have hbody := (encodeWindowTM M q_halt c_true w₀).toInitBodyList_eq_map hval
  have hS0_le : predS (Γ := Γ) w₀.left.length w₀.state ≤
      w₀.size * (Fintype.card Q + Fintype.card Γ) :=
    (predS_bounds (Γ := Γ) (by simp [TM0Window.Cfg.size]) w₀.state).2
  change Multiset.ofList (encodeWindowTM M q_halt c_true w₀).toInitBodyList = _
  rw [hbody]
  simp only [encodeWindowTM, List.map_cons, List.map_map, hS0_le, ↓reduceIte]
  change (headFact (Γ := Γ) w₀.size w₀.left.length (by simp [TM0Window.Cfg.size]) w₀.state 0 ::ₘ
    Multiset.ofList _) = _
  rw [← Multiset.singleton_add]
  congr 1
  congr 1
  apply List.ext_getElem
  · simp [tapeList_length]
  · intro j hj1 hj2
    have hjW : j < w₀.size := by simpa [tapeList_length] using hj1
    have hRj_le : predR (Q := Q) j ((tapeList w₀)[j]'(by rw [tapeList_length]; exact hjW)) ≤
        w₀.size * (Fintype.card Q + Fintype.card Γ) :=
      (predR_bounds (Q := Q) hjW _).2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_finRange, Nat.zero_add,
      Function.comp_apply, hRj_le, ↓reduceIte]
    rfl

private theorem encodeWindowTM_isCritical_iff [Inhabited Q] (M : TM0.Machine Γ Q) (q_halt : Q)
    (c_true : Γ) (w₀ : TM0Window.Cfg Γ Q) (h2 : 2 ≤ w₀.size)
    {S : Configuration (GroundSig (w₀.size * (Fintype.card Q + Fintype.card Γ)))}
    {w : TM0Window.Cfg Γ Q} {waiting : Bool} (hrep : Represents w₀.size S w waiting) :
    (encodeWindowTM M q_halt c_true w₀).toCriticalSpec.IsCritical S ↔
      w.left.length = 1 ∧ w.state = q_halt ∧ w.scanned = c_true := by
  have h1lt : 1 < w₀.size := by omega
  have hS1 := predS_bounds (Γ := Γ) h1lt q_halt
  have hR1 := predR_bounds (Q := Q) h1lt c_true
  dsimp only [encodeWindowTM]
  rw [CriticalSpec.isCritical_iff]
  simp only [GroundPTSInstance.toCriticalSpec_patterns,
    h2, decide_true, ↓reduceIte, List.mem_singleton]
  constructor
  · rintro ⟨_, ⟨pat, rfl, hp, rfl⟩, σ, τ, -, -, hsub⟩
    have hmemS : headFact (Γ := Γ) w₀.size 1 h1lt q_halt (τ 1) ∈ S.toMultiset :=
      Multiset.mem_of_le hsub (by simp [headFact, hS1.2])
    have hmemR : cellFact (Q := Q) w₀.size 1 h1lt c_true (τ 2) ∈ S.toMultiset :=
      Multiset.mem_of_le hsub (by simp [cellFact, hR1.2])
    have hmemSb : headFact (Γ := Γ) w₀.size 1 h1lt q_halt (τ 1) ∈ S.body := by
      rcases (S.mem_toMultiset_iff _).mp hmemS with heq | hb
      · have hv := congrArg (fun x => x.fact.pred.val) heq
        simp only [headFact, groundFactMk_pred, GroundFact.time_pred, GroundSig_timePred] at hv
        omega
      · exact hb
    have hmemRb : cellFact (Q := Q) w₀.size 1 h1lt c_true (τ 2) ∈ S.body := by
      rcases (S.mem_toMultiset_iff _).mp hmemR with heq | hb
      · have hv := congrArg (fun x => x.fact.pred.val) heq
        simp only [cellFact, groundFactMk_pred, GroundFact.time_pred, GroundSig_timePred] at hv
        omega
      · exact hb
    obtain ⟨hl1, hq1, -, -⟩ := represents_mem_predS hrep hmemSb
    obtain ⟨hγ1, -⟩ := represents_mem_predR hrep hmemRb
    have hsc : (tapeList w)[1]'(by rw [tapeList_length]; rcases hrep with ⟨hw, _⟩; omega) =
        w.scanned := by
      simpa [hl1.symm] using tapeList_get_head w
    exact ⟨hl1.symm, hq1.symm, hsc.symm.trans hγ1.symm⟩
  · rintro ⟨hl1, hq1, hsc1⟩
    rcases hrep with ⟨hw, tS, ts, hbody, -⟩
    have hp : ({ useTime := false
                 preds := [predS (Γ := Γ) 1 q_halt, predR (Q := Q) 1 c_true]
                 guard := [] } : GroundCritPattern).isValid
        (w₀.size * (Fintype.card Q + Fintype.card Γ)) 1 = true := by
      have hv := (GroundPTSInstance.isValid_iff.mp (encodeWindowTM_isValid M q_halt c_true w₀)).2.2
      simp only [encodeWindowTM, h2, decide_true, ↓reduceIte, List.mem_singleton] at hv
      exact hv _ rfl
    refine ⟨_, ⟨_, rfl, hp, rfl⟩, fun _ => groundDummyTerm,
      fun k => if k = 1 then tS else ts ⟨1, h1lt⟩,
      fun _ => groundDummyTerm_wellTyped _, by simp, ?_⟩
    have hscan_eq : (tapeList w)[1]'(by rw [tapeList_length, hw]; exact h1lt) = c_true := by
      have h := tapeList_get_head w
      simpa [hl1, hsc1] using h
    obtain ⟨rest, htm, -⟩ := tapeMultiset_extract (Q := Q) w₀.size (tapeList w)
      (by rw [tapeList_length, hw]) ts ⟨1, h1lt⟩
    rw [hscan_eq] at htm
    have hhead_eq : headFact (Γ := Γ) w₀.size w.left.length
        (by rw [← hw]; simp [TM0Window.Cfg.size]) w.state tS =
        headFact (Γ := Γ) w₀.size 1 h1lt q_halt tS := by
      simp only [headFact, hl1, hq1]
    have hle : Multiset.ofList
        [headFact (Γ := Γ) w₀.size 1 h1lt q_halt tS,
         cellFact (Q := Q) w₀.size 1 h1lt c_true (ts ⟨1, h1lt⟩)] ≤ S.body := by
      rw [hbody, htm, hhead_eq]
      change (headFact (Γ := Γ) w₀.size 1 h1lt q_halt tS ::ₘ
        {cellFact (Q := Q) w₀.size 1 h1lt c_true (ts ⟨1, h1lt⟩)}) ≤ _
      rw [← Multiset.singleton_add, ← add_assoc]
      exact Multiset.le_add_right _ _
    have hle' : Multiset.ofList
        [headFact (Γ := Γ) w₀.size 1 h1lt q_halt tS,
         cellFact (Q := Q) w₀.size 1 h1lt c_true (ts ⟨1, h1lt⟩)] ≤ S.toMultiset :=
      hle.trans (Multiset.le_add_left S.body {⟨GroundFact.time _, S.globalTime⟩})
    have hpre_eq : InstantaneousRule.instPre (fun _ => groundDummyTerm)
        (fun k => if k = 1 then tS else ts ⟨1, h1lt⟩)
        (GroundCritPattern.toCritPattern (w₀.size * (Fintype.card Q + Fintype.card Γ)) 1
          { useTime := false
            preds := [predS (Γ := Γ) 1 q_halt, predR (Q := Q) 1 c_true]
            guard := [] } hp).facts =
        [headFact (Γ := Γ) w₀.size 1 h1lt q_halt tS,
         cellFact (Q := Q) w₀.size 1 h1lt c_true (ts ⟨1, h1lt⟩)] := by
      simp [headFact, cellFact, hS1.2, hR1.2]
    rw [hpre_eq]
    exact hle'

private theorem encodeWindowTM_instStep_iff [Inhabited Q]
    (M : TM0.Machine Γ Q) (q_halt : Q) (c_true : Γ) (w₀ : TM0Window.Cfg Γ Q)
    {S S' : Configuration (GroundSig (w₀.size * (Fintype.card Q + Fintype.card Γ)))}
    {w : TM0Window.Cfg Γ Q} {waiting : Bool} (hrep : Represents w₀.size S w waiting) :
    (∃ r ∈ (encodeWindowTM M q_halt c_true w₀).toTimedMSR.rules, r.AppliesTo S S') →
      waiting = false ∧ ∃ w', TM0Window.step M w = some w' ∧ Represents w₀.size S' w' true := by
  rintro ⟨_, ⟨r, hr_mem, hr_val, rfl⟩, σ, τ, rest, -, hT0, hguard, hpres, hbody1, hT2, hbody2⟩
  dsimp only [encodeWindowTM] at σ rest hT0 hguard hpres hbody1 hT2 hbody2 hr_val
  simp only [encodeWindowTM, tmPairs, List.mem_flatMap, List.mem_range, Finset.mem_toList,
    Finset.mem_univ, true_and] at hr_mem
  rcases hr_mem with ⟨i, hi, ⟨q, γ⟩, hr_at⟩
  have hSi := predS_bounds (Γ := Γ) hi q
  have hRi := predR_bounds (Q := Q) hi γ
  have hT0' : τ 0 = S.globalTime := by simpa using hT0
  have hge1 : τ 1 ≤ S.globalTime := by
    have hg : TimeConstraint.ge 0 1 ∈ r.guard := (GroundRule.isValid_iff.mp hr_val).2.2.2.2.2.2.1.1
    have hev := hguard _ (by simpa using hg)
    simp only [TimeConstraint.eval_ge, hT0'] at hev
    exact hev
  unfold tmRulesAt at hr_at
  cases hM : M q γ with
  | none => simp [hM] at hr_at
  | some res =>
    rcases res with ⟨q', stmt⟩
    cases stmt with
    | write b =>
      simp only [hM, List.mem_singleton] at hr_at
      subst hr_at
      have hS'b := predS_bounds (Γ := Γ) hi q'
      have hR'b := predR_bounds (Q := Q) hi b
      have hcons_eq : InstantaneousRule.instPre σ τ
          (GroundRule.toInstRule (w₀.size * (Fintype.card Q + Fintype.card Γ)) 1
            { consumed := [predS (Γ := Γ) i q, predR (Q := Q) i γ]
              preserved := []
              created := [(predS (Γ := Γ) i q', 1), (predR (Q := Q) i b, 1)]
              guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2] } hr_val).consumed =
          [headFact (Γ := Γ) w₀.size i hi q (τ 1), cellFact (Q := Q) w₀.size i hi γ (τ 2)] := by
        simp [headFact, cellFact, hSi.2, hRi.2]
      have hb1 : S.body = Multiset.ofList
          [headFact (Γ := Γ) w₀.size i hi q (τ 1), cellFact (Q := Q) w₀.size i hi γ (τ 2)] +
          rest := by
        rw [← hcons_eq]; exact hbody1
      have hmemS : headFact (Γ := Γ) w₀.size i hi q (τ 1) ∈ S.body := by rw [hb1]; simp
      have hmemR : cellFact (Q := Q) w₀.size i hi γ (τ 2) ∈ S.body := by rw [hb1]; simp
      obtain ⟨rfl, rfl, -, hwait_false⟩ := represents_mem_predS hrep hmemS
      have hw_false : waiting = false := by
        cases waiting with
        | false => rfl
        | true => have := hwait_false rfl; omega
      subst hw_false
      obtain ⟨hγ_eq, -⟩ := represents_mem_predR hrep hmemR
      have hsc_eq : γ = w.scanned := by
        rw [hγ_eq]; exact tapeList_get_head w
      subst hsc_eq
      refine ⟨rfl, ⟨q', b, w.left, w.right⟩, ?_, ?_⟩
      · simp [TM0Window.step, hM]
      · rcases hrep with ⟨hw, tS, ts, hbodyS, htsS⟩
        obtain ⟨trest, htm, htm_upd⟩ := tapeMultiset_extract (Q := Q) w₀.size (tapeList w)
          (by rw [tapeList_length, hw]) ts ⟨w.left.length, hi⟩
        have hsc_t : (tapeList w)[w.left.length]'(by rw [tapeList_length, hw]; exact hi) =
            w.scanned := tapeList_get_head w
        rw [hsc_t] at htm
        have ht1 : τ 1 = tS := by
          have := hmemS; rw [hbodyS, Multiset.mem_add] at this
          rcases this with h1 | h2
          · rw [Multiset.mem_singleton] at h1; exact congrArg TimestampedFact.time h1
          · simp only [tapeMultiset, Multiset.mem_coe, List.mem_map] at h2
            rcases h2 with ⟨j, -, heq⟩
            exact False.elim (predS_ne_predR _ j.val _ _
              (by simpa [headFact] using (congrArg (fun x => x.fact.pred.val) heq).symm))
        have ht2 : τ 2 = ts ⟨w.left.length, hi⟩ := by
          have := hmemR; rw [hbodyS, Multiset.mem_add] at this
          rcases this with h1 | h2
          · rw [Multiset.mem_singleton] at h1
            exact False.elim (predS_ne_predR _ _ _ _
              (by simpa [headFact, cellFact] using (congrArg (fun x => x.fact.pred.val) h1).symm))
          · simp only [tapeMultiset, Multiset.mem_coe, List.mem_map] at h2
            rcases h2 with ⟨j, -, heq⟩
            have hp := congrArg (fun x => x.fact.pred.val) heq
            simp only [cellFact, groundFactMk_pred] at hp
            have hji := (predR_inj hp).1
            have hj : j = ⟨w.left.length, hi⟩ := Fin.ext hji
            subst hj
            exact (congrArg TimestampedFact.time heq).symm
        have hrest_eq : rest = trest := by
          have hpair : Multiset.ofList
              [headFact (Γ := Γ) w₀.size w.left.length hi w.state (τ 1),
               cellFact (Q := Q) w₀.size w.left.length hi w.scanned (τ 2)] =
              {headFact (Γ := Γ) w₀.size w.left.length hi w.state (τ 1)} +
              {cellFact (Q := Q) w₀.size w.left.length hi w.scanned (τ 2)} := by
            change (_ ::ₘ _ ::ₘ 0) = _
            rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_zero]
          have h1 : ({headFact (Γ := Γ) w₀.size w.left.length hi w.state tS} +
              {cellFact (Q := Q) w₀.size w.left.length hi w.scanned (ts ⟨w.left.length, hi⟩)}) +
              rest =
              ({headFact (Γ := Γ) w₀.size w.left.length hi w.state tS} +
              {cellFact (Q := Q) w₀.size w.left.length hi w.scanned (ts ⟨w.left.length, hi⟩)}) +
              trest := by
            calc ({headFact (Γ := Γ) w₀.size w.left.length hi w.state tS} +
                  {cellFact (Q := Q) w₀.size w.left.length hi w.scanned (ts ⟨w.left.length, hi⟩)}) +
                  rest
                = Multiset.ofList
                    [headFact (Γ := Γ) w₀.size w.left.length hi w.state (τ 1),
                     cellFact (Q := Q) w₀.size w.left.length hi w.scanned (τ 2)] + rest := by
                    rw [hpair, ht1, ht2]
              _ = S.body := hb1.symm
              _ = {headFact (Γ := Γ) w₀.size w.left.length hi w.state tS} +
                  ({cellFact (Q := Q) w₀.size w.left.length hi w.scanned (ts ⟨w.left.length, hi⟩)} +
                    trest) := by rw [hbodyS, htm]
              _ = ({headFact (Γ := Γ) w₀.size w.left.length hi w.state tS} +
                  {cellFact (Q := Q) w₀.size w.left.length hi w.scanned (ts ⟨w.left.length, hi⟩)}) +
                  trest := (add_assoc _ _ _).symm
          exact add_left_cancel h1
        have hcr_eq : InstantaneousRule.instCreated σ S.globalTime
            (GroundRule.toInstRule (w₀.size * (Fintype.card Q + Fintype.card Γ)) 1
              { consumed := [predS (Γ := Γ) w.left.length w.state,
                             predR (Q := Q) w.left.length w.scanned]
                preserved := []
                created := [(predS (Γ := Γ) w.left.length q', 1),
                            (predR (Q := Q) w.left.length b, 1)]
                guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2] } hr_val).created =
            [headFact (Γ := Γ) w₀.size w.left.length hi q' (S.globalTime + 1),
             cellFact (Q := Q) w₀.size w.left.length hi b (S.globalTime + 1)] := by
          simp [headFact, cellFact, hS'b.2, hR'b.2]
        have hb2 : S'.body = rest + Multiset.ofList
            [headFact (Γ := Γ) w₀.size w.left.length hi q' (S.globalTime + 1),
             cellFact (Q := Q) w₀.size w.left.length hi b (S.globalTime + 1)] := by
          rw [← hcr_eq]; exact hbody2
        refine ⟨by simpa [TM0Window.Cfg.size] using hw, S'.globalTime + 1,
          Function.update ts ⟨w.left.length, hi⟩ (S'.globalTime + 1), ?_, ?_⟩
        · rw [hb2, hrest_eq, ← hT2]
          have hpair : Multiset.ofList
              [headFact (Γ := Γ) w₀.size w.left.length hi q' (S'.globalTime + 1),
               cellFact (Q := Q) w₀.size w.left.length hi b (S'.globalTime + 1)] =
              {headFact (Γ := Γ) w₀.size w.left.length hi q' (S'.globalTime + 1)} +
              {cellFact (Q := Q) w₀.size w.left.length hi b (S'.globalTime + 1)} := by
            change (_ ::ₘ _ ::ₘ 0) = _
            rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_zero]
          rw [hpair]
          have hupd := htm_upd b (S'.globalTime + 1)
          have htl : tapeList (⟨q', b, w.left, w.right⟩ : TM0Window.Cfg Γ Q) =
              (tapeList w).set w.left.length b := tapeList_write q' b w
          have htm_eq : tapeMultiset (Q := Q) w₀.size
              (tapeList (⟨q', b, w.left, w.right⟩ : TM0Window.Cfg Γ Q))
              (by rw [tapeList_length]; simpa [TM0Window.Cfg.size] using hw)
              (Function.update ts ⟨w.left.length, hi⟩ (S'.globalTime + 1)) =
              trest + {cellFact (Q := Q) w₀.size w.left.length hi b (S'.globalTime + 1)} := by
            convert hupd using 1
            simp only [tapeMultiset]
            congr 1; refine List.map_congr_left fun j _ => ?_
            simp only [htl]
          rw [htm_eq]
          ac_rfl
        · simp only [↓reduceIte, true_and]
          intro j
          by_cases hj : j = ⟨w.left.length, hi⟩
          · simp [hj]
          · simp only [Function.update_of_ne hj]
            simp only [Bool.false_eq_true, ↓reduceIte] at htsS
            have := htsS.2 j
            omega
    | move dir =>
      cases dir with
      | left =>
        simp only [hM] at hr_at
        by_cases h1 : 1 ≤ i
        · simp only [h1, decide_true, ↓reduceIte, List.mem_singleton] at hr_at
          subst hr_at
          have hS'b := predS_bounds (Γ := Γ) (by omega : i - 1 < w₀.size) q'
          have hcons_eq : InstantaneousRule.instPre σ τ (GroundRule.toInstRule _ 1
              ⟨[predS (Γ := Γ) i q], [predR (Q := Q) i γ], [(predS (Γ := Γ) (i - 1) q', 1)],
                [TimeConstraint.ge 0 1]⟩ hr_val).consumed =
              [headFact (Γ := Γ) w₀.size i hi q (τ 1)] := by
            simp [headFact, hSi.2]
          have hb1 : S.body = {headFact (Γ := Γ) w₀.size i hi q (τ 1)} + rest := by
            rw [hcons_eq, Multiset.coe_singleton] at hbody1; exact hbody1
          have hpr_eq : InstantaneousRule.instPre σ τ (GroundRule.toInstRule _ 1
              ⟨[predS (Γ := Γ) i q], [predR (Q := Q) i γ], [(predS (Γ := Γ) (i - 1) q', 1)],
                [TimeConstraint.ge 0 1]⟩ hr_val).preserved =
              [cellFact (Q := Q) w₀.size i hi γ (τ 2)] := by
            simp [cellFact, hRi.2]
          have hpr : cellFact (Q := Q) w₀.size i hi γ (τ 2) ∈ rest := by
            rw [hpr_eq, Multiset.coe_singleton] at hpres
            change {cellFact (Q := Q) w₀.size i hi γ (τ 2)} ≤ rest at hpres
            exact Multiset.singleton_le.mp hpres
          have hmemS : headFact (Γ := Γ) w₀.size i hi q (τ 1) ∈ S.body := by rw [hb1]; simp
          have hmemR : cellFact (Q := Q) w₀.size i hi γ (τ 2) ∈ S.body := by
            rw [hb1]; exact Multiset.mem_add.mpr (Or.inr hpr)
          obtain ⟨rfl, rfl, -, hwait_false⟩ := represents_mem_predS hrep hmemS
          have hw_false : waiting = false := by
            cases waiting with
            | false => rfl
            | true => have := hwait_false rfl; omega
          subst hw_false
          obtain ⟨hγ_eq, -⟩ := represents_mem_predR hrep hmemR
          have hsc_eq : γ = w.scanned := by rw [hγ_eq]; exact tapeList_get_head w
          subst hsc_eq
          rcases w with ⟨qs, sc, L, R⟩
          cases L with
          | nil => simp at h1
          | cons b L' =>
            refine ⟨rfl, ⟨q', b, L', sc :: R⟩, ?_, ?_⟩
            · simp [TM0Window.step, hM]
            · rcases hrep with ⟨hw, tS, ts, hbodyS, htsS⟩
              have ht1 : τ 1 = tS := by
                have := hmemS; rw [hbodyS, Multiset.mem_add] at this
                rcases this with h1' | h2'
                · rw [Multiset.mem_singleton] at h1'; exact congrArg TimestampedFact.time h1'
                · simp only [tapeMultiset, Multiset.mem_coe, List.mem_map] at h2'
                  rcases h2' with ⟨j, -, heq⟩
                  exact False.elim (predS_ne_predR _ j.val _ _
                    (by simpa [headFact] using (congrArg (fun x => x.fact.pred.val) heq).symm))
              have hrest_eq : rest = tapeMultiset (Q := Q) w₀.size
                  (tapeList (⟨qs, sc, b :: L', R⟩ : TM0Window.Cfg Γ Q))
                  (by rw [tapeList_length, hw]) ts := by
                dsimp only at hbodyS hb1
                apply add_left_cancel (a := {headFact (Γ := Γ) w₀.size (b :: L').length hi qs tS})
                rw [← ht1, ← hb1, hbodyS, ht1]
              have hS'bL : predS (Γ := Γ) L'.length q' ≤
                  w₀.size * (Fintype.card Q + Fintype.card Γ) := hS'b.2
              have hcr_eq : InstantaneousRule.instCreated σ S.globalTime (GroundRule.toInstRule _ 1
                  ⟨[predS (Γ := Γ) (b :: L').length qs], [predR (Q := Q) (b :: L').length sc],
                    [(predS (Γ := Γ) ((b :: L').length - 1) q', 1)],
                    [TimeConstraint.ge 0 1]⟩ hr_val).created =
                  [headFact (Γ := Γ) w₀.size ((b :: L').length - 1)
                    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi) q' (S.globalTime + 1)] := by
                simp [headFact, hS'bL]
              have hb2 : S'.body = rest +
                  {headFact (Γ := Γ) w₀.size ((b :: L').length - 1)
                    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi) q' (S.globalTime + 1)} := by
                dsimp only at hbody2
                rw [hcr_eq, Multiset.coe_singleton] at hbody2; exact hbody2
              have hsz' : (⟨q', b, L', sc :: R⟩ : TM0Window.Cfg Γ Q).size = w₀.size := by
                simp only [TM0Window.Cfg.size, List.length_cons] at hw ⊢; omega
              refine ⟨hsz', S'.globalTime + 1, ts, ?_, ?_⟩
              · rw [hb2, hrest_eq, ← hT2]
                rw [AddCommMagma.add_comm (tapeMultiset (Q := Q) w₀.size _ _ ts)]
                congr 1
                · simp only [tapeMultiset]
                  congr 1; refine List.map_congr_left fun j _ => ?_
                  simp only [tapeList_move_left q' qs]
              · simp only [Bool.false_eq_true, ↓reduceIte] at htsS
                simp only [↓reduceIte, true_and]
                intro j; have := htsS.2 j; omega
        · simp [h1] at hr_at
      | right =>
        simp only [hM] at hr_at
        by_cases h1 : i + 1 < w₀.size
        · simp only [h1, decide_true, ↓reduceIte, List.mem_singleton] at hr_at
          subst hr_at
          have hS'b := predS_bounds (Γ := Γ) h1 q'
          have hcons_eq : InstantaneousRule.instPre σ τ (GroundRule.toInstRule _ 1
              ⟨[predS (Γ := Γ) i q], [predR (Q := Q) i γ], [(predS (Γ := Γ) (i + 1) q', 1)],
                [TimeConstraint.ge 0 1]⟩ hr_val).consumed =
              [headFact (Γ := Γ) w₀.size i hi q (τ 1)] := by
            simp [headFact, hSi.2]
          have hb1 : S.body = {headFact (Γ := Γ) w₀.size i hi q (τ 1)} + rest := by
            rw [hcons_eq, Multiset.coe_singleton] at hbody1; exact hbody1
          have hpr_eq : InstantaneousRule.instPre σ τ (GroundRule.toInstRule _ 1
              ⟨[predS (Γ := Γ) i q], [predR (Q := Q) i γ], [(predS (Γ := Γ) (i + 1) q', 1)],
                [TimeConstraint.ge 0 1]⟩ hr_val).preserved =
              [cellFact (Q := Q) w₀.size i hi γ (τ 2)] := by
            simp [cellFact, hRi.2]
          have hpr : cellFact (Q := Q) w₀.size i hi γ (τ 2) ∈ rest := by
            rw [hpr_eq, Multiset.coe_singleton] at hpres
            change {cellFact (Q := Q) w₀.size i hi γ (τ 2)} ≤ rest at hpres
            exact Multiset.singleton_le.mp hpres
          have hmemS : headFact (Γ := Γ) w₀.size i hi q (τ 1) ∈ S.body := by rw [hb1]; simp
          have hmemR : cellFact (Q := Q) w₀.size i hi γ (τ 2) ∈ S.body := by
            rw [hb1]; exact Multiset.mem_add.mpr (Or.inr hpr)
          obtain ⟨rfl, rfl, -, hwait_false⟩ := represents_mem_predS hrep hmemS
          have hw_false : waiting = false := by
            cases waiting with
            | false => rfl
            | true => have := hwait_false rfl; omega
          subst hw_false
          obtain ⟨hγ_eq, -⟩ := represents_mem_predR hrep hmemR
          have hsc_eq : γ = w.scanned := by rw [hγ_eq]; exact tapeList_get_head w
          subst hsc_eq
          rcases hrep with ⟨hw, tS, ts, hbodyS, htsS⟩
          rcases w with ⟨qs, sc, L, R⟩
          cases R with
          | nil =>
            have hsz : L.length + ([] : List Γ).length + 1 = w₀.size := hw
            simp only [List.length_nil] at hsz; dsimp only at h1; omega
          | cons b R' =>
            refine ⟨rfl, ⟨q', b, sc :: L, R'⟩, ?_, ?_⟩
            · simp [TM0Window.step, hM]
            · have ht1 : τ 1 = tS := by
                have := hmemS; rw [hbodyS, Multiset.mem_add] at this
                rcases this with h1' | h2'
                · rw [Multiset.mem_singleton] at h1'; exact congrArg TimestampedFact.time h1'
                · simp only [tapeMultiset, Multiset.mem_coe, List.mem_map] at h2'
                  rcases h2' with ⟨j, -, heq⟩
                  exact False.elim (predS_ne_predR _ j.val _ _
                    (by simpa [headFact] using (congrArg (fun x => x.fact.pred.val) heq).symm))
              have hrest_eq : rest = tapeMultiset (Q := Q) w₀.size
                  (tapeList (⟨qs, sc, L, b :: R'⟩ : TM0Window.Cfg Γ Q))
                  (by rw [tapeList_length, hw]) ts := by
                dsimp only at hbodyS hb1
                apply add_left_cancel (a := {headFact (Γ := Γ) w₀.size L.length hi qs tS})
                rw [← ht1, ← hb1, hbodyS, ht1]
              have hcr_eq : InstantaneousRule.instCreated σ S.globalTime (GroundRule.toInstRule _ 1
                  ⟨[predS (Γ := Γ) L.length qs], [predR (Q := Q) L.length sc],
                    [(predS (Γ := Γ) (L.length + 1) q', 1)],
                    [TimeConstraint.ge 0 1]⟩ hr_val).created =
                  [headFact (Γ := Γ) w₀.size (L.length + 1) h1 q' (S.globalTime + 1)] := by
                dsimp only at hS'b
                simp [headFact, hS'b.2]
              have hb2 : S'.body = rest +
                  {headFact (Γ := Γ) w₀.size (L.length + 1) h1 q' (S.globalTime + 1)} := by
                dsimp only at hbody2
                rw [hcr_eq, Multiset.coe_singleton] at hbody2; exact hbody2
              have hsz' : (⟨q', b, sc :: L, R'⟩ : TM0Window.Cfg Γ Q).size = w₀.size := by
                simp only [TM0Window.Cfg.size, List.length_cons] at hw ⊢; omega
              refine ⟨hsz', S'.globalTime + 1, ts, ?_, ?_⟩
              · rw [hb2, hrest_eq, ← hT2]
                rw [AddCommMagma.add_comm (tapeMultiset (Q := Q) w₀.size _ _ ts)]
                congr 1
                · simp only [tapeMultiset]
                  congr 1; refine List.map_congr_left fun j _ => ?_
                  simp only [tapeList_move_right q' qs]
              · simp only [Bool.false_eq_true, ↓reduceIte] at htsS
                simp only [↓reduceIte, true_and]
                intro j; have := htsS.2 j; omega
        · simp [h1] at hr_at

private theorem encodeWindowTM_instEnabled_of_step [Inhabited Q]
    (M : TM0.Machine Γ Q) (q_halt : Q) (c_true : Γ) (w₀ : TM0Window.Cfg Γ Q)
    {S : Configuration (GroundSig (w₀.size * (Fintype.card Q + Fintype.card Γ)))}
    {w w' : TM0Window.Cfg Γ Q} (hrep : Represents w₀.size S w false)
    (hstep : TM0Window.step M w = some w') :
    (encodeWindowTM M q_halt c_true w₀).toTimedMSR.SomeInstEnabled S := by
  rcases hrep with ⟨hw, tS, ts, hbody, hts⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hts
  have hval := encodeWindowTM_isValid M q_halt c_true w₀
  have hi : w.left.length < w₀.size := by rw [← hw]; simp [TM0Window.Cfg.size]
  obtain ⟨trest, htm, -⟩ := tapeMultiset_extract (Q := Q) w₀.size (tapeList w)
    (by rw [tapeList_length, hw]) ts ⟨w.left.length, hi⟩
  have hsc : (tapeList w)[w.left.length]'(by rw [tapeList_length, hw]; exact hi) = w.scanned :=
    tapeList_get_head w
  rw [hsc] at htm
  have hSi := predS_bounds (Γ := Γ) hi w.state
  have hRi := predR_bounds (Q := Q) hi w.scanned
  have hrule_val : ∀ r ∈ (encodeWindowTM M q_halt c_true w₀).rules,
      r.isValid (w₀.size * (Fintype.card Q + Fintype.card Γ)) 1 = true :=
    (GroundPTSInstance.isValid_iff.mp hval).2.1
  unfold TM0Window.step at hstep
  cases hM : M w.state w.scanned with
  | none => simp [hM] at hstep
  | some res =>
    rcases res with ⟨q', stmt⟩
    cases stmt with
    | write b =>
      let r : GroundRule :=
        { consumed := [predS (Γ := Γ) w.left.length w.state, predR (Q := Q) w.left.length w.scanned]
          preserved := []
          created := [(predS (Γ := Γ) w.left.length q', 1), (predR (Q := Q) w.left.length b, 1)]
          guard := [TimeConstraint.ge 0 1, TimeConstraint.ge 0 2] }
      have hr_mem : r ∈ (encodeWindowTM M q_halt c_true w₀).rules := by
        simp only [encodeWindowTM, tmPairs, List.mem_flatMap, List.mem_range, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact ⟨w.left.length, hi, (w.state, w.scanned), by simp [tmRulesAt, hM, r]⟩
      have hr_v := hrule_val r hr_mem
      refine ⟨r.toInstRule _ 1 hr_v, ⟨r, hr_mem, hr_v, rfl⟩, ?_⟩
      dsimp only [encodeWindowTM]
      rw [InstantaneousRule.enabledAt_iff]
      refine ⟨fun _ => groundDummyTerm,
        fun k => if k = 0 then S.globalTime else if k = 1 then tS else ts ⟨w.left.length, hi⟩,
        trest, fun _ => groundDummyTerm_wellTyped _, rfl, ?_, ?_, ?_⟩
      · intro c hc
        simp only [GroundRule.toInstRule_guard, r, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simpa using hts.1
        · simpa using hts.2 ⟨w.left.length, hi⟩
      · simp only [GroundRule.toInstRule_preserved, r, List.zipIdx_nil, List.map_nil,
          InstantaneousRule.instPre_nil, Multiset.coe_nil]
        exact Multiset.zero_le _
      · rw [hbody, htm, ← add_assoc]
        congr 1
        simp only [GroundRule.toInstRule_consumed, r, List.zipIdx_cons, List.zipIdx_nil,
          List.map_cons, List.map_nil, InstantaneousRule.instPre_cons,
          InstantaneousRule.instPre_nil, groundPatMk_subst, hSi.2, hRi.2, ↓reduceIte]
        change _ = (headFact (Γ := Γ) w₀.size w.left.length hi w.state tS ::ₘ
          {cellFact (Q := Q) w₀.size w.left.length hi w.scanned (ts ⟨w.left.length, hi⟩)})
        rw [← Multiset.singleton_add]
    | move dir =>
      cases dir with
      | left =>
        have h1 : 1 ≤ w.left.length := by
          cases hL : w.left with
          | nil => simp [hM, hL] at hstep
          | cons _ _ => simp
        let r : GroundRule :=
          { consumed := [predS (Γ := Γ) w.left.length w.state]
            preserved := [predR (Q := Q) w.left.length w.scanned]
            created := [(predS (Γ := Γ) (w.left.length - 1) q', 1)]
            guard := [TimeConstraint.ge 0 1] }
        have hr_mem : r ∈ (encodeWindowTM M q_halt c_true w₀).rules := by
          simp only [encodeWindowTM, tmPairs, List.mem_flatMap, List.mem_range, Finset.mem_toList,
            Finset.mem_univ, true_and]
          exact ⟨w.left.length, hi, (w.state, w.scanned), by simp [tmRulesAt, hM, h1, r]⟩
        have hr_v := hrule_val r hr_mem
        refine ⟨r.toInstRule _ 1 hr_v, ⟨r, hr_mem, hr_v, rfl⟩, ?_⟩
        dsimp only [encodeWindowTM]
        rw [InstantaneousRule.enabledAt_iff]
        refine ⟨fun _ => groundDummyTerm,
          fun k => if k = 0 then S.globalTime else if k = 1 then tS else ts ⟨w.left.length, hi⟩,
          tapeMultiset (Q := Q) w₀.size (tapeList w) (by rw [tapeList_length, hw]) ts,
          fun _ => groundDummyTerm_wellTyped _, rfl, ?_, ?_, ?_⟩
        · intro c hc
          simp only [GroundRule.toInstRule_guard, r, List.mem_singleton] at hc; subst hc
          simpa using hts.1
        · rw [htm]
          simp [r, cellFact, hRi.2]
        · simpa [r, headFact, hSi.2] using hbody
      | right =>
        have h1 : w.left.length + 1 < w₀.size := by
          cases hR : w.right with
          | nil => simp [hM, hR] at hstep
          | cons _ _ =>
            have hsz : w.left.length + w.right.length + 1 = w₀.size := hw
            rw [hR, List.length_cons] at hsz
            omega
        let r : GroundRule :=
          { consumed := [predS (Γ := Γ) w.left.length w.state]
            preserved := [predR (Q := Q) w.left.length w.scanned]
            created := [(predS (Γ := Γ) (w.left.length + 1) q', 1)]
            guard := [TimeConstraint.ge 0 1] }
        have hr_mem : r ∈ (encodeWindowTM M q_halt c_true w₀).rules := by
          simp only [encodeWindowTM, tmPairs, List.mem_flatMap, List.mem_range, Finset.mem_toList,
            Finset.mem_univ, true_and]
          exact ⟨w.left.length, hi, (w.state, w.scanned), by simp [tmRulesAt, hM, h1, r]⟩
        have hr_v := hrule_val r hr_mem
        refine ⟨r.toInstRule _ 1 hr_v, ⟨r, hr_mem, hr_v, rfl⟩, ?_⟩
        dsimp only [encodeWindowTM]
        rw [InstantaneousRule.enabledAt_iff]
        refine ⟨fun _ => groundDummyTerm,
          fun k => if k = 0 then S.globalTime else if k = 1 then tS else ts ⟨w.left.length, hi⟩,
          tapeMultiset (Q := Q) w₀.size (tapeList w) (by rw [tapeList_length, hw]) ts,
          fun _ => groundDummyTerm_wellTyped _, rfl, ?_, ?_, ?_⟩
        · intro c hc
          simp only [GroundRule.toInstRule_guard, r, List.mem_singleton] at hc; subst hc
          simpa using hts.1
        · rw [htm]
          simp [r, cellFact, hRi.2]
        · simpa [r, headFact, hSi.2] using hbody

private theorem encodeWindowTM_lazyStep_spec [Inhabited Q]
    (M : TM0.Machine Γ Q) (q_halt : Q) (c_true : Γ) (w₀ : TM0Window.Cfg Γ Q)
    {S S' : Configuration (GroundSig (w₀.size * (Fintype.card Q + Fintype.card Γ)))}
    {w : TM0Window.Cfg Γ Q} {waiting : Bool} (hrep : Represents w₀.size S w waiting)
    (hlazy : (encodeWindowTM M q_halt c_true w₀).toTimedMSR.LazyStep S S') :
    match waiting with
    | true => Represents w₀.size S' w false
    | false =>
        match TM0Window.step M w with
        | none => Represents w₀.size S' w false
        | some w' => Represents w₀.size S' w' true := by
  dsimp only [encodeWindowTM] at hlazy
  cases waiting with
  | true =>
    rcases hlazy with ⟨r, hr, happ⟩ | ⟨-, rfl⟩
    · have := encodeWindowTM_instStep_iff M q_halt c_true w₀ hrep ⟨r, hr, happ⟩
      simp at this
    · rcases hrep with ⟨hw, tS, ts, hbody, hts⟩
      simp only [↓reduceIte] at hts
      exact ⟨hw, tS, ts, hbody, by simp [hts.1, hts.2]⟩
  | false =>
    cases hst : TM0Window.step M w with
    | none =>
      rcases hlazy with ⟨r, hr, happ⟩ | ⟨-, rfl⟩
      · obtain ⟨-, w', hw', -⟩ := encodeWindowTM_instStep_iff M q_halt c_true w₀ hrep ⟨r, hr, happ⟩
        simp [hst] at hw'
      · rcases hrep with ⟨hw, tS, ts, hbody, hts⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hts
        refine ⟨hw, tS, ts, hbody, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, Configuration.tick_globalTime]
        exact ⟨by omega, fun j => by have := hts.2 j; omega⟩
    | some w' =>
      rcases hlazy with ⟨r, hr, happ⟩ | ⟨hno, -⟩
      · obtain ⟨-, w'', hw'', hrep''⟩ :=
          encodeWindowTM_instStep_iff M q_halt c_true w₀ hrep ⟨r, hr, happ⟩
        rw [hst, Option.some.injEq] at hw''
        exact hw'' ▸ hrep''
      · exact False.elim (hno (encodeWindowTM_instEnabled_of_step M q_halt c_true w₀ hrep hst))

private theorem encodeWindowTM_sim_iff [Inhabited Q]
    (M : TM0.Machine Γ Q) (q_halt : Q) (c_true : Γ)
    (hq_term : M q_halt c_true = none)
    {w₀ d : TM0Window.Cfg Γ Q} (h2 : 2 ≤ w₀.size)
    (hreach : StateTransition.Reaches (TM0Window.step M) w₀ d)
    (hd_term : TM0Window.step M d = none)
    (hd_left : d.left.length = 1) (hd_state : d.state = q_halt) :
    ((encodeWindowTM M q_halt c_true w₀ ∈ PTSRealizability ↔ d.scanned ≠ c_true) ∧
     (encodeWindowTM M q_halt c_true w₀ ∈ PTSSurvivability ↔ d.scanned ≠ c_true)) := by
  let inst := encodeWindowTM M q_halt c_true w₀
  have hval : inst.isValid = true := encodeWindowTM_isValid M q_halt c_true w₀
  -- Decompose `hreach` into a finite step count `N` along `TM0Window.step M`.
  have hN : ∃ N : ℕ, ∃ seq : ℕ → TM0Window.Cfg Γ Q,
      seq 0 = w₀ ∧ seq N = d ∧
      (∀ k < N, TM0Window.step M (seq k) = some (seq (k + 1))) ∧
      (∀ k ≥ N, seq k = d) := by
    clear hd_term hd_left hd_state
    induction hreach with
    | refl => exact ⟨0, fun _ => w₀, rfl, rfl, fun _ hk => by omega, fun _ _ => rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨N, seq, h0, hN, hst, hge⟩ := ih
      refine ⟨N + 1, fun k => if k ≤ N then seq k else c, by simp [h0], by simp, ?_, ?_⟩
      · intro k hk
        by_cases hkn : k < N
        · simp only [show k ≤ N by omega, show k + 1 ≤ N by omega, ↓reduceIte]
          exact hst k hkn
        · have hkeq : k = N := by omega
          rw [hkeq]
          simp only [le_refl, ↓reduceIte, show ¬ (N + 1 ≤ N) by omega, hN]
          exact Option.mem_def.mp hbc
      · intro k hk
        simp only [show ¬ (k ≤ N) by omega, ↓reduceIte]
  obtain ⟨N, seq, hseq0, hseqN, hseq_step, hseq_ge⟩ := hN
  -- Clean exact tracking: `P.cfg n` represents `seq ((n + 1) / 2)` with `waiting = (n % 2 = 1)`
  -- for `n < 2 * N`, and represents `d` with `waiting = false` for `n ≥ 2 * N`.
  have htrack' : ∀ (P : InfTrace inst.toTimedMSR inst.toInitConfig), P.IsLazy →
      ∀ n : ℕ,
        if n < 2 * N then
          Represents (Γ := Γ) (Q := Q) w₀.size (P.cfg n) (seq ((n + 1) / 2)) (decide (n % 2 = 1))
        else
          Represents (Γ := Γ) (Q := Q) w₀.size (P.cfg n) d false := by
    intro P hPlazy n
    induction n with
    | zero =>
      rw [P.start_eq]
      by_cases hN0 : N = 0
      · subst hN0
        simp only [Nat.mul_zero, lt_self_iff_false, ↓reduceIte, ← hseqN, hseq0]
        exact encodeWindowTM_init_represents M q_halt c_true w₀
      · simp only [show 0 < 2 * N by omega, ↓reduceIte, Nat.zero_add,
          show (1 : ℕ) / 2 = 0 by omega, Nat.zero_mod, zero_ne_one, decide_false, hseq0]
        exact encodeWindowTM_init_represents M q_halt c_true w₀
    | succ n ih =>
      by_cases hn : n < 2 * N
      · simp only [hn, ↓reduceIte] at ih
        by_cases hpar : n % 2 = 1
        · simp only [hpar, decide_true] at ih
          have hstep := encodeWindowTM_lazyStep_spec M q_halt c_true w₀ ih (hPlazy n)
          dsimp only at hstep
          have hdiv : (n + 1) / 2 = (n + 1 + 1) / 2 := by omega
          by_cases hn1 : n + 1 < 2 * N
          · simp only [hn1, ↓reduceIte, show (n + 1) % 2 = 0 by omega, zero_ne_one, decide_false,
              ← hdiv]
            exact hstep
          · have hlast : (n + 1) / 2 = N := by omega
            simp only [hn1, ↓reduceIte]
            rwa [hlast, hseqN] at hstep
        · simp only [hpar, decide_false] at ih
          have hstep := encodeWindowTM_lazyStep_spec M q_halt c_true w₀ ih (hPlazy n)
          dsimp only at hstep
          have hklt : (n + 1) / 2 < N := by omega
          have hst := hseq_step ((n + 1) / 2) hklt
          rw [hst] at hstep
          have hn1 : n + 1 < 2 * N := by omega
          have hdiv : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
          simp only [hn1, ↓reduceIte, show (n + 1) % 2 = 1 by omega, decide_true, hdiv]
          exact hstep
      · simp only [hn, ↓reduceIte] at ih
        have hstep := encodeWindowTM_lazyStep_spec M q_halt c_true w₀ ih (hPlazy n)
        simp only [hd_term] at hstep
        simp only [show ¬ (n + 1 < 2 * N) by omega, ↓reduceIte]
        exact hstep
  have hnoncrit_lt : ∀ k < N, ¬ ((seq k).state = q_halt ∧ (seq k).scanned = c_true) := by
    rintro k hk ⟨hq, hsc⟩
    have hst := hseq_step k hk
    unfold TM0Window.step at hst
    rw [hq, hsc, hq_term] at hst
    simp at hst
  have hser : ∃ P : InfTrace inst.toTimedMSR inst.toInitConfig, P.IsLazy := by
    have hstep_ser : ∀ S, ∃ S', inst.toTimedMSR.LazyStep S S' := inst.toTimedMSR.lazyStep_serial
    choose next hnext using hstep_ser
    refine ⟨⟨fun n => next^[n] inst.toInitConfig, rfl, fun n => ?_⟩, fun n => ?_⟩
    · simpa only [Function.iterate_succ_apply'] using (hnext (next^[n] inst.toInitConfig)).toStep
    · simpa only [Function.iterate_succ_apply'] using hnext (next^[n] inst.toInitConfig)
  have hall_comp : d.scanned ≠ c_true →
      ∀ (P : InfTrace inst.toTimedMSR inst.toInitConfig), P.IsLazy →
        P.IsCompliant inst.toCriticalSpec := by
    intro hne P hPlazy n hcrit
    have htn := htrack' P hPlazy n
    by_cases hn : n < 2 * N
    · simp only [hn, ↓reduceIte] at htn
      obtain ⟨-, hq, hsc⟩ := (encodeWindowTM_isCritical_iff M q_halt c_true w₀ h2 htn).mp hcrit
      by_cases hlt : (n + 1) / 2 < N
      · exact hnoncrit_lt _ hlt ⟨hq, hsc⟩
      · have heq : (n + 1) / 2 = N := by omega
        rw [heq, hseqN] at hsc
        exact hne hsc
    · simp only [hn, ↓reduceIte] at htn
      obtain ⟨-, -, hsc⟩ := (encodeWindowTM_isCritical_iff M q_halt c_true w₀ h2 htn).mp hcrit
      exact hne hsc
  have hprog := inst.toTimedMSR_isProgressive
  have hreal : Realizable inst.toTimedMSR inst.toCriticalSpec inst.toInitConfig ↔
      d.scanned ≠ c_true := by
    rw [progressive_realizable_iff hprog]
    constructor
    · rintro ⟨P, hPlazy, hcomp⟩ hsc
      have h2N := htrack' P hPlazy (2 * N)
      simp only [lt_self_iff_false, ↓reduceIte] at h2N
      exact hcomp (2 * N) ((encodeWindowTM_isCritical_iff M q_halt c_true w₀ h2 h2N).mpr
        ⟨hd_left, hd_state, hsc⟩)
    · intro hne
      obtain ⟨P, hPlazy⟩ := hser
      exact ⟨P, hPlazy, hall_comp hne P hPlazy⟩
  have hsurv : Survivable inst.toTimedMSR inst.toCriticalSpec inst.toInitConfig ↔
      d.scanned ≠ c_true := by
    constructor
    · intro hS hsc
      obtain ⟨P, hPlazy⟩ := hser
      have h2N := htrack' P hPlazy (2 * N)
      simp only [lt_self_iff_false, ↓reduceIte] at h2N
      exact (hS.2 P hPlazy).1 (2 * N)
        ((encodeWindowTM_isCritical_iff M q_halt c_true w₀ h2 h2N).mpr ⟨hd_left, hd_state, hsc⟩)
    · intro hne
      exact ⟨hreal.mpr hne, fun P hPlazy =>
        ⟨hall_comp hne P hPlazy, progressive_infTrace_timeTendsToInfty hprog P⟩⟩
  exact ⟨by simpa [mem_PTSRealizability_iff, inst, hval] using hreal,
    by simpa [mem_PTSSurvivability_iff, inst, hval] using hsurv⟩

end WindowSimulation

/-! ### Corollary 1: PSPACE-Hardness and PSPACE-Completeness -/

private theorem pspace_reduce_both {α : Type} {encIn : α ↪ List Bool} {A : Set α}
    (hA : A ∈ PSPACE encIn) :
    ∃ g : α → GroundPTSInstance,
      ComputableInPolyTime g encIn encGroundPTSInstance ∧
      (∀ a, a ∈ A ↔ g a ∈ PTSRealizability) ∧
      (∀ a, a ∈ A ↔ g a ∈ PTSSurvivability) := by
  obtain ⟨f, h, hfinΓ, p, hreach_w, hf_iff, -⟩ :=
    mem_PSPACE_exists_boundedTM0 (compl_mem_PSPACE hA)
  let : ∀ k, Finite (h.tm.Γ k) := hfinΓ
  let : Finite (TM2to1.Γ' h.tm.K h.tm.Γ) := inferInstance
  let : Fintype (TM2to1.Γ' h.tm.K h.tm.Γ) := Fintype.ofFinite _
  let : Fintype (FinTM2.TM0Control h.tm) := inferInstance
  classical
  let q_halt : FinTM2.TM0Control h.tm :=
    ⟨(none, h.tm.initialState), FinTM2.halt_mem_toTM0States h.tm⟩
  let c_true : TM2to1.Γ' h.tm.K h.tm.Γ :=
    (TM2to1.trInit h.tm.k₁ [h.outputAlphabet.symm true]).headI
  have hq_c_term : h.tm.toTM0 q_halt c_true = none := by
    have ht := h.tm.toTM0Halt_terminal [h.outputAlphabet.symm true]
    cases hm : h.tm.toTM0 q_halt c_true with
    | none => rfl
    | some x =>
      change Option.map _ (h.tm.toTM0 q_halt c_true) = none at ht
      rw [hm] at ht
      cases ht
  let g : α → GroundPTSInstance :=
    fun a => encodeWindowTM h.tm.toTM0 q_halt c_true (h.inputWindow p a)
  have hboth : ∀ a, (g a ∈ PTSRealizability ↔ a ∈ A) ∧ (g a ∈ PTSSurvivability ↔ a ∈ A) := by
    intro a
    let R := h.tm.windowRadius p (encIn a).length
    have hr_mono : HeadPosition.ReachesWithin h.tm.toTM0 (-1) (R : ℤ)
        ⟨(h.inputWindow p a).toNative, 0⟩
        ⟨(h.haltWindow p a (f a)).toNative, 0⟩ := by
      rw [h.inputWindow_toNative p a, h.haltWindow_toNative p a (f a)]
      exact (hreach_w a).mono le_rfl (by dsimp only [R, FinTM2.windowRadius]; omega)
    have hL0 : ((h.inputWindow p a).left.length : ℤ) = (0 : ℤ) - (-1 : ℤ) := by
      simp [TM2Computable.inputWindow, Cfg.ofList]
    have hR0 : ((h.inputWindow p a).right.length : ℤ) = (R : ℤ) - 0 := by
      have hsz := h.inputWindow_size p a
      have hL1 : (h.inputWindow p a).left.length = 1 := by
        simp [TM2Computable.inputWindow, Cfg.ofList]
      simp only [Cfg.size, hL1] at hsz
      dsimp only [R]; omega
    obtain ⟨d, hreaches_d, hd_nat, hd_L, -⟩ :=
      TM0Window.headRange_reaches hr_mono (h.inputWindow p a) rfl hL0 hR0
    have hd_term : TM0Window.step h.tm.toTM0 d = none := by
      cases hs : TM0Window.step h.tm.toTM0 d with
      | none => rfl
      | some d' =>
        have hn := TM0Window.step_native hs
        rw [hd_nat, h.haltWindow_toNative p a (f a), h.tm.toTM0Halt_terminal] at hn
        cases hn
    have hd_state : d.state = q_halt := by
      have hq := congrArg TM0.Cfg.q hd_nat
      simpa [Cfg.toNative, TM0.cfgOf, TM2Computable.haltWindow, Cfg.ofList, q_halt,
        FinTM2.toTM0Halt] using hq
    have hd_scan : d.scanned = (TM2to1.trInit h.tm.k₁ [h.outputAlphabet.symm (f a)]).headI := by
      have hsc := congrArg (fun c => c.Tape.head) hd_nat
      simpa [Cfg.toNative, TM0.cfgOf, TM2Computable.haltWindow, Cfg.ofList] using hsc
    have hscan_ne : d.scanned ≠ c_true ↔ a ∈ A := by
      have hsc_eq : d.scanned = c_true ↔ f a = true := by
        rw [hd_scan]
        constructor
        · intro heq
          have h1 := congrArg (fun x => x.2 h.tm.k₁) heq
          change (Function.update (fun k => (none : Option (h.tm.Γ k))) h.tm.k₁
              (some (h.outputAlphabet.symm (f a)))) h.tm.k₁ =
            (Function.update (fun k => (none : Option (h.tm.Γ k))) h.tm.k₁
              (some (h.outputAlphabet.symm true))) h.tm.k₁ at h1
          simp only [Function.update_self, Option.some.injEq] at h1
          exact h.outputAlphabet.symm.injective h1
        · intro hft; rw [hft]
      have ha_iff : a ∈ A ↔ f a ≠ true := by
        have := hf_iff a
        simp only [Set.mem_compl_iff] at this
        tauto
      simp only [ne_eq, ha_iff, hsc_eq]
    have h2 : 2 ≤ (h.inputWindow p a).size := by rw [h.inputWindow_size p a]; omega
    have hd_left : d.left.length = 1 := by dsimp only at hd_L; omega
    have hsim := encodeWindowTM_sim_iff h.tm.toTM0 q_halt c_true hq_c_term
      h2 hreaches_d hd_term hd_left hd_state
    exact ⟨hsim.1.trans hscan_ne, hsim.2.trans hscan_ne⟩
  exact ⟨g, (computableInPolyTime_encodeWindowTM h.tm.toTM0 q_halt c_true).comp
    (h.computableInPolyTime_inputWindow p), fun a => (hboth a).1.symm, fun a => (hboth a).2.symm⟩

/-- **Corollary 1 (Section 5.1 & Appendix C, `main.tex:727-729`, hardness)**:
realizability of ground progressive timed systems is `PSPACE`-hard. -/
theorem PTSRealizability_pspaceHard :
    PSPACEHard encGroundPTSInstance PTSRealizability := by
  intro α encIn A hA
  obtain ⟨g, hg, hreal, -⟩ := pspace_reduce_both hA
  exact ⟨g, hg, hreal⟩

/-- **Corollary 1 (Section 5.1 & Appendix C, `main.tex:727-729`, completeness)**:
realizability of ground progressive timed systems is `PSPACE`-complete. -/
theorem PTSRealizability_pspaceComplete :
    PSPACEComplete encGroundPTSInstance PTSRealizability :=
  ⟨PTSRealizability_mem_PSPACE, PTSRealizability_pspaceHard⟩

/-- **Corollary 1 (Section 5.1 & Appendix C, `main.tex:727-729`, hardness)**:
survivability of ground progressive timed systems is `PSPACE`-hard. -/
theorem PTSSurvivability_pspaceHard :
    PSPACEHard encGroundPTSInstance PTSSurvivability := by
  intro α encIn A hA
  obtain ⟨g, hg, -, hsurv⟩ := pspace_reduce_both hA
  exact ⟨g, hg, hsurv⟩

/-- **Corollary 1 (Section 5.1 & Appendix C, `main.tex:727-729`, completeness)**:
survivability of ground progressive timed systems is `PSPACE`-complete. -/
theorem PTSSurvivability_pspaceComplete :
    PSPACEComplete encGroundPTSInstance PTSSurvivability :=
  ⟨PTSSurvivability_mem_PSPACE, PTSSurvivability_pspaceHard⟩

end Papers.arxiv_1606_07886
