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

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
public import CslibFrontier.Foundations.Relation.RelatesWithinSteps
public import Papers.arxiv_1606_07886.StateBound
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Classes.PH.OracleNP
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability

/-!
# Complexity Engine for PSPACE, NP, and Δ₂ᵖ Verification Upper Bounds

This module builds the complexity-theoretic engine used to establish the upper bounds of
Kanovich et al. (`arXiv:1606.07886`, Section 5):

1. **`Δ₂ᵖ = P^{NP}` (`Delta2P`)**: defined on top of `Cslib.Complexity.PWithOracle` and
   `Cslib.Complexity.NP`, proved equal to `PWithOracle (encCNF '' SAT)`, contained in
   `Σ₂ᵖ ∩ Π₂ᵖ`, and closed under complement and intersection (in particular containing every
   intersection `A ∩ B` of an `NP` problem and a `coNP` problem).
2. **Savitch `PSPACE` graph engine**: fixed-width padded reachability over any decoded vertex type
   `V`, yielding general `PSPACE` membership theorems for lasso existence (`graph_lasso_mem_PSPACE`,
   used for realizability) and bounded bad-state avoidance (`graph_noBadReachable_mem_PSPACE`, used
   for survivability).
3. **`NP` bounded-trace witness engine**: polynomial-time witness verification for bounded-length
   labelled traces (`graph_boundedTrace_mem_NP`), yielding `NP` membership for `n`-time-bounded
   realizability and `coNP` membership for `n`-time-bounded critical-state avoidance, and hence
   `Δ₂ᵖ` membership for `n`-time-bounded survivability.
4. **General first-order PTS upper bounds**: parameterized forms of Theorems 1, 2, 3, and 4
   (`th:PSPACE-feasibility`, `th:PSPACE-survivability`, `thm:np-feasible`, and Theorem 4 of
   Section 5.2) for arbitrary finite first-order signatures with polynomial-time `δ`-configuration
   step and criticality oracles.

## Main definitions

* `Papers.arxiv_1606_07886.Delta2P`: the second deterministic level `Δ₂ᵖ = P^{NP}` of the
  polynomial hierarchy.
* `Papers.arxiv_1606_07886.isValidPadded`: polynomial-time validation of a padded vertex code.
* `Papers.arxiv_1606_07886.checkTraceSteps`: polynomial-time verifier for bounded-length
  labelled traces.

## Main results

* `Papers.arxiv_1606_07886.Delta2P_eq_PWithOracle_SAT`,
  `Papers.arxiv_1606_07886.Delta2P_subset_SigmaP_two_inter_PiP_two`,
  `Papers.arxiv_1606_07886.inter_NP_coNP_mem_Delta2P`: structural properties of `Δ₂ᵖ`.
* `Papers.arxiv_1606_07886.graph_lasso_mem_PSPACE`,
  `Papers.arxiv_1606_07886.graph_noBadReachable_mem_PSPACE`: `PSPACE` graph decision theorems
  via Savitch's algorithm.
* `Papers.arxiv_1606_07886.graph_boundedTrace_mem_NP`: `NP` bounded-trace verification theorem.
* `Papers.arxiv_1606_07886.pts_realizable_mem_PSPACE_of_oracle`,
  `Papers.arxiv_1606_07886.pts_survivable_mem_PSPACE_of_oracle`,
  `Papers.arxiv_1606_07886.pts_timeBoundedRealizable_mem_NP_of_oracle`,
  `Papers.arxiv_1606_07886.pts_timeBoundedSurvivable_mem_Delta2P_of_oracle`: general
  first-order parameterized upper bounds (Theorems 1–4).
-/

public section

namespace Papers.arxiv_1606_07886

open Cslib.Complexity Cslib.Logic.PL Cslib.BitString Cslib.Reachability
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### The Complexity Class `Δ₂ᵖ = P^{NP}` -/

/-- The complexity class `Δ₂ᵖ = P^{NP}` of problems decidable in polynomial time with access to
some oracle in `NP`. -/
@[expose] def Delta2P {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NP encBits, PWithOracle O enc

/-- Every problem in `NP` reduces in polynomial time to the raw-word image `encCNF '' SAT`. -/
theorem polyTimeReducible_image_SAT {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ NP enc) : PolyTimeReducible enc encBits L (encCNF '' SAT) := by
  obtain ⟨f, hf, hfL⟩ := CookLevin.SAT_npHard enc L hL
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    .of_eq fun _ => rfl
  refine ⟨fun a => encCNF (f a), henc.comp hf, fun a => ?_⟩
  rw [hfL a]
  exact ⟨fun h => ⟨f a, h, rfl⟩, fun ⟨_, h, he⟩ => encCNF.injective he ▸ h⟩

/-- `Δ₂ᵖ` equals `P^{SAT}` (polynomial time with the `SAT` oracle). -/
theorem Delta2P_eq_PWithOracle_SAT {α : Type} (enc : α ↪ List Bool) :
    Delta2P enc = PWithOracle (encCNF '' SAT) enc := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun O hO => (polyTimeReducible_image_SAT hO).PWithOracle_subset enc
  · exact Set.subset_iUnion₂_of_subset (encCNF '' SAT) image_SAT_mem_NP le_rfl

/-- `Δ₂ᵖ ⊆ Σ₂ᵖ ∩ Π₂ᵖ`. -/
theorem Delta2P_subset_SigmaP_two_inter_PiP_two {α : Type} (enc : α ↪ List Bool) :
    Delta2P enc ⊆ SigmaP 2 enc ∩ PiP 2 enc :=
  Set.iUnion₂_subset fun _ hO => PWithOracle_subset_SigmaP_two_inter_PiP_two hO

/-- `NP ⊆ Δ₂ᵖ`. -/
theorem NP_subset_Delta2P {α : Type} (enc : α ↪ List Bool) : NP enc ⊆ Delta2P enc := by
  rw [Delta2P_eq_PWithOracle_SAT]
  intro L hL
  exact PWithOracleQueries_subset_PWithOracle (NP_subset_PWithOracleQueries_image_SAT enc hL)

/-- `Δ₂ᵖ` is closed under complement. -/
theorem compl_mem_Delta2P {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ Delta2P enc) : Aᶜ ∈ Delta2P enc := by
  rw [Delta2P_eq_PWithOracle_SAT] at hA ⊢
  exact compl_mem_PWithOracle hA

/-- `coNP ⊆ Δ₂ᵖ`. -/
theorem coNP_subset_Delta2P {α : Type} (enc : α ↪ List Bool) : coNP enc ⊆ Delta2P enc := by
  intro L hL
  simpa only [compl_compl] using compl_mem_Delta2P (NP_subset_Delta2P enc hL)

/-- `Δ₂ᵖ` is closed under intersection. -/
theorem inter_mem_Delta2P {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hA : A ∈ Delta2P enc) (hB : B ∈ Delta2P enc) : A ∩ B ∈ Delta2P enc := by
  rw [Delta2P_eq_PWithOracle_SAT] at hA hB ⊢
  exact inter_mem_PWithOracle hA hB

/-- The intersection of an `NP` problem and a `coNP` problem lies in `Δ₂ᵖ` (as used in Section 5.2
and Appendix H of Kanovich et al., `arXiv:1606.07886`). -/
theorem inter_NP_coNP_mem_Delta2P {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hA : A ∈ NP enc) (hB : B ∈ coNP enc) : A ∩ B ∈ Delta2P enc :=
  inter_mem_Delta2P (NP_subset_Delta2P enc hA) (coNP_subset_Delta2P enc hB)

/-! ### Bridges Between `Relation.RelatesWithinSteps` and Finite Sequences -/

/-- A walk of at most `N` steps in `Relation.RelatesWithinSteps` is equivalent to a finite indexed
sequence `Fin (L + 1) → α` of length `L ≤ N`. -/
theorem relatesWithinSteps_iff_exists_fin_seq {α : Type*} {r : α → α → Prop} {a b : α} {N : ℕ} :
    Relation.RelatesWithinSteps r a b N ↔
      ∃ (L : ℕ), L ≤ N ∧ ∃ seq : Fin (L + 1) → α,
        seq 0 = a ∧ seq (Fin.last L) = b ∧ ∀ i : Fin L, r (seq i.castSucc) (seq i.succ) := by
  constructor
  · rintro ⟨L, hLN, hsteps⟩
    suffices hex : ∃ seq : Fin (L + 1) → α,
        seq 0 = a ∧ seq (Fin.last L) = b ∧ ∀ i : Fin L, r (seq i.castSucc) (seq i.succ) from
      ⟨L, hLN, hex⟩
    clear hLN
    induction hsteps with
    | refl => exact ⟨fun _ => a, rfl, rfl, fun i => Fin.elim0 i⟩
    | @tail y z n _ hyz ih =>
      obtain ⟨seq, h0, hlast, hs⟩ := ih
      let seq' : Fin (n + 2) → α := fun i =>
        if hi : i.val ≤ n then seq ⟨i.val, Nat.lt_succ_of_le hi⟩ else z
      refine ⟨seq', by simp [seq', h0], by simp [seq'], fun i => ?_⟩
      by_cases hi : i.val < n
      · simp only [seq', Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ n),
          dite_eq_left (by omega : i.val + 1 ≤ n)]
        exact hs ⟨i.val, hi⟩
      · have heq : i.val = n := by omega
        simp only [seq', Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ n),
          dite_eq_right (by omega : ¬ (i.val + 1 ≤ n))]
        have hidx : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = Fin.last n :=
          Fin.ext heq
        rw [hidx, hlast]
        exact hyz
  · rintro ⟨L, hLN, seq, h0, hlast, hs⟩
    refine ⟨L, hLN, ?_⟩
    have haux : ∀ k (hk : k ≤ L),
        Relation.RelatesInSteps r a (seq ⟨k, Nat.lt_succ_of_le hk⟩) k := by
      intro k
      induction k with
      | zero =>
        intro _
        have : seq ⟨0, Nat.zero_lt_succ L⟩ = a := h0
        rw [this]
        exact .refl a
      | succ k ih =>
        intro hk
        exact .tail a (seq ⟨k, by omega⟩) (seq ⟨k + 1, by omega⟩) k (ih (by omega))
          (hs ⟨k, by omega⟩)
    have hL := haux L le_rfl
    rw [show (⟨L, Nat.lt_succ_of_le le_rfl⟩ : Fin (L + 1)) = Fin.last L from rfl, hlast] at hL
    exact hL

/-- Transport of `Relation.RelatesWithinSteps` along an injective encoding into padded words. -/
private theorem relatesWithinSteps_map_iff {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {P : α → Prop} (f : α → β)
    (hinj : ∀ a₁ a₂, P a₁ → P a₂ → f a₁ = f a₂ → a₁ = a₂)
    (hdom : ∀ a₁ a₂, r a₁ a₂ → P a₁ ∧ P a₂)
    (hcod : ∀ u v, s u v → (∃ a, P a ∧ u = f a) ∧ (∃ b, P b ∧ v = f b))
    (hstep : ∀ a b, P a → P b → (s (f a) (f b) ↔ r a b))
    {a b : α} (ha : P a) (hb : P b) (N : ℕ) :
    Relation.RelatesWithinSteps s (f a) (f b) N ↔ Relation.RelatesWithinSteps r a b N := by
  constructor
  · rintro ⟨L, hLN, h⟩
    refine ⟨L, hLN, ?_⟩
    suffices haux : ∀ {u v : β} {k : ℕ}, Relation.RelatesInSteps s u v k →
        ∀ a' b', P a' → P b' → u = f a' → v = f b' → Relation.RelatesInSteps r a' b' k from
      haux h a b ha hb rfl rfl
    intro u v k h
    induction h with
    | refl =>
      intro a' b' ha' hb' hu hv
      have : a' = b' := hinj a' b' ha' hb' (hu.symm.trans hv)
      subst this
      exact .refl a'
    | @tail y z n _ hyz ih =>
      intro a' b' ha' hb' hx hz
      obtain ⟨⟨c, hc, hy⟩, -⟩ := hcod y z hyz
      subst hx; subst hy; subst hz
      exact .tail a' c b' n (ih a' c ha' hc rfl rfl) ((hstep c b' hc hb').mp hyz)
  · rintro ⟨L, hLN, h⟩
    refine ⟨L, hLN, ?_⟩
    clear hLN ha hb
    induction h with
    | refl => exact .refl (f a)
    | @tail y z n _ hyz ih =>
      obtain ⟨hy, hz⟩ := hdom y z hyz
      exact .tail (f a) (f y) (f z) n ih ((hstep y z hy hz).mpr hyz)

/-! ### Fixed-Width Padded Reachability Engine (`PSPACE` via Savitch) -/

/-- Validate that a bit string `u` is the canonical `padWord b (encV v)` encoding of a valid vertex
`v` with `(encV v).length ≤ b`. -/
@[expose] def isValidPadded {ι V : Type} {encV : V ↪ List Bool} (decV : Decoder encV)
    (valid : ι → V → Bool) (x : ι) (b : ℕ) (u : List Bool) : Bool :=
  let v := decV.decode (unframe u)
  decide (u.length = 2 * b + 1) && decide ((encV v).length ≤ b) &&
    decide (padWord b (encV v) = u) && valid x v

theorem isValidPadded_eq_true_iff {ι V : Type} {encV : V ↪ List Bool} {decV : Decoder encV}
    {valid : ι → V → Bool} {x : ι} {b : ℕ} {u : List Bool} :
    isValidPadded decV valid x b u = true ↔
      ∃ v : V, valid x v = true ∧ (encV v).length ≤ b ∧ u = padWord b (encV v) := by
  simp only [isValidPadded, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨_, hlen⟩, heq⟩, hv⟩
    exact ⟨decV.decode (unframe u), hv, hlen, heq.symm⟩
  · rintro ⟨v, hv, hlen, rfl⟩
    have hunf : unframe (padWord b (encV v)) = encV v := by
      simp [padWord, unframe_frame_append]
    rw [hunf, decV.decode_enc]
    exact ⟨⟨⟨length_padWord hlen, hlen⟩, rfl⟩, hv⟩

/-- Pad or truncate a bit string `u` to exact length `w`. -/
@[expose] def fitWidth (w : ℕ) (u : List Bool) : List Bool :=
  (u ++ List.replicate w false).take w

theorem length_fitWidth (w : ℕ) (u : List Bool) : (fitWidth w u).length = w := by
  simp only [fitWidth, List.length_take, List.length_append, List.length_replicate]
  omega

theorem fitWidth_eq_of_length {w : ℕ} {u : List Bool} (h : u.length = w) :
    fitWidth w u = u := by
  simp only [fitWidth, List.take_append_of_le_length (le_of_eq h.symm)]
  rw [← h, List.take_length]

private theorem computableInPolyTime_isValidPadded {ι V : Type} {encIn : ι ↪ List Bool}
    {encV : V ↪ List Bool} (decV : Decoder encV) {valid : ι → V → Bool} {bound : ι → ℕ}
    (hvalid : ComputableInPolyTime (fun p : ι × V => valid p.1 p.2) (encPair encIn encV) encBool)
    (hbound : ComputableInPolyTime bound encIn encUnary) :
    ComputableInPolyTime (fun q : ι × List Bool => isValidPadded decV valid q.1 (bound q.1) q.2)
      (encPair encIn encBits) encBool := by
  obtain ⟨_, _, hD⟩ := decV.computable
  have hdec : ComputableInPolyTime (fun q : ι × List Bool => decV.decode (unframe q.2))
      (encPair encIn encBits) encV :=
    hD.computableInPolyTime.comp (unframe.comp (snd encIn encBits))
  have hb : ComputableInPolyTime (fun q : ι × List Bool => bound q.1)
      (encPair encIn encBits) encUnary :=
    hbound.comp (fst encIn encBits)
  have hwidth : ComputableInPolyTime (fun q : ι × List Bool => 2 * bound q.1 + 1)
      (encPair encIn encBits) encUnary := by
    exact unary_add' (unary_mul' (const 2) hb) (const 1)
  have hulen : ComputableInPolyTime (fun q : ι × List Bool => q.2.length)
      (encPair encIn encBits) encUnary :=
    (encoding_length encBits).comp (snd encIn encBits)
  have hvbits : ComputableInPolyTime (fun q : ι × List Bool => encV (decV.decode (unframe q.2)))
      (encPair encIn encBits) encBits :=
    (of_eq (f := encV) (encIn := encV) (encOut := encBits) fun _ => rfl).comp hdec
  have hvlen : ComputableInPolyTime
      (fun q : ι × List Bool => (encV (decV.decode (unframe q.2))).length)
      (encPair encIn encBits) encUnary :=
    (encoding_length encV).comp hdec
  have hpad : ComputableInPolyTime
      (fun q : ι × List Bool => padWord (bound q.1) (encV (decV.decode (unframe q.2))))
      (encPair encIn encBits) encBits :=
    bitsPadWord hb hvbits
  unfold isValidPadded
  exact bool_and'
    (bool_and'
      (bool_and' (decide_eq' hulen hwidth) (unary_le' hvlen hb))
      (decide_eq' hpad (snd encIn encBits)))
    (hvalid.comp ((fst encIn encBits).prod hdec))

/-- Savitch reachability on padded fixed-width vertex codes lies in `PSPACE`. -/
private theorem savitch_padded_mem_PSPACE {ι V : Type} {encIn : ι ↪ List Bool}
    {encV : V ↪ List Bool} (decV : Decoder encV)
    {bound depth : ι → ℕ} {valid : ι → V → Bool} {edge : ι → V → V → Bool}
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hdepth : ComputableInPolyTime depth encIn encUnary)
    (hvalid : ComputableInPolyTime (fun p : ι × V => valid p.1 p.2) (encPair encIn encV) encBool)
    (hedge : ComputableInPolyTime (fun p : ι × V × V => edge p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encV encV)) encBool) :
    let codeEdge : ι → List Bool → List Bool → Bool := fun x u₁ u₂ =>
      isValidPadded decV valid x (bound x) u₁ &&
      isValidPadded decV valid x (bound x) u₂ &&
      edge x (decV.decode (unframe u₁)) (decV.decode (unframe u₂))
    {q : ι × List Bool × List Bool |
      savitch (codeEdge q.1) (2 * bound q.1 + 1) (depth q.1)
        (fitWidth (2 * bound q.1 + 1) q.2.1)
        (fitWidth (2 * bound q.1 + 1) q.2.2) = true} ∈
      PSPACE (encPair encIn (encPair encBits encBits)) := by
  intro codeEdge
  obtain ⟨_, _, hD⟩ := decV.computable
  have hisV := computableInPolyTime_isValidPadded decV hvalid hbound
  have hcodeEdge : ComputableInPolyTime
      (fun q : ι × List Bool × List Bool => codeEdge q.1 q.2.1 q.2.2)
      (encEdgeArgs encIn) encBool := by
    let encQ := encEdgeArgs encIn
    have hx : ComputableInPolyTime (fun q : ι × List Bool × List Bool => q.1) encQ encIn :=
      fst encIn (encPair encBits encBits)
    have hu1 : ComputableInPolyTime (fun q : ι × List Bool × List Bool => q.2.1) encQ encBits :=
      (fst encBits encBits).comp (snd encIn (encPair encBits encBits))
    have hu2 : ComputableInPolyTime (fun q : ι × List Bool × List Bool => q.2.2) encQ encBits :=
      (snd encBits encBits).comp (snd encIn (encPair encBits encBits))
    have hd1 : ComputableInPolyTime
        (fun q : ι × List Bool × List Bool => decV.decode (unframe q.2.1)) encQ encV :=
      hD.computableInPolyTime.comp (unframe.comp hu1)
    have hd2 : ComputableInPolyTime
        (fun q : ι × List Bool × List Bool => decV.decode (unframe q.2.2)) encQ encV :=
      hD.computableInPolyTime.comp (unframe.comp hu2)
    exact bool_and'
      (bool_and' (hisV.comp (hx.prod hu1)) (hisV.comp (hx.prod hu2)))
      (hedge.comp (hx.prod (hd1.prod hd2)))
  have hin : ComputableInPolyTime
      (fun q : ι × List Bool × List Bool =>
        (q.1, 2 * bound q.1 + 1, depth q.1,
          fitWidth (2 * bound q.1 + 1) q.2.1, fitWidth (2 * bound q.1 + 1) q.2.2))
      (encPair encIn (encPair encBits encBits)) (encArgs encIn) := by
    let encQ := encPair encIn (encPair encBits encBits)
    have hx : ComputableInPolyTime (fun q : ι × List Bool × List Bool => q.1) encQ encIn :=
      fst encIn (encPair encBits encBits)
    have hu1 : ComputableInPolyTime (fun q : ι × List Bool × List Bool => q.2.1) encQ encBits :=
      (fst encBits encBits).comp (snd encIn (encPair encBits encBits))
    have hu2 : ComputableInPolyTime (fun q : ι × List Bool × List Bool => q.2.2) encQ encBits :=
      (snd encBits encBits).comp (snd encIn (encPair encBits encBits))
    have hw : ComputableInPolyTime (fun q : ι × List Bool × List Bool => 2 * bound q.1 + 1)
        encQ encUnary :=
      unary_add' (unary_mul' (const 2) (hbound.comp hx)) (const 1)
    have hd : ComputableInPolyTime (fun q : ι × List Bool × List Bool => depth q.1)
        encQ encUnary :=
      hdepth.comp hx
    have hfit1 : ComputableInPolyTime
        (fun q : ι × List Bool × List Bool => fitWidth (2 * bound q.1 + 1) q.2.1) encQ encBits :=
      bitsTakeWithInput (bitsAppend hu1 ((bitsReplicate false).comp hw)) hw
    have hfit2 : ComputableInPolyTime
        (fun q : ι × List Bool × List Bool => fitWidth (2 * bound q.1 + 1) q.2.2) encQ encBits :=
      bitsTakeWithInput (bitsAppend hu2 ((bitsReplicate false).comp hw)) hw
    exact hx.prod (hw.prod (hd.prod (hfit1.prod hfit2)))
  obtain ⟨t, s, hs, hcomp⟩ := exists_polyBounded_space_savitch hcodeEdge hin
    (fun q => length_fitWidth _ _) (fun q => length_fitWidth _ _)
  exact mem_PSPACE_of_computableInTimeAndSpace hs hcomp fun _ => Iff.rfl

/-- **General `PSPACE` survivability engine**: deciding whether no `bad` valid vertex is reachable
from `init x` within `2 ^ depth x` steps lies in `PSPACE`. -/
theorem graph_noBadReachable_mem_PSPACE {ι V : Type} {encIn : ι ↪ List Bool}
    {encV : V ↪ List Bool} (decV : Decoder encV)
    {bound depth : ι → ℕ} {init : ι → V}
    {valid bad : ι → V → Bool} {edge : ι → V → V → Bool}
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hdepth : ComputableInPolyTime depth encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encV)
    (hvalid : ComputableInPolyTime (fun p : ι × V => valid p.1 p.2) (encPair encIn encV) encBool)
    (hbad : ComputableInPolyTime (fun p : ι × V => bad p.1 p.2) (encPair encIn encV) encBool)
    (hedge : ComputableInPolyTime (fun p : ι × V × V => edge p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encV encV)) encBool)
    (hinit_valid : ∀ x, valid x (init x) = true)
    (hinit_len : ∀ x, (encV (init x)).length ≤ bound x) :
    let step : ι → V → V → Prop := fun x a b =>
      valid x a = true ∧ valid x b = true ∧ (encV a).length ≤ bound x ∧
      (encV b).length ≤ bound x ∧ edge x a b = true
    {x : ι | ¬ ∃ u : V, valid x u = true ∧ (encV u).length ≤ bound x ∧ bad x u = true ∧
      Relation.RelatesWithinSteps (step x) (init x) u (2 ^ depth x)} ∈ PSPACE encIn := by
  intro step
  let codeEdge : ι → List Bool → List Bool → Bool := fun x u₁ u₂ =>
    isValidPadded decV valid x (bound x) u₁ &&
    isValidPadded decV valid x (bound x) u₂ &&
    edge x (decV.decode (unframe u₁)) (decV.decode (unframe u₂))
  have hsav := savitch_padded_mem_PSPACE decV hbound hdepth hvalid hedge
  obtain ⟨_, _, hD⟩ := decV.computable
  have hwidth : ComputableInPolyTime (fun x : ι => 2 * bound x + 1) encIn encUnary :=
    unary_add' (unary_mul' (const 2) hbound) (const 1)
  have hisV := computableInPolyTime_isValidPadded decV hvalid hbound
  have hdec : ComputableInPolyTime (fun q : ι × List Bool => decV.decode (unframe q.2))
      (encPair encIn encBits) encV :=
    hD.computableInPolyTime.comp (unframe.comp (snd encIn encBits))
  have hbad_valid : {q : ι × List Bool |
      isValidPadded decV valid q.1 (bound q.1) q.2 = true ∧
      bad q.1 (decV.decode (unframe q.2)) = true} ∈ PSPACE (encPair encIn encBits) := by
    refine P_subset_PSPACE ⟨fun q =>
        isValidPadded decV valid q.1 (bound q.1) q.2 && bad q.1 (decV.decode (unframe q.2)),
      bool_and' hisV (hbad.comp ((fst encIn encBits).prod hdec)), fun q => by simp⟩
  have hreach_pair : {q : ι × List Bool |
      savitch (codeEdge q.1) (2 * bound q.1 + 1) (depth q.1)
        (fitWidth (2 * bound q.1 + 1) (padWord (bound q.1) (encV (init q.1))))
        (fitWidth (2 * bound q.1 + 1) q.2) = true} ∈ PSPACE (encPair encIn encBits) := by
    let g : ι × List Bool → ι × List Bool × List Bool := fun q =>
      (q.1, padWord (bound q.1) (encV (init q.1)), q.2)
    have hg : ComputableInPolyTime g (encPair encIn encBits)
        (encPair encIn (encPair encBits encBits)) := by
      have hx := fst encIn encBits
      have hsrc : ComputableInPolyTime
          (fun q : ι × List Bool => padWord (bound q.1) (encV (init q.1)))
          (encPair encIn encBits) encBits :=
        bitsPadWord (hbound.comp hx)
          ((of_eq (f := encV) (encIn := encV) (encOut := encBits) fun _ => rfl).comp
            (hinit.comp hx))
      exact hx.prod (hsrc.prod (snd encIn encBits))
    exact (show PolyTimeReducible (encPair encIn encBits) (encPair encIn (encPair encBits encBits))
      _ _ from ⟨g, hg, fun _ => Iff.rfl⟩).mem_PSPACE hsav
  have hex_bad := setOf_exists_mem_PSPACE (inter_mem_PSPACE hbad_valid hreach_pair) hwidth
  have hcompl := compl_mem_PSPACE hex_bad
  convert hcompl using 1
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_inter_iff]
  apply not_congr
  constructor
  · rintro ⟨u, hu_val, hu_len, hu_bad, hreach⟩
    let w := padWord (bound x) (encV u)
    have hw_len : w.length = 2 * bound x + 1 := length_padWord hu_len
    have hsrc_len : (padWord (bound x) (encV (init x))).length = 2 * bound x + 1 :=
      length_padWord (hinit_len x)
    refine ⟨w, hw_len, ⟨isValidPadded_eq_true_iff.mpr ⟨u, hu_val, hu_len, rfl⟩, ?_⟩, ?_⟩
    · have : unframe w = encV u := by simp [w, padWord, unframe_frame_append]
      rw [this, decV.decode_enc]
      exact hu_bad
    · rw [fitWidth_eq_of_length hsrc_len, fitWidth_eq_of_length hw_len,
        savitch_iff hsrc_len hw_len]
      refine (relatesWithinSteps_map_iff (f := fun v => padWord (bound x) (encV v))
        (P := fun v => valid x v = true ∧ (encV v).length ≤ bound x)
        (fun a b _ _ hab => encV.injective (word_eq_of_padWord_eq hab))
        (fun a b hab => ⟨⟨hab.1, hab.2.2.1⟩, ⟨hab.2.1, hab.2.2.2.1⟩⟩)
        (fun a b hab => ?_) (fun a b ha hb => ?_)
        ⟨hinit_valid x, hinit_len x⟩ ⟨hu_val, hu_len⟩ (2 ^ depth x)).mpr hreach
      · simp only [codeEdge, Bool.and_eq_true] at hab
        obtain ⟨va, hva, hlena, haeq⟩ := isValidPadded_eq_true_iff.mp hab.2.2.1.1
        obtain ⟨vb, hvb, hlenb, hbeq⟩ := isValidPadded_eq_true_iff.mp hab.2.2.1.2
        exact ⟨⟨va, ⟨hva, hlena⟩, haeq⟩, ⟨vb, ⟨hvb, hlenb⟩, hbeq⟩⟩
      · simp only [codeEdge, Bool.and_eq_true, step]
        have huA : unframe (padWord (bound x) (encV a)) = encV a := by
          simp [padWord, unframe_frame_append]
        have huB : unframe (padWord (bound x) (encV b)) = encV b := by
          simp [padWord, unframe_frame_append]
        rw [huA, huB, decV.decode_enc, decV.decode_enc,
          isValidPadded_eq_true_iff.mpr ⟨a, ha.1, ha.2, rfl⟩,
          isValidPadded_eq_true_iff.mpr ⟨b, hb.1, hb.2, rfl⟩,
          length_padWord ha.2, length_padWord hb.2]
        simp [ha.1, ha.2, hb.1, hb.2]
  · rintro ⟨w, hw_len, ⟨hw_val, hw_bad⟩, hsav_true⟩
    obtain ⟨u, hu_val, hu_len, rfl⟩ := isValidPadded_eq_true_iff.mp hw_val
    have hsrc_len : (padWord (bound x) (encV (init x))).length = 2 * bound x + 1 :=
      length_padWord (hinit_len x)
    have hunf : unframe (padWord (bound x) (encV u)) = encV u := by
      simp [padWord, unframe_frame_append]
    rw [hunf, decV.decode_enc] at hw_bad
    rw [fitWidth_eq_of_length hsrc_len, fitWidth_eq_of_length hw_len,
      savitch_iff hsrc_len hw_len] at hsav_true
    refine ⟨u, hu_val, hu_len, hw_bad, ?_⟩
    exact (relatesWithinSteps_map_iff (f := fun v => padWord (bound x) (encV v))
      (P := fun v => valid x v = true ∧ (encV v).length ≤ bound x)
      (fun a b _ _ hab => encV.injective (word_eq_of_padWord_eq hab))
      (fun a b hab => ⟨⟨hab.1, hab.2.2.1⟩, ⟨hab.2.1, hab.2.2.2.1⟩⟩)
      (fun a b hab => by
        simp only [codeEdge, Bool.and_eq_true] at hab
        obtain ⟨va, hva, hlena, haeq⟩ := isValidPadded_eq_true_iff.mp hab.2.2.1.1
        obtain ⟨vb, hvb, hlenb, hbeq⟩ := isValidPadded_eq_true_iff.mp hab.2.2.1.2
        exact ⟨⟨va, ⟨hva, hlena⟩, haeq⟩, ⟨vb, ⟨hvb, hlenb⟩, hbeq⟩⟩)
      (fun a b ha hb => by
        simp only [codeEdge, Bool.and_eq_true, step]
        have huA : unframe (padWord (bound x) (encV a)) = encV a := by
          simp [padWord, unframe_frame_append]
        have huB : unframe (padWord (bound x) (encV b)) = encV b := by
          simp [padWord, unframe_frame_append]
        rw [huA, huB, decV.decode_enc, decV.decode_enc,
          isValidPadded_eq_true_iff.mpr ⟨a, ha.1, ha.2, rfl⟩,
          isValidPadded_eq_true_iff.mpr ⟨b, hb.1, hb.2, rfl⟩,
          length_padWord ha.2, length_padWord hb.2]
        simp [ha.1, ha.2, hb.1, hb.2])
      ⟨hinit_valid x, hinit_len x⟩ ⟨hu_val, hu_len⟩ (2 ^ depth x)).mp hsav_true

/-- **General `PSPACE` realizability (lasso) engine**: deciding whether `init x` is non-bad and
reaches a non-bad cycle `(u, v)` within `2 ^ depth x` compliant steps lies in `PSPACE`. -/
theorem graph_lasso_mem_PSPACE {ι V : Type} {encIn : ι ↪ List Bool}
    {encV : V ↪ List Bool} (decV : Decoder encV)
    {bound depth : ι → ℕ} {init : ι → V}
    {valid bad : ι → V → Bool} {edge : ι → V → V → Bool}
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hdepth : ComputableInPolyTime depth encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encV)
    (hvalid : ComputableInPolyTime (fun p : ι × V => valid p.1 p.2) (encPair encIn encV) encBool)
    (hbad : ComputableInPolyTime (fun p : ι × V => bad p.1 p.2) (encPair encIn encV) encBool)
    (hedge : ComputableInPolyTime (fun p : ι × V × V => edge p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encV encV)) encBool)
    (hinit_valid : ∀ x, valid x (init x) = true)
    (hinit_len : ∀ x, (encV (init x)).length ≤ bound x) :
    let compStep : ι → V → V → Prop := fun x a b =>
      valid x a = true ∧ valid x b = true ∧ (encV a).length ≤ bound x ∧
      (encV b).length ≤ bound x ∧ bad x a = false ∧ bad x b = false ∧ edge x a b = true
    {x : ι | bad x (init x) = false ∧
      ∃ u v : V, valid x u = true ∧ valid x v = true ∧
        (encV u).length ≤ bound x ∧ (encV v).length ≤ bound x ∧
        bad x u = false ∧ bad x v = false ∧ edge x u v = true ∧
        Relation.RelatesWithinSteps (compStep x) (init x) u (2 ^ depth x) ∧
        Relation.RelatesWithinSteps (compStep x) v u (2 ^ depth x)} ∈ PSPACE encIn := by
  intro compStep
  let compValid : ι → V → Bool := fun x v => valid x v && !bad x v
  have hcompValid : ComputableInPolyTime (fun p : ι × V => compValid p.1 p.2)
      (encPair encIn encV) encBool :=
    bool_and' hvalid (bool_not.comp hbad)
  let codeEdge : ι → List Bool → List Bool → Bool := fun x u₁ u₂ =>
    isValidPadded decV compValid x (bound x) u₁ &&
    isValidPadded decV compValid x (bound x) u₂ &&
    edge x (decV.decode (unframe u₁)) (decV.decode (unframe u₂))
  have hsav := savitch_padded_mem_PSPACE decV hbound hdepth hcompValid hedge
  obtain ⟨_, _, hD⟩ := decV.computable
  have hwidth : ComputableInPolyTime (fun x : ι => 2 * bound x + 1) encIn encUnary :=
    unary_add' (unary_mul' (const 2) hbound) (const 1)
  have hisV := computableInPolyTime_isValidPadded decV hcompValid hbound
  let encXU := encPair encIn encBits
  let encXUV := encPair encXU encBits
  have hP_xuv : {q : (ι × List Bool) × List Bool |
      isValidPadded decV compValid q.1.1 (bound q.1.1) q.1.2 = true ∧
      isValidPadded decV compValid q.1.1 (bound q.1.1) q.2 = true ∧
      edge q.1.1 (decV.decode (unframe q.1.2)) (decV.decode (unframe q.2)) = true} ∈
      PSPACE encXUV := by
    have hx : ComputableInPolyTime (fun q : (ι × List Bool) × List Bool => q.1.1) encXUV encIn :=
      (fst encIn encBits).comp (fst encXU encBits)
    have hu : ComputableInPolyTime (fun q : (ι × List Bool) × List Bool => q.1.2) encXUV encBits :=
      (snd encIn encBits).comp (fst encXU encBits)
    have hv : ComputableInPolyTime (fun q : (ι × List Bool) × List Bool => q.2) encXUV encBits :=
      snd encXU encBits
    have hdu := hD.computableInPolyTime.comp (unframe.comp hu)
    have hdv := hD.computableInPolyTime.comp (unframe.comp hv)
    refine P_subset_PSPACE ⟨fun q =>
        isValidPadded decV compValid q.1.1 (bound q.1.1) q.1.2 &&
        isValidPadded decV compValid q.1.1 (bound q.1.1) q.2 &&
        edge q.1.1 (decV.decode (unframe q.1.2)) (decV.decode (unframe q.2)),
      bool_and' (bool_and' (hisV.comp (hx.prod hu)) (hisV.comp (hx.prod hv)))
        (hedge.comp (hx.prod (hdu.prod hdv))),
      fun q => by simp [and_assoc]⟩
  have hreach1 : {q : (ι × List Bool) × List Bool |
      savitch (codeEdge q.1.1) (2 * bound q.1.1 + 1) (depth q.1.1)
        (fitWidth (2 * bound q.1.1 + 1) (padWord (bound q.1.1) (encV (init q.1.1))))
        (fitWidth (2 * bound q.1.1 + 1) q.1.2) = true} ∈ PSPACE encXUV := by
    let g : (ι × List Bool) × List Bool → ι × List Bool × List Bool := fun q =>
      (q.1.1, padWord (bound q.1.1) (encV (init q.1.1)), q.1.2)
    have hg : ComputableInPolyTime g encXUV (encPair encIn (encPair encBits encBits)) := by
      have hx := (fst encIn encBits).comp (fst encXU encBits)
      have hu := (snd encIn encBits).comp (fst encXU encBits)
      have hsrc := bitsPadWord (hbound.comp hx)
        ((of_eq (f := encV) (encIn := encV) (encOut := encBits) fun _ => rfl).comp (hinit.comp hx))
      exact hx.prod (hsrc.prod hu)
    exact (show PolyTimeReducible encXUV _ _ _ from ⟨g, hg, fun _ => Iff.rfl⟩).mem_PSPACE hsav
  have hreach2 : {q : (ι × List Bool) × List Bool |
      savitch (codeEdge q.1.1) (2 * bound q.1.1 + 1) (depth q.1.1)
        (fitWidth (2 * bound q.1.1 + 1) q.2)
        (fitWidth (2 * bound q.1.1 + 1) q.1.2) = true} ∈ PSPACE encXUV := by
    let g : (ι × List Bool) × List Bool → ι × List Bool × List Bool := fun q =>
      (q.1.1, q.2, q.1.2)
    have hg : ComputableInPolyTime g encXUV (encPair encIn (encPair encBits encBits)) := by
      have hx := (fst encIn encBits).comp (fst encXU encBits)
      have hu := (snd encIn encBits).comp (fst encXU encBits)
      have hv := snd encXU encBits
      exact hx.prod (hv.prod hu)
    exact (show PolyTimeReducible encXUV _ _ _ from ⟨g, hg, fun _ => Iff.rfl⟩).mem_PSPACE hsav
  have hwidth_xu : ComputableInPolyTime (fun q : ι × List Bool => 2 * bound q.1 + 1)
      encXU encUnary := hwidth.comp (fst encIn encBits)
  have hex_v := setOf_exists_mem_PSPACE
    (inter_mem_PSPACE hP_xuv (inter_mem_PSPACE hreach1 hreach2)) hwidth_xu
  have hex_uv := setOf_exists_mem_PSPACE hex_v hwidth
  have hinit_nb : {x : ι | bad x (init x) = false} ∈ PSPACE encIn :=
    P_subset_PSPACE ⟨fun x => !bad x (init x),
      bool_not.comp (hbad.comp (id'.prod hinit)), fun x => by simp⟩
  have hfull := inter_mem_PSPACE hinit_nb hex_uv
  convert hfull using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hb0 => ?_
  have hc0 : compValid x (init x) = true := by simp [compValid, hinit_valid x, hb0]
  have hbridge : ∀ (a b : V), compValid x a = true → compValid x b = true →
      (encV a).length ≤ bound x → (encV b).length ≤ bound x →
      (savitch (codeEdge x) (2 * bound x + 1) (depth x)
          (padWord (bound x) (encV a)) (padWord (bound x) (encV b)) = true ↔
        Relation.RelatesWithinSteps (compStep x) a b (2 ^ depth x)) := by
    intro a b ha hb hlena hlenb
    rw [savitch_iff (length_padWord hlena) (length_padWord hlenb)]
    exact relatesWithinSteps_map_iff (f := fun v => padWord (bound x) (encV v))
      (P := fun v => compValid x v = true ∧ (encV v).length ≤ bound x)
      (fun u v _ _ huv => encV.injective (word_eq_of_padWord_eq huv))
      (fun u v huv => ⟨⟨by simp [compValid, huv.1, huv.2.2.2.2.1], huv.2.2.1⟩,
        ⟨by simp [compValid, huv.2.1, huv.2.2.2.2.2.1], huv.2.2.2.1⟩⟩)
      (fun u v huv => by
        simp only [codeEdge, Bool.and_eq_true] at huv
        obtain ⟨va, hva, hlenva, haeq⟩ := isValidPadded_eq_true_iff.mp huv.2.2.1.1
        obtain ⟨vb, hvb, hlenvb, hbeq⟩ := isValidPadded_eq_true_iff.mp huv.2.2.1.2
        exact ⟨⟨va, ⟨hva, hlenva⟩, haeq⟩, ⟨vb, ⟨hvb, hlenvb⟩, hbeq⟩⟩)
      (fun u v hu hv => by
        simp only [codeEdge, Bool.and_eq_true, compStep]
        have huA : unframe (padWord (bound x) (encV u)) = encV u := by
          simp [padWord, unframe_frame_append]
        have huB : unframe (padWord (bound x) (encV v)) = encV v := by
          simp [padWord, unframe_frame_append]
        have hva := (isValidPadded_eq_true_iff (decV := decV) (valid := compValid)).mpr
          ⟨u, hu.1, hu.2, rfl⟩
        have hvb := (isValidPadded_eq_true_iff (decV := decV) (valid := compValid)).mpr
          ⟨v, hv.1, hv.2, rfl⟩
        have hu' := hu.1; have hv' := hv.1
        simp only [compValid, Bool.and_eq_true, Bool.not_eq_true'] at hu' hv'
        simp only [huA, huB, decV.decode_enc, hva, hvb, length_padWord hu.2, length_padWord hv.2,
          hu'.1, hu'.2, hv'.1, hv'.2, hu.2, hv.2, true_and, and_true])
      ⟨ha, hlena⟩ ⟨hb, hlenb⟩ (2 ^ depth x)
  constructor
  · rintro ⟨u, v, huv, hvv, hlu, hlv, hbu, hbv, hedge_uv, hr1, hr2⟩
    have hsrc_len := length_padWord (hinit_len x)
    have hulen := length_padWord hlu
    have hvlen := length_padWord hlv
    have hcu : compValid x u = true := by simp [compValid, huv, hbu]
    have hcv : compValid x v = true := by simp [compValid, hvv, hbv]
    refine ⟨padWord (bound x) (encV u), hulen, padWord (bound x) (encV v), hvlen,
      ⟨isValidPadded_eq_true_iff.mpr ⟨u, hcu, hlu, rfl⟩,
       isValidPadded_eq_true_iff.mpr ⟨v, hcv, hlv, rfl⟩, ?_⟩, ?_, ?_⟩
    · simp [padWord, unframe_frame_append, decV.decode_enc, hedge_uv]
    · rw [fitWidth_eq_of_length hsrc_len, fitWidth_eq_of_length hulen]
      exact (hbridge (init x) u hc0 hcu (hinit_len x) hlu).mpr hr1
    · rw [fitWidth_eq_of_length hvlen, fitWidth_eq_of_length hulen]
      exact (hbridge v u hcv hcu hlv hlu).mpr hr2
  · rintro ⟨wu, hwulen, wv, hwvlen, ⟨hwu_val, hwv_val, hedge_w⟩, hr1, hr2⟩
    obtain ⟨u, hcu, hlu, rfl⟩ := isValidPadded_eq_true_iff.mp hwu_val
    obtain ⟨v, hcv, hlv, rfl⟩ := isValidPadded_eq_true_iff.mp hwv_val
    have hsrc_len := length_padWord (hinit_len x)
    have hunfu : unframe (padWord (bound x) (encV u)) = encV u := by
      simp [padWord, unframe_frame_append]
    have hunfv : unframe (padWord (bound x) (encV v)) = encV v := by
      simp [padWord, unframe_frame_append]
    rw [hunfu, hunfv, decV.decode_enc, decV.decode_enc] at hedge_w
    rw [fitWidth_eq_of_length hsrc_len, fitWidth_eq_of_length hwulen] at hr1
    rw [fitWidth_eq_of_length hwvlen, fitWidth_eq_of_length hwulen] at hr2
    have hcu' := hcu; have hcv' := hcv
    simp only [compValid, Bool.and_eq_true, Bool.not_eq_true'] at hcu' hcv'
    exact ⟨u, v, hcu'.1, hcv'.1, hlu, hlv, hcu'.2, hcv'.2, hedge_w,
      (hbridge (init x) u hc0 hcu (hinit_len x) hlu).mp hr1,
      (hbridge v u hcv hcu hlv hlu).mp hr2⟩

/-! ### Bounded-Length Labelled Trace Engine (`NP` Witness Verification) -/

/-- Polynomial-time verifier for a finite labelled trace `steps : List (V × Bool)` starting from
`init x`, checking step count `≤ maxLen x`, tick count (`= targetTicks x` if `exactTicks`, else
`≤ targetTicks x`), vertex validity, consecutive labelled transitions, and either full compliance
(`wantBadEnd = false`) or reaching a bad end state (`wantBadEnd = true`). -/
@[expose] def checkTraceSteps {ι V : Type} (init : ι → V) (valid : ι → V → Bool)
    (stepWith : ι → Bool → V → V → Bool) (bad : ι → V → Bool)
    (maxLen targetTicks : ι → ℕ) (exactTicks wantBadEnd : Bool)
    (p : ι × List (V × Bool)) : Bool :=
  let x := p.1
  let steps := p.2
  let L := steps.length
  let w0 := init x
  let states : List V := w0 :: steps.map Prod.fst
  let ticks := steps.countP Prod.snd
  decide (L ≤ maxLen x) &&
  (if exactTicks then decide (ticks = targetTicks x) else decide (ticks ≤ targetTicks x)) &&
  valid x w0 &&
  (List.range L).all (fun i =>
    let prev := (states[i]?).getD w0
    let st := (steps[i]?).getD (w0, false)
    valid x st.1 && stepWith x st.2 prev st.1) &&
  (if wantBadEnd then bad x ((states[L]?).getD w0)
   else states.all (fun v => !bad x v))

private theorem length_encList_pair_bool_le {V : Type} (encV : V ↪ List Bool)
    (steps : List (V × Bool)) {B : ℕ} (hB : ∀ s ∈ steps, (encV s.1).length ≤ B) :
    (encList (encPair encV encBool) steps).length ≤ steps.length * (4 * B + 5) := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hB
    simp only [encList_cons, List.length_append, length_frame, length_encPair, encBool_apply,
      List.length_cons, List.length_nil]
    have hrest := ih hB.2
    have h1 := hB.1
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem computableInPolyTime_checkTraceSteps {ι V : Type} {encIn : ι ↪ List Bool}
    {encV : V ↪ List Bool} {init : ι → V} {valid bad : ι → V → Bool}
    {stepWith : ι → Bool → V → V → Bool} {maxLen targetTicks : ι → ℕ}
    (exactTicks wantBadEnd : Bool)
    (hinit : ComputableInPolyTime init encIn encV)
    (hvalid : ComputableInPolyTime (fun p : ι × V => valid p.1 p.2) (encPair encIn encV) encBool)
    (hbad : ComputableInPolyTime (fun p : ι × V => bad p.1 p.2) (encPair encIn encV) encBool)
    (hstep : ComputableInPolyTime (fun p : ι × Bool × V × V => stepWith p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encIn (encPair encBool (encPair encV encV))) encBool)
    (hmaxLen : ComputableInPolyTime maxLen encIn encUnary)
    (htarget : ComputableInPolyTime targetTicks encIn encUnary) :
    ComputableInPolyTime
      (checkTraceSteps init valid stepWith bad maxLen targetTicks exactTicks wantBadEnd)
      (encPair encIn (encList (encPair encV encBool))) encBool := by
  let encS := encPair encV encBool
  let encP := encPair encIn (encList encS)
  have hx : ComputableInPolyTime (fun p : ι × List (V × Bool) => p.1) encP encIn :=
    fst encIn (encList encS)
  have hsteps : ComputableInPolyTime (fun p : ι × List (V × Bool) => p.2) encP (encList encS) :=
    snd encIn (encList encS)
  have hL : ComputableInPolyTime (fun p : ι × List (V × Bool) => p.2.length) encP encUnary :=
    (length (enc := encS)).comp hsteps
  have hw0 : ComputableInPolyTime (fun p : ι × List (V × Bool) => init p.1) encP encV :=
    hinit.comp hx
  have hfstMap : ComputableInPolyTime (fun p : ι × List (V × Bool) => p.2.map Prod.fst)
      encP (encList encV) :=
    (map (fst encV encBool)).comp hsteps
  have hstates : ComputableInPolyTime (fun p : ι × List (V × Bool) => init p.1 :: p.2.map Prod.fst)
      encP (encList encV) :=
    (cons encV).comp (hw0.prod hfstMap)
  have hticks : ComputableInPolyTime (fun p : ι × List (V × Bool) => p.2.countP Prod.snd)
      encP encUnary :=
    countPWithInput hsteps ((snd encV encBool).comp (snd encP encS))
  have hlenOk : ComputableInPolyTime
      (fun p : ι × List (V × Bool) => decide (p.2.length ≤ maxLen p.1)) encP encBool :=
    unary_le' hL (hmaxLen.comp hx)
  have htickOk : ComputableInPolyTime
      (fun p : ι × List (V × Bool) =>
        if exactTicks then decide (p.2.countP Prod.snd = targetTicks p.1)
        else decide (p.2.countP Prod.snd ≤ targetTicks p.1)) encP encBool := by
    cases exactTicks
    · simpa only [Bool.false_eq_true, ↓reduceIte, Function.comp_def] using
        unary_le' hticks (htarget.comp hx)
    · simpa only [↓reduceIte, Function.comp_def] using decide_eq' hticks (htarget.comp hx)
  have hv0 : ComputableInPolyTime (fun p : ι × List (V × Bool) => valid p.1 (init p.1))
      encP encBool :=
    hvalid.comp (hx.prod hw0)
  have hrange : ComputableInPolyTime (fun p : ι × List (V × Bool) => List.range p.2.length)
      encP (encList encUnary) :=
    range.comp hL
  have hstepCheck : ComputableInPolyTime
      (fun q : (ι × List (V × Bool)) × ℕ =>
        let p := q.1
        let i := q.2
        let w0 := init p.1
        let states := w0 :: p.2.map Prod.fst
        let prev := (states[i]?).getD w0
        let st := (p.2[i]?).getD (w0, false)
        valid p.1 st.1 && stepWith p.1 st.2 prev st.1)
      (encPair encP encUnary) encBool := by
    have hp : ComputableInPolyTime (fun q : (ι × List (V × Bool)) × ℕ => q.1)
        (encPair encP encUnary) encP := fst encP encUnary
    have hi : ComputableInPolyTime (fun q : (ι × List (V × Bool)) × ℕ => q.2)
        (encPair encP encUnary) encUnary := snd encP encUnary
    have hqx := hx.comp hp
    have hqw0 := hw0.comp hp
    have hqstates := hstates.comp hp
    have hqsteps := hsteps.comp hp
    have hprev : ComputableInPolyTime
        (fun q : (ι × List (V × Bool)) × ℕ => ((init q.1.1 :: q.1.2.map Prod.fst)[q.2]?).getD
          (init q.1.1)) (encPair encP encUnary) encV :=
      optionGetDWithInput (getElem? hqstates hi) hqw0
    have hst : ComputableInPolyTime
        (fun q : (ι × List (V × Bool)) × ℕ => (q.1.2[q.2]?).getD (init q.1.1, false))
        (encPair encP encUnary) encS :=
      optionGetDWithInput (getElem? hqsteps hi) (hqw0.prod (const false))
    have hst1 := (fst encV encBool).comp hst
    have hst2 := (snd encV encBool).comp hst
    exact bool_and' (hvalid.comp (hqx.prod hst1))
      (hstep.comp (hqx.prod (hst2.prod (hprev.prod hst1))))
  have hallSteps : ComputableInPolyTime
      (fun p : ι × List (V × Bool) =>
        (List.range p.2.length).all (fun i =>
          let w0 := init p.1
          let states := w0 :: p.2.map Prod.fst
          let prev := (states[i]?).getD w0
          let st := (p.2[i]?).getD (w0, false)
          valid p.1 st.1 && stepWith p.1 st.2 prev st.1)) encP encBool :=
    allWithInput hrange hstepCheck
  have hendOk : ComputableInPolyTime
      (fun p : ι × List (V × Bool) =>
        if wantBadEnd then bad p.1 (((init p.1 :: p.2.map Prod.fst)[p.2.length]?).getD (init p.1))
        else (init p.1 :: p.2.map Prod.fst).all (fun v => !bad p.1 v)) encP encBool := by
    cases wantBadEnd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact allWithInput hstates
        (bool_not.comp (hbad.comp ((hx.comp (fst encP encV)).prod (snd encP encV))))
    · simp only [↓reduceIte]
      have hlast := optionGetDWithInput (getElem? hstates hL) hw0
      exact hbad.comp (hx.prod hlast)
  unfold checkTraceSteps
  exact bool_and' (bool_and' (bool_and' (bool_and' hlenOk htickOk) hv0) hallSteps) hendOk

/-- Semantic characterization of `checkTraceSteps`: a step list passes `checkTraceSteps` if and
only if it defines a finite labelled trace of length `L ≤ maxLen x` with the required tick count
and compliance/bad-endpoint condition. -/
theorem checkTraceSteps_eq_true_iff {ι V : Type} {init : ι → V} {valid bad : ι → V → Bool}
    {stepWith : ι → Bool → V → V → Bool} {maxLen targetTicks : ι → ℕ}
    {exactTicks wantBadEnd : Bool} {x : ι} {steps : List (V × Bool)} :
    checkTraceSteps init valid stepWith bad maxLen targetTicks exactTicks wantBadEnd (x, steps) =
        true ↔
      steps.length ≤ maxLen x ∧
      (if exactTicks then steps.countP Prod.snd = targetTicks x
       else steps.countP Prod.snd ≤ targetTicks x) ∧
      valid x (init x) = true ∧
      (∀ (i : ℕ) (hi : i < steps.length),
        let states := init x :: steps.map Prod.fst
        valid x steps[i].1 = true ∧
        stepWith x steps[i].2 (states[i]'(by simp [states]; omega)) steps[i].1 = true) ∧
      (let states := init x :: steps.map Prod.fst
       if wantBadEnd then bad x (states[steps.length]'(by simp [states])) = true
       else ∀ v ∈ states, bad x v = false) := by
  unfold checkTraceSteps
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  have htick_iff :
      ((if exactTicks then decide (steps.countP Prod.snd = targetTicks x)
        else decide (steps.countP Prod.snd ≤ targetTicks x)) = true) ↔
      (if exactTicks then steps.countP Prod.snd = targetTicks x
       else steps.countP Prod.snd ≤ targetTicks x) := by
    cases exactTicks <;> simp
  have hstates_len : (init x :: steps.map Prod.fst).length = steps.length + 1 := by simp
  have hsteps_iff :
      (∀ i < steps.length,
        valid x ((steps[i]?).getD (init x, false)).1 = true ∧
        stepWith x ((steps[i]?).getD (init x, false)).2
          (((init x :: steps.map Prod.fst)[i]?).getD (init x))
          ((steps[i]?).getD (init x, false)).1 = true) ↔
      (∀ (i : ℕ) (hi : i < steps.length),
        valid x steps[i].1 = true ∧
        stepWith x steps[i].2
          ((init x :: steps.map Prod.fst)[i]'(by omega)) steps[i].1 = true) := by
    constructor <;> intro h i hi
    · have h1 := h i hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at h1
      simpa using h1
    · have h1 := h i hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)]
      simpa using h1
  have hend_iff :
      ((if wantBadEnd then
          bad x (((init x :: steps.map Prod.fst)[steps.length]?).getD (init x))
        else (init x :: steps.map Prod.fst).all (fun v => !bad x v)) = true) ↔
      (if wantBadEnd then bad x ((init x :: steps.map Prod.fst)[steps.length]'(by omega)) = true
       else ∀ v ∈ init x :: steps.map Prod.fst, bad x v = false) := by
    cases wantBadEnd
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.not_eq_true']
    · simp only [↓reduceIte]
      rw [List.getElem?_eq_getElem (by omega)]
      simp
  rw [htick_iff, hsteps_iff, hend_iff]
  tauto

/-- **General `NP` bounded-trace engine**: deciding existence of a labelled trace of length
`≤ maxLen x` whose states all satisfy `(encV v).length ≤ bound x`, with specified tick-count and
compliance/critical-endpoint predicates, lies in `NP`. -/
theorem graph_boundedTrace_mem_NP {ι V : Type} {encIn : ι ↪ List Bool}
    {encV : V ↪ List Bool} (decV : Decoder encV)
    {bound maxLen targetTicks : ι → ℕ} {init : ι → V}
    {valid bad : ι → V → Bool} {stepWith : ι → Bool → V → V → Bool}
    (exactTicks wantBadEnd : Bool)
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hmaxLen : ComputableInPolyTime maxLen encIn encUnary)
    (htarget : ComputableInPolyTime targetTicks encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encV)
    (hvalid : ComputableInPolyTime (fun p : ι × V => valid p.1 p.2) (encPair encIn encV) encBool)
    (hbad : ComputableInPolyTime (fun p : ι × V => bad p.1 p.2) (encPair encIn encV) encBool)
    (hstep : ComputableInPolyTime (fun p : ι × Bool × V × V => stepWith p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encIn (encPair encBool (encPair encV encV))) encBool)
    (hvalid_len : ∀ x v, valid x v = true → (encV v).length ≤ bound x) :
    {x : ι | ∃ steps : List (V × Bool),
      checkTraceSteps init valid stepWith bad maxLen targetTicks exactTicks wantBadEnd
        (x, steps) = true} ∈ NP encIn := by
  have hcheck := computableInPolyTime_checkTraceSteps (encIn := encIn) (encV := encV)
    exactTicks wantBadEnd hinit hvalid hbad hstep hmaxLen htarget
  have hpoly_wit : ComputableInPolyTime
      (fun x : ι => maxLen x * (4 * bound x + 5)) encIn encUnary :=
    unary_mul' hmaxLen (unary_add' (unary_mul' (const 4) hbound) (const 5))
  obtain ⟨c, d, hcd⟩ := hpoly_wit.polyBounded_length.exists_le
  let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  refine mem_NP_of_check (p := p) (Decoder.list (decV.pair Decoder.bool)) hcheck
    (fun x steps h => ⟨steps, h⟩) fun x ⟨steps, hsteps⟩ => ⟨steps, hsteps, ?_⟩
  have hok := checkTraceSteps_eq_true_iff.mp hsteps
  have hlen_steps : steps.length ≤ maxLen x := hok.1
  have hmem_len : ∀ s ∈ steps, (encV s.1).length ≤ bound x := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact hvalid_len x _ (hok.2.2.2.1 i hi).1
  have hlen_enc := length_encList_pair_bool_le encV steps hmem_len
  have hbound_eval : maxLen x * (4 * bound x + 5) ≤ p.eval (encIn x).length := by
    have h := hcd x
    simp only [encUnary_apply, List.length_replicate] at h
    simpa only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using h
  exact hlen_enc.trans ((Nat.mul_le_mul_right _ hlen_steps).trans hbound_eval)

/-! ### Bridges Between Concrete Traces and Labelled `δ`-Step Lists -/

/-- Equivalence between a concrete finite lazy trace of length `L` with tick count `t` (satisfying
either full compliance or reaching a critical endpoint) and a list of `L` labelled `δ`-steps
matching `checkTraceSteps`. -/
theorem concrete_trace_iff_delta_steps {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax k : ℕ} {A : TimedMSR sig} {CS : CriticalSpec sig}
    (hbal : A.IsBalanced) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    {S₀ : Configuration sig} (hfb₀ : S₀.FutureBounded Dmax) (hsz₀ : S₀.FactSizeBounded k)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    {maxLen targetTicks : ℕ} {exactTicks wantBadEnd : Bool}
    {valid bad : DeltaConfig sig Dmax → Bool}
    {stepWith : Bool → DeltaConfig sig Dmax → DeltaConfig sig Dmax → Bool}
    (hvalid_spec : ∀ W, valid W = true ↔
      W.facts.length = S₀.card ∧ ∀ F ∈ W.facts, GroundFact.WellTyped sig F ∧ F.size ≤ k)
    (hbad_spec : ∀ W, valid W = true → (bad W = true ↔ DeltaCritical CS Dmax W))
    (hstep_spec : ∀ b W₁ W₂, valid W₁ = true → valid W₂ = true →
      (stepWith b W₁ W₂ = true ↔ DeltaLazyStepWith A Dmax b W₁ W₂)) :
    (∃ (L : ℕ) (P : FiniteTrace A S₀ L),
        L ≤ maxLen ∧ P.IsLazy ∧
        (if exactTicks then P.tickCount = targetTicks else P.tickCount ≤ targetTicks) ∧
        (if wantBadEnd then CS.IsCritical (P.cfg (Fin.last L)) else P.IsCompliant CS)) ↔
      ∃ steps : List (DeltaConfig sig Dmax × Bool),
        checkTraceSteps (fun _ : Unit => toDeltaConfig Dmax S₀) (fun _ => valid)
          (fun _ => stepWith) (fun _ => bad) (fun _ => maxLen) (fun _ => targetTicks)
          exactTicks wantBadEnd ((), steps) = true := by
  constructor
  · rintro ⟨L, P, hL, hPlazy, hticks, hcond⟩
    have hPsz : ∀ i : Fin (L + 1), (P.cfg i).FactSizeBounded k := by
      intro ⟨i, hi⟩
      induction i with
      | zero => simpa [P.start_eq] using hsz₀
      | succ i ih => exact hsz_inv _ _ (ih (by omega)) (hPlazy ⟨i, by omega⟩)
    have hPvalid : ∀ i : Fin (L + 1), valid (toDeltaConfig Dmax (P.cfg i)) = true := by
      intro i
      rw [hvalid_spec]
      have hcard := balanced_finiteTrace_card hbal P i
      simpa [hcard] using toDeltaConfig_valid (Dmax := Dmax) (hPsz i)
    let steps : List (DeltaConfig sig Dmax × Bool) :=
      (List.finRange L).map fun i =>
        (toDeltaConfig Dmax (P.cfg i.succ),
         decide ((P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime))
    refine ⟨steps, checkTraceSteps_eq_true_iff.mpr ?_⟩
    have hsteps_len : steps.length = L := by simp [steps]
    have hstates_get : ∀ (i : ℕ) (hi : i < L + 1),
        (toDeltaConfig Dmax S₀ :: steps.map Prod.fst)[i]'(by simp [hsteps_len]; omega) =
          toDeltaConfig Dmax (P.cfg ⟨i, hi⟩) := by
      intro i hi
      cases i with
      | zero => simp [P.start_eq]
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem_map, steps, List.getElem_finRange]
        rfl
    have hcount : steps.countP Prod.snd = P.tickCount := by
      rw [FiniteTrace.tickCount_eq_card_filter, List.countP_eq_length_filter]
      simp only [steps, List.filter_map, List.length_map]
      rfl
    refine ⟨by omega, by simpa [hcount] using hticks,
      by simpa [P.start_eq] using hPvalid 0, ?_, ?_⟩
    · intro i hi
      have hiL : i < L := by omega
      have hprev := hstates_get i (by omega)
      simp only [hprev, steps, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
        Fin.castSucc_mk, Fin.succ_mk]
      refine ⟨hPvalid ⟨i + 1, by omega⟩, ?_⟩
      rw [hstep_spec _ _ _ (hPvalid ⟨i, by omega⟩) (hPvalid ⟨i + 1, by omega⟩)]
      exact ⟨P.cfg ⟨i, by omega⟩, P.cfg ⟨i + 1, by omega⟩,
        P.futureBounded hA hfb₀ ⟨i, by omega⟩, rfl, rfl, hPlazy ⟨i, hiL⟩, decide_eq_true_iff⟩
    · cases wantBadEnd
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcond ⊢
        intro v hv
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
        have hidx' : idx < L + 1 := by simp [hsteps_len] at hidx; omega
        rw [hstates_get idx hidx']
        by_contra hnb
        have htrue : bad (toDeltaConfig Dmax (P.cfg ⟨idx, hidx'⟩)) = true := by
          cases h : bad (toDeltaConfig Dmax (P.cfg ⟨idx, hidx'⟩)) <;> simp_all
        have hcrit := (hbad_spec _ (hPvalid ⟨idx, hidx'⟩)).mp htrue
        exact hcond ⟨idx, hidx'⟩
          ((deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb₀ ⟨idx, hidx'⟩)).mp hcrit)
      · simp only [↓reduceIte] at hcond ⊢
        have hlast_eq : (toDeltaConfig Dmax S₀ :: steps.map Prod.fst)[steps.length]'(by simp) =
            toDeltaConfig Dmax (P.cfg (Fin.last L)) := by
          simpa [hsteps_len, Fin.last] using hstates_get L (Nat.lt_succ_self L)
        rw [hlast_eq]
        rw [hbad_spec _ (hPvalid (Fin.last L)),
          deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb₀ (Fin.last L))]
        exact hcond
  · rintro ⟨steps, hcheck⟩
    have hok := checkTraceSteps_eq_true_iff.mp hcheck
    let L := steps.length
    let states := toDeltaConfig Dmax S₀ :: steps.map Prod.fst
    have hstates_len : states.length = L + 1 := by simp [states, L]
    have hvalid_st : ∀ (i : ℕ) (hi : i < L + 1), valid (states[i]'(by omega)) = true := by
      intro i hi
      cases i with
      | zero => exact hok.2.2.1
      | succ i =>
        have hi' : i < steps.length := by omega
        simpa [states, List.getElem_cons_succ, List.getElem_map] using (hok.2.2.2.1 i hi').1
    have hlift : ∀ (n : ℕ) (hn : n ≤ L),
        ∃ P : FiniteTrace A S₀ n, P.IsLazy ∧
          (∀ i : Fin (n + 1), toDeltaConfig Dmax (P.cfg i) = states[i.val]'(by omega)) ∧
          (∀ i : Fin n,
            (steps[i.val]'(by omega)).2 = true ↔
              (P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime) := by
      intro n
      induction n with
      | zero =>
        intro _
        refine ⟨⟨fun _ => S₀, rfl, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i, fun i => ?_,
          fun i => Fin.elim0 i⟩
        rw [Fin.eq_zero i]; rfl
      | succ n ih =>
        intro hn
        obtain ⟨P, hPlazy, hPeq, hPtick⟩ := ih (by omega)
        have hfb_last := P.futureBounded hA hfb₀ (Fin.last n)
        have hst_n := hok.2.2.2.1 n (by omega)
        have hstep_n : DeltaLazyStepWith A Dmax (steps[n]'(by omega)).2
            (states[n]'(by omega)) (steps[n]'(by omega)).1 :=
          (hstep_spec _ _ _ (hvalid_st n (by omega)) hst_n.1).mp hst_n.2
        have heq_last : toDeltaConfig Dmax (P.cfg (Fin.last n)) = states[n]'(by omega) :=
          hPeq (Fin.last n)
        rw [← heq_last] at hstep_n
        obtain ⟨S_next, -, hS_next_eq, hstep_next, htick_next⟩ :=
          deltaLazyStepWith_lift hA hfb_last hstep_n
        let cfgs : Fin (n + 2) → Configuration sig := fun i =>
          if h : i.val ≤ n then P.cfg ⟨i.val, Nat.lt_succ_of_le h⟩ else S_next
        have hcfgs_lazy : ∀ i : Fin (n + 1), A.LazyStep (cfgs i.castSucc) (cfgs i.succ) := by
          intro i
          by_cases hi : i.val < n
          · simp only [cfgs, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ n),
              dite_eq_left (by omega : i.val + 1 ≤ n)]
            exact hPlazy ⟨i.val, hi⟩
          · have heq : i.val = n := by omega
            simp only [cfgs, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ n),
              dite_eq_right (by omega : ¬ (i.val + 1 ≤ n))]
            have hidx : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = Fin.last n :=
              Fin.ext heq
            rw [hidx]; exact hstep_next
        refine ⟨⟨cfgs, by simp [cfgs, P.start_eq], fun i => (hcfgs_lazy i).toStep⟩,
          hcfgs_lazy, fun i => ?_, fun i => ?_⟩
        · by_cases hi : i.val ≤ n
          · simp only [cfgs, dite_eq_left hi]
            exact hPeq ⟨i.val, Nat.lt_succ_of_le hi⟩
          · have heq : i.val = n + 1 := by omega
            simp only [cfgs, dite_eq_right hi, hS_next_eq]
            simp only [states, heq, List.getElem_cons_succ, List.getElem_map]
        · by_cases hi : i.val < n
          · simp only [cfgs, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ n),
              dite_eq_left (by omega : i.val + 1 ≤ n)]
            exact hPtick ⟨i.val, hi⟩
          · have heq : i.val = n := by omega
            simp only [cfgs, Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ n),
              dite_eq_right (by omega : ¬ (i.val + 1 ≤ n))]
            have hidx : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = Fin.last n :=
              Fin.ext heq
            rw [hidx]
            simpa [heq] using htick_next
    obtain ⟨P, hPlazy, hPeq, hPtick⟩ := hlift L le_rfl
    have hcount : P.tickCount = steps.countP Prod.snd := by
      rw [FiniteTrace.tickCount_eq_card_filter, List.countP_eq_length_filter]
      have h1 : steps = (List.finRange L).map fun i => steps[i.val] := by
        apply List.ext_getElem (by simp [L])
        intro k hk1 hk2; simp
      conv_rhs => rw [h1, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun i _ => ?_
      change decide ((P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime) = (steps[i.val]).2
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (hPtick i).symm
    refine ⟨L, P, hok.1, hPlazy, by simpa [hcount] using hok.2.1, ?_⟩
    have hcond := hok.2.2.2.2
    cases wantBadEnd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcond ⊢
      intro i
      rw [← deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb₀ i), hPeq i]
      intro hcrit
      have htrue := (hbad_spec _ (hvalid_st i.val i.isLt)).mpr hcrit
      have hi_lt : i.val < states.length := by rw [hstates_len]; exact i.isLt
      have hmem : states[i.val]'hi_lt ∈ toDeltaConfig Dmax S₀ :: steps.map Prod.fst :=
        List.getElem_mem hi_lt
      have hfalse := hcond _ hmem
      simp [htrue] at hfalse
    · simp only [↓reduceIte] at hcond ⊢
      rw [← deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb₀ (Fin.last L)),
        hPeq (Fin.last L)]
      exact (hbad_spec _ (hvalid_st L (Nat.lt_succ_self L))).mp hcond

/-! ### General First-Order Parameterized Theorems 1–4 -/

/-- **Theorem 1 (`th:PSPACE-feasibility`, `main.tex:704-706`, general first-order oracle form)**:
for any finite first-order signature `sig`, PTS `A`, critical specification `CS`, fact-size bound
`k`, numeric bound `Dmax`, and polynomial-time `δ`-configuration operations over an encoded family
of initial configurations, realizability lies in `PSPACE`. -/
theorem pts_realizable_mem_PSPACE_of_oracle {sig : TypedSignature}
    [Fintype sig.PredSym] [Fintype sig.FunSym] [LinearOrder (GroundFact sig)]
    {ι : Type} {encIn : ι ↪ List Bool}
    {Dmax k : ℕ} {A : TimedMSR sig} {CS : CriticalSpec sig}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    {S₀ : ι → Configuration sig}
    (hfb₀ : ∀ x, (S₀ x).FutureBounded Dmax) (hsz₀ : ∀ x, (S₀ x).FactSizeBounded k)
    {encW : DeltaConfig sig Dmax ↪ List Bool} (decW : Decoder encW)
    {bound depth : ι → ℕ} {valid bad : ι → DeltaConfig sig Dmax → Bool}
    {edge : ι → DeltaConfig sig Dmax → DeltaConfig sig Dmax → Bool}
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hdepth : ComputableInPolyTime depth encIn encUnary)
    (hinit : ComputableInPolyTime (fun x => toDeltaConfig Dmax (S₀ x)) encIn encW)
    (hvalid : ComputableInPolyTime (fun p : ι × DeltaConfig sig Dmax => valid p.1 p.2)
      (encPair encIn encW) encBool)
    (hbad : ComputableInPolyTime (fun p : ι × DeltaConfig sig Dmax => bad p.1 p.2)
      (encPair encIn encW) encBool)
    (hedge : ComputableInPolyTime
      (fun p : ι × DeltaConfig sig Dmax × DeltaConfig sig Dmax => edge p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encW encW)) encBool)
    (hvalid_spec : ∀ x W, valid x W = true ↔
      W.facts.length = (S₀ x).card ∧ ∀ F ∈ W.facts, GroundFact.WellTyped sig F ∧ F.size ≤ k)
    (hvalid_len : ∀ x W, valid x W = true → (encW W).length ≤ bound x)
    (hdepth_bound : ∀ x, numDeltaConfigs sig (S₀ x).card k Dmax ≤ 2 ^ depth x)
    (hbad_spec : ∀ x W, valid x W = true → (bad x W = true ↔ DeltaCritical CS Dmax W))
    (hedge_spec : ∀ x W₁ W₂, valid x W₁ = true → valid x W₂ = true →
      (edge x W₁ W₂ = true ↔ DeltaLazyStep A Dmax W₁ W₂)) :
    {x : ι | Realizable A CS (S₀ x)} ∈ PSPACE encIn := by
  have hinit_val : ∀ x, valid x (toDeltaConfig Dmax (S₀ x)) = true := fun x =>
    (hvalid_spec x _).mpr (toDeltaConfig_valid (hsz₀ x))
  have hinit_len : ∀ x, (encW (toDeltaConfig Dmax (S₀ x))).length ≤ bound x := fun x =>
    hvalid_len x _ (hinit_val x)
  have hps := graph_lasso_mem_PSPACE decW hbound hdepth hinit hvalid hbad hedge
    hinit_val hinit_len
  convert hps using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  have hiff := realizable_iff_delta_lasso hprog hA hCS (hfb₀ x) (hsz₀ x) hsz_inv
  dsimp only at hiff
  rw [hiff]
  have hbad0 : ¬ DeltaCritical CS Dmax (toDeltaConfig Dmax (S₀ x)) ↔
      bad x (toDeltaConfig Dmax (S₀ x)) = false := by
    rw [← hbad_spec x _ (hinit_val x)]; cases bad x (toDeltaConfig Dmax (S₀ x)) <;> simp
  refine and_congr hbad0 ?_
  let compV (a b : ValidDeltaConfig sig (S₀ x).card k Dmax) : Prop :=
    ¬ DeltaCritical CS Dmax a.val ∧ ¬ DeltaCritical CS Dmax b.val ∧ DeltaLazyStep A Dmax a.val b.val
  let compW (a b : DeltaConfig sig Dmax) : Prop :=
    valid x a = true ∧ valid x b = true ∧ (encW a).length ≤ bound x ∧
    (encW b).length ≤ bound x ∧ bad x a = false ∧ bad x b = false ∧ edge x a b = true
  have hstep_eq : ∀ a b : ValidDeltaConfig sig (S₀ x).card k Dmax,
      compV a b ↔ compW a.val b.val := by
    intro a b
    have ha : valid x a.val = true := (hvalid_spec x _).mpr a.property
    have hb : valid x b.val = true := (hvalid_spec x _).mpr b.property
    have hla := hvalid_len x _ ha
    have hlb := hvalid_len x _ hb
    have hba : ¬ DeltaCritical CS Dmax a.val ↔ bad x a.val = false := by
      rw [← hbad_spec x _ ha]; cases bad x a.val <;> simp
    have hbb : ¬ DeltaCritical CS Dmax b.val ↔ bad x b.val = false := by
      rw [← hbad_spec x _ hb]; cases bad x b.val <;> simp
    simp only [compV, compW, ha, hb, hla, hlb, hba, hbb, hedge_spec x _ _ ha hb, true_and]
  have hreach_eq : ∀ (a b : ValidDeltaConfig sig (S₀ x).card k Dmax),
      (∃ L ≤ numDeltaConfigs sig (S₀ x).card k Dmax,
        ∃ s : Fin (L + 1) → ValidDeltaConfig sig (S₀ x).card k Dmax,
          s 0 = a ∧ s (Fin.last L) = b ∧ ∀ i : Fin L, compV (s i.castSucc) (s i.succ)) ↔
      Relation.RelatesWithinSteps compW a.val b.val (2 ^ depth x) := by
    intro a b
    rw [← relatesWithinSteps_iff_exists_fin_seq]
    constructor
    · intro h
      have h' : Relation.RelatesWithinSteps compV a b (2 ^ depth x) :=
        h.mono (hdepth_bound x)
      obtain ⟨L, hL, hsteps⟩ := h'
      refine ⟨L, hL, ?_⟩
      clear h hL
      induction hsteps with
      | refl => exact .refl a.val
      | @tail v w n _ hvw ih => exact .tail a.val v.val w.val n ih ((hstep_eq v w).mp hvw)
    · intro h
      have hrt : Relation.ReflTransGen compV a b := by
        have hrtW := h.reflTransGen
        suffices ∀ {u v : DeltaConfig sig Dmax}, Relation.ReflTransGen compW u v →
            ∀ (hu : valid x u = true) (hv : valid x v = true),
              Relation.ReflTransGen compV ⟨u, (hvalid_spec x u).mp hu⟩
                ⟨v, (hvalid_spec x v).mp hv⟩ from
          this hrtW ((hvalid_spec x _).mpr a.property) ((hvalid_spec x _).mpr b.property)
        intro u v hrtW
        induction hrtW with
        | refl => intro hu hv; exact .refl
        | @tail y z hyz hstep ih =>
          intro hu hz
          have hy : valid x y = true := hstep.1
          exact (ih hu hy).tail ((hstep_eq ⟨y, (hvalid_spec x y).mp hy⟩
            ⟨z, (hvalid_spec x z).mp hz⟩).mpr hstep)
      obtain ⟨L, s, hL, h0, hlast, hs⟩ := reachable_within_card hrt
      exact relatesWithinSteps_iff_exists_fin_seq.mpr ⟨L, hL, s, h0, hlast, hs⟩
  constructor
  · rintro ⟨u, v, hr1, ⟨hnu, hnv, huv⟩, hr2⟩
    have hu := (hvalid_spec x _).mpr u.property
    have hv := (hvalid_spec x _).mpr v.property
    have hbu : bad x u.val = false := by
      rw [← hbad_spec x _ hu] at *; cases h : bad x u.val <;> simp_all
    have hbv : bad x v.val = false := by
      rw [← hbad_spec x _ hv] at *; cases h : bad x v.val <;> simp_all
    exact ⟨u.val, v.val, hu, hv, hvalid_len x _ hu, hvalid_len x _ hv, hbu, hbv,
      (hedge_spec x _ _ hu hv).mpr huv,
      (hreach_eq ⟨toDeltaConfig Dmax (S₀ x), toDeltaConfig_valid (hsz₀ x)⟩ u).mp hr1,
      (hreach_eq v u).mp hr2⟩
  · rintro ⟨u, v, hu, hv, -, -, hbu, hbv, huv, hr1, hr2⟩
    let u' : ValidDeltaConfig sig (S₀ x).card k Dmax := ⟨u, (hvalid_spec x u).mp hu⟩
    let v' : ValidDeltaConfig sig (S₀ x).card k Dmax := ⟨v, (hvalid_spec x v).mp hv⟩
    have hnu : ¬ DeltaCritical CS Dmax u := by rw [← hbad_spec x _ hu, hbu]; simp
    have hnv : ¬ DeltaCritical CS Dmax v := by rw [← hbad_spec x _ hv, hbv]; simp
    exact ⟨u', v',
      (hreach_eq ⟨toDeltaConfig Dmax (S₀ x), toDeltaConfig_valid (hsz₀ x)⟩ u').mpr hr1,
      ⟨hnu, hnv, (hedge_spec x _ _ hu hv).mp huv⟩,
      (hreach_eq v' u').mpr hr2⟩

/-- **Theorem 2 (`th:PSPACE-survivability`, `main.tex:718-720`, general first-order oracle form)**:
for any finite first-order signature `sig`, PTS `A`, critical specification `CS`, fact-size bound
`k`, numeric bound `Dmax`, and polynomial-time `δ`-configuration operations, survivability lies
in `PSPACE`. -/
theorem pts_survivable_mem_PSPACE_of_oracle {sig : TypedSignature}
    [Fintype sig.PredSym] [Fintype sig.FunSym] [LinearOrder (GroundFact sig)]
    {ι : Type} {encIn : ι ↪ List Bool}
    {Dmax k : ℕ} {A : TimedMSR sig} {CS : CriticalSpec sig}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    {S₀ : ι → Configuration sig}
    (hfb₀ : ∀ x, (S₀ x).FutureBounded Dmax) (hsz₀ : ∀ x, (S₀ x).FactSizeBounded k)
    {encW : DeltaConfig sig Dmax ↪ List Bool} (decW : Decoder encW)
    {bound depth : ι → ℕ} {valid bad : ι → DeltaConfig sig Dmax → Bool}
    {edge : ι → DeltaConfig sig Dmax → DeltaConfig sig Dmax → Bool}
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hdepth : ComputableInPolyTime depth encIn encUnary)
    (hinit : ComputableInPolyTime (fun x => toDeltaConfig Dmax (S₀ x)) encIn encW)
    (hvalid : ComputableInPolyTime (fun p : ι × DeltaConfig sig Dmax => valid p.1 p.2)
      (encPair encIn encW) encBool)
    (hbad : ComputableInPolyTime (fun p : ι × DeltaConfig sig Dmax => bad p.1 p.2)
      (encPair encIn encW) encBool)
    (hedge : ComputableInPolyTime
      (fun p : ι × DeltaConfig sig Dmax × DeltaConfig sig Dmax => edge p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encW encW)) encBool)
    (hvalid_spec : ∀ x W, valid x W = true ↔
      W.facts.length = (S₀ x).card ∧ ∀ F ∈ W.facts, GroundFact.WellTyped sig F ∧ F.size ≤ k)
    (hvalid_len : ∀ x W, valid x W = true → (encW W).length ≤ bound x)
    (hdepth_bound : ∀ x, numDeltaConfigs sig (S₀ x).card k Dmax ≤ 2 ^ depth x)
    (hbad_spec : ∀ x W, valid x W = true → (bad x W = true ↔ DeltaCritical CS Dmax W))
    (hedge_spec : ∀ x W₁ W₂, valid x W₁ = true → valid x W₂ = true →
      (edge x W₁ W₂ = true ↔ DeltaLazyStep A Dmax W₁ W₂)) :
    {x : ι | Survivable A CS (S₀ x)} ∈ PSPACE encIn := by
  have hinit_val : ∀ x, valid x (toDeltaConfig Dmax (S₀ x)) = true := fun x =>
    (hvalid_spec x _).mpr (toDeltaConfig_valid (hsz₀ x))
  have hinit_len : ∀ x, (encW (toDeltaConfig Dmax (S₀ x))).length ≤ bound x := fun x =>
    hvalid_len x _ (hinit_val x)
  have hps := graph_noBadReachable_mem_PSPACE decW hbound hdepth hinit hvalid hbad hedge
    hinit_val hinit_len
  convert hps using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  have hiff := survivable_iff_no_delta_critical_within_bound hprog hA hCS (hfb₀ x) (hsz₀ x) hsz_inv
  dsimp only at hiff
  rw [hiff]
  apply not_congr
  let stepV (a b : ValidDeltaConfig sig (S₀ x).card k Dmax) : Prop :=
    DeltaLazyStep A Dmax a.val b.val
  let stepW (a b : DeltaConfig sig Dmax) : Prop :=
    valid x a = true ∧ valid x b = true ∧ (encW a).length ≤ bound x ∧
    (encW b).length ≤ bound x ∧ edge x a b = true
  have hstep_eq : ∀ a b : ValidDeltaConfig sig (S₀ x).card k Dmax,
      stepV a b ↔ stepW a.val b.val := by
    intro a b
    have ha : valid x a.val = true := (hvalid_spec x _).mpr a.property
    have hb : valid x b.val = true := (hvalid_spec x _).mpr b.property
    simp only [stepV, stepW, ha, hb, hvalid_len x _ ha, hvalid_len x _ hb,
      hedge_spec x _ _ ha hb, true_and]
  constructor
  · rintro ⟨L, seq, hL, h0, hbadL, hs⟩
    let u := seq (Fin.last L)
    have hu : valid x u.val = true := (hvalid_spec x _).mpr u.property
    have hreachV : Relation.RelatesWithinSteps stepV
        ⟨toDeltaConfig Dmax (S₀ x), toDeltaConfig_valid (hsz₀ x)⟩ u (2 ^ depth x) :=
      (relatesWithinSteps_iff_exists_fin_seq.mpr ⟨L, hL, seq, h0, rfl, hs⟩).mono (hdepth_bound x)
    obtain ⟨L', hL', hsteps⟩ := hreachV
    have hlift : ∀ {u' : ValidDeltaConfig sig (S₀ x).card k Dmax} {m : ℕ},
        Relation.RelatesInSteps stepV ⟨toDeltaConfig Dmax (S₀ x), toDeltaConfig_valid (hsz₀ x)⟩
          u' m → Relation.RelatesInSteps stepW (toDeltaConfig Dmax (S₀ x)) u'.val m := by
      intro u' m hs'
      induction hs' with
      | refl => exact .refl _
      | @tail b c n _ hbc ih => exact .tail _ b.val c.val n ih ((hstep_eq b c).mp hbc)
    exact ⟨u.val, hu, hvalid_len x _ hu, (hbad_spec x _ hu).mpr hbadL, L', hL', hlift hsteps⟩
  · rintro ⟨u, hu, -, hbadu, hreachW⟩
    let W₀' : ValidDeltaConfig sig (S₀ x).card k Dmax :=
      ⟨toDeltaConfig Dmax (S₀ x), toDeltaConfig_valid (hsz₀ x)⟩
    let u' : ValidDeltaConfig sig (S₀ x).card k Dmax := ⟨u, (hvalid_spec x u).mp hu⟩
    have hrt : Relation.ReflTransGen stepV W₀' u' := by
      have hrtW := hreachW.reflTransGen
      suffices ∀ {a b : DeltaConfig sig Dmax}, Relation.ReflTransGen stepW a b →
          ∀ (ha : valid x a = true) (hb : valid x b = true),
            Relation.ReflTransGen stepV ⟨a, (hvalid_spec x a).mp ha⟩
              ⟨b, (hvalid_spec x b).mp hb⟩ from
        this hrtW (hinit_val x) hu
      intro a b hrtW
      induction hrtW with
      | refl => intro ha hb; exact .refl
      | @tail y z _ hstep ih =>
        intro ha hz
        have hy : valid x y = true := hstep.1
        exact (ih ha hy).tail ((hstep_eq ⟨y, (hvalid_spec x y).mp hy⟩
          ⟨z, (hvalid_spec x z).mp hz⟩).mpr hstep)
    obtain ⟨L, seq, hL, h0, hlast, hs⟩ := reachable_within_card hrt
    exact ⟨L, seq, hL, h0, hlast ▸ (hbad_spec x _ hu).mp hbadu, hs⟩

/-- **Theorem 3 (`thm:np-feasible`, `main.tex:747-749`, general first-order oracle form)**:
for any finite first-order signature `sig`, PTS `A`, critical specification `CS`, fact-size bound
`k`, numeric bound `Dmax`, and polynomial-time labelled `δ`-configuration operations,
`n`-time-bounded realizability (with `n` in unary) lies in `NP`. -/
theorem pts_timeBoundedRealizable_mem_NP_of_oracle {sig : TypedSignature}
    [LinearOrder (GroundFact sig)]
    {ι : Type} {encIn : ι ↪ List Bool}
    {Dmax k : ℕ} {A : TimedMSR sig} {CS : CriticalSpec sig}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    {S₀ : ι → Configuration sig} {nTicks : ι → ℕ}
    (hfb₀ : ∀ x, (S₀ x).FutureBounded Dmax) (hsz₀ : ∀ x, (S₀ x).FactSizeBounded k)
    {encW : DeltaConfig sig Dmax ↪ List Bool} (decW : Decoder encW)
    {bound : ι → ℕ} {valid bad : ι → DeltaConfig sig Dmax → Bool}
    {stepWith : ι → Bool → DeltaConfig sig Dmax → DeltaConfig sig Dmax → Bool}
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hcard : ComputableInPolyTime (fun x => (S₀ x).card) encIn encUnary)
    (hnTicks : ComputableInPolyTime nTicks encIn encUnary)
    (hinit : ComputableInPolyTime (fun x => toDeltaConfig Dmax (S₀ x)) encIn encW)
    (hvalid : ComputableInPolyTime (fun p : ι × DeltaConfig sig Dmax => valid p.1 p.2)
      (encPair encIn encW) encBool)
    (hbad : ComputableInPolyTime (fun p : ι × DeltaConfig sig Dmax => bad p.1 p.2)
      (encPair encIn encW) encBool)
    (hstep : ComputableInPolyTime
      (fun p : ι × Bool × DeltaConfig sig Dmax × DeltaConfig sig Dmax =>
        stepWith p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encIn (encPair encBool (encPair encW encW))) encBool)
    (hvalid_spec : ∀ x W, valid x W = true ↔
      W.facts.length = (S₀ x).card ∧ ∀ F ∈ W.facts, GroundFact.WellTyped sig F ∧ F.size ≤ k)
    (hvalid_len : ∀ x W, valid x W = true → (encW W).length ≤ bound x)
    (hbad_spec : ∀ x W, valid x W = true → (bad x W = true ↔ DeltaCritical CS Dmax W))
    (hstep_spec : ∀ x b W₁ W₂, valid x W₁ = true → valid x W₂ = true →
      (stepWith x b W₁ W₂ = true ↔ DeltaLazyStepWith A Dmax b W₁ W₂)) :
    {x : ι | TimeBoundedRealizable (nTicks x) A CS (S₀ x)} ∈ NP encIn := by
  let maxLen : ι → ℕ := fun x => (nTicks x + 2) * (S₀ x).card + nTicks x
  have hmaxLen : ComputableInPolyTime maxLen encIn encUnary :=
    unary_add' (unary_mul' (unary_add' hnTicks (const 2)) hcard) hnTicks
  have hnp := graph_boundedTrace_mem_NP decW true false hbound hmaxLen hnTicks hinit
    hvalid hbad hstep hvalid_len
  convert hnp using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [timeBoundedRealizable_iff]
  have hch : ∀ steps,
      checkTraceSteps (fun y => toDeltaConfig Dmax (S₀ y)) valid stepWith bad
        maxLen nTicks true false (x, steps) =
      checkTraceSteps (fun _ : Unit => toDeltaConfig Dmax (S₀ x)) (fun _ => valid x)
        (fun _ => stepWith x) (fun _ => bad x) (fun _ => maxLen x) (fun _ => nTicks x)
        true false ((), steps) := fun _ => rfl
  simp_rw [hch]
  rw [← concrete_trace_iff_delta_steps hprog.1 hA hCS (hfb₀ x) (hsz₀ x) hsz_inv
    (hvalid_spec x) (hbad_spec x) (hstep_spec x)]
  simp only [↓reduceIte, Bool.false_eq_true]
  constructor
  · rintro ⟨L, P, hPlazy, hcomp, hticks⟩
    exact ⟨L, P, progressive_finiteTrace_length_le hprog P hticks, hPlazy, hticks, hcomp⟩
  · rintro ⟨L, P, -, hPlazy, hticks, hcomp⟩
    exact ⟨L, P, hPlazy, hcomp, hticks⟩

/-- **Theorem 4 (`main.tex:768-771`, Appendix H, general first-order oracle form)**:
for any finite first-order signature `sig`, PTS `A`, critical specification `CS`, fact-size bound
`k`, numeric bound `Dmax`, and polynomial-time labelled `δ`-configuration operations,
`n`-time-bounded survivability (with `n` in unary) lies in `Δ₂ᵖ = P^{NP}`. -/
theorem pts_timeBoundedSurvivable_mem_Delta2P_of_oracle {sig : TypedSignature}
    [LinearOrder (GroundFact sig)]
    {ι : Type} {encIn : ι ↪ List Bool}
    {Dmax k : ℕ} {A : TimedMSR sig} {CS : CriticalSpec sig}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    {S₀ : ι → Configuration sig} {nTicks : ι → ℕ}
    (hfb₀ : ∀ x, (S₀ x).FutureBounded Dmax) (hsz₀ : ∀ x, (S₀ x).FactSizeBounded k)
    {encW : DeltaConfig sig Dmax ↪ List Bool} (decW : Decoder encW)
    {bound : ι → ℕ} {valid bad : ι → DeltaConfig sig Dmax → Bool}
    {stepWith : ι → Bool → DeltaConfig sig Dmax → DeltaConfig sig Dmax → Bool}
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hcard : ComputableInPolyTime (fun x => (S₀ x).card) encIn encUnary)
    (hnTicks : ComputableInPolyTime nTicks encIn encUnary)
    (hinit : ComputableInPolyTime (fun x => toDeltaConfig Dmax (S₀ x)) encIn encW)
    (hvalid : ComputableInPolyTime (fun p : ι × DeltaConfig sig Dmax => valid p.1 p.2)
      (encPair encIn encW) encBool)
    (hbad : ComputableInPolyTime (fun p : ι × DeltaConfig sig Dmax => bad p.1 p.2)
      (encPair encIn encW) encBool)
    (hstep : ComputableInPolyTime
      (fun p : ι × Bool × DeltaConfig sig Dmax × DeltaConfig sig Dmax =>
        stepWith p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encIn (encPair encBool (encPair encW encW))) encBool)
    (hvalid_spec : ∀ x W, valid x W = true ↔
      W.facts.length = (S₀ x).card ∧ ∀ F ∈ W.facts, GroundFact.WellTyped sig F ∧ F.size ≤ k)
    (hvalid_len : ∀ x W, valid x W = true → (encW W).length ≤ bound x)
    (hbad_spec : ∀ x W, valid x W = true → (bad x W = true ↔ DeltaCritical CS Dmax W))
    (hstep_spec : ∀ x b W₁ W₂, valid x W₁ = true → valid x W₂ = true →
      (stepWith x b W₁ W₂ = true ↔ DeltaLazyStepWith A Dmax b W₁ W₂)) :
    {x : ι | TimeBoundedSurvivable (nTicks x) A CS (S₀ x)} ∈ Delta2P encIn := by
  let maxLen : ι → ℕ := fun x => (nTicks x + 2) * (S₀ x).card + nTicks x
  have hmaxLen : ComputableInPolyTime maxLen encIn encUnary :=
    unary_add' (unary_mul' (unary_add' hnTicks (const 2)) hcard) hnTicks
  have hreal : {x : ι | TimeBoundedRealizable (nTicks x) A CS (S₀ x)} ∈ NP encIn :=
    pts_timeBoundedRealizable_mem_NP_of_oracle hprog hA hCS hsz_inv hfb₀ hsz₀ decW hbound hcard
      hnTicks hinit hvalid hbad hstep hvalid_spec hvalid_len hbad_spec hstep_spec
  have hbad_np : {x : ι | ∃ steps : List (DeltaConfig sig Dmax × Bool),
      checkTraceSteps (fun y => toDeltaConfig Dmax (S₀ y)) valid stepWith bad
        maxLen nTicks false true (x, steps) = true} ∈ NP encIn :=
    graph_boundedTrace_mem_NP decW false true hbound hmaxLen hnTicks hinit
      hvalid hbad hstep hvalid_len
  have hno_bad_conp : {x : ι | ¬ ∃ steps : List (DeltaConfig sig Dmax × Bool),
      checkTraceSteps (fun y => toDeltaConfig Dmax (S₀ y)) valid stepWith bad
        maxLen nTicks false true (x, steps) = true} ∈ coNP encIn := by
    change {x : ι | ¬ _}ᶜ ∈ NP encIn
    simpa only [Set.compl_ofPred, not_not] using hbad_np
  have hinter := inter_NP_coNP_mem_Delta2P hreal hno_bad_conp
  convert hinter using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [progressive_timeBoundedSurvivable_iff hprog]
  refine and_congr Iff.rfl (not_congr ?_)
  have hch : ∀ steps,
      checkTraceSteps (fun y => toDeltaConfig Dmax (S₀ y)) valid stepWith bad
        maxLen nTicks false true (x, steps) =
      checkTraceSteps (fun _ : Unit => toDeltaConfig Dmax (S₀ x)) (fun _ => valid x)
        (fun _ => stepWith x) (fun _ => bad x) (fun _ => maxLen x) (fun _ => nTicks x)
        false true ((), steps) := fun _ => rfl
  simp_rw [hch]
  rw [← concrete_trace_iff_delta_steps hprog.1 hA hCS (hfb₀ x) (hsz₀ x) hsz_inv
    (hvalid_spec x) (hbad_spec x) (hstep_spec x)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨L, P, hPlazy, hticks, hcrit⟩
    have hL : L ≤ maxLen x := by
      have hsharp := progressive_finiteTrace_length_le_sharp hprog P
      have hm : (P.tickCount + 1) * ((S₀ x).card - 1) ≤ (nTicks x + 2) * (S₀ x).card :=
        Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
      dsimp only [maxLen]; omega
    exact ⟨L, P, hL, hPlazy, hticks, hcrit⟩
  · rintro ⟨L, P, -, hPlazy, hticks, hcrit⟩
    exact ⟨L, P, hPlazy, hticks, hcrit⟩

end Papers.arxiv_1606_07886
