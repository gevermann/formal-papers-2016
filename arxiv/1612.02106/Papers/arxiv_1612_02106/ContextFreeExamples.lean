module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Computability.ContextFreeGrammar
public import Papers.arxiv_1612_02106.LinearCoterms

/-!
# Context-Free Languages as the Free Regular Idempotent Semiring (Example 6.4)

Formalizes the Mezei–Wright equivalence and Example 6.4 from Section 6 of
Zoltán Ésik and Dexter Kozen, "On Free $\omega$-Continuous and Regular Ordered Algebras"
(`arXiv:1612.02106v5`, `Regalg.tex`, lines 650–688):

1. `mem_contextFreeLanguageSubalgebra_iff_isContextFree` and `isContextFree_countable`:
   a countable language over `X` lies in `contextFreeLanguageSubalgebra X` iff it satisfies
   Mathlib's `Language.IsContextFree`, and every context-free language is at most countable.
2. `cfgLanguageSubalgebra`, `CFGLanguage`, `freeRegularIdempotentSemiringIsoCFGLang`,
   `CFGLanguage.liftEquiv`, and `deltaIdealFreeIdempotentSemiringIsoCFGLang`: `CFGLanguage X`
   is the free $\mathsf{RT}$-idempotent semiring on `X`, canonically isomorphic to $R(X)$ and
   $D_{\mathsf{RT}}(F_r(X))$.
3. `isContextFree_anbnLanguage` and `freeRegularIdempotentSemiringCFG_nonvacuous`:
   $\{a^n b^n \mid n \ge 0\}$ is `Language.IsContextFree` via `Coterm.anbnTree`, with nontriviality
   witnessed on `Bool`.

All results are proved under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1612_02106

open scoped Computability

universe u

private local instance instOrderedAlgebraCotermSemiringOpCfg (X : Type u) :
    OrderedAlgebra SemiringSig (Coterm SemiringOp X) :=
  Coterm.instOrderedAlgebra (Sig := SemiringSig)

private local instance instIsOmegaChainCompleteCotermSemiringOpCfg (X : Type u) :
    Order.IsOmegaChainComplete (Coterm SemiringOp X) :=
  Coterm.instIsOmegaChainComplete (Sig := SemiringSig)

private local instance instIsOmegaContinuousAlgebraCotermSemiringOpCfg (X : Type u) :
    IsOmegaContinuousAlgebra SemiringSig (Coterm SemiringOp X) :=
  Coterm.instIsOmegaContinuousAlgebra (Sig := SemiringSig)

/-! ### Language Evaluation and Symbol-List Helpers -/

section Helpers

private theorem isDeltaRegularAlgebra_of_iso {Δ : QuasiRegularFamily SemiringSig}
    {A B : Type} [OrderedAlgebra SemiringSig A] [OrderedAlgebra SemiringSig B]
    [IsDeltaRegularAlgebra Δ A] (e : OrderedAlgebraIso SemiringSig A B) :
    IsDeltaRegularAlgebra Δ B where
  exists_isLUB_deltaSet := by
    rintro D ⟨t, ht, rfl⟩
    obtain ⟨u, hu⟩ := IsDeltaRegularAlgebra.exists_isLUB_deltaSet (Δ := Δ)
      ⟨t.map e.symm, Δ.map_mem e.symm ht,
        Coterm.image_finApproxEval_eq e.symm.toOrderedAlgebraHom t⟩
    exact ⟨e u, fun _ hb ↦ by simpa using OrderHomClass.monotone e (hu.1 ⟨_, hb, rfl⟩),
      fun v hv ↦ (e.apply_symm_apply v) ▸ OrderHomClass.monotone e
        (hu.2 fun _ ⟨_, hb, h⟩ ↦ h ▸ OrderHomClass.monotone e.symm (hv hb))⟩
  map_op_isLUB_deltaSet f D hD u hu := by
    have hDA : ∀ i, IsDeltaSet Δ A (e.symm '' D i) := fun i ↦ by
      rcases hD i with ⟨t, ht, hEq⟩
      exact ⟨t.map e.symm, Δ.map_mem e.symm ht,
        hEq ▸ Coterm.image_finApproxEval_eq e.symm.toOrderedAlgebraHom t⟩
    have huA : ∀ i, IsLUB (e.symm '' D i) (e.symm (u i)) := fun i ↦
      ⟨by rintro _ ⟨_, hb, rfl⟩; exact OrderHomClass.monotone e.symm ((hu i).1 hb),
       fun _ ha ↦ by
         have hle : u i ≤ _ := (hu i).2 fun _ hb ↦ by
           simpa using OrderHomClass.monotone e (ha ⟨_, hb, rfl⟩)
         simpa using OrderHomClass.monotone e.symm hle⟩
    have hop := IsDeltaRegularAlgebra.map_op_isLUB_deltaSet (Δ := Δ) f _ hDA _ huA
    refine ⟨by rintro _ ⟨_, hb, rfl⟩; exact OrderedAlgebra.op_mono f fun i ↦ (hu i).1 (hb i),
      fun v hv ↦ ?_⟩
    have hle : OrderedAlgebra.op f (fun i ↦ e.symm (u i)) ≤ e.symm v := hop.2 fun _ ⟨a, ha, h⟩ ↦ by
      have hb : ∀ i, e (a i) ∈ D i := fun i ↦ by rcases ha i with ⟨_, hbD, hab⟩; simpa [← hab]
      simpa [h, e.symm.map_op] using OrderHomClass.monotone e.symm (hv ⟨_, hb, rfl⟩)
    simpa [e.map_op] using OrderHomClass.monotone e hle

private theorem evalL_var {X : Type u} (x : X) :
    (Coterm.evalHom (Sig := SemiringSig) (singletonWordLang (X := X)) (.var x)).1 = {[x]} :=
  congrArg Subtype.val (Coterm.evalHom_var (Sig := SemiringSig) singletonWordLang x)

private theorem evalL_op_one {X : Type u} (a : Fin 0 → Coterm SemiringOp X) :
    (Coterm.evalHom (Sig := SemiringSig) (singletonWordLang (X := X)) (.op SemiringOp.one a)).1 =
      1 :=
  congrArg Subtype.val
    ((Coterm.evalHom (Sig := SemiringSig) singletonWordLang).map_op SemiringOp.one a)

private theorem evalL_op_add {X : Type u} (a : Fin 2 → Coterm SemiringOp X) :
    (Coterm.evalHom (Sig := SemiringSig) (singletonWordLang (X := X)) (.op SemiringOp.add a)).1 =
      (Coterm.evalHom (Sig := SemiringSig) singletonWordLang (a 0)).1 +
        (Coterm.evalHom (Sig := SemiringSig) singletonWordLang (a 1)).1 :=
  congrArg Subtype.val
    ((Coterm.evalHom (Sig := SemiringSig) singletonWordLang).map_op SemiringOp.add a)

private theorem evalL_op_mul {X : Type u} (a : Fin 2 → Coterm SemiringOp X) :
    (Coterm.evalHom (Sig := SemiringSig) (singletonWordLang (X := X)) (.op SemiringOp.mul a)).1 =
      (Coterm.evalHom (Sig := SemiringSig) singletonWordLang (a 0)).1 *
        (Coterm.evalHom (Sig := SemiringSig) singletonWordLang (a 1)).1 :=
  congrArg Subtype.val
    ((Coterm.evalHom (Sig := SemiringSig) singletonWordLang).map_op SemiringOp.mul a)

private theorem mem_evalL_iff {X : Type u} {t : Coterm SemiringOp X} {w : List X} :
    w ∈ (Coterm.evalHom (Sig := SemiringSig) singletonWordLang t).1 ↔
      ∃ s : PartialTerm SemiringSig X,
        PartialTerm.toCoterm s ≤ t ∧ w ∈ (s.eval singletonWordLang).1 := by
  have hlub := Coterm.isLUB_evalHom (Sig := SemiringSig) (singletonWordLang (X := X)) t
  refine ⟨fun hw ↦ ?_, fun ⟨s, hs, hw⟩ ↦ (hlub.1 ⟨s, ⟨PartialTerm.isFinite_toCoterm s, hs⟩,
    rfl⟩) hw⟩
  let L₀ : Language X := { v | ∃ s : PartialTerm SemiringSig X,
    PartialTerm.toCoterm s ≤ t ∧ v ∈ (s.eval singletonWordLang).1 }
  have hcnt : Set.Countable { v : List X | v ∈ L₀ } := by
    have hset : { v : List X | v ∈ L₀ } = ⋃ s ∈ { s : PartialTerm SemiringSig X |
        PartialTerm.toCoterm s ≤ t }, { v : List X | v ∈ (s.eval singletonWordLang).1 } := by
      ext v; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]; exact Iff.rfl
    rw [hset]
    exact (Coterm.countable_toCoterm_le t).biUnion fun s _ ↦ (s.eval (singletonWordLang (X := X))).2
  exact (hlub.2 (by rintro _ ⟨s, hs, rfl⟩ v hv; exact ⟨s, hs.2, hv⟩ : ⟨L₀,
    hcnt⟩ ∈ upperBounds _)) hw

private def evalSymList {X : Type u} {NT : Type*} (val : NT → Language X) :
    List (Symbol X NT) → Language X
  | [] => 1
  | .terminal x :: rest => {[x]} * evalSymList val rest
  | .nonterminal u :: rest => val u * evalSymList val rest

private theorem evalSymList_append {X : Type u} {NT : Type*} (val : NT → Language X)
    (γ₁ γ₂ : List (Symbol X NT)) :
    evalSymList val (γ₁ ++ γ₂) = evalSymList val γ₁ * evalSymList val γ₂ := by
  induction γ₁ with
  | nil => simp [evalSymList]
  | cons s _ ih => cases s <;> simp [evalSymList, ih, mul_assoc]

private theorem map_terminal_mem_evalSymList {X : Type u} {NT : Type*} (val : NT → Language X)
    (w : List X) : w ∈ evalSymList val (w.map Symbol.terminal) := by
  induction w with
  | nil => simp [evalSymList]
  | cons x _ ih =>
    rw [List.map_cons, evalSymList]
    exact Language.append_mem_mul (Set.mem_singleton [x] : [x] ∈ ({[x]} : Language X)) ih

private theorem evalSymList_mono_derives {X : Type u} {g : ContextFreeGrammar X}
    (val : g.NT → Language X) (hr : ∀ r ∈ g.rules, evalSymList val r.output ≤ val r.input)
    {γ₁ γ₂ : List (Symbol X g.NT)} (h : g.Derives γ₁ γ₂) :
    evalSymList val γ₂ ≤ evalSymList val γ₁ := by
  have hprod : ∀ {u v : List (Symbol X g.NT)}, g.Produces u v →
      evalSymList val v ≤ evalSymList val u := by
    rintro u v ⟨r, hrmem, hrew⟩
    obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.Rewrites.exists_parts hrew
    rw [evalSymList_append, evalSymList_append, evalSymList_append, evalSymList_append]
    exact mul_le_mul' (mul_le_mul' le_rfl (by simpa [evalSymList] using hr r hrmem)) le_rfl
  induction h with | refl => exact le_rfl | tail _ step ih => exact (hprod step).trans ih

end Helpers

/-! ### Mezei–Wright Theorem: Forward Direction (`IsRegular → IsContextFree`) -/

section ForwardDirection

private theorem isContextFree_of_isRegular_coterm {X : Type u}
    {t : Coterm SemiringOp X} (ht : t.IsRegular) :
    (Coterm.evalHom (Sig := SemiringSig) singletonWordLang t).1.IsContextFree := by
  classical
  let Sfin : Finset (Coterm SemiringOp X) := ht.toFinset
  let NT := Fin Sfin.card
  let e : NT ≃ ↥Sfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Sfin)).symm
  let sub : NT → ℕ → NT := fun u k ↦ e.symm ⟨(e u).1.subtree [k], by
    obtain ⟨p, hp⟩ := ht.mem_toFinset.mp (e u).2
    exact ht.mem_toFinset.mpr ⟨p ++ [k],
      (Coterm.subtree_append t p [k]).symm.trans (congrArg (·.subtree [k]) hp)⟩⟩
  let rulesFor : NT → Finset (ContextFreeRule X NT) := fun u ↦ match (e u).1.label [] with
    | none | some (.op _ .zero) => ∅
    | some (.var x) => {⟨u, [.terminal x]⟩}
    | some (.op _ .one) => {⟨u, []⟩}
    | some (.op _ .add) => {⟨u, [.nonterminal (sub u 0)]⟩, ⟨u, [.nonterminal (sub u 1)]⟩}
    | some (.op _ .mul) => {⟨u, [.nonterminal (sub u 0), .nonterminal (sub u 1)]⟩}
  let g : ContextFreeGrammar X :=
    { NT := NT, initial := e.symm ⟨t, ht.mem_toFinset.mpr ⟨[], Coterm.subtree_nil t⟩⟩
      rules := Finset.univ.biUnion rulesFor }
  have hrules_mem : ∀ r : ContextFreeRule X NT, r ∈ g.rules ↔ r ∈ rulesFor r.input := by
    intro r
    simp only [g, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hr ↦ ⟨r.input, hr⟩⟩
    have hinput : r.input = u := by
      dsimp only [rulesFor] at hu
      cases hlab : (e u).1.label [] with
      | none => rw [hlab] at hu; simp at hu
      | some l => rw [hlab] at hu; cases l with
        | var _ => rw [Finset.mem_singleton.mp hu]
        | op _ f => cases f with
          | zero => simp at hu
          | one | mul => rw [Finset.mem_singleton.mp hu]
          | add =>
            rcases Finset.mem_insert.mp hu with h | h
            · rw [h]
            · rw [Finset.mem_singleton.mp h]
    rwa [hinput]
  let val : NT → Language X := fun u ↦
    (Coterm.evalHom (Sig := SemiringSig) singletonWordLang (e u).1).1
  have hsound : ∀ r ∈ g.rules, evalSymList val r.output ≤ val r.input := fun r hr ↦ by
    have hru := (hrules_mem r).mp hr; let u := r.input; change r ∈ rulesFor u at hru
    rcases Coterm.eq_bot_or_eq_var_or_eq_op (e u).1 with hbot | ⟨x, hvar⟩ | ⟨n, f, args, hop⟩
    · simp [rulesFor, hbot] at hru
    · have hlab : (e u).1.label [] = some (.var x) := by rw [hvar]; rfl
      simp only [rulesFor, hlab, Finset.mem_singleton] at hru
      rw [hru]; dsimp only [evalSymList, val]; rw [hvar, evalL_var, mul_one]
    · have hlab : (e u).1.label [] = some (.op n f) := by rw [hop]; rfl
      have hsub : ∀ i : Fin n, (e (sub u i.val)).1 = args i := fun i ↦ by
        dsimp only [sub]; rw [e.apply_symm_apply]; dsimp only; rw [hop]
        exact Coterm.subtree_op_cons f args i
      cases f with
      | zero => simp [rulesFor, hlab] at hru
      | one =>
        simp only [rulesFor, hlab, Finset.mem_singleton] at hru
        rw [hru]; dsimp only [evalSymList, val]; rw [hop, evalL_op_one]
      | add =>
        have h0 : (e (sub u 0)).1 = args 0 := hsub 0
        have h1 : (e (sub u 1)).1 = args 1 := hsub 1
        simp only [rulesFor, hlab, Finset.mem_insert, Finset.mem_singleton] at hru
        rcases hru with hru | hru
        · rw [hru]; dsimp only [evalSymList, val]; rw [mul_one, h0, hop, evalL_op_add]
          exact fun _ hw ↦ Or.inl hw
        · rw [hru]; dsimp only [evalSymList, val]; rw [mul_one, h1, hop, evalL_op_add]
          exact fun _ hw ↦ Or.inr hw
      | mul =>
        have h0 : (e (sub u 0)).1 = args 0 := hsub 0
        have h1 : (e (sub u 1)).1 = args 1 := hsub 1
        simp only [rulesFor, hlab, Finset.mem_singleton] at hru
        rw [hru]; dsimp only [evalSymList, val]; rw [mul_one, h0, h1, hop, evalL_op_mul]
  have hcomplete : ∀ (s : PartialTerm SemiringSig X) (u : NT) (w : List X),
      PartialTerm.toCoterm s ≤ (e u).1 → w ∈ (s.eval singletonWordLang).1 →
      g.Derives [.nonterminal u] (w.map Symbol.terminal) := by
    intro s; induction s with
    | bot => intro _ _ _ hw; cases hw
    | var x =>
      intro u w hle hw
      have hlab : (e u).1.label [] = some (.var x) := hle [] (.var x) rfl
      rw [Set.mem_singleton_iff.mp hw]
      exact ContextFreeGrammar.Produces.single
        ⟨⟨u, [.terminal x]⟩, (hrules_mem _).mpr (by simp [rulesFor, hlab]),
          ContextFreeRule.Rewrites.input_output⟩
    | @op n f args ih =>
      intro u w hle hw
      have hlab : (e u).1.label [] = some (.op n f) :=
        hle [] (.op n f) (Coterm.label_op_nil f (fun i ↦ PartialTerm.toCoterm (args i)))
      have hsub : ∀ i : Fin n, PartialTerm.toCoterm (args i) ≤ (e (sub u i.val)).1 := fun i ↦ by
        dsimp only [sub]
        rw [e.apply_symm_apply,
          ← Coterm.subtree_op_cons f (fun j ↦ PartialTerm.toCoterm (args j)) i]
        exact Coterm.subtree_mono hle [i.val]
      cases f with
      | zero => cases hw
      | one =>
        rw [Set.mem_singleton_iff.mp hw]
        exact ContextFreeGrammar.Produces.single
          ⟨⟨u, []⟩, (hrules_mem _).mpr (by simp [rulesFor, hlab]),
            ContextFreeRule.Rewrites.input_output⟩
      | add =>
        rcases hw with hw₀ | hw₁
        · exact ContextFreeGrammar.Produces.trans_derives
            ⟨⟨u, [.nonterminal (sub u 0)]⟩, (hrules_mem _).mpr (by simp [rulesFor, hlab]),
              ContextFreeRule.Rewrites.input_output⟩ (ih 0 (sub u 0) w (hsub 0) hw₀)
        · exact ContextFreeGrammar.Produces.trans_derives
            ⟨⟨u, [.nonterminal (sub u 1)]⟩, (hrules_mem _).mpr (by simp [rulesFor, hlab]),
              ContextFreeRule.Rewrites.input_output⟩ (ih 1 (sub u 1) w (hsub 1) hw₁)
      | mul =>
        rcases Language.mem_mul.mp hw with ⟨w₀, hw₀, w₁, hw₁, rfl⟩
        rw [List.map_append]
        exact ContextFreeGrammar.Produces.trans_derives
          ⟨⟨u, [.nonterminal (sub u 0), .nonterminal (sub u 1)]⟩,
            (hrules_mem _).mpr (by simp [rulesFor, hlab]), ContextFreeRule.Rewrites.input_output⟩
          (((ih 0 (sub u 0) w₀ (hsub 0) hw₀).append_right [.nonterminal (sub u 1)]).trans
            ((ih 1 (sub u 1) w₁ (hsub 1) hw₁).append_left (w₀.map Symbol.terminal)))
  refine ⟨g, Language.ext fun w ↦ ?_⟩
  rw [ContextFreeGrammar.mem_language_iff]
  refine ⟨fun hder ↦ ?_, fun hw ↦ ?_⟩
  · have hmem := evalSymList_mono_derives val hsound hder (map_terminal_mem_evalSymList val w)
    rw [evalSymList, evalSymList, mul_one] at hmem
    dsimp only [val, g] at hmem
    rw [e.apply_symm_apply] at hmem
    exact hmem
  · obtain ⟨s, hs, hws⟩ := mem_evalL_iff.mp hw
    have hs' : PartialTerm.toCoterm s ≤ (e g.initial).1 := by
      dsimp only [g]; rw [e.apply_symm_apply]; exact hs
    exact hcomplete s g.initial w hs' hws

end ForwardDirection

/-! ### Mezei–Wright Theorem: Backward Direction (`IsContextFree → IsRegular`) -/

section BackwardDirection

private inductive CFGState (X N : Type*)
  | term : X → CFGState X N
  | ruleList : List (ContextFreeRule X N) → CFGState X N
  | symList : List (Symbol X N) → CFGState X N

private noncomputable def rulesOf {X : Type u} (g : ContextFreeGrammar X) (A : g.NT) :
    List (ContextFreeRule X g.NT) := by
  classical
  exact (g.rules.filter (·.input = A)).toList

private theorem mem_rulesOf {X : Type u} (g : ContextFreeGrammar X) (A : g.NT)
    {r : ContextFreeRule X g.NT} : r ∈ rulesOf g A ↔ r ∈ g.rules ∧ r.input = A := by
  classical
  change r ∈ (g.rules.filter (·.input = A)).toList ↔ _
  simp [Finset.mem_toList, Finset.mem_filter]

private def cfgHead {X : Type u} (g : ContextFreeGrammar X) :
    CFGState X g.NT → CotermLabel SemiringOp X
  | .term x => .var x | .ruleList [] => .op 0 SemiringOp.zero
  | .ruleList (_ :: _) => .op 2 SemiringOp.add | .symList [] => .op 0 SemiringOp.one
  | .symList (_ :: _) => .op 2 SemiringOp.mul

private noncomputable def cfgChild {X : Type u} (g : ContextFreeGrammar X) :
    CFGState X g.NT → ℕ → Option (CFGState X g.NT)
  | .ruleList (r :: _), 0 => some (.symList r.output)
  | .ruleList (_ :: rs), 1 => some (.ruleList rs)
  | .symList (.terminal x :: _), 0 => some (.term x)
  | .symList (.nonterminal B :: _), 0 => some (.ruleList (rulesOf g B))
  | .symList (_ :: ss), 1 => some (.symList ss)
  | _, _ => none

private theorem lt_arity_of_cfgChild_eq_some {X : Type u} (g : ContextFreeGrammar X)
    {s s' : CFGState X g.NT} {k : ℕ} (h : cfgChild g s k = some s') : k < (cfgHead g s).arity := by
  rcases s with _ | (_ | ⟨_, _⟩) | (_ | ⟨sym, _⟩)
  · simp [cfgChild] at h
  · simp [cfgChild] at h
  · rcases k with _ | _ | k <;> simp [cfgChild, cfgHead] at h ⊢
  · simp [cfgChild] at h
  · cases sym <;> rcases k with _ | _ | k <;> simp [cfgChild, cfgHead] at h ⊢

private noncomputable def cfgLabel {X : Type u} (g : ContextFreeGrammar X) :
    CFGState X g.NT → List ℕ → Option (CotermLabel SemiringOp X)
  | s, [] => some (cfgHead g s)
  | s, k :: p => match cfgChild g s k with | none => none | some s' => cfgLabel g s' p

private theorem cfgLabel_prefix_closed {X : Type u} (g : ContextFreeGrammar X)
    (s : CFGState X g.NT) (p : List ℕ) (k : ℕ) (l' : CotermLabel SemiringOp X)
    (h : cfgLabel g s (p ++ [k]) = some l') : ∃ l, cfgLabel g s p = some l ∧ k < l.arity := by
  induction p generalizing s with
  | nil =>
    simp only [List.nil_append, cfgLabel] at h
    cases hc : cfgChild g s k <;> [simp [hc] at h;
      exact ⟨cfgHead g s, rfl, lt_arity_of_cfgChild_eq_some g hc⟩]
  | cons j p' ih =>
    simp only [List.cons_append, cfgLabel] at h ⊢
    cases hc : cfgChild g s j with
    | none => simp [hc] at h
    | some s' => simp only [hc] at h ⊢; exact ih s' h

private noncomputable def cfgCoterm {X : Type u} (g : ContextFreeGrammar X)
    (s : CFGState X g.NT) : Coterm SemiringOp X where
  label := cfgLabel g s; prefix_closed := cfgLabel_prefix_closed g s

private theorem cfgCoterm_eq_op_pair {X : Type u} (g : ContextFreeGrammar X)
    {s s₀ s₁ : CFGState X g.NT} {f : SemiringOp 2} (hh : cfgHead g s = .op 2 f)
    (h0 : cfgChild g s 0 = some s₀) (h1 : cfgChild g s 1 = some s₁)
    (h2 : ∀ k, cfgChild g s (k + 2) = none) :
    cfgCoterm g s = Coterm.op f ![cfgCoterm g s₀, cfgCoterm g s₁] := by
  apply Coterm.ext; rintro (_ | (_ | _ | k)) <;>
    simp [cfgCoterm, cfgLabel, hh, h0, h1, h2, show ∀ m, ¬ (m + 2 < 2) by omega]

private def listSuffixes {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (x :: xs) :: listSuffixes xs

private theorem self_mem_listSuffixes {α : Type*} (l : List α) : l ∈ listSuffixes l := by
  cases l <;> simp [listSuffixes]

private theorem mem_of_cons_mem_listSuffixes {α : Type*} {x : α} {xs l : List α}
    (h : x :: xs ∈ listSuffixes l) : x ∈ l ∧ xs ∈ listSuffixes l := by
  induction l with
  | nil => simp [listSuffixes] at h
  | cons _ _ ih =>
    rcases List.mem_cons.mp h with h | h
    · injection h with hxy hxs; subst hxy; subst hxs
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (self_mem_listSuffixes xs)⟩
    · obtain ⟨hx, hxs⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hxs⟩

private theorem isRegular_cfgCoterm_initial {X : Type u} (g : ContextFreeGrammar X) :
    (cfgCoterm g (.ruleList (rulesOf g g.initial))).IsRegular := by
  classical
  let allTerms : Finset X := g.rules.biUnion fun r ↦
    r.output.toFinset.biUnion fun | .terminal x => {x} | .nonterminal _ => ∅
  let allRuleLists : Finset (List (ContextFreeRule X g.NT)) :=
    insert [] (g.rules.biUnion fun r ↦ (listSuffixes (rulesOf g r.input)).toFinset)
  let allSymLists : Finset (List (Symbol X g.NT)) :=
    insert [] (g.rules.biUnion fun r ↦ (listSuffixes r.output).toFinset)
  let reachStates : Finset (CFGState X g.NT) :=
    (allTerms.image CFGState.term) ∪ (allRuleLists.image CFGState.ruleList) ∪
      (allSymLists.image CFGState.symList)
  have h_rule : ∀ {rs}, rs ∈ allRuleLists → CFGState.ruleList rs ∈ reachStates := fun h ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
  have h_sym : ∀ {ss}, ss ∈ allSymLists → CFGState.symList ss ∈ reachStates := fun h ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  have hrulesOf_mem : ∀ B : g.NT, rulesOf g B ∈ allRuleLists := fun B ↦ by
    cases h : rulesOf g B with
    | nil => exact Finset.mem_insert_self _ _
    | cons r _ =>
      obtain ⟨hrmem, hrin⟩ := (mem_rulesOf g B).mp (h ▸ List.mem_cons_self)
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hrmem, ?_⟩)
      rw [List.mem_toFinset, hrin, ← h]; exact self_mem_listSuffixes _
  have hclosed : ∀ {s s' : CFGState X g.NT} {k : ℕ},
      s ∈ reachStates → cfgChild g s k = some s' → s' ∈ reachStates := by
    intro s s' k hs hk
    rcases s with _ | (_ | ⟨r, rs'⟩) | (_ | ⟨sym, ss'⟩)
    · simp [cfgChild] at hk
    · simp [cfgChild] at hk
    · rcases Finset.mem_insert.mp (by simpa [reachStates] using hs :
          r :: rs' ∈ allRuleLists) with hnil | hbi
      · cases hnil
      · obtain ⟨r₀, hr₀_rules, hr₀⟩ := Finset.mem_biUnion.mp hbi
        obtain ⟨hr_mem, hrs'_mem⟩ := mem_of_cons_mem_listSuffixes (List.mem_toFinset.mp hr₀)
        rcases k with _ | _ | k <;> cases hk
        · exact h_sym (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨r, ((mem_rulesOf g r₀.input).mp hr_mem).1,
              List.mem_toFinset.mpr (self_mem_listSuffixes r.output)⟩))
        · exact h_rule (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨r₀, hr₀_rules, List.mem_toFinset.mpr hrs'_mem⟩))
    · simp [cfgChild] at hk
    · rcases Finset.mem_insert.mp (by simpa [reachStates] using hs :
          sym :: ss' ∈ allSymLists) with hnil | hbi
      · cases hnil
      · obtain ⟨r₀, hr₀_rules, hr₀⟩ := Finset.mem_biUnion.mp hbi
        obtain ⟨hsym_mem, hss'_mem⟩ := mem_of_cons_mem_listSuffixes (List.mem_toFinset.mp hr₀)
        have hss'_in := h_sym (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨r₀, hr₀_rules, List.mem_toFinset.mpr hss'_mem⟩))
        cases sym with
        | terminal x =>
          rcases k with _ | _ | k <;> cases hk
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
              (Finset.mem_biUnion.mpr ⟨r₀, hr₀_rules, Finset.mem_biUnion.mpr
                ⟨.terminal x, List.mem_toFinset.mpr hsym_mem, Finset.mem_singleton_self x⟩⟩)))
          · exact hss'_in
        | nonterminal B =>
          rcases k with _ | _ | k <;> cases hk
          · exact h_rule (hrulesOf_mem B)
          · exact hss'_in
  let S : Set (Coterm SemiringOp X) := insert ⊥ (cfgCoterm g '' (reachStates : Set _))
  have hsub : ∀ (p : List ℕ) (s : CFGState X g.NT),
      s ∈ reachStates → (cfgCoterm g s).subtree p ∈ S := fun p ↦ by
    induction p with
    | nil => intro s hs; rw [Coterm.subtree_nil]; exact Or.inr ⟨s, hs, rfl⟩
    | cons k p' ih =>
      intro s hs; cases hk : cfgChild g s k with
      | none => exact (Coterm.ext fun q ↦ by
          change cfgLabel g s (k :: (p' ++ q)) = none; simp [cfgLabel, hk] :
          (cfgCoterm g s).subtree (k :: p') = ⊥) ▸ Or.inl rfl
      | some s' =>
        have hst : (cfgCoterm g s).subtree [k] = cfgCoterm g s' := Coterm.ext fun q ↦ by
          change cfgLabel g s (k :: q) = cfgLabel g s' q; simp [cfgLabel, hk]
        rw [show (k :: p' : List ℕ) = [k] ++ p' from rfl, ← Coterm.subtree_append, hst]
        exact ih s' (hclosed hs hk)
  refine ((reachStates.finite_toSet.image (cfgCoterm g)).insert ⊥).subset ?_
  rintro _ ⟨p, rfl⟩
  exact hsub p (.ruleList (rulesOf g g.initial)) (h_rule (hrulesOf_mem g.initial))

private def stateDerives {X : Type u} (g : ContextFreeGrammar X) :
    CFGState X g.NT → List X → Prop
  | .term x, w => w = [x]
  | .ruleList rs, w => ∃ r ∈ rs, g.Derives r.output (w.map Symbol.terminal)
  | .symList ss, w => g.Derives ss (w.map Symbol.terminal)

private theorem stateDerives_of_toCoterm_le {X : Type u} (g : ContextFreeGrammar X) :
    ∀ (pt : PartialTerm SemiringSig X) (s : CFGState X g.NT) (w : List X),
      PartialTerm.toCoterm pt ≤ cfgCoterm g s →
      w ∈ (pt.eval singletonWordLang).1 → stateDerives g s w := by
  intro pt; induction pt with
  | bot => intro _ _ _ hw; cases hw
  | var x =>
    intro s w hle hw
    have hlab : (cfgCoterm g s).label [] = some (.var x) := hle [] (.var x) rfl
    rcases s with x' | (_ | ⟨_, _⟩) | (_ | ⟨_, _⟩)
    · simp only [cfgCoterm, cfgLabel, cfgHead, Option.some.injEq, CotermLabel.var.injEq] at hlab
      rw [hlab]; exact Set.mem_singleton_iff.mp hw
    all_goals simp [cfgCoterm, cfgLabel, cfgHead] at hlab
  | @op n f args ih =>
    intro s w hle hw
    have hlab : (cfgCoterm g s).label [] = some (.op n f) :=
      hle [] (.op n f) (Coterm.label_op_nil f (fun i ↦ PartialTerm.toCoterm (args i)))
    cases f with
    | zero => cases hw
    | one =>
      rcases s with _ | (_ | ⟨_, _⟩) | (_ | ⟨_, _⟩) <;> simp [cfgCoterm, cfgLabel, cfgHead] at hlab
      dsimp only [stateDerives]; rw [Set.mem_singleton_iff.mp hw]
      exact ContextFreeGrammar.Derives.refl []
    | add =>
      rcases s with _ | (_ | ⟨r, rs'⟩) | (_ | ⟨_, _⟩) <;>
        simp [cfgCoterm, cfgLabel, cfgHead] at hlab
      rw [cfgCoterm_eq_op_pair g (s := .ruleList (r :: rs')) rfl rfl rfl (fun _ ↦ rfl),
        PartialTerm.toCoterm_op] at hle
      have hargs := Coterm.op_le_op_iff.mp hle
      rcases hw with hw₀ | hw₁
      · exact ⟨r, List.mem_cons_self, ih 0 (.symList r.output) w (hargs 0) hw₀⟩
      · obtain ⟨r', hr', hder⟩ := ih 1 (.ruleList rs') w (hargs 1) hw₁
        exact ⟨r', List.mem_cons_of_mem _ hr', hder⟩
    | mul =>
      rcases Language.mem_mul.mp hw with ⟨w₀, hw₀, w₁, hw₁, rfl⟩
      rcases s with _ | (_ | ⟨_, _⟩) | (_ | ⟨sym, ss'⟩) <;>
        simp [cfgCoterm, cfgLabel, cfgHead] at hlab
      cases sym with
      | terminal x =>
        rw [cfgCoterm_eq_op_pair g (s := .symList (.terminal x :: ss')) rfl rfl rfl (fun _ ↦ rfl),
          PartialTerm.toCoterm_op] at hle
        have hargs := Coterm.op_le_op_iff.mp hle
        have hw₀' : w₀ = [x] := ih 0 (.term x) w₀ (hargs 0) hw₀
        dsimp only [stateDerives]; rw [hw₀', List.singleton_append, List.map_cons]
        exact (ih 1 (.symList ss') w₁ (hargs 1) hw₁).append_left [Symbol.terminal x]
      | nonterminal B =>
        rw [cfgCoterm_eq_op_pair g (s := .symList (.nonterminal B :: ss')) rfl rfl rfl
            (fun _ ↦ rfl), PartialTerm.toCoterm_op] at hle
        have hargs := Coterm.op_le_op_iff.mp hle
        obtain ⟨r, hr, hder₀⟩ := ih 0 (.ruleList (rulesOf g B)) w₀ (hargs 0) hw₀
        obtain ⟨hr_rules, hr_in⟩ := (mem_rulesOf g B).mp hr
        have hstep : g.Produces [.nonterminal B] r.output :=
          ⟨r, hr_rules, hr_in ▸ ContextFreeRule.Rewrites.input_output⟩
        dsimp only [stateDerives]; rw [List.map_append]
        exact ((hstep.trans_derives hder₀).append_right ss').trans
          ((ih 1 (.symList ss') w₁ (hargs 1) hw₁).append_left (w₀.map Symbol.terminal))

private theorem exists_isRegular_coterm_of_isContextFree {X : Type u} {L : Language X}
    (hL : L.IsContextFree) :
    ∃ t : Coterm SemiringOp X, t.IsRegular ∧
      (Coterm.evalHom (Sig := SemiringSig) singletonWordLang t).1 = L := by
  obtain ⟨g, rfl⟩ := hL
  let val : g.NT → Language X := fun B ↦ (Coterm.evalHom (Sig := SemiringSig) singletonWordLang
    (cfgCoterm g (.ruleList (rulesOf g B)))).1
  have hsym : ∀ ss : List (Symbol X g.NT), evalSymList val ss =
      (Coterm.evalHom (Sig := SemiringSig) singletonWordLang (cfgCoterm g (.symList ss))).1 := by
    intro ss; induction ss with
    | nil =>
      have hnil : cfgCoterm g (.symList []) = Coterm.op SemiringOp.one Fin.elim0 := by
        apply Coterm.ext; rintro (_ | k) <;> simp [cfgCoterm, cfgLabel, cfgHead, cfgChild]
      rw [hnil, evalL_op_one]; rfl
    | cons s ss' ih => cases s with
      | terminal x =>
        have htm : cfgCoterm g (.term x) = Coterm.var x := by
          apply Coterm.ext; rintro (_ | _) <;> simp [cfgCoterm, cfgLabel, cfgHead, cfgChild]
        rw [cfgCoterm_eq_op_pair g (s := .symList (.terminal x :: ss')) rfl rfl rfl (fun _ ↦ rfl),
          evalL_op_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, htm,
          evalL_var, ← ih]; rfl
      | nonterminal B =>
        rw [cfgCoterm_eq_op_pair g (s := .symList (.nonterminal B :: ss')) rfl rfl rfl
          (fun _ ↦ rfl), evalL_op_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero, ← ih]; rfl
  have hrule_le : ∀ {r : ContextFreeRule X g.NT} {rs : List (ContextFreeRule X g.NT)}, r ∈ rs →
      (Coterm.evalHom (Sig := SemiringSig) singletonWordLang (cfgCoterm g (.symList r.output))).1 ≤
        (Coterm.evalHom (Sig := SemiringSig) singletonWordLang (cfgCoterm g (.ruleList rs))).1 := by
    intro r rs hr; induction rs with
    | nil => cases hr
    | cons r' rs' ih =>
      rw [cfgCoterm_eq_op_pair g (s := .ruleList (r' :: rs')) rfl rfl rfl (fun _ ↦ rfl),
        evalL_op_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
      rcases List.mem_cons.mp hr with rfl | hr₀
      · exact fun _ hw ↦ Or.inl hw
      · exact fun _ hw ↦ Or.inr (ih hr₀ hw)
  refine ⟨cfgCoterm g (.ruleList (rulesOf g g.initial)),
    isRegular_cfgCoterm_initial g, Language.ext fun w ↦ ?_⟩
  rw [ContextFreeGrammar.mem_language_iff]; refine ⟨fun hw ↦ ?_, fun hder ↦ ?_⟩
  · obtain ⟨pt, hpt, hwpt⟩ := mem_evalL_iff.mp hw
    obtain ⟨r, hr, hder⟩ :=
      stateDerives_of_toCoterm_le g pt (.ruleList (rulesOf g g.initial)) w hpt hwpt
    obtain ⟨hr_rules, hr_in⟩ := (mem_rulesOf g g.initial).mp hr
    exact ContextFreeGrammar.Produces.trans_derives
      ⟨r, hr_rules, hr_in ▸ ContextFreeRule.Rewrites.input_output⟩ hder
  · have hsound : ∀ r ∈ g.rules, evalSymList val r.output ≤ val r.input := fun r hr ↦ by
      rw [hsym]; exact hrule_le ((mem_rulesOf g r.input).mpr ⟨hr, rfl⟩)
    have hmem := evalSymList_mono_derives val hsound hder (map_terminal_mem_evalSymList val w)
    rw [evalSymList, evalSymList, mul_one] at hmem; exact hmem

end BackwardDirection

/-! ### Mezei–Wright Theorem, Countability, and `CFGLanguage` Universal Property -/

section MezeiWright

/-- **Mezei–Wright Theorem (`Regalg.tex`, Example 6.4, lines 652–664)**:
a countable language $L \in \mathrm{CountableLanguage}\,X$ lies in `contextFreeLanguageSubalgebra X`
iff $L$ is context-free (`Language.IsContextFree`). -/
theorem mem_contextFreeLanguageSubalgebra_iff_isContextFree {X : Type}
    {L : CountableLanguage X} : L ∈ contextFreeLanguageSubalgebra X ↔ L.1.IsContextFree := by
  change L ∈ deltaImageSubalgebra (QuasiRegularFamily.regular SemiringSig) singletonWordLang ↔ _
  rw [mem_deltaImageSubalgebra_iff]
  exact ⟨fun ⟨⟨_, ht⟩, h⟩ ↦ h ▸ isContextFree_of_isRegular_coterm ht,
    fun hcf ↦ let ⟨t, ht, heq⟩ := exists_isRegular_coterm_of_isContextFree hcf
      ⟨⟨t, ht⟩, Subtype.ext heq⟩⟩

/-- Every context-free language over `X` is at most countable. -/
theorem isContextFree_countable {X : Type u} {L : Language X}
    (hL : L.IsContextFree) : Set.Countable { w : List X | w ∈ L } := by
  obtain ⟨t, _, hteq⟩ := exists_isRegular_coterm_of_isContextFree hL
  rw [← hteq]; exact (Coterm.evalHom (Sig := SemiringSig) singletonWordLang t).2

/-- The ordered subalgebra of context-free languages in `CountableLanguage X` defined via
Mathlib's `Language.IsContextFree` (`Regalg.tex`, Example 6.4, lines 652–664). -/
@[expose] def cfgLanguageSubalgebra (X : Type) :
    OrderedSubalgebra SemiringSig (CountableLanguage X) where
  carrier := { L : CountableLanguage X | L.1.IsContextFree }
  bot_mem' := mem_contextFreeLanguageSubalgebra_iff_isContextFree.mp
    (contextFreeLanguageSubalgebra X).bot_mem
  op_mem' f _ ha := mem_contextFreeLanguageSubalgebra_iff_isContextFree.mp
    ((contextFreeLanguageSubalgebra X).op_mem f fun i ↦
      mem_contextFreeLanguageSubalgebra_iff_isContextFree.mpr (ha i))

/-- Definitional equation for `cfgLanguageSubalgebra`. -/
theorem cfgLanguageSubalgebra_def (X : Type) :
    (cfgLanguageSubalgebra X : Set (CountableLanguage X)) =
      { L : CountableLanguage X | L.1.IsContextFree } := rfl

@[simp, grind =]
theorem mem_cfgLanguageSubalgebra_iff {X : Type} {L : CountableLanguage X} :
    L ∈ cfgLanguageSubalgebra X ↔ L.1.IsContextFree := Iff.rfl

/-- `contextFreeLanguageSubalgebra X` coincides with `cfgLanguageSubalgebra X`. -/
theorem contextFreeLanguageSubalgebra_eq_cfgLanguageSubalgebra (X : Type) :
    contextFreeLanguageSubalgebra X = cfgLanguageSubalgebra X :=
  OrderedSubalgebra.ext fun _ ↦ mem_contextFreeLanguageSubalgebra_iff_isContextFree

/-- The $\mathsf{RT}$-algebra of Mathlib context-free languages over `X`. -/
abbrev CFGLanguage (X : Type) : Type := ↥(cfgLanguageSubalgebra X)

private noncomputable def contextFreeToCFGOrderedIso (X : Type) :
    OrderedAlgebraIso SemiringSig (ContextFreeLanguage X) (CFGLanguage X) where
  toEquiv :=
    { toFun := fun L ↦ ⟨L.1, mem_contextFreeLanguageSubalgebra_iff_isContextFree.mp L.2⟩
      invFun := fun L ↦ ⟨L.1, mem_contextFreeLanguageSubalgebra_iff_isContextFree.mpr L.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl; map_bot' := rfl; map_op' _ _ := rfl

/-- `CFGLanguage X` is a `QuasiRegularFamily.regular SemiringSig`-regular ordered algebra. -/
instance instIsDeltaRegularAlgebraCFGLanguage (X : Type) :
    IsDeltaRegularAlgebra (QuasiRegularFamily.regular SemiringSig) (CFGLanguage X) :=
  isDeltaRegularAlgebra_of_iso (contextFreeToCFGOrderedIso X)

/-- `CFGLanguage X` satisfies every inequality in `idempotentSemiringInequalities`. -/
theorem satisfiesInequalities_cfgLanguage (X : Type) :
    SatisfiesInequalities (CFGLanguage X) idempotentSemiringInequalities :=
  satisfiesInequalities_subalgebra (satisfiesInequalities_countableLanguage X)
    (cfgLanguageSubalgebra X)

/-- Generator embedding $x \mapsto \{[x]\}$ into `CFGLanguage X`. -/
@[expose] noncomputable def CFGLanguage.var {X : Type} (x : X) : CFGLanguage X :=
  ⟨singletonWordLang x, mem_contextFreeLanguageSubalgebra_iff_isContextFree.mp
    ⟨(QuasiRegularFamily.regular SemiringSig).var x,
      Coterm.evalHom_var (Sig := SemiringSig) singletonWordLang x⟩⟩

@[simp, grind =]
theorem CFGLanguage.coe_var {X : Type} (x : X) :
    ((CFGLanguage.var x : CFGLanguage X) : CountableLanguage X) = singletonWordLang x := rfl

/-- Canonical $\mathsf{RT}$-algebra isomorphism between `ContextFreeLanguage X` and
`CFGLanguage X`. -/
noncomputable def contextFreeLanguageIsoCFGLanguage (X : Type) :
    DeltaRegularIso (QuasiRegularFamily.regular SemiringSig)
      (ContextFreeLanguage X) (CFGLanguage X) where
  toOrderedAlgebraIso := contextFreeToCFGOrderedIso X

/-- **Example 6.4 (`Regalg.tex`, lines 661–664)**: the free $\mathsf{RT}$-idempotent semiring on
`X` is canonically isomorphic to `CFGLanguage X`. -/
noncomputable def freeRegularIdempotentSemiringIsoCFGLang (X : Type) :
    DeltaRegularIso (QuasiRegularFamily.regular SemiringSig)
      (FreeDeltaAlgebra (QuasiRegularFamily.regular SemiringSig)
        idempotentSemiringInequalities X) (CFGLanguage X) :=
  (deltaImageIsoOfOmegaIso (QuasiRegularFamily.regular SemiringSig)
    (freeOmegaIdempotentSemiringIsoCountableLang X) FreeOmegaAlgebra.var singletonWordLang
    (freeOmegaIdempotentSemiringIsoCountableLang_var X)).trans
      (contextFreeLanguageIsoCFGLanguage X)

@[simp, grind =]
theorem freeRegularIdempotentSemiringIsoCFGLang_var (X : Type) (x : X) :
    freeRegularIdempotentSemiringIsoCFGLang X
      (FreeDeltaAlgebra.var (QuasiRegularFamily.regular SemiringSig) x) = CFGLanguage.var x := by
  apply Subtype.ext
  change (freeOmegaIdempotentSemiringIsoCountableLang X)
    ((FreeDeltaAlgebra.var (QuasiRegularFamily.regular SemiringSig) x :
      FreeDeltaAlgebra (QuasiRegularFamily.regular SemiringSig)
        idempotentSemiringInequalities X) :
      FreeOmegaAlgebra SemiringSig idempotentSemiringInequalities X) = singletonWordLang x
  rw [FreeDeltaAlgebra.coe_var]; exact freeOmegaIdempotentSemiringIsoCountableLang_var X x

/-- Uniqueness of $\mathsf{RT}$-algebra morphisms out of `CFGLanguage X` determined on
`CFGLanguage.var x`. -/
theorem CFGLanguage.hom_ext {X B : Type} [OrderedAlgebra SemiringSig B]
    [IsDeltaRegularAlgebra (QuasiRegularFamily.regular SemiringSig) B]
    {g₁ g₂ : DeltaRegularHom (QuasiRegularFamily.regular SemiringSig) (CFGLanguage X) B}
    (h : ∀ x : X, g₁ (CFGLanguage.var x) = g₂ (CFGLanguage.var x)) : g₁ = g₂ := by
  let Φ := contextFreeLanguageIsoCFGLanguage X
  have hcomp : g₁.comp Φ.toDeltaRegularHom = g₂.comp Φ.toDeltaRegularHom :=
    deltaImage_hom_ext (QuasiRegularFamily.regular SemiringSig) fun x ↦ by
      have hvar : Φ (deltaImageVar (QuasiRegularFamily.regular SemiringSig)
          singletonWordLang x) = CFGLanguage.var x := Subtype.ext (coe_deltaImageVar _ _ x)
      simpa [DeltaRegularHom.comp_apply, DeltaRegularIso.toDeltaRegularHom_apply, hvar] using h x
  ext L; simpa [DeltaRegularHom.comp_apply, DeltaRegularIso.toDeltaRegularHom_apply] using
    DFunLike.congr_fun hcomp (Φ.symm L)

/-- **Universal property of `CFGLanguage X` (`Regalg.tex`, Example 6.4, lines 661–664)**:
Mathlib's context-free languages form the free $\mathsf{RT}$-idempotent semiring on `X`. -/
noncomputable def CFGLanguage.liftEquiv {X B : Type} [OrderedAlgebra SemiringSig B]
    [IsDeltaRegularAlgebra (QuasiRegularFamily.regular SemiringSig) B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities) :
    (X → B) ≃ DeltaRegularHom (QuasiRegularFamily.regular SemiringSig) (CFGLanguage X) B where
  toFun h := (FreeDeltaAlgebra.liftEquiv (QuasiRegularFamily.regular SemiringSig) hB h).comp
    (freeRegularIdempotentSemiringIsoCFGLang X).symm.toDeltaRegularHom
  invFun g x := g (CFGLanguage.var x)
  left_inv h := funext fun x ↦ by
    simp only [DeltaRegularHom.comp_apply, DeltaRegularIso.toDeltaRegularHom_apply,
      FreeDeltaAlgebra.liftEquiv_apply]
    rw [← freeRegularIdempotentSemiringIsoCFGLang_var X x,
      (freeRegularIdempotentSemiringIsoCFGLang X).symm_apply_apply, FreeDeltaAlgebra.lift_var]
  right_inv g := CFGLanguage.hom_ext fun x ↦ by
    simp only [DeltaRegularHom.comp_apply, DeltaRegularIso.toDeltaRegularHom_apply,
      FreeDeltaAlgebra.liftEquiv_apply]
    rw [← freeRegularIdempotentSemiringIsoCFGLang_var X x,
      (freeRegularIdempotentSemiringIsoCFGLang X).symm_apply_apply, FreeDeltaAlgebra.lift_var,
      freeRegularIdempotentSemiringIsoCFGLang_var]

@[simp, grind =]
theorem CFGLanguage.liftEquiv_var {X B : Type} [OrderedAlgebra SemiringSig B]
    [IsDeltaRegularAlgebra (QuasiRegularFamily.regular SemiringSig) B]
    (hB : SatisfiesInequalities B idempotentSemiringInequalities) (h : X → B) (x : X) :
    CFGLanguage.liftEquiv hB h (CFGLanguage.var x) = h x :=
  congrFun ((CFGLanguage.liftEquiv hB).left_inv h) x

/-- Canonical $\mathsf{RT}$-algebra isomorphism between the $\mathsf{RT}$-ideal completion of the
free ordered idempotent semiring and `CFGLanguage X`. -/
noncomputable def deltaIdealFreeIdempotentSemiringIsoCFGLang (X : Type) :
    DeltaRegularIso (QuasiRegularFamily.regular SemiringSig)
      (DeltaIdeal (QuasiRegularFamily.regular SemiringSig)
        (FreeOrderedAlgebra SemiringSig idempotentSemiringInequalities X)) (CFGLanguage X) :=
  (freeDeltaAlgebraIsoDeltaIdeal (QuasiRegularFamily.regular SemiringSig)
    idempotentSemiringInequalities X).symm.trans (freeRegularIdempotentSemiringIsoCFGLang X)

end MezeiWright

/-! ### Example 6.4 (`anbnLanguage`) and Intended-Domain Non-Vacuity -/

section ExampleAndNonVacuity

/-- **Example 6.4 (`Regalg.tex`, lines 658–660)**: $\{a^n b^n \mid n \ge 0\}$ is context-free in
the sense of Mathlib's `Language.IsContextFree`. -/
theorem isContextFree_anbnLanguage {X : Type u} (a b : X) : (anbnLanguage a b).IsContextFree := by
  rw [← evalHom_anbnTree_countableLanguage a b]
  exact isContextFree_of_isRegular_coterm (Coterm.isRegular_anbnTree a b)

/-- Concrete intended-domain non-vacuity witness for Example 6.4 (`CFGLanguage Bool`):
generators `true` and `false` are distinct, evaluate to `{[true]}` and `{[false]}`,
`anbnLanguage true false` inhabits `CFGLanguage Bool`, and the canonical $\mathsf{RT}$-algebra
isomorphisms with $R(\mathrm{Bool})$ and $D_{\mathsf{RT}}(F_r(\mathrm{Bool}))$ are inhabited. -/
theorem freeRegularIdempotentSemiringCFG_nonvacuous :
    let Δ := QuasiRegularFamily.regular SemiringSig
    let E := idempotentSemiringInequalities
    FreeDeltaAlgebra.var Δ (E := E) true ≠ FreeDeltaAlgebra.var Δ (E := E) false ∧
      CFGLanguage.var true ≠ CFGLanguage.var false ∧
      (CFGLanguage.var true).1.1 = {[true]} ∧ (CFGLanguage.var false).1.1 = {[false]} ∧
      (∃ L : CFGLanguage Bool, L.1.1 = anbnLanguage true false) ∧
      Nonempty (DeltaRegularIso Δ (FreeDeltaAlgebra Δ E Bool) (CFGLanguage Bool)) ∧
      Nonempty (DeltaRegularIso Δ (DeltaIdeal Δ (FreeOrderedAlgebra SemiringSig E Bool))
        (CFGLanguage Bool)) := by
  intro Δ E
  have htrue : (CFGLanguage.var true).1.1 = {[true]} := rfl
  have hfalse : (CFGLanguage.var false).1.1 = {[false]} := rfl
  have hsep_cfg : CFGLanguage.var true ≠ CFGLanguage.var false := fun hEq ↦ by
    have h1 := congrArg (fun L : CFGLanguage Bool ↦ L.1.1) hEq; rw [htrue, hfalse] at h1
    exact Bool.noConfusion (List.cons.inj (Set.mem_singleton_iff.mp
      (h1 ▸ (Set.mem_singleton [true] : [true] ∈ ({[true]} : Language Bool))))).1
  have hsep_free : FreeDeltaAlgebra.var Δ (E := E) true ≠
      FreeDeltaAlgebra.var Δ (E := E) false := fun hEq ↦ by
    have h1 := congrArg (freeRegularIdempotentSemiringIsoCFGLang Bool) hEq
    rw [freeRegularIdempotentSemiringIsoCFGLang_var,
      freeRegularIdempotentSemiringIsoCFGLang_var] at h1
    exact hsep_cfg h1
  exact ⟨hsep_free, hsep_cfg, htrue, hfalse,
    ⟨⟨Coterm.evalHom (Sig := SemiringSig) singletonWordLang (Coterm.anbnTree true false),
      mem_contextFreeLanguageSubalgebra_iff_isContextFree.mp
        (anbnTree_mem_contextFreeLanguageSubalgebra true false)⟩,
      evalHom_anbnTree_countableLanguage true false⟩,
    ⟨freeRegularIdempotentSemiringIsoCFGLang Bool⟩,
    ⟨deltaIdealFreeIdempotentSemiringIsoCFGLang Bool⟩⟩

end ExampleAndNonVacuity

end Papers.arxiv_1612_02106
