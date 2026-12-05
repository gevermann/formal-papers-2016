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

public import Papers.arxiv_1602_00912.Encoding

/-!
# Subformula and Fixpoint-Body Game Embeddings for `A(φ)`

Proves the subformula acceptance-game equivalence `wins_encodeFormula_subformula_iff` used by
Appendix Lemmas 2–5 (`main.tex:751-819`), together with the shared fixpoint-body transition,
owner, and edge correspondences used in both the `μ` and `ν` cases of the main correctness proof.

## Main results

- `trans_subformula_embed`, `wins_encodeFormula_subformula_iff`.
- `fixpoint_body_owner_eq`, `fixpoint_body_edge_fwd`, `fixpoint_body_edge_bwd`,
  `fixpoint_varp_body_spec`, `fixpoint_varp_root_spec`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib

/-! ### Subformula Embedding (`wins_encodeFormula_subformula_iff`) -/

theorem trans_subformula_embed {P : Type*} [DecidableEq P]
    {φ ψ : MuFormula P} (hnf : φ.NormalForm) (hψ : ψ ∈ φ.subformulas)
    (hfree : ∀ x ∈ ψ.freeVars, x ∈ φ.freeVars)
    (q : SubformulaState ψ) :
    (encodeFormula φ).trans ⟨q.1, MuFormula.subformulas_subset_of_mem hψ q.2⟩ =
      match (encodeFormula ψ).trans q with
      | .false => .false
      | .true => .true
      | .prop p => .prop p
      | .negProp p => .negProp p
      | .state u => .state ⟨u.1, MuFormula.subformulas_subset_of_mem hψ u.2⟩
      | .or u₁ u₂ => .or ⟨u₁.1, MuFormula.subformulas_subset_of_mem hψ u₁.2⟩
          ⟨u₂.1, MuFormula.subformulas_subset_of_mem hψ u₂.2⟩
      | .and u₁ u₂ => .and ⟨u₁.1, MuFormula.subformulas_subset_of_mem hψ u₁.2⟩
          ⟨u₂.1, MuFormula.subformulas_subset_of_mem hψ u₂.2⟩
      | .box u => .box ⟨u.1, MuFormula.subformulas_subset_of_mem hψ u.2⟩
      | .diamond u => .diamond ⟨u.1, MuFormula.subformulas_subset_of_mem hψ u.2⟩ := by
  rcases q with ⟨θ, hθ⟩
  cases θ with
  | bot | top | negVar _ | or _ _ | and _ _ | box _ | diamond _ | mu _ _ | nu _ _ => rfl
  | var p =>
    by_cases hpψ : p ∈ ψ.freeVars
    · have hpφ : p ∈ φ.freeVars := hfree p hpψ
      have h1 : (encodeFormula ψ).trans ⟨.var p, hθ⟩ = .prop p := encodeVarTrans_of_free hpψ
      have h2 : (encodeFormula φ).trans ⟨.var p, MuFormula.subformulas_subset_of_mem hψ hθ⟩ =
          .prop p := encodeVarTrans_of_free hpφ
      rw [h1, h2]
    · have hpbψ : p ∈ ψ.boundVars := (MuFormula.var_mem_free_or_bound hθ).resolve_left hpψ
      have hpbφ : p ∈ φ.boundVars := MuFormula.boundVars_subset_of_mem_subformulas hψ hpbψ
      have hpφ : p ∉ φ.freeVars := Finset.disjoint_right.mp hnf.disjointFreeBound hpbφ
      obtain ⟨η, hη⟩ := MuFormula.exists_findBinder_of_mem_boundVars hpbψ
      obtain ⟨hηm, hηb⟩ := MuFormula.findBinder_spec hη
      have hηφ : MuFormula.findBinder p φ = some η :=
        MuFormula.findBinder_eq_some_of_normalForm hnf
          (MuFormula.subformulas_subset_of_mem hψ hηm) hηb
      have h1 : (encodeFormula ψ).trans ⟨.var p, hθ⟩ =
          .state ⟨η, hηm⟩ := encodeVarTrans_of_binder hpψ hη
      have h2 : (encodeFormula φ).trans ⟨.var p, MuFormula.subformulas_subset_of_mem hψ hθ⟩ =
          .state ⟨η, (MuFormula.findBinder_spec hηφ).1⟩ := encodeVarTrans_of_binder hpφ hηφ
      rw [h1, h2]

/-- If `ψ ∈ φ.subformulas` preserves free variables into `φ`, then winning `G(A(φ), K)` from
`(⟨ψ⟩, s)` is equivalent to `(K, s) ∈ L(A(ψ))`. -/
theorem wins_encodeFormula_subformula_iff {P S : Type*} [DecidableEq P]
    {φ ψ : MuFormula P} (hnf : φ.NormalForm) (hψ : ψ ∈ φ.subformulas)
    (hfree : ∀ x ∈ ψ.freeVars, x ∈ φ.freeVars) (K : TransitionSystem P S) (s : S) :
    PlayerWinsOn ((encodeFormula φ).acceptanceGame K).toGame .zero
      {(⟨ψ, hψ⟩, s)} ↔ (encodeFormula ψ).Accepts K s := by
  let emb : SubformulaState ψ → SubformulaState φ :=
    fun u => ⟨u.1, MuFormula.subformulas_subset_of_mem hψ u.2⟩
  let embV : SubformulaState ψ × S → SubformulaState φ × S := fun v => (emb v.1, v.2)
  have hemb_inj : Function.Injective embV := by
    rintro ⟨⟨a, ha⟩, sa⟩ ⟨⟨b, hb⟩, sb⟩ heq; cases heq; rfl
  let Gφ := (encodeFormula φ).acceptanceGame K
  let Gψ := (encodeFormula ψ).acceptanceGame K
  have hown : ∀ v : SubformulaState ψ × S, Gφ.arena.owner (embV v) = Gψ.arena.owner v := by
    rintro ⟨q, t⟩
    have ht := trans_subformula_embed hnf hψ hfree q
    simp only [Gφ, Gψ, embV, emb, AlternatingTreeAutomaton.acceptanceGame_arena_owner,
      AlternatingTreeAutomaton.acceptanceOwner_eq, ht]
    cases (encodeFormula ψ).trans q <;> rfl
  have hedge_fwd : ∀ v w : SubformulaState ψ × S,
      Gψ.arena.edge v w → Gφ.arena.edge (embV v) (embV w) := by
    rintro ⟨q, t⟩ ⟨q', t'⟩ he
    have ht := trans_subformula_embed hnf hψ hfree q
    simp only [Gφ, Gψ, AlternatingTreeAutomaton.acceptanceGame_arena_edge,
      AlternatingTreeAutomaton.acceptanceEdge_iff, embV, emb, ht] at he ⊢
    cases htr : (encodeFormula ψ).trans q with
    | false | true | prop _ | negProp _ => simp only [htr] at he
    | state _ => simp only [htr] at he ⊢; rcases he with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | and _ _ | or _ _ =>
      simp only [htr] at he ⊢; rcases he with ⟨rfl | rfl, rfl⟩ <;> simp
    | box _ | diamond _ =>
      simp only [htr] at he ⊢; rcases he with ⟨rfl, hr⟩; exact ⟨rfl, hr⟩
  have hedge_bwd : ∀ (v : SubformulaState ψ × S) (w : SubformulaState φ × S),
      Gφ.arena.edge (embV v) w → ∃ u : SubformulaState ψ × S, embV u = w ∧ Gψ.arena.edge v u := by
    rintro ⟨q, t⟩ ⟨q', t'⟩ he
    have ht := trans_subformula_embed hnf hψ hfree q
    simp only [Gφ, AlternatingTreeAutomaton.acceptanceGame_arena_edge,
      AlternatingTreeAutomaton.acceptanceEdge_iff, embV, emb, ht] at he
    cases htr : (encodeFormula ψ).trans q with
    | false | true | prop _ | negProp _ => simp only [htr] at he
    | state u =>
      simp only [htr] at he; rcases he with ⟨hq', ht'⟩
      exact ⟨(u, t'), Prod.ext hq'.symm rfl, by
        rw [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
          AlternatingTreeAutomaton.acceptanceEdge_iff, htr]
        exact ⟨rfl, ht'⟩⟩
    | and u₁ u₂ | or u₁ u₂ =>
      simp only [htr] at he; rcases he with ⟨hq' | hq', ht'⟩
      · exact ⟨(u₁, t'), Prod.ext hq'.symm rfl, by
          rw [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
            AlternatingTreeAutomaton.acceptanceEdge_iff, htr]
          exact ⟨Or.inl rfl, ht'⟩⟩
      · exact ⟨(u₂, t'), Prod.ext hq'.symm rfl, by
          rw [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
            AlternatingTreeAutomaton.acceptanceEdge_iff, htr]
          exact ⟨Or.inr rfl, ht'⟩⟩
    | box u | diamond u =>
      simp only [htr] at he; rcases he with ⟨hq', hr⟩
      exact ⟨(u, t'), Prod.ext hq'.symm rfl, by
        rw [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
          AlternatingTreeAutomaton.acceptanceEdge_iff, htr]
        exact ⟨rfl, hr⟩⟩
  have hdead_iff : ∀ v : SubformulaState ψ × S,
      Gφ.arena.IsDeadEnd (embV v) ↔ Gψ.arena.IsDeadEnd v := by
    intro v
    constructor
    · intro hd u hu; exact hd (embV u) (hedge_fwd v u hu)
    · intro hd w hw; obtain ⟨u, _, hu⟩ := hedge_bwd v w hw; exact hd u hu
  constructor
  · intro hwin
    rw [playerWinsOn_iff_memoryless_of_bdd Gφ (fun v => encodeFormula_priority_bdd φ v.1)] at hwin
    obtain ⟨m, hmS, hmW⟩ := hwin
    let mψ : MemorylessStrategy (SubformulaState ψ × S) := fun v =>
      match m (embV v) with
      | none => none
      | some w => if h : w.1.1 ∈ ψ.subformulas then some (⟨w.1.1, h⟩, w.2) else none
    refine playerWinsOn_of_memoryless ⟨mψ, ?_, ?_⟩
    · intro hist v hp ho hnd
      have hstartφ : (hist.map embV ++ [embV v])[0]'(by simp) = (⟨ψ, hψ⟩, s) := by
        have h0 := hp.1
        cases hist with
        | nil => simp only [List.nil_append, List.getElem_cons_zero] at h0 ⊢; exact congrArg embV h0
        | cons a l =>
          simp only [List.cons_append, List.getElem_cons_zero] at h0 ⊢; exact congrArg embV h0
      have hmap_get : ∀ (j : ℕ) (hj : j < (hist.map embV ++ [embV v]).length),
          (hist.map embV ++ [embV v])[j]'hj = embV ((hist ++ [v])[j]'(by simpa using hj)) := by
        intro j hj
        by_cases hlt : j < hist.length
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_append_left hlt,
            List.getElem_map]
        · have hj' : j = hist.length := by simp at hj; omega
          subst hj'
          rw [List.getElem_append_right (by simp), List.getElem_append_right le_rfl]; simp
      have hpφ : IsConformPrefix Gφ.toGame.arena .zero m.toStrategy {(⟨ψ, hψ⟩, s)}
          (hist.map embV) (embV v) := by
        refine ⟨hstartφ, ?_, ?_⟩
        · intro i hi
          have hi' : i + 1 < (hist ++ [v]).length := by simpa using hi
          rw [hmap_get i (by omega), hmap_get (i + 1) hi]
          exact hedge_fwd _ _ (hp.2.1 i hi')
        · intro i hi hoφ
          have hi' : i + 1 < (hist ++ [v]).length := by simpa using hi
          rw [hmap_get i (by omega)] at hoφ ⊢
          have hoψ : Gψ.toGame.arena.owner ((hist ++ [v])[i]'(by omega)) = .zero :=
            (hown _).symm.trans hoφ
          have hc := hp.2.2 i hi' hoψ
          simp only [MemorylessStrategy.toStrategy_apply, mψ] at hc
          cases hmv : m (embV ((hist ++ [v])[i]'(by omega))) with
          | none => simp [hmv] at hc
          | some w =>
            simp only [hmv] at hc
            split_ifs at hc with hw
            · simp only [Option.some.injEq] at hc
              have heqw : w = embV ((hist ++ [v])[i + 1]'hi') := by rw [← hc]
              change m (embV ((hist ++ [v])[i]'(by omega))) = some _
              rw [hmap_get (i + 1) hi, ← heqw]; exact hmv
      obtain ⟨w, hmw, hew⟩ := hmS (hist.map embV) (embV v) hpφ ((hown v).trans ho)
        (fun hd => hnd ((hdead_iff v).mp hd))
      obtain ⟨u, rfl, heu⟩ := hedge_bwd v w hew
      refine ⟨u, ?_, heu⟩
      change m (embV v) = some (embV u) at hmw
      change (match m (embV v) with
        | none => none
        | some w => if h : w.1.1 ∈ ψ.subformulas then some (⟨w.1.1, h⟩, w.2) else none) = some u
      rw [hmw]
      simp only [embV, emb, u.1.2, ↓reduceDIte]
    · intro π hst hc
      cases π with
      | finite verts hne hstep hdead =>
        let πφ : Play Gφ.toGame.arena := Play.finite (verts.map embV) (by simp [hne])
          (fun i hi => by
            have hi' : i + 1 < verts.length := by simpa using hi
            simp only [List.getElem_map]; exact hedge_fwd _ _ (hstep i hi'))
          (fun w hw => by
            rw [List.getLast_map] at hw
            obtain ⟨u, _, hu⟩ := hedge_bwd _ w hw; exact hdead u hu)
        have hstφ : πφ.start ∈ ({(⟨ψ, hψ⟩, s)} : Set _) := by
          have h0 : verts.head hne = (⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s) := hst
          change (verts.map embV).head _ = (⟨ψ, hψ⟩, s)
          rw [List.head_map, h0]
        have hcφ : IsConformPlay Gφ.toGame.arena .zero m.toStrategy πφ := by
          intro i hi hoφ
          have hi' : i + 1 < verts.length := by simpa using hi
          simp only [List.getElem_map] at hoφ ⊢
          have hoψ : Gψ.toGame.arena.owner (verts[i]'(by omega)) = .zero :=
            (hown _).symm.trans hoφ
          have hci := hc i hi' hoψ
          simp only [MemorylessStrategy.toStrategy_apply, mψ] at hci
          cases hmv : m (embV (verts[i]'(by omega))) with
          | none => simp [hmv] at hci
          | some w =>
            simp only [hmv] at hci
            split_ifs at hci with hw
            · simp only [Option.some.injEq] at hci
              have heqw : w = embV (verts[i + 1]'hi') := by rw [← hci]
              change m (embV (verts[i]'(by omega))) = some (embV (verts[i + 1]'hi'))
              rw [← heqw]; exact hmv
        have hwinφ := hmW πφ hstφ hcφ
        change Gφ.arena.owner ((verts.map embV).getLast _) = .one at hwinφ
        rw [List.getLast_map, hown] at hwinφ; exact hwinφ
      | infinite seq hstep =>
        let seqφ : ωSequence (SubformulaState φ × S) := seq.map embV
        let πφ : Play Gφ.toGame.arena := Play.infinite seqφ (fun i => hedge_fwd _ _ (hstep i))
        have hstφ : πφ.start ∈ ({(⟨ψ, hψ⟩, s)} : Set _) := by
          have h0 : seq 0 = (⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s) := hst
          change embV (seq 0) = (⟨ψ, hψ⟩, s); rw [h0]
        have hcφ : IsConformPlay Gφ.toGame.arena .zero m.toStrategy πφ := by
          intro i hoφ
          have hoψ : Gψ.toGame.arena.owner (seq i) = .zero := (hown _).symm.trans hoφ
          have hci := hc i hoψ
          simp only [MemorylessStrategy.toStrategy_apply, mψ] at hci
          cases hmv : m (embV (seq i)) with
          | none => simp [hmv] at hci
          | some w =>
            simp only [hmv] at hci
            split_ifs at hci with hw
            · simp only [Option.some.injEq] at hci
              have heqw : w = embV (seq (i + 1)) := by rw [← hci]
              change m (embV (seq i)) = some (embV (seq (i + 1)))
              rw [← heqw]; exact hmv
        have hwinφ := hmW πφ hstφ hcφ
        have hmap : seqφ.map Gφ.priority = seq.map Gψ.priority := DFunLike.ext _ _ fun _ => rfl
        have hwinφ' : seqφ ∈ MaxParityWin Gφ.priority := hwinφ
        change seq ∈ MaxParityWin Gψ.priority
        simpa only [mem_maxParityWin_iff, ← hmap] using hwinφ'
  · intro hwin
    rw [AlternatingTreeAutomaton.accepts_iff,
      playerWinsOn_iff_memoryless_of_bdd Gψ (fun v => encodeFormula_priority_bdd ψ v.1)] at hwin
    obtain ⟨m, hmS, hmW⟩ := hwin
    let mφ : MemorylessStrategy (SubformulaState φ × S) := fun v =>
      if h : v.1.1 ∈ ψ.subformulas then (m (⟨v.1.1, h⟩, v.2)).map embV else none
    refine playerWinsOn_of_memoryless ⟨mφ, ?_, ?_⟩
    · intro hist v hp ho hnd
      have hall : ∀ i (hi : i < (hist ++ [v]).length),
          ((hist ++ [v])[i]'hi).1.1 ∈ ψ.subformulas := by
        intro i hi
        induction i with
        | zero =>
          have h0 : (hist ++ [v])[0]'hi = (⟨ψ, hψ⟩, s) := hp.1
          rw [h0]; exact MuFormula.self_mem_subformulas ψ
        | succ k ih =>
          have hk := ih (by omega)
          let vk : SubformulaState ψ × S := (⟨((hist ++ [v])[k]'(by omega)).1.1, hk⟩,
            ((hist ++ [v])[k]'(by omega)).2)
          obtain ⟨u, hu, _⟩ := hedge_bwd vk ((hist ++ [v])[k + 1]'hi) (hp.2.1 k hi)
          rw [← hu]; exact u.1.2
      let toψ : ∀ w : SubformulaState φ × S, w.1.1 ∈ ψ.subformulas → SubformulaState ψ × S :=
        fun w hw => (⟨w.1.1, hw⟩, w.2)
      let histψ : List (SubformulaState ψ × S) :=
        List.ofFn fun i : Fin hist.length =>
          toψ ((hist ++ [v])[i.1]'(by simp)) (hall i.1 (by simp))
      let vψ : SubformulaState ψ × S := toψ v (by
        have := hall hist.length (by simp); simpa using this)
      have hget : ∀ i (hi : i < (histψ ++ [vψ]).length),
          embV ((histψ ++ [vψ])[i]'hi) = (hist ++ [v])[i]'(by simpa [histψ] using hi) := by
        intro i hi
        have hlenψ : histψ.length = hist.length := by simp [histψ]
        by_cases hilt : i < hist.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
          simp [histψ, toψ, embV, emb]
        · have hieq : i = hist.length := by simp [histψ] at hi; omega
          subst hieq
          rw [List.getElem_append_right (by omega), List.getElem_append_right le_rfl]
          simp [histψ, vψ, toψ, embV, emb]
      have hpψ : IsConformPrefix Gψ.toGame.arena .zero m.toStrategy
          {(⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s)} histψ vψ := by
        refine ⟨?_, ?_, ?_⟩
        · apply hemb_inj; rw [hget 0 (by simp)]; exact hp.1
        · intro i hi
          have hiφ : i + 1 < (hist ++ [v]).length := by simpa [histψ] using hi
          have he := hp.2.1 i hiφ
          rw [← hget i (by omega), ← hget (i + 1) hi] at he
          obtain ⟨u, hu, heu⟩ := hedge_bwd _ _ he
          exact (hemb_inj hu) ▸ heu
        · intro i hi hoψ
          have hiφ : i + 1 < (hist ++ [v]).length := by simpa [histψ] using hi
          have hoφ : Gφ.toGame.arena.owner ((hist ++ [v])[i]'(by omega)) = .zero := by
            rw [← hget i (by omega)]; exact (hown _).trans hoψ
          have hc := hp.2.2 i hiφ hoφ
          have hmemi : ((hist ++ [v])[i]'(by omega)).1.1 ∈ ψ.subformulas := hall i (by omega)
          simp only [MemorylessStrategy.toStrategy_apply, mφ, hmemi, ↓reduceDIte] at hc
          cases hmi : m (toψ ((hist ++ [v])[i]'(by omega)) hmemi) with
          | none =>
            have : (m (toψ ((hist ++ [v])[i]'(by omega)) hmemi)).map embV = _ := hc
            simp [hmi] at this
          | some u =>
            have : (m (toψ ((hist ++ [v])[i]'(by omega)) hmemi)).map embV = _ := hc
            simp only [hmi, Option.map_some, Option.some.injEq] at this
            have hli : (histψ ++ [vψ])[i]'(by omega) = toψ ((hist ++ [v])[i]'(by omega)) hmemi :=
              hemb_inj (hget i (by omega))
            have hli1 : u = (histψ ++ [vψ])[i + 1]'hi :=
              hemb_inj (this.trans (hget (i + 1) hi).symm)
            change m ((histψ ++ [vψ])[i]'(by omega)) = some ((histψ ++ [vψ])[i + 1]'hi)
            rw [hli, hmi, hli1]
      have hv_eq : embV vψ = v := rfl
      have hndψ : ¬ Gψ.toGame.arena.IsDeadEnd vψ := fun hd => hnd ((hdead_iff vψ).mpr hd)
      have hoψ : Gψ.toGame.arena.owner vψ = .zero := (hown vψ).symm.trans ho
      obtain ⟨u, hmu, heu⟩ := hmS histψ vψ hpψ hoψ hndψ
      refine ⟨embV u, ?_, hedge_fwd vψ u heu⟩
      have hmv : v.1.1 ∈ ψ.subformulas := vψ.1.2
      simp only [MemorylessStrategy.toStrategy_apply, mφ, hmv, ↓reduceDIte]
      change (m vψ).map embV = some (embV u)
      change m vψ = some u at hmu
      rw [hmu]; rfl
    · intro π hst hc
      cases π with
      | finite verts hne hstep hdead =>
        have hall : ∀ i (hi : i < verts.length), (verts[i]'hi).1.1 ∈ ψ.subformulas := by
          intro i hi
          induction i with
          | zero =>
            have h0 : verts[0]'hi = (⟨ψ, hψ⟩, s) := by
              rw [← List.head_eq_getElem_zero hne]; exact hst
            rw [h0]; exact MuFormula.self_mem_subformulas ψ
          | succ k ih =>
            have hk := ih (by omega)
            obtain ⟨u, hu, _⟩ := hedge_bwd
              (⟨(verts[k]'(by omega)).1.1, hk⟩, (verts[k]'(by omega)).2)
              (verts[k + 1]'hi) (hstep k hi)
            rw [← hu]; exact u.1.2
        let vertsψ : List (SubformulaState ψ × S) :=
          List.ofFn fun i : Fin verts.length =>
            (⟨(verts[i.1]'i.2).1.1, hall i.1 i.2⟩, (verts[i.1]'i.2).2)
        have hlen : vertsψ.length = verts.length := by simp [vertsψ]
        have hneψ : vertsψ ≠ [] := by
          intro h
          have h0 : verts.length = 0 := hlen.symm.trans (congrArg List.length h)
          exact hne (List.length_eq_zero_iff.mp h0)
        have hval : ∀ i (hi : i < vertsψ.length), embV (vertsψ[i]'hi) = verts[i]'(hlen ▸ hi) := by
          intro i hi; simp [vertsψ, embV, emb]
        have hgl : embV (vertsψ.getLast hneψ) = verts.getLast hne := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem, hval]; simp only [hlen]
        let πψ : Play Gψ.toGame.arena := Play.finite vertsψ hneψ
          (fun i hi => by
            have he := hstep i (hlen ▸ hi)
            rw [← hval i (by omega), ← hval (i + 1) hi] at he
            obtain ⟨u, hu, heu⟩ := hedge_bwd _ _ he; exact (hemb_inj hu) ▸ heu)
          (fun u hu => hdead (embV u) (hgl ▸ hedge_fwd _ u hu))
        have hstψ : πψ.start ∈ ({(⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s)} : Set _) := by
          apply hemb_inj
          change embV (vertsψ.head hneψ) = (⟨ψ, hψ⟩, s)
          rw [List.head_eq_getElem_zero, hval, ← List.head_eq_getElem_zero hne]; exact hst
        have hcψ : IsConformPlay Gψ.toGame.arena .zero m.toStrategy πψ := by
          intro i hi hoψ
          have hoφ : Gφ.toGame.arena.owner (verts[i]'(by omega)) = .zero := by
            rw [← hval i (by omega)]; exact (hown _).trans hoψ
          have hci := hc i (hlen ▸ hi) hoφ
          simp only [MemorylessStrategy.toStrategy_apply, mφ, hall i (by omega), ↓reduceDIte] at hci
          have hvi : vertsψ[i]'(by omega) =
              (⟨(verts[i]'(by omega)).1.1, hall i (by omega)⟩, (verts[i]'(by omega)).2) := by
            simp [vertsψ]
          cases hmi : m (vertsψ[i]'(by omega)) with
          | none =>
            have : (m (vertsψ[i]'(by omega))).map embV = some (verts[i + 1]'(hlen ▸ hi)) := by
              rw [hvi]; exact hci
            simp [hmi] at this
          | some u =>
            have : (m (vertsψ[i]'(by omega))).map embV = some (verts[i + 1]'(hlen ▸ hi)) := by
              rw [hvi]; exact hci
            simp only [hmi, Option.map_some, Option.some.injEq] at this
            have hu : u = vertsψ[i + 1]'hi := hemb_inj (this.trans (hval (i + 1) hi).symm)
            change m (vertsψ[i]'(by omega)) = some (vertsψ[i + 1]'hi)
            rw [hmi, hu]
        have hwinψ := hmW πψ hstψ hcψ
        change Gφ.arena.owner (verts.getLast hne) = .one
        rw [← hgl, hown]; exact hwinψ
      | infinite seq hstep =>
        have hall : ∀ i, (seq i).1.1 ∈ ψ.subformulas := by
          intro i
          induction i with
          | zero =>
            have h0 : seq 0 = (⟨ψ, hψ⟩, s) := hst
            rw [h0]; exact MuFormula.self_mem_subformulas ψ
          | succ k ih =>
            obtain ⟨u, hu, _⟩ := hedge_bwd (⟨(seq k).1.1, ih⟩, (seq k).2) (seq (k + 1)) (hstep k)
            rw [← hu]; exact u.1.2
        let seqψ : ωSequence (SubformulaState ψ × S) :=
          ⟨fun i => (⟨(seq i).1.1, hall i⟩, (seq i).2)⟩
        have hval : ∀ i, embV (seqψ i) = seq i := fun _ => rfl
        let πψ : Play Gψ.toGame.arena := Play.infinite seqψ (fun i => by
          have he := hstep i
          rw [← hval i, ← hval (i + 1)] at he
          obtain ⟨u, hu, heu⟩ := hedge_bwd _ _ he; exact (hemb_inj hu) ▸ heu)
        have hstψ : πψ.start ∈ ({(⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s)} : Set _) := by
          apply hemb_inj; change embV (seqψ 0) = (⟨ψ, hψ⟩, s); rw [hval 0]; exact hst
        have hcψ : IsConformPlay Gψ.toGame.arena .zero m.toStrategy πψ := by
          intro i hoψ
          have hoφ : Gφ.toGame.arena.owner (seq i) = .zero := by
            rw [← hval i]; exact (hown _).trans hoψ
          have hci := hc i hoφ
          simp only [MemorylessStrategy.toStrategy_apply, mφ, hall i, ↓reduceDIte] at hci
          cases hmi : m (seqψ i) with
          | none =>
            have : (m (seqψ i)).map embV = some (seq (i + 1)) := hci
            simp [hmi] at this
          | some u =>
            have : (m (seqψ i)).map embV = some (seq (i + 1)) := hci
            simp only [hmi, Option.map_some, Option.some.injEq] at this
            have hu : u = seqψ (i + 1) := hemb_inj (this.trans (hval (i + 1)).symm)
            change m (seqψ i) = some (seqψ (i + 1))
            rw [hmi, hu]
        have hwinψ := hmW πψ hstψ hcψ
        have hmap : seqψ.map Gψ.priority = seq.map Gφ.priority := DFunLike.ext _ _ fun _ => rfl
        have hwinψ' : seqψ ∈ MaxParityWin Gψ.priority := hwinψ
        change seq ∈ MaxParityWin Gφ.priority
        simpa only [mem_maxParityWin_iff, ← hmap] using hwinψ'

/-! ### Shared Fixpoint-Body Embedding Lemmas -/

theorem negVar_notMem_subformulas_of_positiveIn {P : Type*} [DecidableEq P]
    {ψ : MuFormula P} {p : P} (hpos : ψ.PositiveIn p) (hnb : p ∉ ψ.boundVars) :
    MuFormula.negVar p ∉ ψ.subformulas := by
  intro hm
  have hrec : ∀ {χ : MuFormula P}, χ.PositiveIn p → MuFormula.negVar p ∈ χ.subformulas →
      p ∈ χ.boundVars := by
    intro χ hp hmem
    induction χ with
    | bot | top | var _ => simp at hmem
    | negVar w =>
      simp only [MuFormula.subformulas_negVar, Finset.mem_singleton, MuFormula.negVar.injEq] at hmem
      subst hmem; exact absurd rfl hp
    | or _ _ i1 i2 | and _ _ i1 i2 =>
      simp only [MuFormula.subformulas_or, MuFormula.subformulas_and, Finset.mem_insert,
        Finset.mem_union, reduceCtorEq, false_or] at hmem
      rcases hmem with h1 | h2
      · simp [i1 hp.1 h1]
      · simp [i2 hp.2 h2]
    | box _ i | diamond _ i =>
      simp only [MuFormula.subformulas_box, MuFormula.subformulas_diamond, Finset.mem_insert,
        reduceCtorEq, false_or] at hmem
      exact i hp hmem
    | mu q' χ' i | nu q' χ' i =>
      simp only [MuFormula.subformulas_mu, MuFormula.subformulas_nu, Finset.mem_insert,
        reduceCtorEq, false_or] at hmem
      rcases hp with rfl | hp'
      · simp
      · simp [i hp' hmem]
  exact hnb (hrec hpos hm)

theorem trans_fixpoint_body_ne_var {P : Type*} [DecidableEq P]
    {φ ψ : MuFormula P} {p : P} (hnf : φ.NormalForm) (hψ : ψ ∈ φ.subformulas)
    (hfree_other : ∀ x ∈ ψ.freeVars, x ≠ p → x ∈ φ.freeVars)
    (q : SubformulaState ψ) (hne : q.1 ≠ .var p) :
    (encodeFormula φ).trans ⟨q.1, MuFormula.subformulas_subset_of_mem hψ q.2⟩ =
      match (encodeFormula ψ).trans q with
      | .false => .false
      | .true => .true
      | .prop r => .prop r
      | .negProp r => .negProp r
      | .state u => .state ⟨u.1, MuFormula.subformulas_subset_of_mem hψ u.2⟩
      | .or u₁ u₂ => .or ⟨u₁.1, MuFormula.subformulas_subset_of_mem hψ u₁.2⟩
          ⟨u₂.1, MuFormula.subformulas_subset_of_mem hψ u₂.2⟩
      | .and u₁ u₂ => .and ⟨u₁.1, MuFormula.subformulas_subset_of_mem hψ u₁.2⟩
          ⟨u₂.1, MuFormula.subformulas_subset_of_mem hψ u₂.2⟩
      | .box u => .box ⟨u.1, MuFormula.subformulas_subset_of_mem hψ u.2⟩
      | .diamond u => .diamond ⟨u.1, MuFormula.subformulas_subset_of_mem hψ u.2⟩ := by
  rcases q with ⟨θ, hθ⟩
  cases θ with
  | bot | top | negVar _ | or _ _ | and _ _ | box _ | diamond _ | mu _ _ | nu _ _ => rfl
  | var r =>
    have hrp : r ≠ p := fun h => hne (by simp [h])
    by_cases hrψ : r ∈ ψ.freeVars
    · have hrφ : r ∈ φ.freeVars := hfree_other r hrψ hrp
      have h1 : (encodeFormula ψ).trans ⟨.var r, hθ⟩ = .prop r := encodeVarTrans_of_free hrψ
      have h2 : (encodeFormula φ).trans ⟨.var r, MuFormula.subformulas_subset_of_mem hψ hθ⟩ =
          .prop r := encodeVarTrans_of_free hrφ
      rw [h1, h2]
    · have hrbψ : r ∈ ψ.boundVars := (MuFormula.var_mem_free_or_bound hθ).resolve_left hrψ
      have hrbφ : r ∈ φ.boundVars := MuFormula.boundVars_subset_of_mem_subformulas hψ hrbψ
      have hrφ : r ∉ φ.freeVars := Finset.disjoint_right.mp hnf.disjointFreeBound hrbφ
      obtain ⟨η, hη⟩ := MuFormula.exists_findBinder_of_mem_boundVars hrbψ
      obtain ⟨hηm, hηb⟩ := MuFormula.findBinder_spec hη
      have hηφ : MuFormula.findBinder r φ = some η :=
        MuFormula.findBinder_eq_some_of_normalForm hnf
          (MuFormula.subformulas_subset_of_mem hψ hηm) hηb
      have h1 : (encodeFormula ψ).trans ⟨.var r, hθ⟩ = .state ⟨η, hηm⟩ :=
        encodeVarTrans_of_binder hrψ hη
      have h2 : (encodeFormula φ).trans ⟨.var r, MuFormula.subformulas_subset_of_mem hψ hθ⟩ =
          .state ⟨η, (MuFormula.findBinder_spec hηφ).1⟩ := encodeVarTrans_of_binder hrφ hηφ
      rw [h1, h2]

/-- Agreement of vertex owners between `G(A(φ), K)` and `G(A(ψ), K[p ↦ S'])` away from `var p`. -/
theorem fixpoint_body_owner_eq {P S : Type*} [DecidableEq P]
    {φ ψ : MuFormula P} {p : P} (hnf : φ.NormalForm) (hψ : ψ ∈ φ.subformulas)
    (hpos : ψ.PositiveIn p) (hnb : p ∉ ψ.boundVars)
    (hfree_other : ∀ x ∈ ψ.freeVars, x ≠ p → x ∈ φ.freeVars)
    (K : TransitionSystem P S) (S' : Set S) (v : SubformulaState ψ × S) (hne : v.1.1 ≠ .var p) :
    ((encodeFormula φ).acceptanceGame K).arena.owner
      (⟨v.1.1, MuFormula.subformulas_subset_of_mem hψ v.1.2⟩, v.2) =
    ((encodeFormula ψ).acceptanceGame (K.updateLabel p S')).arena.owner v := by
  rcases v with ⟨q, t⟩
  have ht := trans_fixpoint_body_ne_var hnf hψ hfree_other q hne
  simp only [AlternatingTreeAutomaton.acceptanceGame_arena_owner,
    AlternatingTreeAutomaton.acceptanceOwner_eq, ht]
  rcases q with ⟨θ, hθ⟩
  cases θ with
  | bot | top | or _ _ | and _ _ | box _ | diamond _ | mu _ _ | nu _ _ => rfl
  | var r =>
    have hrp : r ≠ p := fun h => hne (by simp [h])
    by_cases hrf : r ∈ ψ.freeVars
    · have h1 : (encodeFormula ψ).trans ⟨.var r, hθ⟩ = .prop r := encodeVarTrans_of_free hrf
      simp only [h1]
      by_cases hl : r ∈ K.label t <;> simp [hl, hrp]
    · cases hb : MuFormula.findBinder r ψ with
      | none =>
        have h1 : (encodeFormula ψ).trans ⟨.var r, hθ⟩ = .prop r := encodeVarTrans_of_none hrf hb
        simp only [h1]
        by_cases hl : r ∈ K.label t <;> simp [hl, hrp]
      | some η =>
        have h1 : (encodeFormula ψ).trans ⟨.var r, hθ⟩ =
            .state ⟨η, (MuFormula.findBinder_spec hb).1⟩ := encodeVarTrans_of_binder hrf hb
        simp only [h1]
  | negVar r =>
    have hrp : r ≠ p := fun h => negVar_notMem_subformulas_of_positiveIn hpos hnb (h ▸ hθ)
    simp only [encodeFormula_trans, encodeTransition_negVar]
    by_cases hl : r ∈ K.label t <;> simp [hl, hrp]

/-- Forward edge correspondence between `G(A(ψ), K[p ↦ S'])` and `G(A(φ), K)` away from `var p`. -/
theorem fixpoint_body_edge_fwd {P S : Type*} [DecidableEq P]
    {φ ψ : MuFormula P} {p : P} (hnf : φ.NormalForm) (hψ : ψ ∈ φ.subformulas)
    (hfree_other : ∀ x ∈ ψ.freeVars, x ≠ p → x ∈ φ.freeVars)
    (K : TransitionSystem P S) (S' : Set S) (v u : SubformulaState ψ × S) (hne : v.1.1 ≠ .var p)
    (he : ((encodeFormula ψ).acceptanceGame (K.updateLabel p S')).arena.edge v u) :
    ((encodeFormula φ).acceptanceGame K).arena.edge
      (⟨v.1.1, MuFormula.subformulas_subset_of_mem hψ v.1.2⟩, v.2)
      (⟨u.1.1, MuFormula.subformulas_subset_of_mem hψ u.1.2⟩, u.2) := by
  rcases v with ⟨q, t⟩
  rcases u with ⟨q', t'⟩
  have ht := trans_fixpoint_body_ne_var hnf hψ hfree_other q hne
  simp only [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
    AlternatingTreeAutomaton.acceptanceEdge_iff, ht] at he ⊢
  cases htr : (encodeFormula ψ).trans q with
  | false | true | prop _ | negProp _ => simp only [htr] at he
  | state _ => simp only [htr] at he ⊢; rcases he with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | and _ _ | or _ _ =>
    simp only [htr] at he ⊢; rcases he with ⟨rfl | rfl, rfl⟩ <;> simp
  | box _ | diamond _ =>
    simp only [htr] at he ⊢; rcases he with ⟨rfl, hr⟩
    simp only [TransitionSystem.updateLabel_rel] at hr; exact ⟨rfl, hr⟩

/-- Backward edge correspondence between `G(A(φ), K)` and `G(A(ψ), K[p ↦ S'])` away from `var p`. -/
theorem fixpoint_body_edge_bwd {P S : Type*} [DecidableEq P]
    {φ ψ : MuFormula P} {p : P} (hnf : φ.NormalForm) (hψ : ψ ∈ φ.subformulas)
    (hfree_other : ∀ x ∈ ψ.freeVars, x ≠ p → x ∈ φ.freeVars)
    (K : TransitionSystem P S) (S' : Set S)
    (v : SubformulaState ψ × S) (w : SubformulaState φ × S) (hne : v.1.1 ≠ .var p)
    (he : ((encodeFormula φ).acceptanceGame K).arena.edge
      (⟨v.1.1, MuFormula.subformulas_subset_of_mem hψ v.1.2⟩, v.2) w) :
    ∃ u : SubformulaState ψ × S,
      (⟨u.1.1, MuFormula.subformulas_subset_of_mem hψ u.1.2⟩, u.2) = w ∧
      ((encodeFormula ψ).acceptanceGame (K.updateLabel p S')).arena.edge v u := by
  rcases v with ⟨q, t⟩
  rcases w with ⟨q', t'⟩
  have ht := trans_fixpoint_body_ne_var hnf hψ hfree_other q hne
  simp only [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
    AlternatingTreeAutomaton.acceptanceEdge_iff, ht] at he
  cases htr : (encodeFormula ψ).trans q with
  | false | true | prop _ | negProp _ => simp only [htr] at he
  | state u =>
    simp only [htr] at he; rcases he with ⟨hq', ht'⟩
    exact ⟨(u, t'), Prod.ext hq'.symm rfl, by
      rw [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
        AlternatingTreeAutomaton.acceptanceEdge_iff, htr]
      exact ⟨rfl, ht'⟩⟩
  | and u₁ u₂ | or u₁ u₂ =>
    simp only [htr] at he; rcases he with ⟨hq' | hq', ht'⟩
    · exact ⟨(u₁, t'), Prod.ext hq'.symm rfl, by
        rw [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
          AlternatingTreeAutomaton.acceptanceEdge_iff, htr]
        exact ⟨Or.inl rfl, ht'⟩⟩
    · exact ⟨(u₂, t'), Prod.ext hq'.symm rfl, by
        rw [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
          AlternatingTreeAutomaton.acceptanceEdge_iff, htr]
        exact ⟨Or.inr rfl, ht'⟩⟩
  | box u | diamond u =>
    simp only [htr] at he; rcases he with ⟨hq', hr⟩
    exact ⟨(u, t'), Prod.ext hq'.symm rfl, by
      rw [AlternatingTreeAutomaton.acceptanceGame_arena_edge,
        AlternatingTreeAutomaton.acceptanceEdge_iff, htr, TransitionSystem.updateLabel_rel]
      exact ⟨rfl, hr⟩⟩

/-- At `(⟨var p⟩, t)` in `G(A(ψ), K[p ↦ S'])` (when `p ∉ ψ.boundVars`): dead end, owned by
Player 1 iff `t ∈ S'`. -/
theorem fixpoint_varp_body_spec {P S : Type*} [DecidableEq P]
    {ψ : MuFormula P} {p : P} (hnb : p ∉ ψ.boundVars)
    (K : TransitionSystem P S) (S' : Set S) (q : SubformulaState ψ) (t : S) (hq : q.1 = .var p) :
    ((encodeFormula ψ).acceptanceGame (K.updateLabel p S')).arena.IsDeadEnd (q, t) ∧
    (((encodeFormula ψ).acceptanceGame (K.updateLabel p S')).arena.owner (q, t) = .one ↔
      t ∈ S') := by
  rcases q with ⟨θ, hθ⟩
  simp only at hq; subst hq
  have hpf : p ∈ ψ.freeVars := (MuFormula.var_mem_free_or_bound hθ).resolve_right hnb
  have ht : encodeVarTrans ψ p = .prop p := encodeVarTrans_of_free hpf
  refine ⟨fun ⟨u₁, u₂⟩ hu => ?_, ?_⟩
  · change (encodeFormula ψ).acceptanceEdge (K.updateLabel p S') (⟨.var p, hθ⟩, t) (u₁, u₂) at hu
    simp [AlternatingTreeAutomaton.acceptanceEdge_iff, ht] at hu
  · change (encodeFormula ψ).acceptanceOwner (K.updateLabel p S') (⟨.var p, hθ⟩, t) = .one ↔ _
    simp only [AlternatingTreeAutomaton.acceptanceOwner_eq, encodeFormula_trans,
      encodeTransition_var, ht, TransitionSystem.mem_updateLabel_label, ↓reduceIte]
    by_cases ht' : t ∈ S' <;> simp [ht']

/-- At `(⟨var p⟩, t)` in `G(A(η p . ψ), K)`: owned by Player 0 with unique edge to
`(⟨η p . ψ⟩, t)`. -/
theorem fixpoint_varp_root_spec {P S : Type*} [DecidableEq P]
    {φ : MuFormula P} {p : P} (hp_nf : p ∉ φ.freeVars) (hfb : MuFormula.findBinder p φ = some φ)
    (K : TransitionSystem P S) (q : SubformulaState φ) (t : S) (hq : q.1 = .var p) :
    ((encodeFormula φ).acceptanceGame K).arena.owner (q, t) = .zero ∧
    ∀ w, ((encodeFormula φ).acceptanceGame K).arena.edge (q, t) w ↔
      w = (⟨φ, MuFormula.self_mem_subformulas φ⟩, t) := by
  rcases q with ⟨θ, hθ⟩
  simp only at hq; subst hq
  have ht : encodeVarTrans φ p = .state ⟨φ, (MuFormula.findBinder_spec hfb).1⟩ :=
    encodeVarTrans_of_binder hp_nf hfb
  refine ⟨?_, fun ⟨w₁, w₂⟩ => ?_⟩
  · change (encodeFormula φ).acceptanceOwner K (⟨.var p, hθ⟩, t) = .zero
    simp [AlternatingTreeAutomaton.acceptanceOwner_eq, ht]
  · change (encodeFormula φ).acceptanceEdge K (⟨.var p, hθ⟩, t) (w₁, w₂) ↔ _
    simp [AlternatingTreeAutomaton.acceptanceEdge_iff, ht]

end Papers.arxiv_1602_00912
