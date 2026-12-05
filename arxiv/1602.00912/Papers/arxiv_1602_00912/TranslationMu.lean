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

public import Papers.arxiv_1602_00912.EncodingEmbed

import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Least-Fixpoint Case of the $\mu$-Calculus to ATA Correctness Proof

Proves the `μ p . ψ` inductive step (`eval_mu_eq_accepts`, `main.tex:617-649`) of the main
equivalence `(K, s) ⊨ φ ↔ (K, s) ∈ L(A(φ))` for arbitrary (finite or infinite) transition systems.

## Main results

- `eval_mu_eq_accepts`: given the inductive hypothesis for `ψ`, `‖μ p . ψ‖_K` equals the set of
  states from which `A(μ p . ψ)` accepts `K`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

private theorem getElem_eq_of_eq {α : Type*} {f : ℕ → List α} {a b i j : ℕ}
    (hab : a = b) (hij : i = j) (ha : i < (f a).length) (hb : j < (f b).length) :
    (f a)[i]'ha = (f b)[j]'hb := by
  subst hab; subst hij; rfl

/-- Least-fixpoint (`μ p . ψ`) inductive step of the main correctness theorem
(`main.tex:617-649`). -/
theorem eval_mu_eq_accepts {P S : Type*} [DecidableEq P]
    {p : P} {ψ : MuFormula P} (hnf : (MuFormula.mu p ψ).NormalForm)
    (ih : ∀ (K : TransitionSystem P S) (s : S),
      s ∈ MuFormula.eval K ψ ↔ (encodeFormula ψ).Accepts K s)
    (K : TransitionSystem P S) :
    MuFormula.eval K (.mu p ψ) = { s | (encodeFormula (.mu p ψ)).Accepts K s } := by
  classical
  let φ : MuFormula P := .mu p ψ
  let S_μ : Set S := { s | (encodeFormula φ).Accepts K s }
  have hψ : ψ ∈ φ.subformulas := by simp [φ]
  have hp_not_free_φ : p ∉ φ.freeVars := by simp [φ]
  have hp_not_bound_ψ : p ∉ ψ.boundVars := hnf.notMem_boundVars_of_mu
  have hfree_other : ∀ x ∈ ψ.freeVars, x ≠ p → x ∈ φ.freeVars := fun x hx hne => by
    simp [φ, hx, hne]
  have hfb_φ : MuFormula.findBinder p φ = some φ := by simp [φ]
  let emb : SubformulaState ψ → SubformulaState φ :=
    fun u => ⟨u.1, MuFormula.subformulas_subset_of_mem hψ u.2⟩
  let embV : SubformulaState ψ × S → SubformulaState φ × S := fun v => (emb v.1, v.2)
  have hemb_inj : Function.Injective embV := by
    rintro ⟨⟨a, ha⟩, sa⟩ ⟨⟨b, hb⟩, sb⟩ heq; cases heq; rfl
  let Gφ := (encodeFormula φ).acceptanceGame K
  have hφ_bdd : ∀ v, Gφ.priority v ≤ φ.alternationDepth :=
    fun v => encodeFormula_priority_bdd φ v.1
  obtain ⟨W₀, W₁, hunion, _, hm₀_win, hm₁_win⟩ := parityGame_positional_determinacy Gφ hφ_bdd
  have hW₀_iff : ∀ v, v ∈ W₀ ↔ PlayerWinsOn Gφ.toGame .zero {v} :=
    mem_W₀_iff_playerWinsOn Gφ hunion hm₀_win hm₁_win
  obtain ⟨m₀, hm₀W⟩ := hm₀_win
  have hown_ne : ∀ (S' : Set S) (v : SubformulaState ψ × S), v.1.1 ≠ .var p →
      Gφ.arena.owner (embV v) =
      ((encodeFormula ψ).acceptanceGame (K.updateLabel p S')).arena.owner v := fun S' v hne =>
    fixpoint_body_owner_eq hnf hψ hnf.wellFormed.1 hp_not_bound_ψ hfree_other K S' v hne
  have hedge_ne_fwd : ∀ (S' : Set S) (v u : SubformulaState ψ × S), v.1.1 ≠ .var p →
      ((encodeFormula ψ).acceptanceGame (K.updateLabel p S')).arena.edge v u →
      Gφ.arena.edge (embV v) (embV u) := fun S' v u hne he =>
    fixpoint_body_edge_fwd hnf hψ hfree_other K S' v u hne he
  have hedge_ne_bwd : ∀ (S' : Set S) (v : SubformulaState ψ × S) (w : SubformulaState φ × S),
      v.1.1 ≠ .var p → Gφ.arena.edge (embV v) w →
      ∃ u : SubformulaState ψ × S, embV u = w ∧
        ((encodeFormula ψ).acceptanceGame (K.updateLabel p S')).arena.edge v u :=
          fun S' v w hne he =>
    fixpoint_body_edge_bwd hnf hψ hfree_other K S' v w hne he
  have hvarp_Gψ_dead : ∀ (S' : Set S) (q : SubformulaState ψ) (t : S), q.1 = .var p →
      ((encodeFormula ψ).acceptanceGame (K.updateLabel p S')).arena.IsDeadEnd (q, t) :=
    fun S' q t hq => (fixpoint_varp_body_spec hp_not_bound_ψ K S' q t hq).1
  have hvarp_Gψ_own : ∀ (S' : Set S) (q : SubformulaState ψ) (t : S), q.1 = .var p →
      (((encodeFormula ψ).acceptanceGame (K.updateLabel p S')).arena.owner (q, t) = .one ↔
        t ∈ S') :=
    fun S' q t hq => (fixpoint_varp_body_spec hp_not_bound_ψ K S' q t hq).2
  have hvarp_Gφ_edge : ∀ (q : SubformulaState φ) (t : S), q.1 = .var p →
      Gφ.arena.owner (q, t) = .zero ∧
      ∀ w, Gφ.arena.edge (q, t) w ↔ w = (⟨φ, MuFormula.self_mem_subformulas φ⟩, t) :=
    fun q t hq => fixpoint_varp_root_spec hp_not_free_φ hfb_φ K q t hq
  apply Set.Subset.antisymm
  · -- Direction 1 (`eval K (.mu p ψ) ⊆ S_μ`): show `eval (K[p ↦ S_μ]) ψ ⊆ S_μ`.
    rw [MuFormula.eval_mu]
    refine Set.sInter_subset_of_mem ?_
    change MuFormula.eval (K.updateLabel p S_μ) ψ ⊆ S_μ
    intro s hs
    have haccψ : (encodeFormula ψ).Accepts (K.updateLabel p S_μ) s := (ih _ s).mp hs
    let Gψ := (encodeFormula ψ).acceptanceGame (K.updateLabel p S_μ)
    rw [AlternatingTreeAutomaton.accepts_iff,
      playerWinsOn_iff_memoryless_of_bdd Gψ (fun v => encodeFormula_priority_bdd ψ v.1)] at haccψ
    obtain ⟨mψ, hmψW⟩ := haccψ
    let hasVarP : List (SubformulaState φ × S) → Bool := fun l =>
      l.any fun v => decide (v.1.1 = .var p)
    let f : Strategy (SubformulaState φ × S) := fun hist v =>
      if hasVarP hist then m₀ v
      else if v.1.1 = .var p then some (⟨φ, MuFormula.self_mem_subformulas φ⟩, v.2)
      else match hist with
      | [] => some (⟨ψ, hψ⟩, s)
      | _ :: _ =>
        if h : v.1.1 ∈ ψ.subformulas then (mψ (⟨v.1.1, h⟩, v.2)).map embV else none
    change PlayerWinsOn Gφ.toGame .zero {(⟨φ, MuFormula.self_mem_subformulas φ⟩, s)}
    have hphase1_prefix : ∀ (hist : List (SubformulaState φ × S)) (v : SubformulaState φ × S),
        IsConformPrefix Gφ.toGame.arena .zero f {(⟨φ, MuFormula.self_mem_subformulas φ⟩, s)}
          hist v →
        hist ≠ [] → hasVarP hist = false →
        ∃ (histψ : List (SubformulaState ψ × S)) (vψ : SubformulaState ψ × S),
          hist.tail = histψ.map embV ∧ v = embV vψ ∧
          IsConformPrefix Gψ.toGame.arena .zero mψ.toStrategy
            {(⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s)} histψ vψ := by
      intro hist v hp hne hnov
      cases hist with
      | nil => exact absurd rfl hne
      | cons a rest =>
        have ha : a = (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) := hp.1
        subst a
        have hnov_rest : ∀ i (hi : i < rest.length), (rest[i]'hi).1.1 ≠ .var p := by
          intro i hi hvp
          have hmem : rest[i]'hi ∈ (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) :: rest :=
            List.mem_cons_of_mem _ (List.getElem_mem hi)
          have : hasVarP ((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) :: rest) = true :=
            List.any_eq_true.mpr ⟨rest[i]'hi, hmem, by simp [hvp]⟩
          rw [this] at hnov; cases hnov
        have h1 : (rest ++ [v])[0]'(by simp) = (⟨ψ, hψ⟩, s) := by
          have hc0 := hp.2.2 0 (by simp) rfl
          simp only [List.take_zero, List.cons_append, List.getElem_cons_zero,
            List.getElem_cons_succ, f, hasVarP, List.any_nil, Bool.false_eq_true, ↓reduceIte,
            φ, reduceCtorEq, Option.some.injEq] at hc0
          exact hc0.symm
        have hall : ∀ i (hi : i < (rest ++ [v]).length),
            ((rest ++ [v])[i]'hi).1.1 ∈ ψ.subformulas := by
          intro i hi
          induction i with
          | zero => rw [h1]; exact MuFormula.self_mem_subformulas ψ
          | succ k ihk =>
            have hk := ihk (by omega)
            have hk_lt : k < rest.length := by simp at hi; omega
            have hne_k : ((rest ++ [v])[k]'(by omega)).1.1 ≠ .var p := by
              rw [List.getElem_append_left hk_lt]; exact hnov_rest k hk_lt
            have he := hp.2.1 (k + 1) (by simpa using hi)
            simp only [List.cons_append, List.getElem_cons_succ] at he
            obtain ⟨u, hu, _⟩ := hedge_ne_bwd S_μ
              (⟨((rest ++ [v])[k]'(by omega)).1.1, hk⟩, ((rest ++ [v])[k]'(by omega)).2)
              ((rest ++ [v])[k + 1]'hi) hne_k he
            rw [← hu]; exact u.1.2
        let histψ : List (SubformulaState ψ × S) :=
          List.ofFn fun i : Fin rest.length =>
            (⟨((rest ++ [v])[i.1]'(by simp)).1.1, hall i.1 (by simp)⟩,
              ((rest ++ [v])[i.1]'(by simp)).2)
        let vψ : SubformulaState ψ × S :=
          (⟨v.1.1, by have := hall rest.length (by simp); simpa using this⟩, v.2)
        have hmap : rest = histψ.map embV := by
          apply List.ext_getElem
          · simp [histψ]
          · intro i hi1 hi2
            simp [histψ, embV, emb]
        have hget : ∀ i (hi : i < (histψ ++ [vψ]).length),
            embV ((histψ ++ [vψ])[i]'hi) = (rest ++ [v])[i]'(by simpa [histψ] using hi) := by
          intro i hi
          have hlenψ : histψ.length = rest.length := by simp [histψ]
          by_cases hilt : i < rest.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
            simp [histψ, embV, emb]
          · have hieq : i = rest.length := by simp [histψ] at hi; omega
            subst hieq
            rw [List.getElem_append_right (by omega), List.getElem_append_right le_rfl]
            simp [histψ, vψ, embV, emb]
        refine ⟨histψ, vψ, hmap, rfl, ?_, ?_, ?_⟩
        · apply hemb_inj; rw [hget 0 (by simp)]; exact h1
        · intro i hi
          have hi' : i + 1 < (rest ++ [v]).length := by simpa [histψ] using hi
          have hilt : i < rest.length := by simp at hi'; omega
          have hnei : ((histψ ++ [vψ])[i]'(by omega)).1.1 ≠ .var p := by
            have := hget i (by omega)
            have h1' : (embV ((histψ ++ [vψ])[i]'(by omega))).1.1 = (rest[i]'hilt).1.1 := by
              rw [this, List.getElem_append_left hilt]
            exact h1' ▸ hnov_rest i hilt
          have he := hp.2.1 (i + 1) (by simpa using hi')
          simp only [List.cons_append, List.getElem_cons_succ] at he
          rw [← hget i (by omega), ← hget (i + 1) hi] at he
          obtain ⟨u, hu, heu⟩ := hedge_ne_bwd S_μ _ _ hnei he
          exact (hemb_inj hu) ▸ heu
        · intro i hi hoψ
          have hi' : i + 1 < (rest ++ [v]).length := by simpa [histψ] using hi
          have hilt : i < rest.length := by simp at hi'; omega
          have hnei : ((histψ ++ [vψ])[i]'(by omega)).1.1 ≠ .var p := by
            have := hget i (by omega)
            have h1' : (embV ((histψ ++ [vψ])[i]'(by omega))).1.1 = (rest[i]'hilt).1.1 := by
              rw [this, List.getElem_append_left hilt]
            exact h1' ▸ hnov_rest i hilt
          have hoφ : Gφ.toGame.arena.owner (((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) ::
              (rest ++ [v]))[i + 1]'(by simp at hi' ⊢; omega)) = .zero := by
            simp only [List.getElem_cons_succ]
            rw [← hget i (by omega)]
            exact (hown_ne S_μ _ hnei).trans hoψ
          have hci := hp.2.2 (i + 1) (by simpa using hi') hoφ
          have htake_nov : hasVarP (((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) ::
              (rest ++ [v])).take (i + 1)) = false := by
            rw [List.any_eq_false]
            intro x hx
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
            simp only [List.length_take] at hj
            rw [List.getElem_take]
            cases j with
            | zero => simp [φ]
            | succ k =>
              have hklt : k < rest.length := by omega
              simp only [List.getElem_cons_succ, List.getElem_append_left hklt, decide_eq_true_eq]
              exact hnov_rest k hklt
          have htake_ne : (((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) ::
              (rest ++ [v])).take (i + 1)) ≠ [] := by simp
          simp only [List.cons_append, List.getElem_cons_succ] at hci
          have hcur_ne : ((rest ++ [v])[i]'(by omega)).1.1 ≠ .var p := by
            rw [List.getElem_append_left hilt]; exact hnov_rest i hilt
          have hcur_mem : ((rest ++ [v])[i]'(by omega)).1.1 ∈ ψ.subformulas := hall i (by omega)
          have hf_eq : f (((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) ::
              (rest ++ [v])).take (i + 1)) ((rest ++ [v])[i]'(by omega)) =
              (mψ ((histψ ++ [vψ])[i]'(by omega))).map embV := by
            simp only [f, htake_nov, Bool.false_eq_true, ↓reduceIte, hcur_ne]
            cases htk : ((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) :: (rest ++ [v])).take (i + 1)
            · exact absurd htk htake_ne
            · simp only [hcur_mem, ↓reduceDIte]
              congr 2; apply hemb_inj; exact (hget i (by omega)).symm
          rw [hf_eq] at hci
          cases hmi : mψ ((histψ ++ [vψ])[i]'(by omega)) with
          | none => simp [hmi] at hci
          | some u =>
            simp only [hmi, Option.map_some, Option.some.injEq] at hci
            have hu : u = (histψ ++ [vψ])[i + 1]'hi :=
              hemb_inj (hci.trans (hget (i + 1) hi).symm)
            change mψ ((histψ ++ [vψ])[i]'(by omega)) = some ((histψ ++ [vψ])[i + 1]'hi)
            rw [hmi, hu]
    have hvarp_in_W₀ : ∀ (hist : List (SubformulaState φ × S)) (v : SubformulaState φ × S),
        IsConformPrefix Gφ.toGame.arena .zero f {(⟨φ, MuFormula.self_mem_subformulas φ⟩, s)}
          hist v →
        hasVarP hist = false → v.1.1 = .var p →
        (⟨φ, MuFormula.self_mem_subformulas φ⟩, v.2) ∈ W₀ := by
      intro hist v hp hnov hvp
      have hne : hist ≠ [] := by
        intro hnil; subst hnil
        have h0 : v = (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) := hp.1
        rw [h0] at hvp; simp [φ] at hvp
      obtain ⟨histψ, vψ, _, hv_eq, hpψ⟩ := hphase1_prefix hist v hp hne hnov
      have hvψp : vψ.1.1 = .var p := by rw [hv_eq] at hvp; exact hvp
      let πψ : Play Gψ.toGame.arena := Play.finite (histψ ++ [vψ]) (by simp)
        hpψ.2.1 (by simpa using hvarp_Gψ_dead S_μ vψ.1 vψ.2 hvψp)
      have hstψ : πψ.start ∈ ({(⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s)} : Set _) := by
        change (histψ ++ [vψ]).head (by simp) = _
        rw [List.head_eq_getElem_zero]; exact hpψ.1
      have hwinψ := hmψW.2 πψ hstψ hpψ.2.2
      have hown1 : Gψ.arena.owner vψ = .one := by
        simpa [πψ] using hwinψ
      have hvSμ : v.2 ∈ S_μ := by
        rw [hv_eq]; exact (hvarp_Gψ_own S_μ vψ.1 vψ.2 hvψp).mp hown1
      exact (hW₀_iff _).mpr hvSμ
    have hphase2_in_W₀ : ∀ (hist : List (SubformulaState φ × S)) (v : SubformulaState φ × S),
        IsConformPrefix Gφ.toGame.arena .zero f {(⟨φ, MuFormula.self_mem_subformulas φ⟩, s)}
          hist v →
        hasVarP hist = true → v ∈ W₀ := by
      intro hist v hp hhas
      have hex : ∃ k, ∃ hk : k < hist.length, (hist[k]'hk).1.1 = .var p := by
        obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hhas
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        exact ⟨k, hk, of_decide_eq_true hxp⟩
      let k₀ := Nat.find hex
      obtain ⟨hk₀_lt, hk₀_vp⟩ := Nat.find_spec hex
      have hk₀_min : ∀ j (hj : j < k₀), (hist[j]'(by omega)).1.1 ≠ .var p := fun j hj hjp =>
        Nat.find_min hex hj ⟨by omega, hjp⟩
      have hpre_k₀ : IsConformPrefix Gφ.toGame.arena .zero f
          {(⟨φ, MuFormula.self_mem_subformulas φ⟩, s)} (hist.take k₀) (hist[k₀]'hk₀_lt) := by
        have hcat : hist.take k₀ ++ [hist[k₀]'hk₀_lt] = hist.take (k₀ + 1) :=
          (List.take_succ_eq_append_getElem hk₀_lt).symm
        refine ⟨?_, ?_, ?_⟩
        · have h0 := hp.1
          simp only [hcat, List.getElem_take]
          simpa [List.getElem_append_left (by omega : 0 < hist.length)] using h0
        · intro i hi
          simp only [hcat, List.length_take, Nat.min_eq_left (by omega : k₀ + 1 ≤
            hist.length)] at hi
          simp only [hcat, List.getElem_take]
          have he := hp.2.1 i (by simp; omega)
          rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at he
        · intro i hi ho
          simp only [hcat, List.length_take, Nat.min_eq_left (by omega : k₀ + 1 ≤
            hist.length)] at hi
          simp only [hcat, List.getElem_take] at ho ⊢
          have hc := hp.2.2 i (by simp; omega) (by rwa [List.getElem_append_left (by omega)])
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hc
          have htk : (hist ++ [v]).take i = (hist.take (k₀ + 1)).take i := by
            rw [List.take_take, Nat.min_eq_left (by omega),
              List.take_append_of_le_length (by omega)]
          rwa [htk] at hc
      have hnov_k₀ : hasVarP (hist.take k₀) = false := by
        rw [List.any_eq_false]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        simp only [List.length_take, Nat.min_eq_left (by omega : k₀ ≤ hist.length)] at hj
        rw [List.getElem_take]; simp [hk₀_min j hj]
      have hW₀_k₀1 : (hist ++ [v])[k₀ + 1]'(by simp; omega) ∈ W₀ := by
        have hown0 := (hvarp_Gφ_edge (hist[k₀]'hk₀_lt).1 (hist[k₀]'hk₀_lt).2 hk₀_vp).1
        have hc := hp.2.2 k₀ (by simp; omega) (by rw [List.getElem_append_left hk₀_lt]; exact hown0)
        have htk : (hist ++ [v]).take k₀ = hist.take k₀ := List.take_append_of_le_length (by omega)
        rw [htk, List.getElem_append_left hk₀_lt] at hc
        simp only [f, hnov_k₀, Bool.false_eq_true, ↓reduceIte, hk₀_vp, Option.some.injEq] at hc
        rw [← hc]
        exact hvarp_in_W₀ (hist.take k₀) (hist[k₀]'hk₀_lt) hpre_k₀ hnov_k₀ hk₀_vp
      have hwalk : ∀ j (hj : k₀ + 1 + j ≤ hist.length),
          (hist ++ [v])[k₀ + 1 + j]'(by simp; omega) ∈ W₀ := by
        intro j
        induction j with
        | zero => intro _; exact hW₀_k₀1
        | succ t iht =>
          intro hj
          have htW₀ := iht (by omega)
          have he := hp.2.1 (k₀ + 1 + t) (by simp; omega)
          by_cases ho : Gφ.arena.owner ((hist ++ [v])[k₀ + 1 + t]'(by simp; omega)) = .zero
          · have hc := hp.2.2 (k₀ + 1 + t) (by simp; omega) ho
            have hhas' : hasVarP ((hist ++ [v]).take (k₀ + 1 + t)) = true := by
              rw [List.any_eq_true]
              refine ⟨hist[k₀]'hk₀_lt, ?_, decide_eq_true hk₀_vp⟩
              have hmem : ((hist ++ [v]).take (k₀ + 1 + t))[k₀]'(by simp; omega) =
                  hist[k₀]'hk₀_lt := by
                rw [List.getElem_take, List.getElem_append_left hk₀_lt]
              rw [← hmem]; exact List.getElem_mem _
            simp only [f, hhas', ↓reduceIte] at hc
            have hwin0_next : PlayerWinsOn Gφ.toGame .zero
                {(hist ++ [v])[k₀ + 1 + t + 1]'(by simp; omega)} := by
              refine ⟨_, residual_winning_strategy hm₀W
                (hist := [(hist ++ [v])[k₀ + 1 + t]'(by simp; omega)])
                (v' := (hist ++ [v])[k₀ + 1 + t + 1]'(by simp; omega)) ?_⟩
              refine ⟨htW₀, fun i hi => ?_, fun i hi _ => ?_⟩
              · have hi0 : i = 0 := by simp at hi; omega
                subst hi0; exact he
              · have hi0 : i = 0 := by simp at hi; omega
                subst hi0; simpa [MemorylessStrategy.toStrategy_apply] using hc
            exact (hW₀_iff _).mpr hwin0_next
          · have ho1 : Gφ.arena.owner ((hist ++ [v])[k₀ + 1 + t]'(by simp; omega)) = .one :=
              Player.ne_iff_eq_opp.mp ho
            have hwin0_next : PlayerWinsOn Gφ.toGame .zero
                {(hist ++ [v])[k₀ + 1 + t + 1]'(by simp; omega)} := by
              refine ⟨_, residual_winning_strategy hm₀W
                (hist := [(hist ++ [v])[k₀ + 1 + t]'(by simp; omega)])
                (v' := (hist ++ [v])[k₀ + 1 + t + 1]'(by simp; omega)) ?_⟩
              refine ⟨htW₀, fun i hi => ?_, fun i hi hoi => ?_⟩
              · have hi0 : i = 0 := by simp at hi; omega
                subst hi0; exact he
              · have hi0 : i = 0 := by simp at hi; omega
                subst hi0
                change Gφ.arena.owner ((hist ++ [v])[k₀ + 1 + t]'(by simp; omega)) = .zero at hoi
                rw [ho1] at hoi; cases hoi
            exact (hW₀_iff _).mpr hwin0_next
      have hlast := hwalk (hist.length - (k₀ + 1)) (by omega)
      have heq : k₀ + 1 + (hist.length - (k₀ + 1)) = hist.length := by omega
      simpa [heq] using hlast
    refine ⟨f, ?_, ?_⟩
    · intro hist v hp ho hnd
      by_cases hhas : hasVarP hist = true
      · have hvW₀ := hphase2_in_W₀ hist v hp hhas
        obtain ⟨w, hmw, hew⟩ := hm₀W.1 [] v
          ⟨hvW₀, fun i hi => by simp at hi, fun i hi => by simp at hi⟩ ho hnd
        exact ⟨w, by simp only [f, hhas, ↓reduceIte]; exact hmw, hew⟩
      · have hnov : hasVarP hist = false := Bool.eq_false_iff.mpr hhas
        by_cases hvp : v.1.1 = .var p
        · refine ⟨(⟨φ, MuFormula.self_mem_subformulas φ⟩, v.2), by simp [f, hnov, hvp],
            (hvarp_Gφ_edge v.1 v.2 hvp).2 _ |>.mpr rfl⟩
        · cases hist with
          | nil =>
            have hv : v = (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) := hp.1
            subst v
            exact ⟨(⟨ψ, hψ⟩, s), by simp [f, hnov, hvp], ⟨rfl, rfl⟩⟩
          | cons a rest =>
            obtain ⟨histψ, vψ, _, hv_eq, hpψ⟩ :=
              hphase1_prefix (a :: rest) v hp (by simp) hnov
            have hneψ : vψ.1.1 ≠ .var p := by rw [hv_eq] at hvp; exact hvp
            have hoψ : Gψ.toGame.arena.owner vψ = .zero := by
              change Gψ.arena.owner vψ = .zero
              rw [← hown_ne S_μ vψ hneψ, ← hv_eq]; exact ho
            have hndψ : ¬ Gψ.toGame.arena.IsDeadEnd vψ := by
              intro hd; apply hnd; intro w hw
              obtain ⟨u, _, hu⟩ := hedge_ne_bwd S_μ vψ w hneψ (hv_eq ▸ hw)
              exact hd u hu
            obtain ⟨u, hmu, heu⟩ := hmψW.1 histψ vψ hpψ hoψ hndψ
            refine ⟨embV u, ?_, hv_eq ▸ hedge_ne_fwd S_μ vψ u hneψ heu⟩
            have hvmem : v.1.1 ∈ ψ.subformulas := by rw [hv_eq]; exact vψ.1.2
            simp only [f, hnov, Bool.false_eq_true, ↓reduceIte, hvp, hvmem, ↓reduceDIte]
            have hv_eq' : (⟨v.1.1, hvmem⟩, v.2) = vψ := hemb_inj hv_eq
            change mψ vψ = some u at hmu
            rw [hv_eq', hmu]; rfl
    · intro π hst hc
      cases π with
      | finite verts hne hstep hdead =>
        by_cases hhit : ∃ i, ∃ hi : i < verts.length, (verts[i]'hi).1.1 = .var p
        · let k₀ := Nat.find hhit
          obtain ⟨hk₀_lt, hk₀_vp⟩ := Nat.find_spec hhit
          have hk₀_min : ∀ j (hj : j < k₀), (verts[j]'(by omega)).1.1 ≠ .var p := fun j hj hjp =>
            Nat.find_min hhit hj ⟨by omega, hjp⟩
          have hk₀_ne_last : k₀ + 1 < verts.length := by
            by_contra hge
            have heq : k₀ = verts.length - 1 := by omega
            have hgl : verts.getLast hne = verts[k₀]'hk₀_lt := by
              rw [List.getLast_eq_getElem]; congr 1; exact heq.symm
            have hed := (hvarp_Gφ_edge (verts[k₀]'hk₀_lt).1 (verts[k₀]'hk₀_lt).2 hk₀_vp).2
              (⟨φ, MuFormula.self_mem_subformulas φ⟩, (verts[k₀]'hk₀_lt).2) |>.mpr rfl
            exact hdead _ (hgl ▸ hed)
          have hpre : IsConformPrefix Gφ.toGame.arena .zero f
              {(⟨φ, MuFormula.self_mem_subformulas φ⟩, s)} (verts.take k₀) (verts[k₀]'hk₀_lt) := by
            have hcat : verts.take k₀ ++ [verts[k₀]'hk₀_lt] = verts.take (k₀ + 1) :=
              (List.take_succ_eq_append_getElem hk₀_lt).symm
            refine ⟨?_, ?_, ?_⟩
            · simp only [hcat, List.getElem_take]
              rw [← List.head_eq_getElem_zero hne]; exact hst
            · intro i hi
              simp only [hcat, List.length_take,
                Nat.min_eq_left (by omega : k₀ + 1 ≤ verts.length)] at hi
              simp only [hcat, List.getElem_take]; exact hstep i (by omega)
            · intro i hi ho
              simp only [hcat, List.length_take,
                Nat.min_eq_left (by omega : k₀ + 1 ≤ verts.length)] at hi
              simp only [hcat, List.getElem_take] at ho ⊢
              have hci := hc i (by omega) ho
              have htk : verts.take i = (verts.take (k₀ + 1)).take i := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
              rwa [htk] at hci
          have hnov : hasVarP (verts.take k₀) = false := by
            rw [List.any_eq_false]; intro x hx
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
            simp only [List.length_take, Nat.min_eq_left (by omega : k₀ ≤ verts.length)] at hj
            rw [List.getElem_take]; simp [hk₀_min j hj]
          have hW₀_next : verts[k₀ + 1]'hk₀_ne_last ∈ W₀ := by
            have hown0 := (hvarp_Gφ_edge (verts[k₀]'hk₀_lt).1 (verts[k₀]'hk₀_lt).2 hk₀_vp).1
            have hc0 := hc k₀ hk₀_ne_last hown0
            simp only [f, hnov, Bool.false_eq_true, ↓reduceIte] at hc0
            split_ifs at hc0 with hcond
            · injection hc0 with hc0
              rw [← hc0]
              exact hvarp_in_W₀ (verts.take k₀) (verts[k₀]'hk₀_lt) hpre hnov hk₀_vp
            · exact absurd hk₀_vp hcond
          let vs := verts.drop (k₀ + 1)
          have hvs_ne : vs ≠ [] := by simp [vs]; omega
          let π' : Play Gφ.toGame.arena := Play.finite vs hvs_ne
            (fun i hi => by
              simp only [vs, List.length_drop] at hi
              simp only [vs, List.getElem_drop]; exact hstep (k₀ + 1 + i) (by omega))
            (by simpa [vs, List.getLast_drop hvs_ne] using hdead)
          have hst' : π'.start ∈ W₀ := by
            change vs.head hvs_ne ∈ W₀
            rw [List.head_eq_getElem_zero]; simp [vs, hW₀_next]
          have hc' : IsConformPlay Gφ.toGame.arena .zero m₀.toStrategy π' := fun i hi ho => by
            simp only [vs, List.length_drop] at hi
            simp only [vs, List.getElem_drop] at ho ⊢
            have hci := hc (k₀ + 1 + i) (by omega) ho
            have hhas' : hasVarP (verts.take (k₀ + 1 + i)) = true := by
              rw [List.any_eq_true]
              refine ⟨verts[k₀]'hk₀_lt, ?_, decide_eq_true hk₀_vp⟩
              have : (verts.take (k₀ + 1 + i))[k₀]'(by simp; omega) = verts[k₀]'hk₀_lt := by
                rw [List.getElem_take]
              rw [← this]; exact List.getElem_mem _
            simp only [f, hhas', ↓reduceIte] at hci
            simpa only [MemorylessStrategy.toStrategy_apply, Nat.add_assoc] using hci
          have hwin' := hm₀W.2 π' hst' hc'
          simpa [π', vs, List.getLast_drop hvs_ne] using hwin'
        · push Not at hhit
          cases verts with
          | nil => exact absurd rfl hne
          | cons a rest =>
            have ha : a = (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) := hst
            subst a
            cases rest with
            | nil =>
              exact absurd (show Gφ.arena.edge (⟨φ, MuFormula.self_mem_subformulas φ⟩, s)
                (⟨ψ, hψ⟩, s) from ⟨rfl, rfl⟩) (by simpa using hdead (⟨ψ, hψ⟩,
                  s))
            | cons b tl =>
              let initList := (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) :: (b :: tl).dropLast
              let lastV := (b :: tl).getLast (by simp)
              have hcat : initList ++ [lastV] =
                  (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) :: b :: tl := by
                simp only [initList, lastV, List.cons_append, List.dropLast_append_getLast]
              have hpre : IsConformPrefix Gφ.toGame.arena .zero f
                  {(⟨φ, MuFormula.self_mem_subformulas φ⟩, s)} initList lastV := by
                refine ⟨by simp only [hcat]; rfl, fun i hi => ?_, fun i hi ho => ?_⟩
                · simp only [hcat] at hi ⊢; exact hstep i hi
                · simp only [hcat] at hi ho ⊢; exact hc i hi ho
              have hnov : hasVarP initList = false := by
                rw [List.any_eq_false]; intro x hx
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                have hj' : j < ((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) :: b :: tl).length := by
                  rw [← hcat]; simp; omega
                have heq : initList[j]'hj =
                    ((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) :: b :: tl)[j]'hj' := by
                  simp only [← hcat, List.getElem_append_left hj]
                rw [heq]; simp [hhit j hj']
              obtain ⟨histψ, vψ, _, hv_eq, hpψ⟩ := hphase1_prefix initList lastV hpre (by simp) hnov
              have hnevψ : vψ.1.1 ≠ .var p := by
                have hgl : lastV = ((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) ::
                    b :: tl)[(b :: tl).length]'(by simp) := by
                  simp only [← hcat,
                    List.getElem_append_right (by simp [initList] : initList.length ≤
                      (b :: tl).length)]
                  simp [initList]
                have hne_last : lastV.1.1 ≠ .var p := by rw [hgl]; exact hhit _ (by simp)
                rwa [hv_eq] at hne_last
              let πψ : Play Gψ.toGame.arena := Play.finite (histψ ++ [vψ]) (by simp) hpψ.2.1 (by
                intro u hu
                simp only [List.getLast_append_singleton] at hu
                have hdead_last : Gφ.arena.IsDeadEnd lastV := by
                  simpa [lastV] using hdead
                exact hdead_last (embV u) (hv_eq ▸ hedge_ne_fwd S_μ vψ u hnevψ hu))
              have hstψ : πψ.start ∈ ({(⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s)} : Set _) := by
                change (histψ ++ [vψ]).head (by simp) = _
                rw [List.head_eq_getElem_zero]; exact hpψ.1
              have hwinψ := hmψW.2 πψ hstψ hpψ.2.2
              have hwinψ' : Gψ.arena.owner ((histψ ++ [vψ]).getLast (by simp)) = .one := hwinψ
              have hown1 : Gψ.arena.owner vψ = .one := by
                simpa using hwinψ'
              change Gφ.arena.owner lastV = .one
              rw [hv_eq, hown_ne S_μ vψ hnevψ]; exact hown1
      | infinite seq hstep =>
        by_cases hhit : ∃ i, (seq i).1.1 = .var p
        · let k₀ := Nat.find hhit
          have hk₀_vp : (seq k₀).1.1 = .var p := Nat.find_spec hhit
          have hk₀_min : ∀ j < k₀, (seq j).1.1 ≠ .var p := fun j hj => Nat.find_min hhit hj
          have hpre : IsConformPrefix Gφ.toGame.arena .zero f
              {(⟨φ, MuFormula.self_mem_subformulas φ⟩, s)} (seq.take k₀) (seq k₀) := by
            have hcat : seq.take k₀ ++ [seq k₀] = seq.take (k₀ + 1) := by
              apply List.ext_getElem
              · simp
              · intro j hj1 hj2
                by_cases hlt : j < k₀
                · rw [List.getElem_append_left (by simp; omega)]; simp
                · have hj_eq : j = k₀ := by simp at hj1; omega
                  subst hj_eq
                  rw [List.getElem_append_right (by simp)]; simp
            refine ⟨?_, ?_, ?_⟩
            · simp only [hcat, take_getElem_eq]; exact hst
            · intro i hi
              simp only [hcat, ωSequence.length_take, take_getElem_eq] at hi ⊢; exact hstep i
            · intro i hi ho
              simp only [hcat, ωSequence.length_take, take_getElem_eq] at hi ho ⊢
              have hci := hc i ho
              have htk : (seq.take (k₀ + 1)).take i = seq.take i := by
                apply List.ext_getElem
                · simp; omega
                · intro j hj1 hj2; simp
              rwa [htk]
          have hnov : hasVarP (seq.take k₀) = false := by
            rw [List.any_eq_false]; intro x hx
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
            simp only [ωSequence.length_take] at hj
            rw [take_getElem_eq]; simp [hk₀_min j hj]
          have hW₀_next : seq (k₀ + 1) ∈ W₀ := by
            have hown0 := (hvarp_Gφ_edge (seq k₀).1 (seq k₀).2 hk₀_vp).1
            have hc0 := hc k₀ hown0
            simp only [f, hnov, Bool.false_eq_true, ↓reduceIte, hk₀_vp, Option.some.injEq] at hc0
            rw [← hc0]
            exact hvarp_in_W₀ (seq.take k₀) (seq k₀) hpre hnov hk₀_vp
          let π' : Play Gφ.toGame.arena := Play.infinite (seq.drop (k₀ + 1)) (fun i => by
            change Gφ.arena.edge (seq (i + (k₀ + 1))) (seq (i + 1 + (k₀ + 1)))
            have : i + 1 + (k₀ + 1) = i + (k₀ + 1) + 1 := by omega
            rw [this]; exact hstep (i + (k₀ + 1)))
          have hst' : π'.start ∈ W₀ := by
            change (seq.drop (k₀ + 1)) 0 ∈ W₀
            rw [drop_get_eq, Nat.zero_add]; exact hW₀_next
          have hc' : IsConformPlay Gφ.toGame.arena .zero m₀.toStrategy π' := fun i ho => by
            have hdrop : ∀ m, (seq.drop (k₀ + 1)) m = seq (m + (k₀ + 1)) := fun _ => rfl
            have ho' : Gφ.toGame.arena.owner (seq (i + (k₀ + 1))) = .zero := by
              simpa only [hdrop] using ho
            have hci := hc (i + (k₀ + 1)) ho'
            have hhas' : hasVarP (seq.take (i + (k₀ + 1))) = true := by
              rw [List.any_eq_true]
              refine ⟨seq k₀, ?_, decide_eq_true hk₀_vp⟩
              have : (seq.take (i + (k₀ + 1)))[k₀]'(by rw [ωSequence.length_take]; omega) =
                seq k₀ :=
                take_getElem_eq seq (i + (k₀ + 1)) k₀ (by rw [ωSequence.length_take]; omega)
              rw [← this]; exact List.getElem_mem _
            have h1 : i + 1 + (k₀ + 1) = i + (k₀ + 1) + 1 := by omega
            change m₀ (seq (i + (k₀ + 1))) = some (seq (i + 1 + (k₀ + 1)))
            rw [h1]; simpa [f, hhas'] using hci
          have hwin' := hm₀W.2 π' hst' hc'
          change seq ∈ MaxParityWin Gφ.priority
          rw [← maxParityWin_drop_iff Gφ.priority seq (k₀ + 1)]
          exact hwin'
        · push Not at hhit
          have h0 : seq 0 = (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) := hst
          have h1 : seq 1 = (⟨ψ, hψ⟩, s) := by
            have hc0 := hc 0 (by rw [h0]; rfl)
            rw [take_zero_eq, h0] at hc0
            simp only [f, hasVarP, List.any_nil, Bool.false_eq_true, ↓reduceIte, φ, reduceCtorEq,
              Option.some.injEq] at hc0
            exact hc0.symm
          have hall : ∀ i, (seq (i + 1)).1.1 ∈ ψ.subformulas := by
            intro i
            induction i with
            | zero => rw [h1]; exact MuFormula.self_mem_subformulas ψ
            | succ k ihk =>
              obtain ⟨u, hu, _⟩ := hedge_ne_bwd S_μ
                (⟨(seq (k + 1)).1.1, ihk⟩, (seq (k + 1)).2) (seq (k + 2)) (hhit (k + 1))
                (hstep (k + 1))
              rw [← hu]; exact u.1.2
          let seqψ : ωSequence (SubformulaState ψ × S) :=
            ⟨fun i => (⟨(seq (i + 1)).1.1, hall i⟩, (seq (i + 1)).2)⟩
          have hval : ∀ i, embV (seqψ i) = seq (i + 1) := fun _ => rfl
          let πψ : Play Gψ.toGame.arena := Play.infinite seqψ (fun i => by
            have he := hstep (i + 1)
            rw [← hval i, ← hval (i + 1)] at he
            obtain ⟨u, hu, heu⟩ := hedge_ne_bwd S_μ _ _ (hhit (i + 1)) he
            exact (hemb_inj hu) ▸ heu)
          have hstψ : πψ.start ∈ ({(⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s)} : Set _) := by
            apply hemb_inj; change embV (seqψ 0) = (⟨ψ, hψ⟩, s); rw [hval 0]; exact h1
          have hcψ : IsConformPlay Gψ.toGame.arena .zero mψ.toStrategy πψ := fun i hoψ => by
            have hoφ : Gφ.toGame.arena.owner (seq (i + 1)) = .zero := by
              rw [← hval i]; exact (hown_ne S_μ _ (hhit (i + 1))).trans hoψ
            have hci := hc (i + 1) hoφ
            have hnov : hasVarP (seq.take (i + 1)) = false := by
              rw [List.any_eq_false]; intro x hx
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
              simp only [ωSequence.length_take] at hj
              rw [take_getElem_eq]; simp [hhit j]
            have htk_ne : seq.take (i + 1) ≠ [] := by
              intro h; have := congrArg List.length h; simp at this
            have hf_eq : f (seq.take (i + 1)) (seq (i + 1)) = (mψ (seqψ i)).map embV := by
              simp only [f, hnov, Bool.false_eq_true, ↓reduceIte, hhit (i + 1)]
              cases htk : seq.take (i + 1)
              · exact absurd htk htk_ne
              · simp only [hall i, ↓reduceDIte]; rfl
            rw [hf_eq] at hci
            cases hmi : mψ (seqψ i) with
            | none => simp [hmi] at hci
            | some u =>
              simp only [hmi, Option.map_some, Option.some.injEq] at hci
              have hu : u = seqψ (i + 1) := hemb_inj (hci.trans (hval (i + 1)).symm)
              change mψ (seqψ i) = some (seqψ (i + 1)); rw [hmi, hu]
          have hwinψ : seqψ ∈ MaxParityWin Gψ.priority := hmψW.2 πψ hstψ hcψ
          have hmap : seqψ.map Gψ.priority = (seq.drop 1).map Gφ.priority :=
            DFunLike.ext _ _ fun _ => rfl
          change seq ∈ MaxParityWin Gφ.priority
          rw [← maxParityWin_drop_iff Gφ.priority seq 1]
          simpa only [mem_maxParityWin_iff, ← hmap] using hwinψ
  · -- Direction 2 (`S_μ ⊆ eval K (.mu p ψ)`): for any prefixpoint `S'`, show `S_μ ⊆ S'`.
    rw [MuFormula.eval_mu]
    intro s₀ hs₀
    rw [Set.mem_sInter]
    intro S' hS'
    change MuFormula.eval (K.updateLabel p S') ψ ⊆ S' at hS'
    by_contra hnotS'
    have hstep_seg : ∀ s ∈ S_μ, s ∉ S' →
        ∃ (t : S) (seg : List (SubformulaState φ × S)),
          t ∈ S_μ ∧ t ∉ S' ∧
          ∃ (hne : seg ≠ []),
            seg.head hne = (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) ∧
            (∀ i (hi : i + 1 < seg.length), Gφ.arena.edge (seg[i]'(by omega)) (seg[i + 1]'hi)) ∧
            (∀ i (hi : i + 1 < seg.length), Gφ.arena.owner (seg[i]'(by omega)) = .zero →
              m₀ (seg[i]'(by omega)) = some (seg[i + 1]'hi)) ∧
            Gφ.arena.edge (seg.getLast hne) (⟨φ, MuFormula.self_mem_subformulas φ⟩, t) ∧
            (Gφ.arena.owner (seg.getLast hne) = .zero →
              m₀ (seg.getLast hne) = some (⟨φ, MuFormula.self_mem_subformulas φ⟩, t)) := by
      intro s hsμ hsnot'
      have hnotψ : ¬ (encodeFormula ψ).Accepts (K.updateLabel p S') s :=
        fun h => hsnot' (hS' ((ih _ s).mpr h))
      let Gψ := (encodeFormula ψ).acceptanceGame (K.updateLabel p S')
      let mψ : MemorylessStrategy (SubformulaState ψ × S) := fun v =>
        if v.1.1 = .var p then none
        else match m₀ (embV v) with
        | none => none
        | some w => if h : w.1.1 ∈ ψ.subformulas then some (⟨w.1.1, h⟩, w.2) else none
      have hv₀W₀ : (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) ∈ W₀ := (hW₀_iff _).mpr hsμ
      have hm₀_init : m₀ (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) = some (⟨ψ, hψ⟩, s) := by
        obtain ⟨w, hmw, hew⟩ := hm₀W.1 [] _
          ⟨hv₀W₀, fun i hi => by simp at hi, fun i hi => by simp at hi⟩
          rfl (fun hd => hd (⟨ψ, hψ⟩, s) ⟨rfl, rfl⟩)
        have hw : w = (⟨ψ, hψ⟩, s) := Prod.ext hew.1 hew.2
        rw [← hw]; exact hmw
      have hlift_pre : ∀ (hist : List (SubformulaState ψ × S)) (v : SubformulaState ψ × S),
          IsConformPrefix Gψ.toGame.arena .zero mψ.toStrategy
            {(⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s)} hist v →
          IsConformPrefix Gφ.toGame.arena .zero m₀.toStrategy W₀
            ((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) :: hist.map embV) (embV v) := by
        intro hist v hp
        have hno_varp : ∀ i (hi : i < hist.length), (hist[i]'hi).1.1 ≠ .var p := by
          intro i hi hvp
          have he := hp.2.1 i (by simp; omega)
          rw [List.getElem_append_left hi] at he
          exact hvarp_Gψ_dead S' (hist[i]'hi).1 (hist[i]'hi).2 hvp _ he
        have hmap_get : ∀ (j : ℕ) (hj : j < (hist.map embV ++ [embV v]).length),
            (hist.map embV ++ [embV v])[j]'hj = embV ((hist ++ [v])[j]'(by simpa using hj)) := by
          intro j hj
          by_cases hlt : j < hist.length
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_append_left hlt,
              List.getElem_map]
          · have hj' : j = hist.length := by simp at hj; omega
            subst hj'
            rw [List.getElem_append_right (by simp), List.getElem_append_right le_rfl]; simp
        refine ⟨hv₀W₀, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero =>
            simp only [List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ]
            rw [hmap_get 0 (by simp), hp.1]; exact ⟨rfl, rfl⟩
          | succ k =>
            have hk : k + 1 < (hist ++ [v]).length := by simpa using hi
            have hklt : k < hist.length := by simp at hk; omega
            have hnek : ((hist ++ [v])[k]'(by omega)).1.1 ≠ .var p := by
              rw [List.getElem_append_left hklt]; exact hno_varp k hklt
            simp only [List.cons_append, List.getElem_cons_succ]
            rw [hmap_get k (by simp; omega), hmap_get (k + 1) (by simpa using hi)]
            exact hedge_ne_fwd S' _ _ hnek (hp.2.1 k hk)
        · intro i hi ho
          cases i with
          | zero =>
            simp only [List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ,
              MemorylessStrategy.toStrategy_apply]
            rw [hmap_get 0 (by simp), hp.1]; exact hm₀_init
          | succ k =>
            have hk : k + 1 < (hist ++ [v]).length := by simpa using hi
            have hklt : k < hist.length := by simp at hk; omega
            have hnek : ((hist ++ [v])[k]'(by omega)).1.1 ≠ .var p := by
              rw [List.getElem_append_left hklt]; exact hno_varp k hklt
            simp only [List.cons_append, List.getElem_cons_succ,
              MemorylessStrategy.toStrategy_apply] at ho ⊢
            rw [hmap_get k (by simp; omega)] at ho ⊢
            have hoψ : Gψ.toGame.arena.owner ((hist ++ [v])[k]'(by omega)) = .zero :=
              (hown_ne S' _ hnek).symm.trans ho
            have hck := hp.2.2 k hk hoψ
            simp only [MemorylessStrategy.toStrategy_apply, mψ, hnek, ↓reduceIte] at hck
            cases hmk : m₀ (embV ((hist ++ [v])[k]'(by omega))) with
            | none => simp [hmk] at hck
            | some w =>
              simp only [hmk] at hck
              split_ifs at hck with hw
              · simp only [Option.some.injEq] at hck
                have heqw : w = embV ((hist ++ [v])[k + 1]'hk) := by rw [← hck]
                rw [hmap_get (k + 1) (by simpa using hi), ← heqw]
      have hmψS : IsStrategyOn Gψ.toGame.arena .zero mψ.toStrategy
          {(⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s)} := by
        intro hist v hp ho hnd
        have hnev : v.1.1 ≠ .var p := fun hvp => hnd (hvarp_Gψ_dead S' v.1 v.2 hvp)
        have hpφ := hlift_pre hist v hp
        have hoφ : Gφ.toGame.arena.owner (embV v) = .zero := (hown_ne S' v hnev).trans ho
        have hndφ : ¬ Gφ.toGame.arena.IsDeadEnd (embV v) := fun hd =>
          hnd fun u hu => hd (embV u) (hedge_ne_fwd S' v u hnev hu)
        obtain ⟨w, hmw, hew⟩ := hm₀W.1 _ _ hpφ hoφ hndφ
        obtain ⟨u, rfl, heu⟩ := hedge_ne_bwd S' v w hnev hew
        refine ⟨u, ?_, heu⟩
        change m₀ (embV v) = some (embV u) at hmw
        change (if v.1.1 = .var p then none
          else match m₀ (embV v) with
          | none => none
          | some w => if h : w.1.1 ∈ ψ.subformulas then some (⟨w.1.1, h⟩, w.2) else none) = some u
        simp only [hnev, ↓reduceIte, hmw, embV, emb, u.1.2, ↓reduceDIte]
      have hnotW : ¬ ∀ π, π.start ∈ ({(⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s)} : Set _) →
          IsConformPlay Gψ.toGame.arena .zero mψ.toStrategy π →
          Gψ.toGame.PlayerWinsPlay .zero π :=
        fun hW => hnotψ ⟨mψ.toStrategy, hmψS, hW⟩
      push Not at hnotW
      obtain ⟨πψ, hstψ, hcψ, hloss⟩ := hnotW
      cases πψ with
      | infinite seq hstep =>
        have hnov : ∀ i, (seq i).1.1 ≠ .var p := fun i hvp =>
          hvarp_Gψ_dead S' (seq i).1 (seq i).2 hvp _ (hstep i)
        let seqφ : ωSequence (SubformulaState φ × S) :=
          ωSequence.appendωSequence [(⟨φ, MuFormula.self_mem_subformulas φ⟩, s)] (seq.map embV)
        have hseq0 : seqφ 0 = (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) := by
          simp [seqφ]
        have hseqS : ∀ i, seqφ (i + 1) = embV (seq i) := fun i => by
          simp [seqφ]
        let πφ : Play Gφ.toGame.arena := Play.infinite seqφ (fun i => by
          cases i with
          | zero =>
            rw [hseq0, hseqS 0]
            have h0 : seq 0 = (⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s) := hstψ
            rw [h0]; exact ⟨rfl, rfl⟩
          | succ k =>
            rw [hseqS k, hseqS (k + 1)]; exact hedge_ne_fwd S' _ _ (hnov k) (hstep k))
        have hcφ : IsConformPlay Gφ.toGame.arena .zero m₀.toStrategy πφ := fun i ho => by
          cases i with
          | zero =>
            change m₀ (seqφ 0) = some (seqφ 1)
            rw [hseq0, hseqS 0]
            have h0 : seq 0 = (⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s) := hstψ
            rw [h0]; exact hm₀_init
          | succ k =>
            change Gφ.arena.owner (seqφ (k + 1)) = .zero at ho
            rw [hseqS k, hown_ne S' _ (hnov k)] at ho
            have hck := hcψ k ho
            simp only [MemorylessStrategy.toStrategy_apply, mψ, hnov k, ↓reduceIte] at hck
            cases hmk : m₀ (embV (seq k)) with
            | none => simp [hmk] at hck
            | some w =>
              simp only [hmk] at hck
              split_ifs at hck with hw
              · simp only [Option.some.injEq] at hck
                have heqw : w = embV (seq (k + 1)) := by rw [← hck]
                change m₀ (seqφ (k + 1)) = some (seqφ (k + 2))
                rw [hseqS k, hseqS (k + 1), ← heqw]; exact hmk
        have hwinφ := hm₀W.2 πφ (by change seqφ 0 ∈ W₀; rw [hseq0]; exact hv₀W₀) hcφ
        have hmap : (seqφ.drop 1).map Gφ.priority = seq.map Gψ.priority := by
          refine DFunLike.ext _ _ fun i => ?_
          change Gφ.priority ((seqφ.drop 1) i) = Gψ.priority (seq i)
          rw [drop_get_eq, hseqS]; rfl
        have hwinψ : seq ∈ MaxParityWin Gψ.priority := by
          have h1 : seqφ ∈ MaxParityWin Gφ.priority := hwinφ
          rw [← maxParityWin_drop_iff Gφ.priority seqφ 1] at h1
          simpa only [mem_maxParityWin_iff, hmap] using h1
        exact absurd hwinψ hloss
      | finite verts hne hstep hdead =>
        have hown0_last : Gψ.arena.owner (verts.getLast hne) = .zero := by
          have : ¬ Gψ.arena.owner (verts.getLast hne) = .one := hloss
          exact Player.ne_iff_eq_opp.mp this
        let initV := verts.dropLast
        let lastV := verts.getLast hne
        have hcatV : initV ++ [lastV] = verts := List.dropLast_append_getLast hne
        have hpV : IsConformPrefix Gψ.toGame.arena .zero mψ.toStrategy
            {(⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s)} initV lastV := by
          refine ⟨?_, ?_, ?_⟩
          · simp only [hcatV]; rw [← List.head_eq_getElem_zero hne]; exact hstψ
          · intro i hi; simp only [hcatV] at hi ⊢; exact hstep i hi
          · intro i hi ho; simp only [hcatV] at hi ho ⊢; exact hcψ i hi ho
        have hpφ := hlift_pre initV lastV hpV
        have hvp : lastV.1.1 = .var p := by
          by_contra hne_vp
          have hdeadφ : Gφ.arena.IsDeadEnd (embV lastV) := fun w hw => by
            obtain ⟨u, _, hu⟩ := hedge_ne_bwd S' lastV w hne_vp hw
            exact hdead u hu
          let seg := ((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) :: initV.map embV) ++ [embV lastV]
          let πφ : Play Gφ.toGame.arena := Play.finite seg (by simp [seg]) hpφ.2.1
            (by simpa [seg] using hdeadφ)
          have hwinφ := hm₀W.2 πφ (by simp [πφ, seg, hv₀W₀]) hpφ.2.2
          have hown1 : Gφ.arena.owner (embV lastV) = .one := by
            simpa [πφ, seg] using hwinφ
          rw [hown_ne S' lastV hne_vp, hown0_last] at hown1; cases hown1
        have htnot' : lastV.2 ∉ S' := fun ht => by
          have := (hvarp_Gψ_own S' lastV.1 lastV.2 hvp).mpr ht
          rw [hown0_last] at this; cases this
        let seg : List (SubformulaState φ × S) :=
          ((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) :: initV.map embV) ++ [embV lastV]
        have hseg_ne : seg ≠ [] := by simp [seg]
        have hseg_hd : seg.head hseg_ne = (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) := by
          simp [seg]
        have hseg_gl : seg.getLast hseg_ne = embV lastV := by simp [seg]
        have hvarp_edge := hvarp_Gφ_edge (embV lastV).1 (embV lastV).2 hvp
        have hm₀_last : m₀ (embV lastV) =
            some (⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2) := by
          obtain ⟨w, hmw, hew⟩ := hm₀W.1 _ _ hpφ hvarp_edge.1
            (fun hd => hd _ ((hvarp_edge.2 _).mpr rfl))
          rw [(hvarp_edge.2 w).mp hew] at hmw; exact hmw
        have ht_in_Sμ : lastV.2 ∈ S_μ := by
          change PlayerWinsOn Gφ.toGame .zero {(⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2)}
          refine ⟨_, residual_winning_strategy hm₀W (hist := seg)
            (v' := (⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2)) ?_⟩
          refine ⟨hv₀W₀, fun i hi => ?_, fun i hi ho => ?_⟩
          · by_cases hilt : i + 1 < seg.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
              exact hpφ.2.1 i hilt
            · have hieq : i = seg.length - 1 := by simp at hi; omega
              have hilt' : i < seg.length := by simp at hi; omega
              have hlen : seg.length = i + 1 := by simp at hi; omega
              have h1 : (seg ++ [(⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2)])[i]'(by omega) =
                  embV lastV := by
                rw [List.getElem_append_left hilt']
                simp only [hieq]
                rw [← List.getLast_eq_getElem hseg_ne]
                exact hseg_gl
              have h2 : (seg ++ [(⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2)])[i + 1]'hi =
                  (⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2) := by
                rw [List.getElem_append_right (by omega)]; simp [hlen]
              rw [h1, h2]; exact (hvarp_edge.2 _).mpr rfl
          · by_cases hilt : i + 1 < seg.length
            · rw [List.getElem_append_left (by omega)] at ho
              rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
              exact hpφ.2.2 i hilt ho
            · have hieq : i = seg.length - 1 := by simp at hi; omega
              have hilt' : i < seg.length := by simp at hi; omega
              have hlen : seg.length = i + 1 := by simp at hi; omega
              have h1 : (seg ++ [(⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2)])[i]'(by omega) =
                  embV lastV := by
                rw [List.getElem_append_left hilt']
                simp only [hieq]
                rw [← List.getLast_eq_getElem hseg_ne]
                exact hseg_gl
              have h2 : (seg ++ [(⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2)])[i + 1]'hi =
                  (⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2) := by
                rw [List.getElem_append_right (by omega)]; simp [hlen]
              change m₀ ((seg ++ [(⟨φ, MuFormula.self_mem_subformulas φ⟩,
                lastV.2)])[i]'(by omega)) =
                some ((seg ++ [(⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2)])[i + 1]'hi)
              rw [h1, h2]; exact hm₀_last
        exact ⟨lastV.2, seg, ht_in_Sμ, htnot', hseg_ne, hseg_hd, hpφ.2.1, hpφ.2.2,
          hseg_gl ▸ (hvarp_edge.2 _).mpr rfl, fun _ => hseg_gl ▸ hm₀_last⟩
    -- Build infinite chain of segments from `s₀ ∈ S_μ \ S'`, flatten into infinite play `π`.
    let Bad := { s : S // s ∈ S_μ ∧ s ∉ S' }
    let nextBad : Bad → Bad := fun b =>
      let h := hstep_seg b.1 b.2.1 b.2.2
      ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1⟩
    let segOf : Bad → List (SubformulaState φ × S) := fun b =>
      (hstep_seg b.1 b.2.1 b.2.2).choose_spec.choose
    let chain : ℕ → Bad := fun n => nextBad^[n] ⟨s₀, hs₀, hnotS'⟩
    have hseg_spec : ∀ n,
        ∃ (hne : (segOf (chain n)) ≠ []),
          (segOf (chain n)).head hne = (⟨φ, MuFormula.self_mem_subformulas φ⟩, (chain n).1) ∧
          (∀ i (hi : i + 1 < (segOf (chain n)).length),
            Gφ.arena.edge ((segOf (chain n))[i]'(by omega)) ((segOf (chain n))[i + 1]'hi)) ∧
          (∀ i (hi : i + 1 < (segOf (chain n)).length),
            Gφ.arena.owner ((segOf (chain n))[i]'(by omega)) = .zero →
            m₀ ((segOf (chain n))[i]'(by omega)) = some ((segOf (chain n))[i + 1]'hi)) ∧
          Gφ.arena.edge ((segOf (chain n)).getLast hne)
            (⟨φ, MuFormula.self_mem_subformulas φ⟩, (chain (n + 1)).1) ∧
          (Gφ.arena.owner ((segOf (chain n)).getLast hne) = .zero →
            m₀ ((segOf (chain n)).getLast hne) =
              some (⟨φ, MuFormula.self_mem_subformulas φ⟩, (chain (n + 1)).1)) := by
      intro n
      have hsucc : chain (n + 1) = nextBad (chain n) := Function.iterate_succ_apply' nextBad n _
      rw [hsucc]
      exact (hstep_seg (chain n).1 (chain n).2.1 (chain n).2.2).choose_spec.choose_spec.2.2
    have hseg_ne : ∀ n, (segOf (chain n)) ≠ [] := fun n => (hseg_spec n).choose
    have hseg_pos : ∀ n, 0 < (segOf (chain n)).length := fun n =>
      List.length_pos_of_ne_nil (hseg_ne n)
    have hseg_hd : ∀ n, (segOf (chain n))[0]'(hseg_pos n) =
        (⟨φ, MuFormula.self_mem_subformulas φ⟩, (chain n).1) := fun n => by
      rw [← List.head_eq_getElem_zero (hseg_ne n)]; exact (hseg_spec n).choose_spec.1
    have hseg_edge : ∀ n i (hi : i + 1 < (segOf (chain n)).length),
        Gφ.arena.edge ((segOf (chain n))[i]'(by omega)) ((segOf (chain n))[i + 1]'hi) :=
      fun n => (hseg_spec n).choose_spec.2.1
    have hseg_conf : ∀ n i (hi : i + 1 < (segOf (chain n)).length),
        Gφ.arena.owner ((segOf (chain n))[i]'(by omega)) = .zero →
        m₀ ((segOf (chain n))[i]'(by omega)) = some ((segOf (chain n))[i + 1]'hi) :=
      fun n => (hseg_spec n).choose_spec.2.2.1
    have hseg_link : ∀ n,
        Gφ.arena.edge ((segOf (chain n)).getLast (hseg_ne n))
          (⟨φ, MuFormula.self_mem_subformulas φ⟩, (chain (n + 1)).1) :=
      fun n => (hseg_spec n).choose_spec.2.2.2.1
    have hseg_link_conf : ∀ n,
        Gφ.arena.owner ((segOf (chain n)).getLast (hseg_ne n)) = .zero →
        m₀ ((segOf (chain n)).getLast (hseg_ne n)) =
          some (⟨φ, MuFormula.self_mem_subformulas φ⟩, (chain (n + 1)).1) :=
      fun n => (hseg_spec n).choose_spec.2.2.2.2
    let off : ℕ → ℕ := fun n => Nat.rec 0 (fun k acc => acc + (segOf (chain k)).length) n
    have hoff_zero : off 0 = 0 := rfl
    have hoff_succ : ∀ n, off (n + 1) = off n + (segOf (chain n)).length := fun _ => rfl
    have hoff_strictMono : StrictMono off := strictMono_nat_of_lt_succ fun n => by
      rw [hoff_succ]; have := hseg_pos n; omega
    have hoff_ge : ∀ n, n ≤ off n := fun n => by
      induction n with
      | zero => exact le_rfl
      | succ k ihk => rw [hoff_succ]; have := hseg_pos k; omega
    have hloc : ∀ m, ∃ n, off n ≤ m ∧ m < off (n + 1) := by
      intro m
      have hex : ∃ k, m < off (k + 1) :=
        ⟨m, lt_of_le_of_lt (hoff_ge m) (hoff_strictMono (Nat.lt_succ_self m))⟩
      set n := Nat.find hex with hn
      refine ⟨n, ?_, Nat.find_spec hex⟩
      cases hnc : n with
      | zero => exact Nat.zero_le m
      | succ k =>
        have hk : k < Nat.find hex := by omega
        have := Nat.find_min hex hk
        omega
    let segIdx : ℕ → ℕ := fun m => (hloc m).choose
    have hsegIdx_spec : ∀ m, off (segIdx m) ≤ m ∧ m < off (segIdx m + 1) :=
      fun m => (hloc m).choose_spec
    have hsegIdx_eq : ∀ n j, j < (segOf (chain n)).length → segIdx (off n + j) = n := by
      intro n j hj
      have hsp := hsegIdx_spec (off n + j)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : off (segIdx (off n + j) + 1) ≤ off n :=
          hoff_strictMono.monotone (show segIdx (off n + j) + 1 ≤ n by omega)
        omega
      · have hle : off (n + 1) ≤ off (segIdx (off n + j)) :=
          hoff_strictMono.monotone (show n + 1 ≤ segIdx (off n + j) by omega)
        rw [hoff_succ] at hle; omega
    let seq : ωSequence (SubformulaState φ × S) := ⟨fun m =>
      (segOf (chain (segIdx m)))[m - off (segIdx m)]'(by
        have hsp := hsegIdx_spec m; rw [hoff_succ] at hsp; omega)⟩
    have hseq_at : ∀ n j (hj : j < (segOf (chain n)).length),
        seq (off n + j) = (segOf (chain n))[j]'hj := by
      intro n j hj
      have hidx := hsegIdx_eq n j hj
      exact getElem_eq_of_eq (f := fun k => segOf (chain k)) hidx (by rw [hidx]; omega) _ hj
    have hseq_step : ∀ m, Gφ.toGame.arena.edge (seq m) (seq (m + 1)) := by
      intro m
      obtain ⟨hlo, hhi⟩ := hsegIdx_spec m
      set n := segIdx m
      set j := m - off n
      have hm : m = off n + j := by omega
      have hj : j < (segOf (chain n)).length := by rw [hoff_succ] at hhi; omega
      rw [hm, hseq_at n j hj]
      by_cases hj1 : j + 1 < (segOf (chain n)).length
      · have hm1 : off n + j + 1 = off n + (j + 1) := by omega
        rw [hm1, hseq_at n (j + 1) hj1]; exact hseg_edge n j hj1
      · have hjeq : j = (segOf (chain n)).length - 1 := by omega
        have hm1 : off n + j + 1 = off (n + 1) + 0 := by rw [hoff_succ]; omega
        rw [hm1, hseq_at (n + 1) 0 (hseg_pos (n + 1)), hseg_hd (n + 1)]
        have hgl : (segOf (chain n))[j]'hj = (segOf (chain n)).getLast (hseg_ne n) := by
          rw [List.getLast_eq_getElem]; congr 1
        rw [hgl]; exact hseg_link n
    have hseq_conf : ∀ m, Gφ.toGame.arena.owner (seq m) = .zero →
        m₀.toStrategy (seq.take m) (seq m) = some (seq (m + 1)) := by
      intro m ho
      obtain ⟨hlo, hhi⟩ := hsegIdx_spec m
      set n := segIdx m
      set j := m - off n
      have hm : m = off n + j := by omega
      have hj : j < (segOf (chain n)).length := by rw [hoff_succ] at hhi; omega
      change m₀ (seq m) = some (seq (m + 1))
      rw [hm, hseq_at n j hj] at ho ⊢
      by_cases hj1 : j + 1 < (segOf (chain n)).length
      · have hm1 : off n + j + 1 = off n + (j + 1) := by omega
        rw [hm1, hseq_at n (j + 1) hj1]; exact hseg_conf n j hj1 ho
      · have hjeq : j = (segOf (chain n)).length - 1 := by omega
        have hm1 : off n + j + 1 = off (n + 1) + 0 := by rw [hoff_succ]; omega
        rw [hm1, hseq_at (n + 1) 0 (hseg_pos (n + 1)), hseg_hd (n + 1)]
        have hgl : (segOf (chain n))[j]'hj = (segOf (chain n)).getLast (hseg_ne n) := by
          rw [List.getLast_eq_getElem]; congr 1
        rw [hgl] at ho ⊢; exact hseg_link_conf n ho
    let π : Play Gφ.toGame.arena := Play.infinite seq hseq_step
    have hstπ : π.start ∈ W₀ := by
      change seq 0 ∈ W₀
      have h0 : seq 0 = (⟨φ, MuFormula.self_mem_subformulas φ⟩, s₀) := by
        have := hseq_at 0 0 (hseg_pos 0)
        rw [hoff_zero, Nat.zero_add, hseg_hd 0] at this; exact this
      rw [h0]; exact (hW₀_iff _).mpr hs₀
    have hwinπ : seq ∈ MaxParityWin Gφ.priority := hm₀W.2 π hstπ hseq_conf
    have hreach_all : ∀ m, Relation.ReflTransGen (encodeFormula φ).transEdge (seq m).1
        ⟨φ, MuFormula.self_mem_subformulas φ⟩ := by
      intro m
      have h1 : ∀ a b, a ≤ b →
          Relation.ReflTransGen (encodeFormula φ).transEdge (seq a).1 (seq b).1 := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => exact .refl
        | succ k ihk =>
          refine (ihk (by omega)).tail ?_
          have he := hseq_step (a + k)
          change (encodeFormula φ).acceptanceEdge K (seq (a + k)) (seq (a + k + 1)) at he
          rcases (encodeFormula_acceptanceEdge_iff φ K _ _ _ _).mp he with ⟨_, hm, _⟩ | ⟨_, hm, _⟩
          · exact hm
          · exact hm
      have hlt := (hsegIdx_spec m).2
      have hgoal := h1 m (off (segIdx m + 1)) (Nat.le_of_lt hlt)
      have hat : (seq (off (segIdx m + 1))).1 = ⟨φ, MuFormula.self_mem_subformulas φ⟩ := by
        have := hseq_at (segIdx m + 1) 0 (hseg_pos (segIdx m + 1))
        rw [Nat.add_zero, hseg_hd (segIdx m + 1)] at this
        exact congrArg Prod.fst this
      rwa [hat] at hgoal
    have hprio_le : ∀ m, Gφ.priority (seq m) ≤ formulaPriority φ := fun m =>
      formulaPriority_le_of_reaches_mu hnf (seq m).1 (hreach_all m)
    have hfreq : ∃ᶠ m in atTop, Gφ.priority (seq m) = formulaPriority φ := by
      rw [Filter.frequently_atTop]
      intro M
      refine ⟨off M, hoff_ge M, ?_⟩
      have := hseq_at M 0 (hseg_pos M)
      rw [Nat.add_zero, hseg_hd M] at this
      change formulaPriority (seq (off M)).1.1 = formulaPriority φ
      rw [this]
    have hlossπ : seq ∉ MaxParityWin Gφ.priority :=
      (not_mem_maxParityWin_iff_of_bdd hφ_bdd seq).mpr
        ⟨formulaPriority φ, odd_formulaPriority_mu p ψ, hfreq,
          Filter.Eventually.of_forall hprio_le⟩
    exact hlossπ hwinπ

end Papers.arxiv_1602_00912
