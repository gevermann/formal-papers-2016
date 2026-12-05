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
# Greatest-Fixpoint Case of the $\mu$-Calculus to ATA Correctness Proof

Proves the `ν p . ψ` inductive step (`eval_nu_eq_accepts`, `main.tex:650`) of the main
equivalence `(K, s) ⊨ φ ↔ (K, s) ∈ L(A(φ))` for arbitrary (finite or infinite) transition systems.

## Main results

- `eval_nu_eq_accepts`: given the inductive hypothesis for `ψ`, `‖ν p . ψ‖_K` equals the set of
  states from which `A(ν p . ψ)` accepts `K`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

/-- Greatest-fixpoint (`ν p . ψ`) inductive step of the main correctness theorem
(`main.tex:650`). -/
theorem eval_nu_eq_accepts {P S : Type*} [DecidableEq P]
    {p : P} {ψ : MuFormula P} (hnf : (MuFormula.nu p ψ).NormalForm)
    (ih : ∀ (K : TransitionSystem P S) (s : S),
      s ∈ MuFormula.eval K ψ ↔ (encodeFormula ψ).Accepts K s)
    (K : TransitionSystem P S) :
    MuFormula.eval K (.nu p ψ) = { s | (encodeFormula (.nu p ψ)).Accepts K s } := by
  classical
  let φ : MuFormula P := .nu p ψ
  let S_ν : Set S := { s | (encodeFormula φ).Accepts K s }
  have hψ : ψ ∈ φ.subformulas := by simp [φ]
  have hp_not_free_φ : p ∉ φ.freeVars := by simp [φ]
  have hp_not_bound_ψ : p ∉ ψ.boundVars := hnf.notMem_boundVars_of_nu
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
  · -- Direction 1 (`eval K (.nu p ψ) ⊆ S_ν`): for any postfixpoint `S'`, build a memoryless
    -- winning strategy in `Gφ` from `(⟨φ⟩, s)` for every `s ∈ S'`.
    rw [MuFormula.eval_nu, Set.sUnion_subset_iff]
    intro S' hS'
    change S' ⊆ MuFormula.eval (K.updateLabel p S') ψ at hS'
    let Gψ := (encodeFormula ψ).acceptanceGame (K.updateLabel p S')
    have hψ_bdd : ∀ v, Gψ.priority v ≤ ψ.alternationDepth :=
      fun v => encodeFormula_priority_bdd ψ v.1
    obtain ⟨U₀, U₁, hUunion, _, hmψ_win, hmψ₁_win⟩ := parityGame_positional_determinacy Gψ hψ_bdd
    have hU₀_iff : ∀ v, v ∈ U₀ ↔ PlayerWinsOn Gψ.toGame .zero {v} :=
      mem_W₀_iff_playerWinsOn Gψ hUunion hmψ_win hmψ₁_win
    obtain ⟨mψ, hmψW⟩ := hmψ_win
    have hS'_in_U₀ : ∀ t ∈ S', (⟨ψ, MuFormula.self_mem_subformulas ψ⟩, t) ∈ U₀ := fun t ht =>
      (hU₀_iff _).mpr ((ih (K.updateLabel p S') t).mp (hS' ht))
    let m : MemorylessStrategy (SubformulaState φ × S) := fun v =>
      if v.1.1 = φ then some (⟨ψ, hψ⟩, v.2)
      else if v.1.1 = .var p then some (⟨φ, MuFormula.self_mem_subformulas φ⟩, v.2)
      else if h : v.1.1 ∈ ψ.subformulas then (mψ (⟨v.1.1, h⟩, v.2)).map embV
      else none
    have hseg_Gψ : ∀ (l : List (SubformulaState φ × S)) (t : S),
        (hne : l ≠ []) →
        l.head hne = (⟨ψ, hψ⟩, t) →
        (∀ i (hi : i < l.length - 1), (l[i]'(by omega)).1.1 ≠ φ ∧ (l[i]'(by omega)).1.1 ≠ .var p) →
        (∀ i (hi : i + 1 < l.length), Gφ.arena.edge (l[i]'(by omega)) (l[i + 1]'hi)) →
        (∀ i (hi : i + 1 < l.length), Gφ.arena.owner (l[i]'(by omega)) = .zero →
          m (l[i]'(by omega)) = some (l[i + 1]'hi)) →
        ∃ (lψ : List (SubformulaState ψ × S)),
          l = lψ.map embV ∧
          ∃ (hneψ : lψ ≠ []),
            lψ.head hneψ = (⟨ψ, MuFormula.self_mem_subformulas ψ⟩, t) ∧
            (∀ i (hi : i + 1 < lψ.length), Gψ.arena.edge (lψ[i]'(by omega)) (lψ[i + 1]'hi)) ∧
            (∀ i (hi : i + 1 < lψ.length), Gψ.arena.owner (lψ[i]'(by omega)) = .zero →
              mψ (lψ[i]'(by omega)) = some (lψ[i + 1]'hi)) := by
      intro l t hne hhd hno hstep hconf
      have hall : ∀ i (hi : i < l.length), (l[i]'hi).1.1 ∈ ψ.subformulas := by
        intro i hi
        induction i with
        | zero =>
          rw [← List.head_eq_getElem_zero hne, hhd]; exact MuFormula.self_mem_subformulas ψ
        | succ k ihk =>
          have hk := ihk (by omega)
          have hnek : (l[k]'(by omega)).1.1 ≠ .var p := (hno k (by omega)).2
          obtain ⟨u, hu, _⟩ := hedge_ne_bwd S' (⟨(l[k]'(by omega)).1.1, hk⟩, (l[k]'(by omega)).2)
            (l[k + 1]'hi) hnek (hstep k hi)
          rw [← hu]; exact u.1.2
      let lψ : List (SubformulaState ψ × S) :=
        List.ofFn fun i : Fin l.length => (⟨(l[i.1]'i.2).1.1, hall i.1 i.2⟩, (l[i.1]'i.2).2)
      have hlen : lψ.length = l.length := by simp [lψ]
      have hneψ : lψ ≠ [] := by
        intro h
        exact hne (List.length_eq_zero_iff.mp (hlen.symm.trans (congrArg List.length h)))
      have hmap : l = lψ.map embV := by
        apply List.ext_getElem
        · simp [lψ]
        · intro i hi1 hi2; simp [lψ, embV, emb]
      have hget : ∀ i (hi : i < lψ.length), embV (lψ[i]'hi) = l[i]'(hlen ▸ hi) := by
        intro i hi; simp [lψ, embV, emb]
      refine ⟨lψ, hmap, hneψ, ?_, ?_, ?_⟩
      · apply hemb_inj
        rw [List.head_eq_getElem_zero, hget, ← List.head_eq_getElem_zero hne]; exact hhd
      · intro i hi
        have hnei : (lψ[i]'(by omega)).1.1 ≠ .var p := by
          have := (hno i (by omega)).2; simpa [lψ] using this
        have he := hstep i (hlen ▸ hi)
        rw [← hget i (by omega), ← hget (i + 1) hi] at he
        obtain ⟨u, hu, heu⟩ := hedge_ne_bwd S' _ _ hnei he
        exact (hemb_inj hu) ▸ heu
      · intro i hi hoψ
        have hnei_φ : (l[i]'(by omega)).1.1 ≠ φ := (hno i (by omega)).1
        have hnei_p : (l[i]'(by omega)).1.1 ≠ .var p := (hno i (by omega)).2
        have hoφ : Gφ.arena.owner (l[i]'(by omega)) = .zero := by
          rw [← hget i (by omega)]
          exact (hown_ne S' _ (by simpa [lψ] using hnei_p)).trans hoψ
        have hci := hconf i (hlen ▸ hi) hoφ
        simp only [m, hnei_φ, ↓reduceIte, hnei_p, hall i (by omega), ↓reduceDIte] at hci
        have hli : lψ[i]'(by omega) =
            (⟨(l[i]'(by omega)).1.1, hall i (by omega)⟩, (l[i]'(by omega)).2) := by
          simp [lψ]
        cases hmi : mψ (lψ[i]'(by omega)) with
        | none =>
          have : (mψ (lψ[i]'(by omega))).map embV = some (l[i + 1]'(hlen ▸ hi)) := by
            rw [hli]; exact hci
          simp [hmi] at this
        | some u =>
          have : (mψ (lψ[i]'(by omega))).map embV = some (l[i + 1]'(hlen ▸ hi)) := by
            rw [hli]; exact hci
          simp only [hmi, Option.map_some, Option.some.injEq] at this
          have hu : u = lψ[i + 1]'hi := hemb_inj (this.trans (hget (i + 1) hi).symm)
          rw [hu]
    have hphi_in_S' : ∀ (l : List (SubformulaState φ × S)) (s : S), s ∈ S' →
        (hne : l ≠ []) → l.head hne = (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) →
        (∀ i (hi : i + 1 < l.length), Gφ.arena.edge (l[i]'(by omega)) (l[i + 1]'hi)) →
        (∀ i (hi : i + 1 < l.length), Gφ.arena.owner (l[i]'(by omega)) = .zero →
          m (l[i]'(by omega)) = some (l[i + 1]'hi)) →
        ∀ i (hi : i < l.length), (l[i]'hi).1.1 = φ → (l[i]'hi).2 ∈ S' := by
      intro l s hs hne hhd hstep hconf i hi
      induction i using Nat.strong_induction_on with
      | ind i ihi =>
        intro hiφ
        cases i with
        | zero =>
          rw [← List.head_eq_getElem_zero hne, hhd]; exact hs
        | succ k =>
          let Sidx := (Finset.range (k + 1)).filter fun j =>
            ∃ hj : j < l.length, (l[j]'hj).1.1 = φ
          have h0in : 0 ∈ Sidx := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), by omega, by
              rw [← List.head_eq_getElem_zero hne, hhd]⟩
          let j₀ := Sidx.max' ⟨0, h0in⟩
          have hj₀_mem := Finset.mem_filter.mp (Finset.max'_mem Sidx ⟨0, h0in⟩)
          have hj₀_le : j₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem.1)
          have hj₀_lt : j₀ < l.length := hj₀_mem.2.choose
          have hj₀_φ : (l[j₀]'hj₀_lt).1.1 = φ := hj₀_mem.2.choose_spec
          have hj₀_max : ∀ r (hr1 : j₀ < r) (hr2 : r ≤ k), (l[r]'(by omega)).1.1 ≠ φ := by
            intro r hr1 hr2 hrφ
            have hrin : r ∈ Sidx := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), by omega, hrφ⟩
            have := Finset.le_max' Sidx r hrin; omega
          have htS' : (l[j₀]'hj₀_lt).2 ∈ S' := ihi j₀ (by omega) (by omega) hj₀_φ
          have hj₀1 : l[j₀ + 1]'(by omega) = (⟨ψ, hψ⟩, (l[j₀]'hj₀_lt).2) := by
            have hown0 : Gφ.arena.owner (l[j₀]'hj₀_lt) = .zero := by
              rcases hlj : l[j₀]'hj₀_lt with ⟨⟨θ, hθ⟩, t⟩
              simp only [hlj] at hj₀_φ; subst hj₀_φ; rfl
            have hc := hconf j₀ (by omega) hown0
            simp only [m, hj₀_φ, ↓reduceIte, Option.some.injEq] at hc
            exact hc.symm
          have hj₀1_le : j₀ + 1 ≤ k := by
            by_contra hgt
            have heq : j₀ + 1 = k + 1 := by omega
            have h1 : (l[j₀ + 1]'(by omega)).1.1 = ψ := by rw [hj₀1]
            have h2 : (l[j₀ + 1]'(by omega)).1.1 = φ := by simpa [heq] using hiφ
            have hsz := congrArg MuFormula.size (h1.symm.trans h2)
            simp [φ] at hsz
          have hlk_vp : (l[k]'(by omega)).1.1 = .var p ∧ (l[k]'(by omega)).2 = (l[k + 1]'hi).2 := by
            have he := hstep k hi
            have hlk_ne_φ : (l[k]'(by omega)).1.1 ≠ φ := hj₀_max k (by omega) le_rfl
            have hlk_mem_ψ : (l[k]'(by omega)).1.1 ∈ ψ.subformulas := by
              have hmem := (l[k]'(by omega)).1.2
              simp only [φ, MuFormula.subformulas_nu, Finset.mem_insert] at hmem
              exact hmem.resolve_left hlk_ne_φ
            by_cases hvp : (l[k]'(by omega)).1.1 = .var p
            · have hed := ((hvarp_Gφ_edge (l[k]'(by omega)).1 (l[k]'(by omega)).2 hvp).2 _).mp he
              exact ⟨hvp, (congrArg Prod.snd hed).symm⟩
            · obtain ⟨u, hu, _⟩ := hedge_ne_bwd S'
                (⟨(l[k]'(by omega)).1.1, hlk_mem_ψ⟩, (l[k]'(by omega)).2) (l[k + 1]'hi) hvp he
              have hφ_in_ψ : φ ∈ ψ.subformulas := by
                have := congrArg (fun x => x.1.1) hu
                rw [hiφ] at this; exact this ▸ u.1.2
              have hsz := MuFormula.size_le_of_mem_subformulas hφ_in_ψ
              simp [φ] at hsz
          have hno_mid : ∀ r (hr1 : j₀ + 1 ≤ r) (hr2 : r < k),
              (l[r]'(by omega)).1.1 ≠ φ ∧ (l[r]'(by omega)).1.1 ≠ .var p := by
            intro r hr1 hr2
            refine ⟨hj₀_max r (by omega) (by omega), fun hvp => ?_⟩
            have he := hstep r (by omega)
            have hed := ((hvarp_Gφ_edge (l[r]'(by omega)).1 (l[r]'(by omega)).2 hvp).2 _).mp he
            exact hj₀_max (r + 1) (by omega) (by omega) (by rw [hed])
          let sub := (l.take (k + 1)).drop (j₀ + 1)
          have hsub_len : sub.length = k - j₀ := by simp [sub]; omega
          have hsub_ne : sub ≠ [] := by
            intro h
            have h0 : k - j₀ = 0 := hsub_len.symm.trans (congrArg List.length h)
            omega
          have hsub_get : ∀ r (hr : r < sub.length), sub[r]'hr = l[j₀ + 1 + r]'(by omega) := by
            intro r hr; simp [sub]
          obtain ⟨lψ, hmap, hneψ, hhdψ, hstepψ, hconfψ⟩ := hseg_Gψ sub (l[j₀]'hj₀_lt).2
            hsub_ne (by rw [List.head_eq_getElem_zero, hsub_get]; simpa using hj₀1)
            (fun r hr => by rw [hsub_get]; exact hno_mid (j₀ + 1 + r) (by omega) (by omega))
            (fun r hr => by
              rw [hsub_get r (by omega), hsub_get (r + 1) hr]
              have hstep' := hstep (j₀ + 1 + r) (by omega)
              simpa only [Nat.add_assoc] using hstep')
            (fun r hr ho => by
              rw [hsub_get r (by omega)] at ho
              rw [hsub_get r (by omega), hsub_get (r + 1) hr]
              have hconf' := hconf (j₀ + 1 + r) (by omega) ho
              simpa only [Nat.add_assoc] using hconf')
          have hgl_sub : sub.getLast hsub_ne = l[k]'(by omega) := by
            rw [List.getLast_eq_getElem, hsub_get]; congr 1; omega
          have hgl_lψ : embV (lψ.getLast hneψ) = l[k]'(by omega) := by
            rw [← hgl_sub]
            simp [hmap]
          have hgl_vp : (lψ.getLast hneψ).1.1 = .var p :=
            (congrArg (fun x => x.1.1) hgl_lψ).trans hlk_vp.1
          let πψ : Play Gψ.toGame.arena := Play.finite lψ hneψ hstepψ
            (hvarp_Gψ_dead S' (lψ.getLast hneψ).1 (lψ.getLast hneψ).2 hgl_vp)
          have hwinψ := hmψW.2 πψ (by change lψ.head hneψ ∈ U₀; rw [hhdψ]; exact hS'_in_U₀ _ htS')
            hconfψ
          have hown1 : Gψ.arena.owner (lψ.getLast hneψ) = .one := hwinψ
          have hgl_s : (lψ.getLast hneψ).2 ∈ S' :=
            (hvarp_Gψ_own S' (lψ.getLast hneψ).1 (lψ.getLast hneψ).2 hgl_vp).mp hown1
          exact ((congrArg Prod.snd hgl_lψ).trans hlk_vp.2) ▸ hgl_s
    intro s hs
    change PlayerWinsOn Gφ.toGame .zero {(⟨φ, MuFormula.self_mem_subformulas φ⟩, s)}
    refine playerWinsOn_of_memoryless ⟨m, ?_, ?_⟩
    · intro hist v hp ho hnd
      by_cases hvφ : v.1.1 = φ
      · refine ⟨(⟨ψ, hψ⟩, v.2), by simp [MemorylessStrategy.toStrategy_apply, m, hvφ], ?_⟩
        rcases v with ⟨⟨θ, hθ⟩, t⟩
        simp only at hvφ; subst hvφ; exact ⟨rfl, rfl⟩
      · by_cases hvp : v.1.1 = .var p
        · refine ⟨(⟨φ, MuFormula.self_mem_subformulas φ⟩, v.2),
            by simp only [MemorylessStrategy.toStrategy_apply, m, hvp, φ, reduceCtorEq, ↓reduceIte],
            ((hvarp_Gφ_edge v.1 v.2 hvp).2 _).mpr rfl⟩
        · have hvψ : v.1.1 ∈ ψ.subformulas := by
            have hmem := v.1.2
            simp only [φ, MuFormula.subformulas_nu, Finset.mem_insert] at hmem
            exact hmem.resolve_left hvφ
          let l := hist ++ [v]
          have hl_ne : l ≠ [] := by simp [l]
          have hl_hd : l.head hl_ne = (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) := by
            rw [List.head_eq_getElem_zero]; exact hp.1
          let Sidx := (Finset.range l.length).filter fun j =>
            ∃ hj : j < l.length, (l[j]'hj).1.1 = φ
          have h0in : 0 ∈ Sidx := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (List.length_pos_of_ne_nil hl_ne),
              List.length_pos_of_ne_nil hl_ne, congrArg (fun x => x.1.1) hp.1⟩
          let j₀ := Sidx.max' ⟨0, h0in⟩
          have hj₀_mem := Finset.mem_filter.mp (Finset.max'_mem Sidx ⟨0, h0in⟩)
          have hj₀_lt : j₀ < l.length := hj₀_mem.2.choose
          have hj₀_φ : (l[j₀]'hj₀_lt).1.1 = φ := hj₀_mem.2.choose_spec
          have hj₀_lt_last : j₀ < hist.length := by
            by_contra hge
            have hjeq : j₀ = hist.length := by simp [l] at hj₀_lt; omega
            have : l[j₀]'hj₀_lt = v := by simp [l, hjeq]
            rw [this] at hj₀_φ; exact hvφ hj₀_φ
          have hj₀_max : ∀ r (hr : r < l.length), j₀ < r → (l[r]'hr).1.1 ≠ φ := by
            intro r hr hgt hrφ
            have hrin : r ∈ Sidx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hr, hrφ⟩
            have := Finset.le_max' Sidx r hrin; omega
          have htS' : (l[j₀]'hj₀_lt).2 ∈ S' :=
            hphi_in_S' l s hs hl_ne hl_hd hp.2.1 hp.2.2 j₀ hj₀_lt hj₀_φ
          have hj₀1 : l[j₀ + 1]'(by simp [l]; omega) = (⟨ψ, hψ⟩, (l[j₀]'hj₀_lt).2) := by
            have hown0 : Gφ.arena.owner (l[j₀]'hj₀_lt) = .zero := by
              rcases hlj : l[j₀]'hj₀_lt with ⟨⟨θ, hθ⟩, t⟩
              simp only [hlj] at hj₀_φ; subst hj₀_φ; rfl
            have hc := hp.2.2 j₀ (by change j₀ + 1 < l.length; simp [l]; omega) hown0
            change m (l[j₀]'hj₀_lt) = some (l[j₀ + 1]'(by simp [l]; omega)) at hc
            simp only [m, hj₀_φ, ↓reduceIte, Option.some.injEq] at hc
            exact hc.symm
          let sub := l.drop (j₀ + 1)
          have hsub_len : sub.length = l.length - (j₀ + 1) := by simp [sub]
          have hsub_ne : sub ≠ [] := by
            intro h
            have h0 : l.length - (j₀ + 1) = 0 := hsub_len.symm.trans (congrArg List.length h)
            simp [l] at h0; omega
          have hsub_get : ∀ r (hr : r < sub.length), sub[r]'hr = l[j₀ + 1 + r]'(by omega) := by
            intro r hr; simp [sub]
          have hno_sub : ∀ r (hr : r < sub.length - 1),
              (sub[r]'(by omega)).1.1 ≠ φ ∧ (sub[r]'(by omega)).1.1 ≠ .var p := by
            intro r hr
            rw [hsub_get]
            refine ⟨hj₀_max _ (by omega) (by omega), fun hvp' => ?_⟩
            have he := hp.2.1 (j₀ + 1 + r) (by change j₀ + 1 + r + 1 < l.length; omega)
            have hed := ((hvarp_Gφ_edge _ _ hvp').2 _).mp he
            exact hj₀_max (j₀ + 1 + r + 1) (by omega) (by omega) (by rw [hed])
          obtain ⟨lψ, hmap, hneψ, hhdψ, hstepψ, hconfψ⟩ := hseg_Gψ sub (l[j₀]'hj₀_lt).2
            hsub_ne (by rw [List.head_eq_getElem_zero, hsub_get]; simpa using hj₀1) hno_sub
            (fun r hr => by
              rw [hsub_get r (by omega), hsub_get (r + 1) hr]
              have hstep' := hp.2.1 (j₀ + 1 + r) (by change j₀ + 1 + r + 1 < l.length; omega)
              simpa only [Nat.add_assoc, ParityGame.toGame_arena, l] using hstep')
            (fun r hr ho' => by
              rw [hsub_get r (by omega)] at ho'
              rw [hsub_get r (by omega), hsub_get (r + 1) hr]
              have hconf' := hp.2.2 (j₀ + 1 + r) (by change j₀ + 1 + r + 1 < l.length; omega) ho'
              simpa only [Nat.add_assoc, MemorylessStrategy.toStrategy_apply, l] using hconf')
          have hgl_sub : sub.getLast hsub_ne = v := by
            rw [List.getLast_eq_getElem, hsub_get]
            have : j₀ + 1 + (sub.length - 1) = hist.length := by simp [l, hsub_len]; omega
            simp [l, this]
          have hgl_lψ : embV (lψ.getLast hneψ) = v := by
            rw [← hgl_sub]
            have h1 : (lψ.map embV).getLast (by simpa [← hmap] using hsub_ne) =
                embV (lψ.getLast hneψ) := List.getLast_map _
            simp [hmap]
          have hvψ_eq : lψ.getLast hneψ = (⟨v.1.1, hvψ⟩, v.2) := hemb_inj hgl_lψ
          have hpψ : IsConformPrefix Gψ.toGame.arena .zero mψ.toStrategy U₀
              lψ.dropLast (lψ.getLast hneψ) := by
            have hcat := List.dropLast_append_getLast hneψ
            refine ⟨?_, ?_, ?_⟩
            · simp only [hcat]; rw [← List.head_eq_getElem_zero hneψ, hhdψ]; exact hS'_in_U₀ _ htS'
            · intro r hr; simp only [hcat] at hr ⊢; exact hstepψ r hr
            · intro r hr ho'; simp only [hcat] at hr ho' ⊢; exact hconfψ r hr ho'
          have hoψ : Gψ.toGame.arena.owner (lψ.getLast hneψ) = .zero :=
            (hown_ne S' _ (by rw [hvψ_eq]; exact hvp)).symm.trans (hgl_lψ.symm ▸ ho)
          have hndψ : ¬ Gψ.toGame.arena.IsDeadEnd (lψ.getLast hneψ) := by
            intro hd; apply hnd; intro w hw
            obtain ⟨u, _, hu⟩ := hedge_ne_bwd S' _ w (by rw [hvψ_eq]; exact hvp) (hgl_lψ ▸ hw)
            exact hd u hu
          obtain ⟨u, hmu, heu⟩ := hmψW.1 lψ.dropLast (lψ.getLast hneψ) hpψ hoψ hndψ
          refine ⟨embV u, ?_, hgl_lψ ▸ hedge_ne_fwd S' _ u (by rw [hvψ_eq]; exact hvp) heu⟩
          simp only [MemorylessStrategy.toStrategy_apply, m, hvφ, ↓reduceIte, hvp, hvψ, ↓reduceDIte]
          change mψ (lψ.getLast hneψ) = some u at hmu
          rw [← hvψ_eq, hmu]; rfl
    · intro π hst hc
      cases π with
      | finite verts hne hstep hdead =>
        have hhd : verts.head hne = (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) := hst
        let Sidx := (Finset.range verts.length).filter fun j =>
          ∃ hj : j < verts.length, (verts[j]'hj).1.1 = φ
        have h0in : 0 ∈ Sidx := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (List.length_pos_of_ne_nil hne), List.length_pos_of_ne_nil hne, by
            rw [← List.head_eq_getElem_zero hne, hhd]⟩
        let j₀ := Sidx.max' ⟨0, h0in⟩
        have hj₀_mem := Finset.mem_filter.mp (Finset.max'_mem Sidx ⟨0, h0in⟩)
        have hj₀_lt : j₀ < verts.length := hj₀_mem.2.choose
        have hj₀_φ : (verts[j₀]'hj₀_lt).1.1 = φ := hj₀_mem.2.choose_spec
        have hj₀_ne_last : j₀ + 1 < verts.length := by
          by_contra hge
          have heq : j₀ = verts.length - 1 := by omega
          have hgl : verts.getLast hne = verts[j₀]'hj₀_lt := by
            rw [List.getLast_eq_getElem]; congr 1; exact heq.symm
          rcases hvj : verts[j₀]'hj₀_lt with ⟨⟨θ, hθ⟩, t⟩
          simp only [hvj] at hj₀_φ; subst hj₀_φ
          exact hdead (⟨ψ, hψ⟩, t) (by rw [hgl, hvj]; exact ⟨rfl, rfl⟩)
        have hj₀_max : ∀ r (hr : r < verts.length), j₀ < r → (verts[r]'hr).1.1 ≠ φ := by
          intro r hr hgt hrφ
          have hrin : r ∈ Sidx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hr, hrφ⟩
          have := Finset.le_max' Sidx r hrin; omega
        have htS' : (verts[j₀]'hj₀_lt).2 ∈ S' :=
          hphi_in_S' verts s hs hne hhd hstep hc j₀ hj₀_lt hj₀_φ
        have hj₀1 : verts[j₀ + 1]'hj₀_ne_last = (⟨ψ, hψ⟩, (verts[j₀]'hj₀_lt).2) := by
          have hown0 : Gφ.arena.owner (verts[j₀]'hj₀_lt) = .zero := by
            rcases hlj : verts[j₀]'hj₀_lt with ⟨⟨θ, hθ⟩, t⟩
            simp only [hlj] at hj₀_φ; subst hj₀_φ; rfl
          have hc0 := hc j₀ hj₀_ne_last hown0
          simp only [MemorylessStrategy.toStrategy_apply, m, hj₀_φ, ↓reduceIte,
            Option.some.injEq] at hc0
          exact hc0.symm
        let sub := verts.drop (j₀ + 1)
        have hsub_ne : sub ≠ [] := by
          intro h
          have h0 : verts.length - (j₀ + 1) = 0 := by
            have := congrArg List.length h; simpa [sub] using this
          omega
        have hsub_get : ∀ r (hr : r < sub.length),
            sub[r]'hr = verts[j₀ + 1 + r]'(by simp [sub] at hr; omega) := by
          intro r hr; simp [sub]
        have hno_sub : ∀ r (hr : r < sub.length - 1),
            (sub[r]'(by omega)).1.1 ≠ φ ∧ (sub[r]'(by omega)).1.1 ≠ .var p := by
          intro r hr
          rw [hsub_get]
          refine ⟨hj₀_max _ (by simp [sub] at hr; omega) (by omega), fun hvp' => ?_⟩
          have he := hstep (j₀ + 1 + r) (by simp [sub] at hr; omega)
          have hed := ((hvarp_Gφ_edge _ _ hvp').2 _).mp he
          exact hj₀_max (j₀ + 1 + r + 1) (by simp [sub] at hr; omega) (by omega) (by rw [hed])
        obtain ⟨lψ, hmap, hneψ, hhdψ, hstepψ, hconfψ⟩ := hseg_Gψ sub (verts[j₀]'hj₀_lt).2
          hsub_ne (by rw [List.head_eq_getElem_zero, hsub_get]; simpa using hj₀1) hno_sub
          (fun r hr => by
            rw [hsub_get r (by omega), hsub_get (r + 1) hr]
            have hstep' := hstep (j₀ + 1 + r) (by simp [sub] at hr; omega)
            simpa only [Nat.add_assoc, ParityGame.toGame_arena] using hstep')
          (fun r hr ho' => by
            rw [hsub_get r (by omega)] at ho'
            rw [hsub_get r (by omega), hsub_get (r + 1) hr]
            have hconf' := hc (j₀ + 1 + r) (by simp [sub] at hr; omega) ho'
            simpa only [Nat.add_assoc, MemorylessStrategy.toStrategy_apply] using hconf')
        have hgl_lψ : embV (lψ.getLast hneψ) = verts.getLast hne := by
          have h1 : sub.getLast hsub_ne = verts.getLast hne := List.getLast_drop hsub_ne
          rw [← h1]
          simp [hmap]
        have hgl_ne_vp : (lψ.getLast hneψ).1.1 ≠ .var p := by
          intro hvp
          have hgl_vp : (verts.getLast hne).1.1 = .var p := by rw [← hgl_lψ]; exact hvp
          exact hdead _ (((hvarp_Gφ_edge _ _ hgl_vp).2 _).mpr rfl)
        let πψ : Play Gψ.toGame.arena := Play.finite lψ hneψ hstepψ (fun u hu =>
          hdead (embV u) (hgl_lψ ▸ hedge_ne_fwd S' _ u hgl_ne_vp hu))
        have hwinψ := hmψW.2 πψ (by change lψ.head hneψ ∈ U₀; rw [hhdψ]; exact hS'_in_U₀ _ htS')
          hconfψ
        change Gφ.arena.owner (verts.getLast hne) = .one
        rw [← hgl_lψ, hown_ne S' _ hgl_ne_vp]; exact hwinψ
      | infinite seq hstep =>
        by_cases hfreq : ∃ᶠ i in atTop, (seq i).1.1 = φ
        · have hreach_all : ∀ i, Relation.ReflTransGen (encodeFormula φ).transEdge (seq i).1
              ⟨φ, MuFormula.self_mem_subformulas φ⟩ := by
            intro i
            obtain ⟨j, hij, hjφ⟩ := Filter.frequently_atTop.mp hfreq i
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
            have hwalk : ∀ k, Relation.ReflTransGen (encodeFormula φ).transEdge (seq i).1
                (seq (i + k)).1 := by
              intro k
              induction k with
              | zero => exact .refl
              | succ r ihr =>
                refine ihr.tail ?_
                have he := hstep (i + r)
                change (encodeFormula φ).acceptanceEdge K (seq (i + r)) (seq (i + r + 1)) at he
                rcases (encodeFormula_acceptanceEdge_iff φ K _ _ _ _).mp he with
                  ⟨_, hm, _⟩ | ⟨_, hm, _⟩
                · exact hm
                · exact hm
            have hgoal := hwalk d
            have hstj : (seq (i + d)).1 = ⟨φ, MuFormula.self_mem_subformulas φ⟩ := Subtype.ext hjφ
            rwa [hstj] at hgoal
          have hprio_le : ∀ i, Gφ.priority (seq i) ≤ formulaPriority φ := fun i =>
            formulaPriority_le_of_reaches_nu hnf (seq i).1 (hreach_all i)
          have hfreq_p : ∃ᶠ i in atTop, Gφ.priority (seq i) = formulaPriority φ :=
            hfreq.mono fun i hi => by
              change formulaPriority (seq i).1.1 = formulaPriority φ; rw [hi]
          exact (mem_maxParityWin_iff_of_bdd hφ_bdd seq).mpr
            ⟨formulaPriority φ, even_formulaPriority_nu p ψ, hfreq_p,
              Filter.Eventually.of_forall hprio_le⟩
        · rw [Filter.not_frequently, Filter.eventually_atTop] at hfreq
          obtain ⟨M, hM⟩ := hfreq
          let Sidx := (Finset.range (M + 1)).filter fun j => (seq j).1.1 = φ
          have h0in : 0 ∈ Sidx := by
            simp only [Sidx, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and]
            exact congrArg (fun x => x.1.1) hst
          let j₀ := Sidx.max' ⟨0, h0in⟩
          have hj₀_mem := Finset.max'_mem Sidx ⟨0, h0in⟩
          simp only [Sidx, Finset.mem_filter, Finset.mem_range] at hj₀_mem
          have hj₀_φ : (seq j₀).1.1 = φ := hj₀_mem.2
          have hj₀_last : ∀ r > j₀, (seq r).1.1 ≠ φ := by
            intro r hr hrφ
            by_cases hle : r ≤ M
            · have hrin : r ∈ Sidx :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrφ⟩
              have := Finset.le_max' Sidx r hrin; omega
            · exact hM r (by omega) hrφ
          have htS' : (seq j₀).2 ∈ S' := by
            have hne_tk : seq.take (j₀ + 1) ≠ [] := by
              intro h; have := congrArg List.length h; simp at this
            have := hphi_in_S' (seq.take (j₀ + 1)) s hs hne_tk
              (by rw [List.head_eq_getElem_zero, take_getElem_eq]; exact hst)
              (fun i hi => by
                simp only [ωSequence.length_take] at hi
                rw [take_getElem_eq, take_getElem_eq]; exact hstep i)
              (fun i hi ho => by
                simp only [ωSequence.length_take] at hi
                rw [take_getElem_eq] at ho
                rw [take_getElem_eq, take_getElem_eq]; exact hc i ho)
              j₀ (by simp)
              (by rw [take_getElem_eq]; exact hj₀_φ)
            simpa [take_getElem_eq] using this
          have hj₀1 : seq (j₀ + 1) = (⟨ψ, hψ⟩, (seq j₀).2) := by
            have hown0 : Gφ.arena.owner (seq j₀) = .zero := by
              rcases hlj : seq j₀ with ⟨⟨θ, hθ⟩, t⟩
              simp only [hlj] at hj₀_φ; subst hj₀_φ; rfl
            have hc0 := hc j₀ hown0
            simp only [MemorylessStrategy.toStrategy_apply, m, hj₀_φ, ↓reduceIte,
              Option.some.injEq] at hc0
            exact hc0.symm
          have hno_tail : ∀ k, (seq (k + (j₀ + 1))).1.1 ≠ φ ∧
            (seq (k + (j₀ + 1))).1.1 ≠ .var p := by
            intro k
            refine ⟨hj₀_last _ (by omega), fun hvp => ?_⟩
            have he := hstep (k + (j₀ + 1))
            have hed := ((hvarp_Gφ_edge _ _ hvp).2 _).mp he
            exact hj₀_last (k + (j₀ + 1) + 1) (by omega) (by rw [hed])
          have hall_tail : ∀ k, (seq (k + (j₀ + 1))).1.1 ∈ ψ.subformulas := by
            intro k
            have hmem := (seq (k + (j₀ + 1))).1.2
            simp only [φ, MuFormula.subformulas_nu, Finset.mem_insert] at hmem
            exact hmem.resolve_left (hno_tail k).1
          let seqψ : ωSequence (SubformulaState ψ × S) :=
            ⟨fun k => (⟨(seq (k + (j₀ + 1))).1.1, hall_tail k⟩, (seq (k + (j₀ + 1))).2)⟩
          have hval : ∀ k, embV (seqψ k) = seq (k + (j₀ + 1)) := fun _ => rfl
          let πψ : Play Gψ.toGame.arena := Play.infinite seqψ (fun k => by
            have he := hstep (k + (j₀ + 1))
            have h1 : k + 1 + (j₀ + 1) = k + (j₀ + 1) + 1 := by omega
            rw [← h1, ← hval k, ← hval (k + 1)] at he
            obtain ⟨u, hu, heu⟩ := hedge_ne_bwd S' _ _ (hno_tail k).2 he
            exact (hemb_inj hu) ▸ heu)
          have hstψ : πψ.start ∈ U₀ := by
            have h0 : seqψ 0 = (⟨ψ, MuFormula.self_mem_subformulas ψ⟩, (seq j₀).2) := by
              apply hemb_inj; rw [hval 0, Nat.zero_add]; exact hj₀1
            change seqψ 0 ∈ U₀; rw [h0]; exact hS'_in_U₀ _ htS'
          have hcψ : IsConformPlay Gψ.toGame.arena .zero mψ.toStrategy πψ := fun k hoψ => by
            have hoφ : Gφ.toGame.arena.owner (seq (k + (j₀ + 1))) = .zero := by
              rw [← hval k]; exact (hown_ne S' _ (hno_tail k).2).trans hoψ
            have hck := hc (k + (j₀ + 1)) hoφ
            have h1 : k + 1 + (j₀ + 1) = k + (j₀ + 1) + 1 := by omega
            simp only [MemorylessStrategy.toStrategy_apply, m, (hno_tail k).1, ↓reduceIte,
              (hno_tail k).2, hall_tail k, ↓reduceDIte] at hck
            cases hmk : mψ (seqψ k) with
            | none =>
              have : (mψ (seqψ k)).map embV = some (seq (k + (j₀ + 1) + 1)) := hck
              simp [hmk] at this
            | some u =>
              have : (mψ (seqψ k)).map embV = some (seq (k + (j₀ + 1) + 1)) := hck
              simp only [hmk, Option.map_some, Option.some.injEq] at this
              have hu : u = seqψ (k + 1) := hemb_inj (by rw [hval, h1]; exact this)
              change mψ (seqψ k) = some (seqψ (k + 1))
              rw [hmk, hu]
          have hwinψ := hmψW.2 πψ hstψ hcψ
          have hmap : seqψ.map Gψ.priority = (seq.drop (j₀ + 1)).map Gφ.priority :=
            DFunLike.ext _ _ fun _ => rfl
          have hwinψ' : seqψ ∈ MaxParityWin Gψ.priority := hwinψ
          change seq ∈ MaxParityWin Gφ.priority
          rw [← maxParityWin_drop_iff Gφ.priority seq (j₀ + 1)]
          simpa only [mem_maxParityWin_iff, ← hmap] using hwinψ'
  · -- Direction 2 (`S_ν ⊆ eval K (.nu p ψ)`): show `S_ν ⊆ eval (K[p ↦ S_ν]) ψ`.
    rw [MuFormula.eval_nu]
    refine Set.subset_sUnion_of_mem ?_
    change S_ν ⊆ MuFormula.eval (K.updateLabel p S_ν) ψ
    obtain ⟨W₀, W₁, hunion, _, hm₀_win, hm₁_win⟩ := parityGame_positional_determinacy Gφ hφ_bdd
    have hW₀_iff : ∀ v, v ∈ W₀ ↔ PlayerWinsOn Gφ.toGame .zero {v} :=
      mem_W₀_iff_playerWinsOn Gφ hunion hm₀_win hm₁_win
    obtain ⟨m₀, hm₀W⟩ := hm₀_win
    intro s hs
    rw [ih (K.updateLabel p S_ν) s]
    let Gψ := (encodeFormula ψ).acceptanceGame (K.updateLabel p S_ν)
    let mψ : MemorylessStrategy (SubformulaState ψ × S) := fun v =>
      if v.1.1 = .var p then none
      else match m₀ (embV v) with
      | none => none
      | some w => if h : w.1.1 ∈ ψ.subformulas then some (⟨w.1.1, h⟩, w.2) else none
    have hv₀W₀ : (⟨φ, MuFormula.self_mem_subformulas φ⟩, s) ∈ W₀ := (hW₀_iff _).mpr hs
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
        exact hvarp_Gψ_dead S_ν (hist[i]'hi).1 (hist[i]'hi).2 hvp _ he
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
          exact hedge_ne_fwd S_ν _ _ hnek (hp.2.1 k hk)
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
            (hown_ne S_ν _ hnek).symm.trans ho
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
    refine playerWinsOn_of_memoryless ⟨mψ, ?_, ?_⟩
    · intro hist v hp ho hnd
      have hnev : v.1.1 ≠ .var p := fun hvp => hnd (hvarp_Gψ_dead S_ν v.1 v.2 hvp)
      have hpφ := hlift_pre hist v hp
      have hoφ : Gφ.toGame.arena.owner (embV v) = .zero := (hown_ne S_ν v hnev).trans ho
      have hndφ : ¬ Gφ.toGame.arena.IsDeadEnd (embV v) := fun hd =>
        hnd fun u hu => hd (embV u) (hedge_ne_fwd S_ν v u hnev hu)
      obtain ⟨w, hmw, hew⟩ := hm₀W.1 _ _ hpφ hoφ hndφ
      obtain ⟨u, rfl, heu⟩ := hedge_ne_bwd S_ν v w hnev hew
      refine ⟨u, ?_, heu⟩
      change m₀ (embV v) = some (embV u) at hmw
      change (if v.1.1 = .var p then none
        else match m₀ (embV v) with
        | none => none
        | some w => if h : w.1.1 ∈ ψ.subformulas then some (⟨w.1.1, h⟩, w.2) else none) = some u
      simp only [hnev, ↓reduceIte, hmw, embV, emb, u.1.2, ↓reduceDIte]
    · intro π hst hc
      cases π with
      | finite verts hne hstep hdead =>
        let initV := verts.dropLast
        let lastV := verts.getLast hne
        have hcatV : initV ++ [lastV] = verts := List.dropLast_append_getLast hne
        have hpV : IsConformPrefix Gψ.toGame.arena .zero mψ.toStrategy
            {(⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s)} initV lastV := by
          refine ⟨?_, ?_, ?_⟩
          · simp only [hcatV]; rw [← List.head_eq_getElem_zero hne]; exact hst
          · intro i hi; simp only [hcatV] at hi ⊢; exact hstep i hi
          · intro i hi ho; simp only [hcatV] at hi ho ⊢; exact hc i hi ho
        have hpφ := hlift_pre initV lastV hpV
        by_cases hvp : lastV.1.1 = .var p
        · have hvarp_edge := hvarp_Gφ_edge (embV lastV).1 (embV lastV).2 hvp
          obtain ⟨w, hmw, hew⟩ := hm₀W.1 _ _ hpφ hvarp_edge.1
            (fun hd => hd _ ((hvarp_edge.2 _).mpr rfl))
          rw [(hvarp_edge.2 w).mp hew] at hmw
          let seg := ((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) :: initV.map embV) ++ [embV lastV]
          have hseg_ne : seg ≠ [] := by simp [seg]
          have htSν : lastV.2 ∈ S_ν := by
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
                have h1 : (seg ++ [(⟨φ, MuFormula.self_mem_subformulas φ⟩,
                  lastV.2)])[i]'(by omega) =
                    embV lastV := by
                  rw [List.getElem_append_left hilt']
                  simp only [hieq]
                  rw [← List.getLast_eq_getElem hseg_ne]
                  simp [seg]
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
                have h1 : (seg ++ [(⟨φ, MuFormula.self_mem_subformulas φ⟩,
                  lastV.2)])[i]'(by omega) =
                    embV lastV := by
                  rw [List.getElem_append_left hilt']
                  simp only [hieq]
                  rw [← List.getLast_eq_getElem hseg_ne]
                  simp [seg]
                have h2 : (seg ++ [(⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2)])[i + 1]'hi =
                    (⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2) := by
                  rw [List.getElem_append_right (by omega)]; simp [hlen]
                change m₀ ((seg ++ [(⟨φ, MuFormula.self_mem_subformulas φ⟩,
                  lastV.2)])[i]'(by omega)) =
                  some ((seg ++ [(⟨φ, MuFormula.self_mem_subformulas φ⟩, lastV.2)])[i + 1]'hi)
                rw [h1, h2]; exact hmw
          exact (hvarp_Gψ_own S_ν lastV.1 lastV.2 hvp).mpr htSν
        · have hdeadφ : Gφ.arena.IsDeadEnd (embV lastV) := fun w hw => by
            obtain ⟨u, _, hu⟩ := hedge_ne_bwd S_ν lastV w hvp hw
            exact hdead u hu
          let seg := ((⟨φ, MuFormula.self_mem_subformulas φ⟩, s) :: initV.map embV) ++ [embV lastV]
          let πφ : Play Gφ.toGame.arena := Play.finite seg (by simp [seg]) hpφ.2.1
            (by simpa [seg] using hdeadφ)
          have hwinφ := hm₀W.2 πφ (by simp [πφ, seg, hv₀W₀]) hpφ.2.2
          have hown1 : Gφ.arena.owner (embV lastV) = .one := by
            simpa [πφ, seg] using hwinφ
          rw [hown_ne S_ν lastV hvp] at hown1; exact hown1
      | infinite seq hstep =>
        have hnov : ∀ i, (seq i).1.1 ≠ .var p := fun i hvp =>
          hvarp_Gψ_dead S_ν (seq i).1 (seq i).2 hvp _ (hstep i)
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
            have h0 : seq 0 = (⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s) := hst
            rw [h0]; exact ⟨rfl, rfl⟩
          | succ k =>
            rw [hseqS k, hseqS (k + 1)]; exact hedge_ne_fwd S_ν _ _ (hnov k) (hstep k))
        have hcφ : IsConformPlay Gφ.toGame.arena .zero m₀.toStrategy πφ := fun i ho => by
          cases i with
          | zero =>
            change m₀ (seqφ 0) = some (seqφ 1)
            rw [hseq0, hseqS 0]
            have h0 : seq 0 = (⟨ψ, MuFormula.self_mem_subformulas ψ⟩, s) := hst
            rw [h0]; exact hm₀_init
          | succ k =>
            change Gφ.arena.owner (seqφ (k + 1)) = .zero at ho
            rw [hseqS k, hown_ne S_ν _ (hnov k)] at ho
            have hck := hc k ho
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
        have h1 : seqφ ∈ MaxParityWin Gφ.priority := hwinφ
        rw [← maxParityWin_drop_iff Gφ.priority seqφ 1] at h1
        change seq ∈ MaxParityWin Gψ.priority
        simpa only [mem_maxParityWin_iff, hmap] using h1

end Papers.arxiv_1602_00912
