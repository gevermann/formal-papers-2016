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

public import Papers.arxiv_1602_00912.Defs

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Finset.Max

/-!
# Parity Game Theory, Appendix Lemma 1, and Section 3 Examples

Proves the foundational game-theoretic results of Section 3 and the Appendix of `arXiv:1602.00912`:

## Main results

- `drop_get_eq`, `infOcc_drop`, `infOcc_append`, `maxParityWin_drop_iff`, `maxParityWin_append_iff`:
  prefix-invariance of infinitely occurring colors and max-parity winning.
- `mem_maxParityWin_iff_of_bdd`, `not_mem_maxParityWin_iff_of_bdd`: finite-priority
  characterizations of max-parity winning and losing plays.
- `exists_joint_conformPlay`, `exists_conformPlay_of_isStrategyOn`, `not_both_playerWinsOn`:
  existence of conforming plays and mutual exclusion of winning regions.
- `winningRegion_wins` (`main.tex:271`): each player wins on their entire winning region.
- `residual_winning_strategy`: residual winning strategy after any conforming prefix.
- `memoryless_winning_restrict_subgame` (**Appendix Lemma 1**, `main.tex:744-749`): restricting a
  memoryless winning strategy to the reachable subgame `G ↓ v'` yields a winning strategy.
- `example_box_zero_accepts_all` (`main.tex:280-282`), `example_diamond_one_accepts_none`
  (`main.tex:284-286`), `example_section3_muller_and_parity` (`main.tex:179-190`): Section 3
  examples.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

/-! ### Prefix Invariance and Bounded-Priority Characterization of Max-Parity -/

theorem drop_get_eq {α : Type*} (s : ωSequence α) (k i : ℕ) :
    (s.drop k) i = s (i + k) := by
  rfl

theorem appendωSequence_get_lt {α : Type*} (l : List α) (s : ωSequence α)
    {i : ℕ} (hi : i < l.length) :
    (ωSequence.appendωSequence l s) i = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (by simpa using hi)

theorem appendωSequence_get_ge {α : Type*} (l : List α) (s : ωSequence α)
    {i : ℕ} (hi : l.length ≤ i) :
    (ωSequence.appendωSequence l s) i = s (i - l.length) := by
  induction l generalizing i with
  | nil => simp [ωSequence.appendωSequence]
  | cons a t ih =>
    cases i with
    | zero => simp at hi
    | succ k =>
      have hk : t.length ≤ k := by simpa using hi
      simpa [ωSequence.appendωSequence, ωSequence.cons, Nat.succ_sub_succ] using ih hk

theorem take_getElem_eq {α : Type*} (s : ωSequence α) (n i : ℕ)
    (hi : i < (s.take n).length) : (s.take n)[i]'hi = s i := by
  have h1 : (s.take n)[i]? = some ((s.take n)[i]'hi) := List.getElem?_eq_getElem hi
  have hin : i < n := by simpa [ωSequence.length_take] using hi
  have h2 : (s.take n)[i]? = some (s i) := ωSequence.getElem?_take hin
  exact Option.some.inj (h1.symm.trans h2)

/-- Infinitely occurring elements are invariant under dropping a finite prefix. -/
theorem infOcc_drop {α : Type*} (s : ωSequence α) (k : ℕ) :
    ωSequence.infOcc (s.drop k) = ωSequence.infOcc s := by
  ext x
  simp only [mem_infOcc_iff, Filter.frequently_atTop, drop_get_eq]
  constructor
  · intro h n
    obtain ⟨m, hm, hxm⟩ := h n
    exact ⟨m + k, by omega, hxm⟩
  · intro h n
    obtain ⟨m, hm, hxm⟩ := h (n + k)
    refine ⟨m - k, by omega, ?_⟩
    have : m - k + k = m := by omega
    rwa [this]

/-- Infinitely occurring elements are invariant under prepending a finite list. -/
theorem infOcc_append {α : Type*} (l : List α) (s : ωSequence α) :
    ωSequence.infOcc (ωSequence.appendωSequence l s) = ωSequence.infOcc s := by
  have hdrop : (ωSequence.appendωSequence l s).drop l.length = s := by
    ext i
    rw [drop_get_eq, appendωSequence_get_ge l s (by omega)]
    simp
  rw [← infOcc_drop _ l.length, hdrop]

/-- Dropping a finite prefix preserves `MaxParityWin`. -/
theorem maxParityWin_drop_iff {V : Type*} (χ : V → ℕ) (s : ωSequence V) (k : ℕ) :
    s.drop k ∈ MaxParityWin χ ↔ s ∈ MaxParityWin χ := by
  have hmap : (s.drop k).map χ = (s.map χ).drop k := by
    ext i; rfl
  simp only [mem_maxParityWin_iff, hmap, infOcc_drop]

/-- Prepending a finite list preserves `MaxParityWin`. -/
theorem maxParityWin_append_iff {V : Type*} (χ : V → ℕ) (l : List V) (s : ωSequence V) :
    ωSequence.appendωSequence l s ∈ MaxParityWin χ ↔ s ∈ MaxParityWin χ := by
  have hmap : (ωSequence.appendωSequence l s).map χ =
      ωSequence.appendωSequence (l.map χ) (s.map χ) := by
    ext i
    change χ ((ωSequence.appendωSequence l s) i) =
      (ωSequence.appendωSequence (l.map χ) (s.map χ)) i
    by_cases hi : i < l.length
    · rw [appendωSequence_get_lt l s hi,
        appendωSequence_get_lt (l.map χ) (s.map χ) (by simpa using hi), List.getElem_map]
    · have hge : l.length ≤ i := by omega
      rw [appendωSequence_get_ge l s hge,
        appendωSequence_get_ge (l.map χ) (s.map χ) (by simpa using hge), List.length_map]
      rfl
  simp only [mem_maxParityWin_iff, hmap, infOcc_append]

/-- Every sequence taking values in `≤ d` has a maximum infinitely occurring element. -/
theorem exists_max_infOcc_of_bdd {s : ωSequence ℕ} {d : ℕ} (hbdd : ∀ i, s i ≤ d) :
    ∃ c, c ∈ ωSequence.infOcc s ∧ (∀ x ∈ ωSequence.infOcc s, x ≤ c) ∧
      (∀ᶠ i in atTop, s i ≤ c) := by
  have hfin : (Set.Iic d).Finite := Set.finite_Iic d
  have hsub : ωSequence.infOcc s ⊆ Set.Iic d := by
    intro x hx
    simp only [mem_infOcc_iff, Filter.frequently_atTop] at hx
    obtain ⟨i, _, hi⟩ := hx 0
    exact hi ▸ hbdd i
  have hne : (ωSequence.infOcc s).Nonempty := by
    let sFin : ωSequence (Fin (d + 1)) := ⟨fun i => ⟨s i, Nat.lt_succ_of_le (hbdd i)⟩⟩
    have hfreq : ∃ᶠ k in atTop, sFin k ∈ (Set.univ : Set (Fin (d + 1))) :=
      Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ => trivial)
    obtain ⟨c, _, hc⟩ := ωSequence.frequently_in_finite_type.mp hfreq
    refine ⟨c.1, ?_⟩
    exact hc.mono fun k hk => congrArg Fin.val hk
  have hfinOcc : (ωSequence.infOcc s).Finite := hfin.subset hsub
  obtain ⟨c, hc_mem, hc_max⟩ := hfinOcc.exists_maximal hne
  refine ⟨c, hc_mem, fun x hx => le_of_not_gt fun hgt => ?_, ?_⟩
  · exact not_le_of_gt hgt (hc_max hx (le_of_lt hgt))
  · have hbad : ∀ x ∈ Finset.Iic d, c < x → ∀ᶠ i in atTop, s i ≠ x := by
      intro x _ hgt
      by_contra h
      rw [Filter.not_eventually] at h
      have hx : x ∈ ωSequence.infOcc s := by
        simpa only [mem_infOcc_iff, not_not] using h
      exact not_le_of_gt hgt (hc_max hx (le_of_lt hgt))
    have hall : ∀ᶠ i in atTop, ∀ x ∈ Finset.Iic d, c < x → s i ≠ x := by
      rw [Filter.eventually_all_finset]
      intro x hx
      by_cases hgt : c < x
      · exact (hbad x hx hgt).mono fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hgt
    refine hall.mono fun i hi => le_of_not_gt fun hgt => ?_
    exact hi (s i) (Finset.mem_Iic.mpr (hbdd i)) hgt rfl

/-- Bounded-priority characterization of `MaxParityWin`. -/
theorem mem_maxParityWin_iff_of_bdd {V : Type*} {χ : V → ℕ} {d : ℕ} (hbdd : ∀ v, χ v ≤ d)
    (π : ωSequence V) :
    π ∈ MaxParityWin χ ↔
      ∃ c, Even c ∧ (∃ᶠ i in atTop, χ (π i) = c) ∧ (∀ᶠ i in atTop, χ (π i) ≤ c) := by
  obtain ⟨c, hc_mem, hc_max, hc_ev⟩ := exists_max_infOcc_of_bdd (s := π.map χ) fun i => hbdd (π i)
  have hne : (ωSequence.infOcc (π.map χ)).Nonempty := ⟨c, hc_mem⟩
  have hbddA : BddAbove (ωSequence.infOcc (π.map χ)) := ⟨c, hc_max⟩
  have hsup : sSup (ωSequence.infOcc (π.map χ)) = c :=
    le_antisymm (csSup_le hne hc_max) (le_csSup hbddA hc_mem)
  constructor
  · intro h
    exact ⟨c, hsup ▸ h.2.2, hc_mem, hc_ev⟩
  · rintro ⟨c', heven, hfreq, hev⟩
    have hc'_mem : c' ∈ ωSequence.infOcc (π.map χ) := hfreq
    have hle1 : c' ≤ c := hc_max c' hc'_mem
    have hle2 : c ≤ c' := by
      have hboth : ∃ᶠ i in atTop, χ (π i) = c ∧ χ (π i) ≤ c' :=
        Filter.Frequently.and_eventually hc_mem hev
      obtain ⟨i, hi1, hi2⟩ := hboth.exists
      omega
    have hcc' : c = c' := le_antisymm hle2 hle1
    exact ⟨hne, hbddA, hsup.symm ▸ hcc' ▸ heven⟩

/-- Bounded-priority characterization of losing a max-parity play (complement of `MaxParityWin`). -/
theorem not_mem_maxParityWin_iff_of_bdd {V : Type*} {χ : V → ℕ} {d : ℕ} (hbdd : ∀ v, χ v ≤ d)
    (π : ωSequence V) :
    π ∉ MaxParityWin χ ↔
      ∃ c, Odd c ∧ (∃ᶠ i in atTop, χ (π i) = c) ∧ (∀ᶠ i in atTop, χ (π i) ≤ c) := by
  obtain ⟨c, hc_mem, hc_max, hc_ev⟩ := exists_max_infOcc_of_bdd (s := π.map χ) fun i => hbdd (π i)
  rw [mem_maxParityWin_iff_of_bdd hbdd]
  constructor
  · intro hnot
    refine ⟨c, ?_, hc_mem, hc_ev⟩
    rw [← Nat.not_even_iff_odd]
    intro hev
    exact hnot ⟨c, hev, hc_mem, hc_ev⟩
  · rintro ⟨c₁, hodd, hfreq₁, hev₁⟩ ⟨c₂, heven, hfreq₂, hev₂⟩
    have h12 : c₁ ≤ c₂ := by
      obtain ⟨i, h1, h2⟩ := (Filter.Frequently.and_eventually hfreq₁ hev₂).exists
      omega
    have h21 : c₂ ≤ c₁ := by
      obtain ⟨i, h2, h1⟩ := (Filter.Frequently.and_eventually hfreq₂ hev₁).exists
      omega
    have heq : c₁ = c₂ := le_antisymm h12 h21
    exact (Nat.not_even_iff_odd.mpr hodd) (heq ▸ heven)

/-! ### Prefix Operations, Non-Vacuity, and Mutual Exclusion of Winning Strategies -/

/-- Extending a conforming prefix by one legal step preserves conformance. -/
theorem isConformPrefix_append_one {V : Type*} {A : Arena V} {σ : Player} {f : Strategy V}
    {U : Set V} {hist : List V} {v w : V}
    (hp : IsConformPrefix A σ f U hist v) (hedge : A.edge v w)
    (hmov : A.owner v = σ → f hist v = some w) :
    IsConformPrefix A σ f U (hist ++ [v]) w := by
  obtain ⟨h0, he, hc⟩ := hp
  have hlen : (hist ++ [v]).length = hist.length + 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < (hist ++ [v]).length := by simp
    have hget : ((hist ++ [v]) ++ [w])[0]'(by simp) = (hist ++ [v])[0]'hpos :=
      List.getElem_append_left hpos
    rw [hget]
    exact h0
  · intro i hi
    have hi' : i + 1 < hist.length + 2 := by simpa [List.length_append] using hi
    by_cases hlt : i + 1 < (hist ++ [v]).length
    · have h1 : ((hist ++ [v]) ++ [w])[i]'(by omega) = (hist ++ [v])[i]'(by omega) :=
        List.getElem_append_left (by omega)
      have h2 : ((hist ++ [v]) ++ [w])[i + 1]'hi = (hist ++ [v])[i + 1]'hlt :=
        List.getElem_append_left hlt
      rw [h1, h2]
      exact he i hlt
    · have hieq : i = hist.length := by omega
      subst hieq
      have h1 : ((hist ++ [v]) ++ [w])[hist.length]'(by simp) = v := by
        rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
        simp
      have h2 : ((hist ++ [v]) ++ [w])[hist.length + 1]'(by simp) = w := by
        rw [List.getElem_append_right (by simp)]
        simp [hlen]
      rw [h1, h2]
      exact hedge
  · intro i hi hown
    have hi' : i + 1 < hist.length + 2 := by simpa [List.length_append] using hi
    by_cases hlt : i + 1 < (hist ++ [v]).length
    · have h1 : ((hist ++ [v]) ++ [w])[i]'(by omega) = (hist ++ [v])[i]'(by omega) :=
        List.getElem_append_left (by omega)
      have h2 : ((hist ++ [v]) ++ [w])[i + 1]'hi = (hist ++ [v])[i + 1]'hlt :=
        List.getElem_append_left hlt
      have htake : ((hist ++ [v]) ++ [w]).take i = (hist ++ [v]).take i :=
        List.take_append_of_le_length (by omega)
      rw [h1, h2, htake]
      exact hc i hlt (h1 ▸ hown)
    · have hieq : i = hist.length := by omega
      subst hieq
      have h1 : ((hist ++ [v]) ++ [w])[hist.length]'(by simp) = v := by
        rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
        simp
      have h2 : ((hist ++ [v]) ++ [w])[hist.length + 1]'(by simp) = w := by
        rw [List.getElem_append_right (by simp)]
        simp [hlen]
      have htake : ((hist ++ [v]) ++ [w]).take hist.length = hist := by
        rw [List.append_assoc, List.take_left]
      rw [h1, h2, htake]
      exact hmov (h1 ▸ hown)

/-- Starting a conforming prefix at a single vertex `u ∈ U`. -/
theorem isConformPrefix_nil {V : Type*} {A : Arena V} {σ : Player} {f : Strategy V}
    {U : Set V} {u : V} (hu : u ∈ U) : IsConformPrefix A σ f U [] u := by
  refine ⟨by simpa using hu, ?_, ?_⟩
  · intro i hi; simp at hi
  · intro i hi; simp at hi

/-- Helper constructing a finite prefix of a joint play by `n` steps of `step`. -/
private noncomputable def buildJointPrefix {V : Type*} (A : Arena V)
    (step : List V → V → Option V) (u : V) : ℕ → List V
  | 0 => [u]
  | n + 1 =>
      let l := buildJointPrefix A step u n
      match l.getLast? with
      | none => l
      | some v =>
          match step l.dropLast v with
          | some w => by classical exact if A.edge v w then l ++ [w] else l
          | none => l

/-- Given strategies for both players `σ` and `σ.opp` on `U`, there exists a play starting from any
`u ∈ U` that conforms simultaneously to both strategies. -/
theorem exists_joint_conformPlay {V : Type*} {A : Arena V} {σ : Player}
    {f g : Strategy V} {U : Set V}
    (hf : IsStrategyOn A σ f U) (hg : IsStrategyOn A σ.opp g U) {u : V} (hu : u ∈ U) :
    ∃ π : Play A, π.start = u ∧ IsConformPlay A σ f π ∧ IsConformPlay A σ.opp g π := by
  classical
  let step : List V → V → Option V := fun hist v =>
    if A.owner v = σ then f hist v else g hist v
  let build : ℕ → List V := buildJointPrefix A step u
  have hbuild_zero : build 0 = [u] := rfl
  have hbuild_succ : ∀ n, build (n + 1) =
      match (build n).getLast? with
      | none => build n
      | some v =>
          match step (build n).dropLast v with
          | some w => if A.edge v w then build n ++ [w] else build n
          | none => build n := fun _ => rfl
  have hbuild_ne : ∀ n, build n ≠ [] := by
    intro n
    induction n with
    | zero => simp [hbuild_zero]
    | succ k ih =>
      rw [hbuild_succ]
      cases hlast : (build k).getLast? with
      | none => exact ih
      | some v =>
        dsimp only
        cases hst : step (build k).dropLast v with
        | none => exact ih
        | some w =>
          dsimp only
          split_ifs <;> simp [ih]
  have hbuild_head : ∀ n, (build n).head (hbuild_ne n) = u := by
    intro n
    induction n with
    | zero => simp [hbuild_zero]
    | succ k ih =>
      have hsucc := hbuild_succ k
      cases hlast : (build k).getLast? with
      | none => simp [hsucc, hlast, ih]
      | some v =>
        cases hst : step (build k).dropLast v with
        | none => simp [hsucc, hlast, hst, ih]
        | some w =>
          by_cases hedge : A.edge v w
          · have heq : build (k + 1) = build k ++ [w] := by simp [hsucc, hlast, hst, hedge]
            simp only [heq]
            rw [List.head_append_of_ne_nil (hbuild_ne k)]
            exact ih
          · have heq : build (k + 1) = build k := by simp [hsucc, hlast, hst, hedge]
            simp [heq, ih]
  have hbuild_pref : ∀ n,
      IsConformPrefix A σ f U (build n).dropLast ((build n).getLast (hbuild_ne n)) ∧
      IsConformPrefix A σ.opp g U (build n).dropLast ((build n).getLast (hbuild_ne n)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨by simpa [hbuild_zero] using isConformPrefix_nil (A := A) (σ := σ) (f := f) hu,
        by simpa [hbuild_zero] using isConformPrefix_nil (A := A) (σ := σ.opp) (f := g) hu⟩
    | succ k ih =>
      have hdecomp : (build k).dropLast ++ [(build k).getLast (hbuild_ne k)] = build k :=
        List.dropLast_append_getLast (hbuild_ne k)
      have hgl : (build k).getLast? = some ((build k).getLast (hbuild_ne k)) :=
        List.getLast?_eq_some_getLast (hbuild_ne k)
      have hsucc := hbuild_succ k
      set v := (build k).getLast (hbuild_ne k)
      set hist := (build k).dropLast
      cases hst : step hist v with
      | none =>
        have heq : build (k + 1) = build k := by simp [hsucc, hgl, hist, v, hst]
        simpa [heq] using ih
      | some w =>
        by_cases hedge : A.edge v w
        · have heq : build (k + 1) = build k ++ [w] := by simp [hsucc, hgl, hist, v, hst, hedge]
          have hdlast : (build (k + 1)).dropLast = hist ++ [v] := by simp [heq, ← hdecomp]
          have hglast : (build (k + 1)).getLast (hbuild_ne (k + 1)) = w := by simp [heq]
          rw [hdlast, hglast]
          constructor
          · refine isConformPrefix_append_one ih.1 hedge fun hown => ?_
            simpa [step, hown] using hst
          · refine isConformPrefix_append_one ih.2 hedge fun hown => ?_
            have hne : A.owner v ≠ σ := by rw [hown]; exact Player.opp_ne σ
            simpa [step, hne] using hst
        · have heq : build (k + 1) = build k := by simp [hsucc, hgl, hist, v, hst, hedge]
          simpa [heq] using ih
  have hbuild_step_or_dead : ∀ n,
      (∃ w, build (n + 1) = build n ++ [w] ∧ A.edge ((build n).getLast (hbuild_ne n)) w) ∨
      A.IsDeadEnd ((build n).getLast (hbuild_ne n)) := by
    intro n
    by_cases hdead : A.IsDeadEnd ((build n).getLast (hbuild_ne n))
    · exact Or.inr hdead
    · left
      have hgl : (build n).getLast? = some ((build n).getLast (hbuild_ne n)) :=
        List.getLast?_eq_some_getLast (hbuild_ne n)
      set v := (build n).getLast (hbuild_ne n)
      set hist := (build n).dropLast
      have hpref := hbuild_pref n
      by_cases hown : A.owner v = σ
      · obtain ⟨w, hw, hedge⟩ := hf hist v hpref.1 hown hdead
        refine ⟨w, ?_, hedge⟩
        rw [hbuild_succ, hgl]
        simp only [step, hown, ↓reduceIte]
        change (match f hist v with
          | some w => if A.edge v w then build n ++ [w] else build n
          | none => build n) = _
        rw [hw]
        simp [hedge]
      · have hown' : A.owner v = σ.opp := Player.ne_iff_eq_opp.mp hown
        obtain ⟨w, hw, hedge⟩ := hg hist v hpref.2 hown' hdead
        refine ⟨w, ?_, hedge⟩
        rw [hbuild_succ, hgl]
        simp only [step, hown, ↓reduceIte]
        change (match g hist v with
          | some w => if A.edge v w then build n ++ [w] else build n
          | none => build n) = _
        rw [hw]
        simp [hedge]
  have hpref_to_list : ∀ {τ : Player} {h : Strategy V} {l : List V} (hne : l ≠ []),
      IsConformPrefix A τ h U l.dropLast (l.getLast hne) →
      (∀ i (hi : i + 1 < l.length), A.edge l[i] l[i + 1]) ∧
      (∀ i (hi : i + 1 < l.length), A.owner l[i] = τ →
        h (l.take i) l[i] = some l[i + 1]) := by
    intro τ h l hne hp
    have hd : l.dropLast ++ [l.getLast hne] = l := List.dropLast_append_getLast hne
    have ⟨_, h1, h2⟩ := hp
    refine ⟨fun i hi => ?_, fun i hi ho => ?_⟩
    · have hi' : i + 1 < (l.dropLast ++ [l.getLast hne]).length := by simpa [hd] using hi
      have hstep := h1 i hi'
      simpa only [hd] using hstep
    · have hi' : i + 1 < (l.dropLast ++ [l.getLast hne]).length := by simpa [hd] using hi
      have ho' : A.owner ((l.dropLast ++ [l.getLast hne])[i]'(by omega)) = τ := by
        simpa only [hd] using ho
      have hconf := h2 i hi' ho'
      simpa only [hd] using hconf
  by_cases hfin : ∃ n, A.IsDeadEnd ((build n).getLast (hbuild_ne n))
  · obtain ⟨n, hdead⟩ := hfin
    have ⟨hp1, hp2⟩ := hbuild_pref n
    have ⟨hstep, hcf⟩ := hpref_to_list (hbuild_ne n) hp1
    have ⟨_, hcg⟩ := hpref_to_list (hbuild_ne n) hp2
    exact ⟨Play.finite (build n) (hbuild_ne n) hstep hdead, hbuild_head n, hcf, hcg⟩
  · push Not at hfin
    have hgrow : ∀ n, ∃ w, build (n + 1) = build n ++ [w] ∧
        A.edge ((build n).getLast (hbuild_ne n)) w := fun n =>
      (hbuild_step_or_dead n).resolve_right (hfin n)
    have hlen : ∀ n, (build n).length = n + 1 := by
      intro n
      induction n with
      | zero => simp [hbuild_zero]
      | succ k ih =>
        obtain ⟨w, hw, _⟩ := hgrow k
        simp [hw, ih]
    have hpref_eq : ∀ n m (hnm : n ≤ m), ∀ i (hi : i < (build n).length),
        (build m)[i]'(by have := hlen n; have := hlen m; omega) = (build n)[i]'hi := by
      intro n m hnm
      induction hnm with
      | refl => intro i _; rfl
      | @step k hnk ih =>
        intro i hi
        obtain ⟨w, hw, _⟩ := hgrow k
        have hnk' : n ≤ k := hnk
        have hlt : i < (build k).length := by
          have := hlen n; have := hlen k; omega
        have h1 : (build (k + 1))[i]'(by simp [hw]; omega) = (build k)[i]'hlt := by
          simp only [hw]
          exact List.getElem_append_left hlt
        rw [h1, ih i hi]
    let seq : ωSequence V := ⟨fun i => (build i)[i]'(by rw [hlen i]; omega)⟩
    have hseq_eq : ∀ n i (hi : i ≤ n), seq i = (build n)[i]'(by rw [hlen n]; omega) := by
      intro n i hi
      exact (hpref_eq i n hi i (by rw [hlen i]; omega)).symm
    have htake : ∀ n, seq.take n = (build n).take n := by
      intro n
      apply List.ext_getElem
      · simp [ωSequence.length_take, hlen n]
      · intro i h1 h2
        rw [take_getElem_eq seq n i h1, List.getElem_take]
        have hi : i < n := by simpa [ωSequence.length_take] using h1
        exact hseq_eq n i (le_of_lt hi)
    have hstep : ∀ i, A.edge (seq i) (seq (i + 1)) := by
      intro i
      have ⟨hs, _⟩ := hpref_to_list (hbuild_ne (i + 1)) (hbuild_pref (i + 1)).1
      rw [hseq_eq (i + 1) i (Nat.le_succ i), hseq_eq (i + 1) (i + 1) le_rfl]
      exact hs i (by rw [hlen]; omega)
    refine ⟨Play.infinite seq hstep, ?_, ?_, ?_⟩
    · simp [seq, hbuild_zero]
    · intro i hown
      have ⟨_, hcf⟩ := hpref_to_list (hbuild_ne (i + 1)) (hbuild_pref (i + 1)).1
      have ht : seq.take i = (build (i + 1)).take i := by
        rw [htake i]
        obtain ⟨w, hw, _⟩ := hgrow i
        rw [hw, List.take_append_of_le_length (by rw [hlen i]; omega)]
      rw [ht, hseq_eq (i + 1) i (Nat.le_succ i), hseq_eq (i + 1) (i + 1) le_rfl]
      exact hcf i (by rw [hlen]; omega) (by rwa [← hseq_eq (i + 1) i (Nat.le_succ i)])
    · intro i hown
      have ⟨_, hcg⟩ := hpref_to_list (hbuild_ne (i + 1)) (hbuild_pref (i + 1)).2
      have ht : seq.take i = (build (i + 1)).take i := by
        rw [htake i]
        obtain ⟨w, hw, _⟩ := hgrow i
        rw [hw, List.take_append_of_le_length (by rw [hlen i]; omega)]
      rw [ht, hseq_eq (i + 1) i (Nat.le_succ i), hseq_eq (i + 1) (i + 1) le_rfl]
      exact hcg i (by rw [hlen]; omega) (by rwa [← hseq_eq (i + 1) i (Nat.le_succ i)])

/-- Every valid strategy `f` on `U` admits at least one conforming play from any `u ∈ U`. -/
theorem exists_conformPlay_of_isStrategyOn {V : Type*} {A : Arena V} {σ : Player}
    {f : Strategy V} {U : Set V} (hf : IsStrategyOn A σ f U) {u : V} (hu : u ∈ U) :
    ∃ π : Play A, π.start = u ∧ IsConformPlay A σ f π := by
  classical
  let g : Strategy V := fun _ v =>
    if h : ∃ w, A.edge v w then some h.choose else none
  have hg : IsStrategyOn A σ.opp g U := by
    intro hist v _ _ hnd
    have hex : ∃ w, A.edge v w := by
      by_contra h
      push Not at h
      exact hnd h
    exact ⟨hex.choose, by simp [g, hex], hex.choose_spec⟩
  obtain ⟨π, hstart, hcf, _⟩ := exists_joint_conformPlay hf hg hu
  exact ⟨π, hstart, hcf⟩

/-- Player `σ` and her opponent `σ.opp` cannot both win from the same vertex `v`. -/
theorem not_both_playerWinsOn {V : Type*} {G : Game V} {σ : Player} {v : V}
    (h1 : PlayerWinsOn G σ {v}) (h2 : PlayerWinsOn G σ.opp {v}) : False := by
  obtain ⟨f, hfS, hfW⟩ := h1
  obtain ⟨g, hgS, hgW⟩ := h2
  obtain ⟨π, hstart, hcf, hcg⟩ := exists_joint_conformPlay hfS hgS (Set.mem_singleton v)
  have hw1 : G.PlayerWinsPlay σ π := hfW π hstart hcf
  have hw2 : G.PlayerWinsPlay σ.opp π := hgW π hstart hcg
  exact (G.playerWinsPlay_opp_iff σ π).mp hw2 hw1

/-- For any game `G`, Player `σ` wins `G` on her entire winning region `W_σ(G)` (`main.tex:271`). -/
theorem winningRegion_wins {V : Type*} (G : Game V) (σ : Player) :
    PlayerWinsOn G σ (G.winningRegion σ) := by
  classical
  let stratOf : V → Strategy V := fun u =>
    if h : u ∈ G.winningRegion σ then h.choose else fun _ _ => none
  let f : Strategy V := fun hist v =>
    match hist with
    | [] => stratOf v [] v
    | u :: _ => stratOf u hist v
  have hf_eq : ∀ u hist v, (hist ++ [v])[0]'(by simp) = u → f hist v = stratOf u hist v := by
    intro u hist v h0
    cases hist with
    | nil =>
      simp only [List.nil_append, List.getElem_cons_zero] at h0
      subst h0; rfl
    | cons a as =>
      simp only [List.cons_append, List.getElem_cons_zero] at h0
      subst h0; rfl
  refine ⟨f, ?_, ?_⟩
  · intro hist v hpref hown hnd
    set u := (hist ++ [v])[0]'(by simp)
    have hu : u ∈ G.winningRegion σ := hpref.1
    have hstrat : IsWinningStrategyOn G σ (stratOf u) {u} := by
      simpa [stratOf, hu] using hu.choose_spec
    have hpref' : IsConformPrefix G.arena σ (stratOf u) {u} hist v := by
      refine ⟨rfl, hpref.2.1, fun i hi ho => ?_⟩
      have h0 : ((hist ++ [v]).take i ++ [(hist ++ [v])[i]'(by omega)])[0]'(by simp) = u := by
        cases i with
        | zero => simp [u]
        | succ k =>
          have hk : 0 < ((hist ++ [v]).take (k + 1)).length := by
            simp only [List.length_take, List.length_append, List.length_singleton]
            omega
          rw [List.getElem_append_left hk, List.getElem_take]
      have hfeq := hf_eq u ((hist ++ [v]).take i) ((hist ++ [v])[i]'(by omega)) h0
      rw [← hfeq]
      exact hpref.2.2 i hi ho
    obtain ⟨v', hv', hedge⟩ := hstrat.1 hist v hpref' hown hnd
    exact ⟨v', (hf_eq u hist v rfl).trans hv', hedge⟩
  · intro π hstart hconf
    have hstrat : IsWinningStrategyOn G σ (stratOf π.start) {π.start} := by
      simpa [stratOf, hstart] using hstart.choose_spec
    refine hstrat.2 π rfl ?_
    cases π with
    | finite verts hne hstep hdead =>
      intro i hi hown
      have h0 : (verts.take i ++ [verts[i]'(by omega)])[0]'(by
          simp only [List.length_append, List.length_singleton]; omega) = verts.head hne := by
        cases i with
        | zero =>
          simp only [List.take_zero, List.nil_append, List.getElem_cons_zero]
          exact (List.head_eq_getElem_zero hne).symm
        | succ k =>
          have hk : 0 < (verts.take (k + 1)).length := by
            have := List.length_pos_of_ne_nil hne
            simp only [List.length_take]; omega
          rw [List.getElem_append_left hk, List.getElem_take]
          exact (List.head_eq_getElem_zero hne).symm
      have hfeq := hf_eq (verts.head hne) (verts.take i) (verts[i]'(by omega)) h0
      simp only [Play.start_finite]
      rw [← hfeq]
      exact hconf i hi hown
    | infinite seq hstep =>
      intro i hown
      have h0 : (seq.take i ++ [seq i])[0]'(by simp) = seq 0 := by
        cases i with
        | zero => simp [ωSequence.take]
        | succ k =>
          have hk : 0 < (seq.take (k + 1)).length := by simp [ωSequence.length_take]
          rw [List.getElem_append_left hk, take_getElem_eq seq (k + 1) 0 hk]
      have hfeq := hf_eq (seq 0) (seq.take i) (seq i) h0
      simp only [Play.start_infinite]
      rw [← hfeq]
      exact hconf i hown

/-! ### Residual Strategies and Appendix Lemma 1 (`main.tex:744-749`) -/

/-- Residual winning strategy in a parity game after any conforming prefix `(hist, v')`. -/
theorem residual_winning_strategy {V : Type*} {G : ParityGame V} {σ : Player}
    {f : Strategy V} {U : Set V}
    (hf : IsWinningStrategyOn G.toGame σ f U)
    {hist : List V} {v' : V} (hp : IsConformPrefix G.arena σ f U hist v') :
    IsWinningStrategyOn G.toGame σ (fun h w => f (hist ++ h) w) {v'} := by
  let f' : Strategy V := fun h w => f (hist ++ h) w
  have hlift_pref : ∀ h w, IsConformPrefix G.arena σ f' {v'} h w →
      IsConformPrefix G.arena σ f U (hist ++ h) w := by
    intro h w hpw
    have hverts : (hist ++ h) ++ [w] = hist ++ (h ++ [w]) := List.append_assoc hist h [w]
    have hhv : (h ++ [w])[0]'(by simp) = v' := hpw.1
    refine ⟨?_, ?_, ?_⟩
    · cases hist with
      | nil =>
        simp only [List.nil_append]
        rw [hhv]
        simpa using hp.1
      | cons a as =>
        simpa using hp.1
    · intro i hi
      have hi' : i + 1 < (hist ++ (h ++ [w])).length := by simpa only [hverts] using hi
      have hgoal : G.arena.edge ((hist ++ (h ++ [w]))[i]'(by omega))
          ((hist ++ (h ++ [w]))[i + 1]'hi') := by
        by_cases hlt : i + 1 < (hist ++ [v']).length
        · have hi1 : i < hist.length := by simp at hlt; omega
          have hget1 : (hist ++ (h ++ [w]))[i]'(by omega) = (hist ++ [v'])[i]'(by omega) := by
            rw [List.getElem_append_left hi1, List.getElem_append_left hi1]
          have hget2 : (hist ++ (h ++ [w]))[i + 1]'hi' = (hist ++ [v'])[i + 1]'hlt := by
            by_cases hlt2 : i + 1 < hist.length
            · rw [List.getElem_append_left hlt2, List.getElem_append_left hlt2]
            · have heq : i + 1 = hist.length := by omega
              rw [List.getElem_append_right (le_of_eq heq.symm),
                List.getElem_append_right (le_of_eq heq.symm)]
              simp only [heq, Nat.sub_self]
              exact hhv
          rw [hget1, hget2]
          exact hp.2.1 i hlt
        · have hge : hist.length ≤ i := by simp at hlt; omega
          have hlt2 : i - hist.length + 1 < (h ++ [w]).length := by
            rw [List.length_append] at hi'; omega
          have hget1 : (hist ++ (h ++ [w]))[i]'(by omega) =
              (h ++ [w])[i - hist.length]'(by omega) := List.getElem_append_right hge
          have hget2 : (hist ++ (h ++ [w]))[i + 1]'hi' =
              (h ++ [w])[i - hist.length + 1]'hlt2 := by
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          rw [hget1, hget2]
          exact hpw.2.1 (i - hist.length) hlt2
      simpa only [hverts] using hgoal
    · intro i hi hown
      have hi' : i + 1 < (hist ++ (h ++ [w])).length := by simpa only [hverts] using hi
      have hown' : G.arena.owner ((hist ++ (h ++ [w]))[i]'(by omega)) = σ := by
        simpa only [hverts] using hown
      have hgoal : f ((hist ++ (h ++ [w])).take i) ((hist ++ (h ++ [w]))[i]'(by omega)) =
          some ((hist ++ (h ++ [w]))[i + 1]'hi') := by
        by_cases hlt : i + 1 < (hist ++ [v']).length
        · have hi1 : i < hist.length := by simp at hlt; omega
          have hget1 : (hist ++ (h ++ [w]))[i]'(by omega) = (hist ++ [v'])[i]'(by omega) := by
            rw [List.getElem_append_left hi1, List.getElem_append_left hi1]
          have hget2 : (hist ++ (h ++ [w]))[i + 1]'hi' = (hist ++ [v'])[i + 1]'hlt := by
            by_cases hlt2 : i + 1 < hist.length
            · rw [List.getElem_append_left hlt2, List.getElem_append_left hlt2]
            · have heq : i + 1 = hist.length := by omega
              rw [List.getElem_append_right (le_of_eq heq.symm),
                List.getElem_append_right (le_of_eq heq.symm)]
              simp only [heq, Nat.sub_self]
              exact hhv
          have htk : (hist ++ (h ++ [w])).take i = (hist ++ [v']).take i := by
            rw [List.take_append_of_le_length (le_of_lt hi1),
              List.take_append_of_le_length (le_of_lt hi1)]
          rw [hget1, hget2, htk]
          exact hp.2.2 i hlt (hget1 ▸ hown')
        · have hge : hist.length ≤ i := by simp at hlt; omega
          have hlt2 : i - hist.length + 1 < (h ++ [w]).length := by
            rw [List.length_append] at hi'; omega
          have hget1 : (hist ++ (h ++ [w]))[i]'(by omega) =
              (h ++ [w])[i - hist.length]'(by omega) := List.getElem_append_right hge
          have hget2 : (hist ++ (h ++ [w]))[i + 1]'hi' =
              (h ++ [w])[i - hist.length + 1]'hlt2 := by
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          have htk : (hist ++ (h ++ [w])).take i = hist ++ (h ++ [w]).take (i - hist.length) := by
            rw [List.take_append, List.take_of_length_le hge]
          rw [hget1, hget2, htk]
          exact hpw.2.2 (i - hist.length) hlt2 (hget1 ▸ hown')
      simpa only [hverts] using hgoal
  refine ⟨fun h w hpw => hf.1 (hist ++ h) w (hlift_pref h w hpw), ?_⟩
  intro π hstart hconf
  have hst : π.start = v' := hstart
  cases π with
  | finite verts hne hstep hdead =>
    have hverts0 : verts[0]'(List.length_pos_of_ne_nil hne) = v' := by
      simpa [List.head_eq_getElem_zero] using hst
    have hne' : hist ++ verts ≠ [] := by simp [hne]
    have hstep' : ∀ i (hi : i + 1 < (hist ++ verts).length),
        G.arena.edge (hist ++ verts)[i] (hist ++ verts)[i + 1] := by
      intro i hi
      by_cases hlt : i + 1 < (hist ++ [v']).length
      · have hi1 : i < hist.length := by simp at hlt; omega
        have h1 : (hist ++ verts)[i]'(by omega) = (hist ++ [v'])[i]'(by omega) := by
          rw [List.getElem_append_left hi1, List.getElem_append_left hi1]
        have h2 : (hist ++ verts)[i + 1]'hi = (hist ++ [v'])[i + 1]'hlt := by
          by_cases hlt2 : i + 1 < hist.length
          · rw [List.getElem_append_left hlt2, List.getElem_append_left hlt2]
          · have heq : i + 1 = hist.length := by omega
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp [heq, hverts0]
        rw [h1, h2]; exact hp.2.1 i hlt
      · have hge : hist.length ≤ i := by simp at hlt; omega
        have hlt2 : i - hist.length + 1 < verts.length := by
          simp only [List.length_append] at hi; omega
        have h1 : (hist ++ verts)[i]'(by omega) = verts[i - hist.length]'(by omega) :=
          List.getElem_append_right hge
        have h2 : (hist ++ verts)[i + 1]'hi = verts[i - hist.length + 1]'hlt2 := by
          rw [List.getElem_append_right (by omega)]; congr 1; omega
        rw [h1, h2]; exact hstep (i - hist.length) hlt2
    have hdead' : G.arena.IsDeadEnd ((hist ++ verts).getLast hne') := by
      rw [List.getLast_append_of_ne_nil hne']
      exact hdead
    let π' : Play G.arena := Play.finite (hist ++ verts) hne' hstep' hdead'
    have hstart' : π'.start ∈ U := by
      cases hist with
      | nil =>
        have : π'.start = v' := by simpa [π'] using hst
        rw [this]; simpa using hp.1
      | cons a as => simpa [π'] using hp.1
    have hconf' : IsConformPlay G.arena σ f π' := by
      intro i hi hown
      by_cases hlt : i + 1 < (hist ++ [v']).length
      · have hi1 : i < hist.length := by simp at hlt; omega
        have h1 : (hist ++ verts)[i]'(by omega) = (hist ++ [v'])[i]'(by omega) := by
          rw [List.getElem_append_left hi1, List.getElem_append_left hi1]
        have h2 : (hist ++ verts)[i + 1]'hi = (hist ++ [v'])[i + 1]'hlt := by
          by_cases hlt2 : i + 1 < hist.length
          · rw [List.getElem_append_left hlt2, List.getElem_append_left hlt2]
          · have heq : i + 1 = hist.length := by omega
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp [heq, hverts0]
        have htk : (hist ++ verts).take i = (hist ++ [v']).take i := by
          rw [List.take_append_of_le_length (le_of_lt hi1),
            List.take_append_of_le_length (le_of_lt hi1)]
        rw [h1, h2, htk]; exact hp.2.2 i hlt (h1 ▸ hown)
      · have hge : hist.length ≤ i := by simp at hlt; omega
        have hlt2 : i - hist.length + 1 < verts.length := by
          simp only [List.length_append] at hi; omega
        have h1 : (hist ++ verts)[i]'(by omega) = verts[i - hist.length]'(by omega) :=
          List.getElem_append_right hge
        have h2 : (hist ++ verts)[i + 1]'hi = verts[i - hist.length + 1]'hlt2 := by
          rw [List.getElem_append_right (by omega)]; congr 1; omega
        have htk : (hist ++ verts).take i = hist ++ verts.take (i - hist.length) := by
          rw [List.take_append, List.take_of_length_le hge]
        rw [h1, h2, htk]; exact hconf (i - hist.length) hlt2 (h1 ▸ hown)
    have hwin' := hf.2 π' hstart' hconf'
    have hgl : (hist ++ verts).getLast hne' = verts.getLast hne :=
      List.getLast_append_of_ne_nil hne' hne
    have hwin'' : G.arena.owner ((hist ++ verts).getLast hne') = σ.opp := by
      cases σ <;> exact hwin'
    rw [hgl] at hwin''
    cases σ <;> exact hwin''
  | infinite seq hstep =>
    have hseq0 : seq 0 = v' := hst
    let seq' : ωSequence V := ωSequence.appendωSequence hist seq
    have hstep' : ∀ i, G.arena.edge (seq' i) (seq' (i + 1)) := by
      intro i
      by_cases hlt : i + 1 < (hist ++ [v']).length
      · have hi1 : i < hist.length := by simp at hlt; omega
        have h1 : seq' i = (hist ++ [v'])[i]'(by omega) := by
          rw [appendωSequence_get_lt hist seq hi1, List.getElem_append_left hi1]
        have h2 : seq' (i + 1) = (hist ++ [v'])[i + 1]'hlt := by
          by_cases hlt2 : i + 1 < hist.length
          · rw [appendωSequence_get_lt hist seq hlt2, List.getElem_append_left hlt2]
          · have heq : i + 1 = hist.length := by omega
            rw [appendωSequence_get_ge hist seq (by omega), List.getElem_append_right (by omega)]
            simp [heq, hseq0]
        rw [h1, h2]; exact hp.2.1 i hlt
      · have hge : hist.length ≤ i := by simp at hlt; omega
        have h1 : seq' i = seq (i - hist.length) := appendωSequence_get_ge hist seq hge
        have h2 : seq' (i + 1) = seq (i - hist.length + 1) := by
          rw [appendωSequence_get_ge hist seq (by omega)]
          congr 1; omega
        rw [h1, h2]; exact hstep (i - hist.length)
    let π' : Play G.arena := Play.infinite seq' hstep'
    have hstart' : π'.start ∈ U := by
      cases hist with
      | nil =>
        have : π'.start = v' := by simpa [π', seq', ωSequence.appendωSequence] using hst
        rw [this]; simpa using hp.1
      | cons a as =>
        simpa [π', seq', ωSequence.appendωSequence, ωSequence.cons] using hp.1
    have hconf' : IsConformPlay G.arena σ f π' := by
      intro i hown
      by_cases hlt : i + 1 < (hist ++ [v']).length
      · have hi1 : i < hist.length := by simp at hlt; omega
        have h1 : seq' i = (hist ++ [v'])[i]'(by omega) := by
          rw [appendωSequence_get_lt hist seq hi1, List.getElem_append_left hi1]
        have h2 : seq' (i + 1) = (hist ++ [v'])[i + 1]'hlt := by
          by_cases hlt2 : i + 1 < hist.length
          · rw [appendωSequence_get_lt hist seq hlt2, List.getElem_append_left hlt2]
          · have heq : i + 1 = hist.length := by omega
            rw [appendωSequence_get_ge hist seq (by omega), List.getElem_append_right (by omega)]
            simp [heq, hseq0]
        have htk : seq'.take i = (hist ++ [v']).take i := by
          have h1 : seq'.take i = hist.take i :=
            ωSequence.take_append_of_le_length (a := seq) (h := le_of_lt hi1)
          have h2 : (hist ++ [v']).take i = hist.take i :=
            List.take_append_of_le_length (le_of_lt hi1)
          exact h1.trans h2.symm
        rw [h1, h2, htk]; exact hp.2.2 i hlt (h1 ▸ hown)
      · have hge : hist.length ≤ i := by simp at hlt; omega
        have h1 : seq' i = seq (i - hist.length) := appendωSequence_get_ge hist seq hge
        have h2 : seq' (i + 1) = seq (i - hist.length + 1) := by
          rw [appendωSequence_get_ge hist seq (by omega)]
          congr 1; omega
        have htk : seq'.take i = hist ++ seq.take (i - hist.length) := by
          have hadd : hist.length + (i - hist.length) = i := by omega
          have happ := ωSequence.append_take (x := hist) (a := seq) (n := i - hist.length)
          rw [hadd] at happ
          exact happ.symm
        rw [h1, h2, htk]; exact hconf (i - hist.length) (h1 ▸ hown)
    have hwin' := hf.2 π' hstart' hconf'
    cases σ with
    | zero =>
      have hwin'' : seq' ∈ MaxParityWin G.priority := hwin'
      exact (maxParityWin_append_iff G.priority hist seq).mp hwin''
    | one =>
      have hwin'' : seq' ∉ MaxParityWin G.priority := hwin'
      exact mt (maxParityWin_append_iff G.priority hist seq).mpr hwin''

/-- **Appendix Lemma 1** (`main.tex:744-749`): Let `(G, v)` be an initialized parity game, `m` a
memoryless winning strategy for Player 0 on `{v}`, and `π` a play starting at `v` conforming to
`m`. For any position `i` with `π.get? i = some v'`, the restriction of `m` to the vertices of
`G ↓ v'` is a memoryless winning strategy for Player 0 in `G ↓ v'` from `v'`. -/
theorem memoryless_winning_restrict_subgame {V : Type*} {G : ParityGame V} {v v' : V}
    {m : MemorylessStrategy V}
    (hm : IsWinningStrategyOn G.toGame .zero m.toStrategy {v})
    {π : Play G.arena} (hstart : π.start = v)
    (hconf : IsConformPlay G.arena .zero m.toStrategy π)
    {i : ℕ} (hi : π.get? i = some v') :
    let mSub : MemorylessStrategy { u : V // Relation.ReflTransGen G.arena.edge v' u } :=
      fun u => match m u.1 with
        | none => none
        | some w => by
            classical
            exact if hw : G.arena.edge u.1 w then some ⟨w, u.2.tail hw⟩ else none
    IsWinningStrategyOn (G.subgame v').toGame .zero mSub.toStrategy {⟨v', .refl⟩} := by
  classical
  have hpref : ∃ hist : List V, IsConformPrefix G.arena .zero m.toStrategy {v} hist v' := by
    cases π with
    | finite verts hne hstep hdead =>
      simp only [Play.get?_finite, List.getElem?_eq_some_iff] at hi
      obtain ⟨hlt, hvi⟩ := hi
      refine ⟨verts.take i, ?_, ?_, ?_⟩
      · have h0 : (verts.take i ++ [v'])[0]'(by simp) = verts[0]'(by omega) := by
          cases i with
          | zero => simp [← hvi]
          | succ k =>
            have hk : 0 < (verts.take (k + 1)).length := by
              simp only [List.length_take]; omega
            rw [List.getElem_append_left hk, List.getElem_take]
        rw [h0]
        simpa [List.head_eq_getElem_zero] using hstart
      · intro j hj
        have hlen : (verts.take i ++ [v']).length = i + 1 := by
          simp [List.length_take, Nat.min_eq_left (le_of_lt hlt)]
        have hj' : j < i := by omega
        have h1 : (verts.take i ++ [v'])[j]'(by omega) = verts[j]'(by omega) := by
          rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
        have h2 : (verts.take i ++ [v'])[j + 1]'hj = verts[j + 1]'(by omega) := by
          by_cases hlt2 : j + 1 < i
          · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
          · have heq : j + 1 = i := by omega
            rw [List.getElem_append_right (by simp [List.length_take]; omega)]
            simp [List.length_take, Nat.min_eq_left (le_of_lt hlt), heq, hvi]
        rw [h1, h2]; exact hstep j (by omega)
      · intro j hj hown
        have hlen : (verts.take i ++ [v']).length = i + 1 := by
          simp [List.length_take, Nat.min_eq_left (le_of_lt hlt)]
        have hj' : j < i := by omega
        have h1 : (verts.take i ++ [v'])[j]'(by omega) = verts[j]'(by omega) := by
          rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
        have h2 : (verts.take i ++ [v'])[j + 1]'hj = verts[j + 1]'(by omega) := by
          by_cases hlt2 : j + 1 < i
          · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
          · have heq : j + 1 = i := by omega
            rw [List.getElem_append_right (by simp [List.length_take]; omega)]
            simp [List.length_take, Nat.min_eq_left (le_of_lt hlt), heq, hvi]
        rw [h1, h2]
        exact hconf j (by omega) (h1 ▸ hown)
    | infinite seq hstep =>
      simp only [Play.get?_infinite, Option.some.injEq] at hi
      refine ⟨seq.take i, ?_, ?_, ?_⟩
      · have h0 : (seq.take i ++ [v'])[0]'(by simp) = seq 0 := by
          cases i with
          | zero => simp [ωSequence.take, ← hi]
          | succ k =>
            have hk : 0 < (seq.take (k + 1)).length := by simp [ωSequence.length_take]
            rw [List.getElem_append_left hk, take_getElem_eq seq (k + 1) 0 hk]
        rw [h0]; exact hstart
      · intro j hj
        have hlen : (seq.take i ++ [v']).length = i + 1 := by simp [ωSequence.length_take]
        have hj' : j < i := by omega
        have h1 : (seq.take i ++ [v'])[j]'(by omega) = seq j := by
          rw [List.getElem_append_left (by simp [ωSequence.length_take]; omega),
            take_getElem_eq seq i j (by simp [ωSequence.length_take]; omega)]
        have h2 : (seq.take i ++ [v'])[j + 1]'hj = seq (j + 1) := by
          by_cases hlt2 : j + 1 < i
          · rw [List.getElem_append_left (by simp [ωSequence.length_take]; omega),
              take_getElem_eq seq i (j + 1) (by simp [ωSequence.length_take]; omega)]
          · have heq : j + 1 = i := by omega
            rw [List.getElem_append_right (by simp [ωSequence.length_take]; omega)]
            simp [ωSequence.length_take, heq, hi]
        rw [h1, h2]; exact hstep j
      · intro j hj hown
        have hlen : (seq.take i ++ [v']).length = i + 1 := by simp [ωSequence.length_take]
        have hj' : j < i := by omega
        have h1 : (seq.take i ++ [v'])[j]'(by omega) = seq j := by
          rw [List.getElem_append_left (by simp [ωSequence.length_take]; omega),
            take_getElem_eq seq i j (by simp [ωSequence.length_take]; omega)]
        have h2 : (seq.take i ++ [v'])[j + 1]'hj = seq (j + 1) := by
          by_cases hlt2 : j + 1 < i
          · rw [List.getElem_append_left (by simp [ωSequence.length_take]; omega),
              take_getElem_eq seq i (j + 1) (by simp [ωSequence.length_take]; omega)]
          · have heq : j + 1 = i := by omega
            rw [List.getElem_append_right (by simp [ωSequence.length_take]; omega)]
            simp [ωSequence.length_take, heq, hi]
        rw [h1, h2]; exact hconf j (h1 ▸ hown)
  obtain ⟨hist, hhp⟩ := hpref
  have hres : IsWinningStrategyOn G.toGame .zero m.toStrategy {v'} :=
    residual_winning_strategy hm hhp
  intro mSub
  have hmSub_eq : ∀ u w, mSub u = some w → m u.1 = some w.1 := by
    intro u w hmw
    simp only [mSub] at hmw
    cases hmu : m u.1 with
    | none => simp [hmu] at hmw
    | some w' =>
      simp only [hmu] at hmw
      split_ifs at hmw with he
      · injection hmw with hww
        subst hww; rfl
  refine ⟨?_, ?_⟩
  · intro hist' u hpSub hown hnd
    have hmap : hist'.map Subtype.val ++ [u.1] = (hist' ++ [u]).map Subtype.val := by simp
    have hpG : IsConformPrefix G.arena .zero m.toStrategy {v'} (hist'.map Subtype.val) u.1 := by
      refine ⟨?_, ?_, ?_⟩
      · have h0 : (hist' ++ [u])[0]'(by simp) = ⟨v', .refl⟩ := hpSub.1
        have h0' : ((hist' ++ [u]).map Subtype.val)[0]'(by simp) = v' := by
          rw [List.getElem_map, h0]
        change (hist'.map Subtype.val ++ [u.1])[0]'(by simp) = v'
        simpa only [hmap] using h0'
      · intro j hj
        have hj' : j + 1 < (hist' ++ [u]).length := by simpa only [hmap, List.length_map] using hj
        have hstep' : G.arena.edge ((hist' ++ [u])[j]'(by omega)).1
            ((hist' ++ [u])[j + 1]'hj').1 := hpSub.2.1 j hj'
        simpa only [hmap, List.getElem_map] using hstep'
      · intro j hj hown'
        have hj' : j + 1 < (hist' ++ [u]).length := by simpa only [hmap, List.length_map] using hj
        have hown'' : (G.subgame v').arena.owner ((hist' ++ [u])[j]'(by omega)) = .zero := by
          change G.arena.owner ((hist' ++ [u])[j]'(by omega)).1 = .zero
          simpa only [hmap, List.getElem_map] using hown'
        have hcm := hmSub_eq _ _ (hpSub.2.2 j hj' hown'')
        simpa only [hmap, List.getElem_map, MemorylessStrategy.toStrategy_apply] using hcm
    have hndG : ¬ G.arena.IsDeadEnd u.1 := fun hd => hnd fun w hw => hd w.1 hw
    obtain ⟨w, hmw, hedge⟩ := hres.1 (hist'.map Subtype.val) u.1 hpG hown hndG
    have hmw' : m u.1 = some w := hmw
    have hedge' : G.arena.edge u.1 w := hedge
    refine ⟨⟨w, u.2.tail hedge'⟩, ?_, hedge'⟩
    change mSub u = some ⟨w, u.2.tail hedge'⟩
    simp only [mSub, hmw', hedge', ↓reduceDIte]
  · intro πSub hstartSub hconfSub
    cases πSub with
    | finite verts hne hstep hdead =>
      have hneM : verts.map Subtype.val ≠ [] := mt List.map_eq_nil_iff.mp hne
      have hlast : (verts.map Subtype.val).getLast hneM = (verts.getLast hne).1 :=
        List.getLast_map hneM
      have hdeadG : G.arena.IsDeadEnd ((verts.map Subtype.val).getLast hneM) := by
        intro w hw
        rw [hlast] at hw
        exact hdead ⟨w, (verts.getLast hne).2.tail hw⟩ hw
      let πG : Play G.arena := Play.finite (verts.map Subtype.val) hneM
        (fun j hj => by
          have hj' : j + 1 < verts.length := by simpa using hj
          have hs : G.arena.edge (verts[j]'(by omega)).1 (verts[j + 1]'hj').1 := hstep j hj'
          simpa only [List.getElem_map] using hs) hdeadG
      have hstG : πG.start ∈ ({v'} : Set V) := by
        have hhd : (verts.map Subtype.val).head hneM = (verts.head hne).1 := List.head_map hneM
        have hst : verts.head hne = ⟨v', .refl⟩ := hstartSub
        change (verts.map Subtype.val).head hneM = v'
        rw [hhd, hst]
      have hcG : IsConformPlay G.arena .zero m.toStrategy πG := by
        intro j hj hown
        have hj' : j + 1 < verts.length := by simpa using hj
        have hown' : (G.subgame v').arena.owner (verts[j]'(by omega)) = .zero := by
          change G.arena.owner (verts[j]'(by omega)).1 = .zero
          simpa only [List.getElem_map] using hown
        have hcm := hmSub_eq _ _ (hconfSub j hj' hown')
        simpa only [List.getElem_map, MemorylessStrategy.toStrategy_apply] using hcm
      have hwin := hres.2 πG hstG hcG
      have hwin' : G.arena.owner ((verts.map Subtype.val).getLast hneM) = .one := hwin
      rw [hlast] at hwin'
      exact hwin'
    | infinite seq hstep =>
      let πG : Play G.arena := Play.infinite (seq.map Subtype.val) (fun j => hstep j)
      have hstG : πG.start ∈ ({v'} : Set V) := by
        have hst : seq 0 = ⟨v', .refl⟩ := hstartSub
        change (seq 0).1 = v'
        rw [hst]
      have hcG : IsConformPlay G.arena .zero m.toStrategy πG := by
        intro j hown
        exact hmSub_eq _ _ (hconfSub j hown)
      have hwin : seq.map Subtype.val ∈ MaxParityWin G.priority := hres.2 πG hstG hcG
      have hmap : (seq.map Subtype.val).map G.priority = seq.map (G.subgame v').priority := by
        ext j; rfl
      change seq ∈ MaxParityWin (G.subgame v').priority
      simp only [mem_maxParityWin_iff] at hwin ⊢
      rwa [← hmap]

/-! ### Section 3 Examples (`main.tex:179-190`, `main.tex:280-286`) -/

/-- **Section 3 Example 2** (`main.tex:280-282`): The single-state automaton with `δ(q_I) = □ q_I`
and `Ω(q_I) = 0` accepts every pointed transition system. -/
theorem example_box_zero_accepts_all {P S : Type*} (K : TransitionSystem P S) (s_I : S) :
    let A : AlternatingTreeAutomaton P Unit :=
      { init := (), trans := fun _ => .box (), priority := fun _ => 0 }
    A.Accepts K s_I := by
  intro A
  refine ⟨fun _ _ => none, ?_, ?_⟩
  · intro _ v _ ho _
    cases v with
    | mk q s =>
      change A.acceptanceOwner K (q, s) = .zero at ho
      simp [AlternatingTreeAutomaton.acceptanceOwner_eq, A] at ho
  · intro π _ _
    cases π with
    | finite verts hne _ _ =>
      cases hlast : verts.getLast hne with
      | mk q s =>
        change A.acceptanceOwner K (verts.getLast hne) = .one
        rw [hlast]
        rfl
    | infinite seq _ =>
      refine (mem_maxParityWin_iff_of_bdd (d := 0) (fun _ => le_rfl) seq).mpr
        ⟨0, ⟨0, rfl⟩, Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ => rfl),
          Filter.Eventually.of_forall fun _ => le_rfl⟩

/-- **Section 3 Example 3** (`main.tex:284-286`): The single-state automaton with `δ(q_I) = ◇ q_I`
and `Ω(q_I) = 1` does not accept any pointed transition system. -/
theorem example_diamond_one_accepts_none {P S : Type*} (K : TransitionSystem P S) (s_I : S) :
    let A : AlternatingTreeAutomaton P Unit :=
      { init := (), trans := fun _ => .diamond (), priority := fun _ => 1 }
    ¬ A.Accepts K s_I := by
  intro A ⟨f, hfS, hfW⟩
  obtain ⟨π, hst, hcf⟩ := exists_conformPlay_of_isStrategyOn hfS (Set.mem_singleton ((), s_I))
  have hwin := hfW π (by simpa using hst) hcf
  cases π with
  | finite verts hne _ _ =>
    cases hlast : verts.getLast hne with
    | mk q s =>
      change A.acceptanceOwner K (verts.getLast hne) = .one at hwin
      rw [hlast] at hwin
      simp [AlternatingTreeAutomaton.acceptanceOwner_eq, A] at hwin
  | infinite seq _ =>
    have hnot : seq ∉ MaxParityWin (A.acceptanceGame K).priority :=
      (not_mem_maxParityWin_iff_of_bdd (d := 1) (fun _ => le_rfl) seq).mpr
        ⟨1, odd_one, Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ => rfl),
          Filter.Eventually.of_forall fun _ => le_rfl⟩
    exact hnot hwin

/-- **Section 3 Example 1** (`main.tex:179-190`): On a coloring yielding periodic tail `(1, 2)^ω`,
the Muller condition `F = {{1, 2}, {1, 2, 3, 4}}` accepts while the min-parity condition rejects
(since `min {1, 2} = 1` is odd). -/
theorem example_section3_muller_and_parity :
    let χ : Fin 7 → ℕ := fun i =>
      match i.1 with | 0 => 4 | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 2 | 5 => 4 | _ => 2
    let π : ωSequence (Fin 7) :=
      ⟨fun n => if n % 2 = 0 then ⟨2, by omega⟩ else ⟨4, by omega⟩⟩
    let F : Set (Set ℕ) := {{1, 2}, {1, 2, 3, 4}}
    π ∈ MullerWin χ F ∧ π ∉ MinParityWin χ := by
  intro χ π F
  have hinf : ωSequence.infOcc (π.map χ) = {1, 2} := by
    ext x
    simp only [mem_infOcc_iff, Filter.frequently_atTop, ωSequence.map,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨n, _, hn⟩ := h 0
      by_cases he : n % 2 = 0
      · left; simpa [π, he, χ] using hn.symm
      · right; simpa [π, he, χ] using hn.symm
    · rintro (rfl | rfl)
      · intro N
        refine ⟨2 * N, by omega, ?_⟩
        simp [π, χ]
      · intro N
        refine ⟨2 * N + 1, by omega, ?_⟩
        simp [π, χ]
  constructor
  · change ωSequence.infOcc (π.map χ) ∈ F
    rw [hinf]
    exact Or.inl rfl
  · intro hmin
    have hinf_val : sInf (ωSequence.infOcc (π.map χ)) = 1 := by
      rw [hinf]
      refine le_antisymm (Nat.sInf_le (Or.inl rfl)) (le_csInf ⟨1, Or.inl rfl⟩ ?_)
      rintro y (rfl | rfl) <;> omega
    have h1 : Even 1 := hinf_val ▸ hmin.2
    exact Nat.not_even_one h1

end Papers.arxiv_1602_00912
