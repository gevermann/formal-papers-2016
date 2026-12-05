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

public import Papers.arxiv_1606_07886.Bisimulation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-!
# State-Space Bound, Finite-Prefix Cycle Lemma, and Lasso Characterizations

This module formalizes Lemma 1 (`lemma:numstates`, Section 5.1 & Appendix B), Lemma 2
(`lem:lengthPSPACE`, Section 5.1), and the finite-graph lasso and bounded-reachability
characterizations of realizability and survivability for progressive timed systems in Kanovich
et al. (`arXiv:1606.07886`).

## Main definitions

* `Papers.arxiv_1606_07886.GroundTerm.toPolish`,
  `Papers.arxiv_1606_07886.GroundTerm.parsePolish`:
  injective Polish-notation serialization and parser for well-typed ground first-order terms.
* `Papers.arxiv_1606_07886.BoundedFact`, `Papers.arxiv_1606_07886.ValidDeltaConfig`,
  `Papers.arxiv_1606_07886.numDeltaConfigs`: well-typed `δ`-configurations of `m` facts of
  size at most `k` and their exact cardinality `L_Σ(m, k, Dmax)`.

## Main results

* `Papers.arxiv_1606_07886.card_validDeltaConfig_le`: Lemma 1 (`lemma:numstates`,
  `main.tex:674-681` & Appendix B, `main.tex:1112-1131`):
  `L_Σ(m, k, Dmax) ≤ (Dmax + 2)^(m - 1) * J^m * (E + 2 * m * k)^(m * k)`.
* `Papers.arxiv_1606_07886.exists_inf_compliant_deltaTrace_of_length_bound`: Lemma 2
  (`lem:lengthPSPACE`, `main.tex:695-698`): a compliant lazy `δ`-trace of length `L ≥ L_Σ(m,k,Dmax)`
  yields an infinite compliant lazy `δ`-trace.
* `Papers.arxiv_1606_07886.realizable_iff_delta_lasso`,
  `Papers.arxiv_1606_07886.survivable_iff_no_delta_critical_within_bound`: exact bounded-step
  graph-reachability characterizations of realizability and survivability.
-/

public section

namespace Papers.arxiv_1606_07886

/-! ### Lemma 1 (`lemma:numstates`, Appendix B): Bound on the Number of Delta-Configurations -/

namespace GroundTerm

mutual
  /-- Preorder (Polish notation) list of function symbols of a ground term. -/
  @[expose] def toPolish {FunSym : Type} : GroundTerm FunSym → List FunSym
    | .app f args => f :: toPolishList args

  /-- Concatenated preorder lists of a list of ground terms. -/
  @[expose] def toPolishList {FunSym : Type} : List (GroundTerm FunSym) → List FunSym
    | [] => []
    | t :: ts => toPolish t ++ toPolishList ts
end

mutual
  theorem length_toPolish {FunSym : Type} :
      ∀ t : GroundTerm FunSym, (toPolish t).length = t.size
    | .app _ args => by simp [toPolish, size, length_toPolishList args]; omega

  theorem length_toPolishList {FunSym : Type} :
      ∀ ts : List (GroundTerm FunSym), (toPolishList ts).length = sizeList ts
    | [] => rfl
    | t :: ts => by simp [toPolishList, sizeList, length_toPolish t, length_toPolishList ts]
end

/-- Parse `n` ground terms from a Polish-notation list of function symbols using arities from `sig`.
-/
@[expose] def parsePolish (sig : TypedSignature) :
    ℕ → ℕ → List sig.FunSym → Option (List (GroundTerm sig.FunSym) × List sig.FunSym)
  | _, 0, xs => some ([], xs)
  | 0, _ + 1, _ => none
  | _ + 1, _ + 1, [] => none
  | fuel + 1, n + 1, f :: xs =>
      match parsePolish sig fuel (sig.funArgSorts f).length xs with
      | none => none
      | some (args, rest₁) =>
          match parsePolish sig fuel n rest₁ with
          | none => none
          | some (ts, rest₂) => some (.app f args :: ts, rest₂)

private theorem parsePolish_toPolish_aux (sig : TypedSignature) :
    (∀ (t : GroundTerm sig.FunSym) (s : sig.SortSym),
      WellTyped sig t s → ∀ (fuel : ℕ) (rest : List sig.FunSym),
        t.size ≤ fuel →
        parsePolish sig fuel 1 (toPolish t ++ rest) = some ([t], rest)) ∧
    (∀ (ts : List (GroundTerm sig.FunSym)) (sorts : List sig.SortSym),
      WellTypedList sig ts sorts → ∀ (fuel : ℕ) (rest : List sig.FunSym),
        sizeList ts ≤ fuel →
        parsePolish sig fuel ts.length (toPolishList ts ++ rest) = some (ts, rest)) := by
  suffices h : ∀ (fuel : ℕ),
      (∀ (t : GroundTerm sig.FunSym) (s : sig.SortSym),
        WellTyped sig t s → t.size ≤ fuel → ∀ rest,
          parsePolish sig fuel 1 (toPolish t ++ rest) = some ([t], rest)) ∧
      (∀ (ts : List (GroundTerm sig.FunSym)) (sorts : List sig.SortSym),
        WellTypedList sig ts sorts → sizeList ts ≤ fuel → ∀ rest,
          parsePolish sig fuel ts.length (toPolishList ts ++ rest) = some (ts, rest)) by
    exact ⟨fun t s ht fuel rest hle => (h fuel).1 t s ht hle rest,
      fun ts sorts hts fuel rest hle => (h fuel).2 ts sorts hts hle rest⟩
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun t _ _ hle => by have := t.size_pos; omega,
      fun ts sorts hts hle rest => ?_⟩
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [sizeList_cons] at hle
      have := t.size_pos
      omega
  | succ fuel ih =>
    have hterm : ∀ (t : GroundTerm sig.FunSym) (s : sig.SortSym),
        WellTyped sig t s → t.size ≤ fuel + 1 → ∀ rest,
          parsePolish sig (fuel + 1) 1 (toPolish t ++ rest) = some ([t], rest) := by
      intro t s ht hle rest
      cases t with
      | app f args =>
        simp only [WellTyped] at ht
        simp only [size_app] at hle
        have hlen_args : args.length = (sig.funArgSorts f).length :=
          ((wellTypedList_iff_forall₂ sig args _).mp ht.2).length_eq
        simp only [toPolish, List.cons_append, parsePolish, ← hlen_args]
        rw [ih.2 args (sig.funArgSorts f) ht.2 (by omega) rest]
    refine ⟨hterm, fun ts sorts hts hle rest => ?_⟩
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases sorts with
      | nil => exact False.elim hts
      | cons s ss =>
        cases t with
        | app f args =>
          simp only [WellTypedList, WellTyped] at hts
          simp only [sizeList_cons, size_app] at hle
          have hlen_args : args.length = (sig.funArgSorts f).length :=
            ((wellTypedList_iff_forall₂ sig args _).mp hts.1.2).length_eq
          simp only [toPolishList, toPolish, List.cons_append, List.append_assoc,
            List.length_cons, parsePolish, ← hlen_args]
          rw [ih.2 args (sig.funArgSorts f) hts.1.2 (by omega) (toPolishList ts ++ rest)]
          dsimp only
          rw [ih.2 ts ss hts.2 (by omega) rest]

/-- Polish serialization is injective on well-typed ground term lists of a given sort list. -/
theorem toPolishList_injective {sig : TypedSignature} {sorts : List sig.SortSym}
    {ts₁ ts₂ : List (GroundTerm sig.FunSym)}
    (h₁ : WellTypedList sig ts₁ sorts) (h₂ : WellTypedList sig ts₂ sorts)
    (heq : toPolishList ts₁ = toPolishList ts₂) : ts₁ = ts₂ := by
  have hlen₁ : ts₁.length = sorts.length :=
    ((wellTypedList_iff_forall₂ sig ts₁ sorts).mp h₁).length_eq
  have hlen₂ : ts₂.length = sorts.length :=
    ((wellTypedList_iff_forall₂ sig ts₂ sorts).mp h₂).length_eq
  let fuel := max (sizeList ts₁) (sizeList ts₂)
  have hp₁ := (parsePolish_toPolish_aux sig).2 ts₁ sorts h₁ fuel [] (le_max_left _ _)
  have hp₂ := (parsePolish_toPolish_aux sig).2 ts₂ sorts h₂ fuel [] (le_max_right _ _)
  rw [List.append_nil] at hp₁ hp₂
  rw [hlen₁] at hp₁
  rw [hlen₂, ← heq] at hp₂
  have hsome : some (ts₁, ([] : List sig.FunSym)) = some (ts₂, []) := hp₁.symm.trans hp₂
  exact congrArg Prod.fst (Option.some.inj hsome)

end GroundTerm

/-- Well-typed ground facts over signature `sig` of symbol-count size at most `k`. -/
abbrev BoundedFact (sig : TypedSignature) (k : ℕ) : Type :=
  {F : GroundFact sig // GroundFact.WellTyped sig F ∧ F.size ≤ k}

/-- Injection of well-typed ground facts of size `≤ k` into `PredSym × (Fin k → Option FunSym)`
via Polish serialization padded with `none`. -/
@[expose] def boundedFactEncode {sig : TypedSignature} {k : ℕ} (F : BoundedFact sig k) :
    sig.PredSym × (Fin k → Option sig.FunSym) :=
  (F.val.pred, fun i => (GroundTerm.toPolishList F.val.args)[i.val]?)

theorem boundedFactEncode_injective {sig : TypedSignature} {k : ℕ} :
    Function.Injective (boundedFactEncode (sig := sig) (k := k)) := by
  rintro ⟨⟨p₁, a₁⟩, hwt₁, hsz₁⟩ ⟨⟨p₂, a₂⟩, hwt₂, hsz₂⟩ heq
  have hp : p₁ = p₂ := congrArg Prod.fst heq
  subst hp
  have hfn : (fun i : Fin k => (GroundTerm.toPolishList a₁)[i.val]?) =
      (fun i : Fin k => (GroundTerm.toPolishList a₂)[i.val]?) := congrArg Prod.snd heq
  have hlen₁ : (GroundTerm.toPolishList a₁).length ≤ k := by
    rw [GroundTerm.length_toPolishList]
    rw [GroundFact.size_eq_succ_sizeList] at hsz₁; dsimp only at hsz₁; omega
  have hlen₂ : (GroundTerm.toPolishList a₂).length ≤ k := by
    rw [GroundTerm.length_toPolishList]
    rw [GroundFact.size_eq_succ_sizeList] at hsz₂; dsimp only at hsz₂; omega
  have hpol : GroundTerm.toPolishList a₁ = GroundTerm.toPolishList a₂ := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < k
    · exact congrFun hfn ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have ha : a₁ = a₂ := GroundTerm.toPolishList_injective hwt₁ hwt₂ hpol
  exact Subtype.ext (by simp [ha])

/-- Well-typed `δ`-configurations of `m` facts of size at most `k` with threshold `Dmax`. -/
abbrev ValidDeltaConfig (sig : TypedSignature) (m k Dmax : ℕ) : Type :=
  {W : DeltaConfig sig Dmax //
    W.facts.length = m ∧ ∀ F ∈ W.facts, GroundFact.WellTyped sig F ∧ F.size ≤ k}

/-- Injection of `ValidDeltaConfig sig m k Dmax` into
`(Fin m → BoundedFact sig k) × (Fin (m - 1) → TruncDiff Dmax)`. -/
@[expose] def validDeltaConfigEncode {sig : TypedSignature} {m k Dmax : ℕ}
    (W : ValidDeltaConfig sig m k Dmax) :
    (Fin m → BoundedFact sig k) × (Fin (m - 1) → TruncDiff Dmax) :=
  (fun i => ⟨W.val.facts[i.val]'(by rw [W.property.1]; exact i.isLt),
      W.property.2 _ (List.getElem_mem _)⟩,
   fun i => W.val.diffs[i.val]'(by rw [W.val.len_diffs, W.property.1]; exact i.isLt))

theorem validDeltaConfigEncode_injective {sig : TypedSignature} {m k Dmax : ℕ} :
    Function.Injective (validDeltaConfigEncode (sig := sig) (m := m) (k := k) (Dmax := Dmax)) := by
  rintro ⟨W₁, hlen₁, hwf₁⟩ ⟨W₂, hlen₂, hwf₂⟩ heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  apply Subtype.ext
  apply DeltaConfig.ext
  · apply List.ext_getElem (hlen₁.trans hlen₂.symm)
    intro i hi₁ hi₂
    exact congrArg Subtype.val (congrFun h1 ⟨i, hlen₁ ▸ hi₁⟩)
  · apply List.ext_getElem (by rw [W₁.len_diffs, W₂.len_diffs, hlen₁, hlen₂])
    intro i hi₁ hi₂
    exact congrFun h2 ⟨i, by rw [W₁.len_diffs, hlen₁] at hi₁; exact hi₁⟩

/-- Noncomputable `Fintype` instance on `BoundedFact sig k` for finite signatures `sig`. -/
noncomputable instance instFintypeBoundedFact {sig : TypedSignature}
    [Fintype sig.PredSym] [Fintype sig.FunSym] (k : ℕ) :
    Fintype (BoundedFact sig k) := by
  classical
  exact Fintype.ofInjective boundedFactEncode boundedFactEncode_injective

/-- Noncomputable `Fintype` instance on `ValidDeltaConfig sig m k Dmax` for finite signatures. -/
noncomputable instance instFintypeValidDeltaConfig {sig : TypedSignature}
    [Fintype sig.PredSym] [Fintype sig.FunSym] (m k Dmax : ℕ) :
    Fintype (ValidDeltaConfig sig m k Dmax) := by
  classical
  exact Fintype.ofInjective validDeltaConfigEncode validDeltaConfigEncode_injective

/-- Exact number `L_Σ(m, k, Dmax)` of valid `δ`-configurations of `m` facts of size `≤ k`. -/
noncomputable abbrev numDeltaConfigs (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (m k Dmax : ℕ) : ℕ :=
  Fintype.card (ValidDeltaConfig sig m k Dmax)

/-- **Lemma 1 (`lemma:numstates`, Section 5.1, `main.tex:674-681` & Appendix B,
`main.tex:1112-1131`)**: for a finite alphabet `sig` with `J = |PredSym|` predicate symbols and
`E = |FunSym|` constant/function symbols, `m ≥ 1` facts, fact-size bound `k ≥ 1`, and numeric
bound `Dmax`, the number of different `δ`-configurations satisfies
`L_Σ(m, k, Dmax) ≤ (Dmax + 2)^(m - 1) * J^m * (E + 2 * m * k)^(m * k)`. -/
theorem card_validDeltaConfig_le (sig : TypedSignature) [Fintype sig.PredSym] [Fintype sig.FunSym]
    {m k Dmax : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    numDeltaConfigs sig m k Dmax ≤
      (Dmax + 2) ^ (m - 1) *
        (Fintype.card sig.PredSym) ^ m *
        (Fintype.card sig.FunSym + 2 * m * k) ^ (m * k) := by
  have hbf : Fintype.card (BoundedFact sig k) ≤
      Fintype.card sig.PredSym * (Fintype.card sig.FunSym + 1) ^ k := by
    have h1 := Fintype.card_le_of_injective
      (boundedFactEncode (sig := sig) (k := k)) boundedFactEncode_injective
    simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_option, Fintype.card_fin] using h1
  have h1 : numDeltaConfigs sig m k Dmax ≤
      (Fintype.card (BoundedFact sig k)) ^ m * (Dmax + 2) ^ (m - 1) := by
    have h := Fintype.card_le_of_injective
      (validDeltaConfigEncode (sig := sig) (m := m) (k := k) (Dmax := Dmax))
      validDeltaConfigEncode_injective
    simpa [numDeltaConfigs, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      TruncDiff.card_eq] using h
  have h2 : (Fintype.card (BoundedFact sig k)) ^ m ≤
      (Fintype.card sig.PredSym) ^ m * (Fintype.card sig.FunSym + 1) ^ (m * k) := by
    calc (Fintype.card (BoundedFact sig k)) ^ m
        ≤ (Fintype.card sig.PredSym * (Fintype.card sig.FunSym + 1) ^ k) ^ m :=
          Nat.pow_le_pow_left hbf m
      _ = (Fintype.card sig.PredSym) ^ m * ((Fintype.card sig.FunSym + 1) ^ k) ^ m :=
          Nat.mul_pow _ _ _
      _ = (Fintype.card sig.PredSym) ^ m * (Fintype.card sig.FunSym + 1) ^ (m * k) := by
          rw [← pow_mul, Nat.mul_comm k m]
  have hbase : Fintype.card sig.FunSym + 1 ≤ Fintype.card sig.FunSym + 2 * m * k := by
    have hmk : 1 ≤ m * k := Nat.mul_pos hm hk
    have h2mk : 2 * m * k = 2 * (m * k) := Nat.mul_assoc 2 m k
    omega
  have h3 : (Fintype.card sig.FunSym + 1) ^ (m * k) ≤
      (Fintype.card sig.FunSym + 2 * m * k) ^ (m * k) :=
    Nat.pow_le_pow_left hbase (m * k)
  calc numDeltaConfigs sig m k Dmax
      ≤ (Fintype.card (BoundedFact sig k)) ^ m * (Dmax + 2) ^ (m - 1) := h1
    _ = (Dmax + 2) ^ (m - 1) * (Fintype.card (BoundedFact sig k)) ^ m := Nat.mul_comm _ _
    _ ≤ (Dmax + 2) ^ (m - 1) *
          ((Fintype.card sig.PredSym) ^ m * (Fintype.card sig.FunSym + 1) ^ (m * k)) :=
        Nat.mul_le_mul_left _ h2
    _ ≤ (Dmax + 2) ^ (m - 1) *
          ((Fintype.card sig.PredSym) ^ m * (Fintype.card sig.FunSym + 2 * m * k) ^ (m * k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = (Dmax + 2) ^ (m - 1) * (Fintype.card sig.PredSym) ^ m *
          (Fintype.card sig.FunSym + 2 * m * k) ^ (m * k) := (Nat.mul_assoc _ _ _).symm

/-! ### Lemma 2 (`lem:lengthPSPACE`): Cycle Construction & Reachability Bounds -/

/-- Abstract finite-state cycle lemma: in any transition system on a finite state space `α`,
a compliant trace of length `L ≥ Fintype.card α` contains a repeated state and hence extends to
an infinite compliant trace. -/
theorem exists_inf_compliant_of_card_le {α : Type*} [Fintype α]
    {step : α → α → Prop} {bad : α → Prop} {x₀ : α} {L : ℕ} (hL : Fintype.card α ≤ L)
    (seq : Fin (L + 1) → α) (hstart : seq 0 = x₀)
    (hstep : ∀ i : Fin L, step (seq i.castSucc) (seq i.succ))
    (hcomp : ∀ i : Fin (L + 1), ¬ bad (seq i)) :
    ∃ inf : ℕ → α, inf 0 = x₀ ∧ (∀ i, step (inf i) (inf (i + 1))) ∧ (∀ i, ¬ bad (inf i)) := by
  have hlt : Fintype.card α < Fintype.card (Fin (L + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hlt
  have hab : ∃ a b : Fin (L + 1), a.val < b.val ∧ seq a = seq b := by
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt' | hgt'
    · exact ⟨i, j, hlt', heq⟩
    · exact ⟨j, i, hgt', heq.symm⟩
  obtain ⟨a, b, hlt_ab, heq_ab⟩ := hab
  let p := b.val - a.val
  have hp_pos : 0 < p := by omega
  let idx : ℕ → Fin (L + 1) := fun n =>
    if hn : n < a.val then ⟨n, by omega⟩
    else ⟨a.val + (n - a.val) % p, by
      have := Nat.mod_lt (n - a.val) hp_pos
      omega⟩
  let inf : ℕ → α := fun n => seq (idx n)
  have hidx_zero : idx 0 = 0 := by
    dsimp only [idx]
    split_ifs with h
    · rfl
    · have ha0 : a.val = 0 := by omega
      exact Fin.ext (by simp [ha0])
  refine ⟨inf, by simp [inf, hidx_zero, hstart], fun n => ?_, fun n => hcomp (idx n)⟩
  dsimp only [inf, idx]
  by_cases hn : n + 1 < a.val
  · have hn0 : n < a.val := by omega
    simp only [dite_eq_left hn0, dite_eq_left hn]
    exact hstep ⟨n, by omega⟩
  · by_cases hn0 : n < a.val
    · have hna : n + 1 = a.val := by omega
      rw [dite_eq_left hn0, dite_eq_right hn]
      simp only [hna, Nat.sub_self, Nat.zero_mod, Nat.add_zero]
      have := hstep ⟨n, by omega⟩
      simpa only [Fin.castSucc_mk, Fin.succ_mk, hna] using this
    · have hn1 : ¬ (n + 1 < a.val) := by omega
      simp only [dite_eq_right hn0, dite_eq_right hn1]
      set r := (n - a.val) % p
      have hr_lt : r < p := Nat.mod_lt _ hp_pos
      have hsub_succ : n + 1 - a.val = (n - a.val) + 1 := by omega
      by_cases hwrap : r + 1 < p
      · have hmod : (n + 1 - a.val) % p = r + 1 := by
          rw [hsub_succ, Nat.add_mod]
          change (r + 1 % p) % p = r + 1
          have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, Nat.mod_eq_of_lt hwrap]
        have hstep_r := hstep ⟨a.val + r, by omega⟩
        have hidx2 : (⟨a.val + (n + 1 - a.val) % p, by
            have := Nat.mod_lt (n + 1 - a.val) hp_pos; omega⟩ : Fin (L + 1)) =
            (⟨a.val + r, by omega⟩ : Fin L).succ := by
          apply Fin.ext
          simp only [Fin.succ_mk, hmod]
          omega
        rw [hidx2]
        exact hstep_r
      · have hr_eq : r + 1 = p := by omega
        have hmod : (n + 1 - a.val) % p = 0 := by
          rw [hsub_succ, Nat.add_mod]
          change (r + 1 % p) % p = 0
          by_cases hp1 : p = 1
          · rw [hp1, Nat.mod_one]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < p), hr_eq, Nat.mod_self]
        have hstep_r := hstep ⟨a.val + r, by omega⟩
        have hb_eq : (⟨a.val + r, by omega⟩ : Fin L).succ = b := Fin.ext (by simp; omega)
        rw [hb_eq, ← heq_ab] at hstep_r
        have hidx2 : (⟨a.val + (n + 1 - a.val) % p, by
            have := Nat.mod_lt (n + 1 - a.val) hp_pos; omega⟩ : Fin (L + 1)) = a :=
          Fin.ext (by simp [hmod])
        rw [hidx2]
        exact hstep_r

/-- Every configuration with fact-size bound `k` projects into `ValidDeltaConfig`. -/
theorem toDeltaConfig_valid {sig : TypedSignature} [LinearOrder (GroundFact sig)]
    {Dmax k : ℕ} {S : Configuration sig} (hsz : S.FactSizeBounded k) :
    (toDeltaConfig Dmax S).facts.length = S.card ∧
    ∀ F ∈ (toDeltaConfig Dmax S).facts, GroundFact.WellTyped sig F ∧ F.size ≤ k := by
  refine ⟨by simp [sortedFacts_length], fun F hF => ?_⟩
  simp only [toDeltaConfig_facts, List.mem_map] at hF
  obtain ⟨tf, htf, rfl⟩ := hF
  have hmem : tf ∈ S.toMultiset := by
    rw [← sortedFacts_coe S, Multiset.mem_coe]; exact htf
  exact ⟨S.toMultiset_wellTyped hmem, hsz tf hmem⟩

/-- **Lemma 2 (`lem:lengthPSPACE`, Section 5.1, `main.tex:695-698`)**:
given a finite alphabet `sig`, timed MSR `A`, critical specification `CS`, fact count `m`,
fact-size bound `k`, and numeric bound `Dmax`: if there is a compliant lazy `δ`-trace starting
from `W₀` of length `L ≥ L_Σ(m, k, Dmax)` staying within valid `δ`-configurations of `m` facts
of size `≤ k`, then there is an infinite compliant lazy `δ`-trace starting from `W₀`. -/
theorem exists_inf_compliant_deltaTrace_of_length_bound {sig : TypedSignature}
    [Fintype sig.PredSym] [Fintype sig.FunSym] [LinearOrder (GroundFact sig)]
    {Dmax m k L : ℕ} {A : TimedMSR sig} {CS : CriticalSpec sig}
    {W₀ : DeltaConfig sig Dmax}
    (hL : numDeltaConfigs sig m k Dmax ≤ L)
    (Q : FiniteDeltaTrace A Dmax W₀ L)
    (hvalid : ∀ i : Fin (L + 1),
      (Q.cfg i).facts.length = m ∧
      ∀ F ∈ (Q.cfg i).facts, GroundFact.WellTyped sig F ∧ F.size ≤ k)
    (hcomp : ∀ i : Fin (L + 1), ¬ DeltaCritical CS Dmax (Q.cfg i)) :
    ∃ Qinf : InfDeltaTrace A Dmax W₀, ∀ i : ℕ, ¬ DeltaCritical CS Dmax (Qinf.cfg i) := by
  let seq : Fin (L + 1) → ValidDeltaConfig sig m k Dmax :=
    fun i => ⟨Q.cfg i, hvalid i⟩
  let W₀' : ValidDeltaConfig sig m k Dmax := ⟨W₀, Q.start_eq ▸ hvalid 0⟩
  obtain ⟨inf, hstart, hstep, hbad⟩ := exists_inf_compliant_of_card_le
    (α := ValidDeltaConfig sig m k Dmax)
    (step := fun u v => DeltaLazyStep A Dmax u.val v.val)
    (bad := fun u => DeltaCritical CS Dmax u.val)
    (x₀ := W₀') hL seq (Subtype.ext Q.start_eq) (fun i => Q.step_valid i) hcomp
  exact ⟨⟨fun i => (inf i).val, congrArg Subtype.val hstart, hstep⟩, hbad⟩

/-- Shortest-path bound on a finite graph: if `y` is reachable from `x` in any number of steps
along `step` on a finite type `α`, then `y` is reachable in at most `Fintype.card α` steps. -/
theorem reachable_within_card {α : Type*} [Fintype α] {step : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen step x y) :
    ∃ (L : ℕ) (seq : Fin (L + 1) → α),
      L ≤ Fintype.card α ∧ seq 0 = x ∧ seq (Fin.last L) = y ∧
      ∀ i : Fin L, step (seq i.castSucc) (seq i.succ) := by
  have hex : ∃ L : ℕ, ∃ seq : Fin (L + 1) → α,
      seq 0 = x ∧ seq (Fin.last L) = y ∧
      ∀ i : Fin L, step (seq i.castSucc) (seq i.succ) := by
    induction h with
    | refl => exact ⟨0, fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩
    | @tail b c _ hbc ih =>
      obtain ⟨L, seq, h0, hlast, hsteps⟩ := ih
      let seq' : Fin (L + 2) → α := fun i =>
        if hi : i.val ≤ L then seq ⟨i.val, Nat.lt_succ_of_le hi⟩ else c
      refine ⟨L + 1, seq', by simp [seq', h0], by simp [seq'], fun i => ?_⟩
      by_cases hi : i.val < L
      · simp only [seq', Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ L),
          dite_eq_left (by omega : i.val + 1 ≤ L)]
        exact hsteps ⟨i.val, hi⟩
      · have heq : i.val = L := by omega
        simp only [seq', Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : i.val ≤ L),
          dite_eq_right (by omega : ¬ (i.val + 1 ≤ L))]
        have hidx : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (L + 1)) = Fin.last L :=
          Fin.ext heq
        rw [hidx, hlast]
        exact hbc
  classical
  let L := Nat.find hex
  obtain ⟨seq, h0, hlast, hsteps⟩ := Nat.find_spec hex
  refine ⟨L, seq, ?_, h0, hlast, hsteps⟩
  by_contra hgt
  have hcard_lt : Fintype.card α < Fintype.card (Fin (L + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hcard_lt
  have hab : ∃ a b : Fin (L + 1), a.val < b.val ∧ seq a = seq b := by
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt' | hgt'
    · exact ⟨i, j, hlt', heq⟩
    · exact ⟨j, i, hgt', heq.symm⟩
  obtain ⟨a, b, hlt_ab, heq_ab⟩ := hab
  let d := b.val - a.val
  let L' := L - d
  have hL'_lt : L' < L := by omega
  let seq' : Fin (L' + 1) → α := fun k =>
    if hk : k.val ≤ a.val then seq ⟨k.val, by omega⟩ else seq ⟨k.val + d, by omega⟩
  have hshort : ∃ s : Fin (L' + 1) → α,
      s 0 = x ∧ s (Fin.last L') = y ∧ ∀ k : Fin L', step (s k.castSucc) (s k.succ) := by
    refine ⟨seq', by simp [seq', h0], ?_, fun k => ?_⟩
    · dsimp only [seq']
      split_ifs with hk
      · have hlast_val : (Fin.last L').val = L' := rfl
        have hle_a : L' ≤ a.val := hlast_val ▸ hk
        have hbL : b.val = L := by omega
        have haL : a.val = L' := by omega
        have h1 : (⟨(Fin.last L').val, by omega⟩ : Fin (L + 1)) = a := Fin.ext (by simp [haL])
        have h2 : b = Fin.last L := Fin.ext hbL
        rw [h1, heq_ab, h2, hlast]
      · have h1 : (⟨(Fin.last L').val + d, by omega⟩ : Fin (L + 1)) = Fin.last L :=
          Fin.ext (by simp [L', d]; omega)
        rw [h1, hlast]
    · by_cases hk : k.val + 1 ≤ a.val
      · simp only [seq', Fin.val_castSucc, Fin.val_succ, dite_eq_left (by omega : k.val ≤ a.val),
          dite_eq_left hk]
        exact hsteps ⟨k.val, by omega⟩
      · by_cases hk0 : k.val ≤ a.val
        · have hka : k.val = a.val := by omega
          simp only [seq', Fin.val_castSucc, Fin.val_succ, dite_eq_left hk0, dite_eq_right hk]
          have h1 : (⟨k.val, by omega⟩ : Fin (L + 1)) = a := Fin.ext hka
          have h2 : (⟨k.val + 1 + d, by omega⟩ : Fin (L + 1)) =
              (⟨b.val, by omega⟩ : Fin L).succ := Fin.ext (by simp [d]; omega)
          rw [h1, heq_ab, h2]
          exact hsteps ⟨b.val, by omega⟩
        · simp only [seq', Fin.val_castSucc, Fin.val_succ, dite_eq_right hk0, dite_eq_right hk]
          have h2 : (⟨k.val + 1 + d, by omega⟩ : Fin (L + 1)) =
              (⟨k.val + d, by omega⟩ : Fin L).succ := Fin.ext (by simp; omega)
          rw [h2]
          exact hsteps ⟨k.val + d, by omega⟩
  exact Nat.find_min hex hL'_lt hshort

/-- Lasso characterization on a finite state space: an infinite compliant path from `x₀` exists if
and only if `x₀` is non-bad and there exist states `u, v` with a compliant path `x₀ →* u` of length
`≤ |α|`, a compliant edge `u → v`, and a compliant path `v →* u` of length `≤ |α|`. -/
theorem exists_inf_compliant_iff_lasso {α : Type*} [Fintype α]
    {step : α → α → Prop} {bad : α → Prop} {x₀ : α} :
    (∃ inf : ℕ → α, inf 0 = x₀ ∧ (∀ i, step (inf i) (inf (i + 1))) ∧ (∀ i, ¬ bad (inf i))) ↔
      ¬ bad x₀ ∧ ∃ u v : α,
        (∃ L₁ ≤ Fintype.card α, ∃ s₁ : Fin (L₁ + 1) → α,
          s₁ 0 = x₀ ∧ s₁ (Fin.last L₁) = u ∧
          ∀ i : Fin L₁, ¬ bad (s₁ i.castSucc) ∧ ¬ bad (s₁ i.succ) ∧
            step (s₁ i.castSucc) (s₁ i.succ)) ∧
        (¬ bad u ∧ ¬ bad v ∧ step u v) ∧
        (∃ L₂ ≤ Fintype.card α, ∃ s₂ : Fin (L₂ + 1) → α,
          s₂ 0 = v ∧ s₂ (Fin.last L₂) = u ∧
          ∀ i : Fin L₂, ¬ bad (s₂ i.castSucc) ∧ ¬ bad (s₂ i.succ) ∧
            step (s₂ i.castSucc) (s₂ i.succ)) := by
  let cstep : α → α → Prop := fun a b => ¬ bad a ∧ ¬ bad b ∧ step a b
  constructor
  · rintro ⟨inf, h0, hstep, hcomp⟩
    have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card α + 1) => inf k.val) hlt
    have hab : ∃ a b : ℕ, a < b ∧ inf a = inf b := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt' | hgt'
      · exact ⟨i.val, j.val, hlt', heq⟩
      · exact ⟨j.val, i.val, hgt', heq.symm⟩
    obtain ⟨a, b, hlt_ab, heq_ab⟩ := hab
    have hreach : ∀ p q, p ≤ q → Relation.ReflTransGen cstep (inf p) (inf q) := by
      intro p q hpq
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
      clear hpq
      induction d with
      | zero => exact .refl
      | succ d ih =>
        exact ih.tail ⟨hcomp (p + d), hcomp (p + d + 1), hstep (p + d)⟩
    have hr1 := reachable_within_card (h0 ▸ hreach 0 a (Nat.zero_le a))
    have hr2 := reachable_within_card (heq_ab ▸ hreach (a + 1) b (by omega))
    obtain ⟨L₁, s₁, hL₁, hs₁0, hs₁l, hs₁⟩ := hr1
    obtain ⟨L₂, s₂, hL₂, hs₂0, hs₂l, hs₂⟩ := hr2
    exact ⟨h0 ▸ hcomp 0, inf a, inf (a + 1),
      ⟨L₁, hL₁, s₁, hs₁0, hs₁l, hs₁⟩,
      ⟨hcomp a, hcomp (a + 1), hstep a⟩,
      ⟨L₂, hL₂, s₂, hs₂0, hs₂l, hs₂⟩⟩
  · rintro ⟨hnb0, u, v, ⟨L₁, -, s₁, hs₁0, hs₁l, hs₁⟩, ⟨hnu, hnv, huv⟩,
      ⟨L₂, -, s₂, hs₂0, hs₂l, hs₂⟩⟩
    let period := L₂ + 1
    have hper_pos : 0 < period := Nat.succ_pos L₂
    let inf : ℕ → α := fun n =>
      if h : n ≤ L₁ then s₁ ⟨n, Nat.lt_succ_of_le h⟩
      else
        let r := (n - L₁) % period
        if hr : r = 0 then u
        else s₂ ⟨r - 1, by have := Nat.mod_lt (n - L₁) hper_pos; omega⟩
    have hinf_L1 : inf L₁ = u := by
      simp only [inf, dite_eq_left le_rfl]
      exact hs₁l
    have hinf_comp : ∀ n, ¬ bad (inf n) := by
      intro n
      dsimp only [inf]
      split_ifs with h hr
      · by_cases h0 : n = 0
        · subst h0; simpa [hs₁0] using hnb0
        · have hb := (hs₁ ⟨n - 1, by omega⟩).2.1
          have hidx : (⟨n - 1, by omega⟩ : Fin L₁).succ = ⟨n, Nat.lt_succ_of_le h⟩ :=
            Fin.ext (by simp; omega)
          rwa [hidx] at hb
      · exact hnu
      · have hmod_lt : (n - L₁) % period < period := Nat.mod_lt _ hper_pos
        by_cases hr1 : (n - L₁) % period - 1 = 0
        · have hidx : (⟨(n - L₁) % period - 1, by omega⟩ : Fin (L₂ + 1)) = 0 := Fin.ext hr1
          rw [hidx, hs₂0]; exact hnv
        · have hb := (hs₂ ⟨(n - L₁) % period - 2, by omega⟩).2.1
          have hidx : (⟨(n - L₁) % period - 2, by omega⟩ : Fin L₂).succ =
              ⟨(n - L₁) % period - 1, by omega⟩ := Fin.ext (by simp; omega)
          rwa [hidx] at hb
    refine ⟨inf, by simp [inf, hs₁0], fun n => ?_, hinf_comp⟩
    by_cases hn : n < L₁
    · simp only [inf, dite_eq_left (by omega : n ≤ L₁), dite_eq_left (by omega : n + 1 ≤ L₁)]
      exact (hs₁ ⟨n, hn⟩).2.2
    · by_cases hne : n = L₁
      · subst hne
        rw [hinf_L1]
        have hnot : ¬ (n + 1 ≤ n) := by omega
        simp only [inf, dite_eq_right hnot, Nat.add_sub_cancel_left]
        by_cases hL2 : L₂ = 0
        · have hper : period = 1 := by omega
          simp only [hper, Nat.mod_one, ↓reduceDIte]
          have hvu : v = u := hs₂0.symm.trans (by
            have : (0 : Fin (L₂ + 1)) = Fin.last L₂ := Fin.ext (by simp [hL2])
            rw [this]; exact hs₂l)
          exact hvu ▸ huv
        · have hmod1 : 1 % period = 1 := Nat.mod_eq_of_lt (by omega)
          have hne0 : (1 % period) ≠ 0 := by omega
          simp only [dite_eq_right hne0]
          have h0 : (⟨1 % period - 1, by omega⟩ : Fin (L₂ + 1)) = 0 := Fin.ext (by simp [hmod1])
          rw [h0, hs₂0]
          exact huv
      · have hnot1 : ¬ (n ≤ L₁) := by omega
        have hnot2 : ¬ (n + 1 ≤ L₁) := by omega
        simp only [inf, dite_eq_right hnot1, dite_eq_right hnot2]
        set r := (n - L₁) % period
        have hr_lt : r < period := Nat.mod_lt _ hper_pos
        have hsub : n + 1 - L₁ = (n - L₁) + 1 := by omega
        by_cases hr0 : r = 0
        · rw [dite_eq_left hr0]
          by_cases hL2 : L₂ = 0
          · have hper : period = 1 := by omega
            simp only [hper, Nat.mod_one, ↓reduceDIte]
            have hvu : v = u := hs₂0.symm.trans (by
              have : (0 : Fin (L₂ + 1)) = Fin.last L₂ := Fin.ext (by simp [hL2])
              rw [this]; exact hs₂l)
            exact hvu ▸ huv
          · have hmod : (n + 1 - L₁) % period = 1 := by
              rw [hsub, Nat.add_mod, show (n - L₁) % period = 0 from hr0, Nat.zero_add,
                Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < period)]
            simp only [dite_eq_right (by omega : (n + 1 - L₁) % period ≠ 0)]
            have h0 : (⟨(n + 1 - L₁) % period - 1, by omega⟩ : Fin (L₂ + 1)) = 0 :=
              Fin.ext (by simp [hmod])
            rw [h0, hs₂0]; exact huv
        · rw [dite_eq_right hr0]
          by_cases hwrap : r + 1 < period
          · have hmod : (n + 1 - L₁) % period = r + 1 := by
              rw [hsub, Nat.add_mod, show (n - L₁) % period = r from rfl,
                Nat.mod_eq_of_lt (by omega : 1 < period), Nat.mod_eq_of_lt hwrap]
            simp only [dite_eq_right (by omega : (n + 1 - L₁) % period ≠ 0)]
            have hstep2 := (hs₂ ⟨r - 1, by omega⟩).2.2
            have h1 : (⟨r - 1, by omega⟩ : Fin L₂).castSucc = ⟨r - 1, by omega⟩ := rfl
            have h2 : (⟨r - 1, by omega⟩ : Fin L₂).succ =
                ⟨(n + 1 - L₁) % period - 1, by omega⟩ := Fin.ext (by simp [hmod]; omega)
            rw [← h1, ← h2]
            exact hstep2
          · have hr_eq : r + 1 = period := by omega
            have hmod : (n + 1 - L₁) % period = 0 := by
              rw [hsub, Nat.add_mod]
              change (r + 1 % period) % period = 0
              by_cases hp1 : period = 1
              · rw [hp1, Nat.mod_one]
              · rw [Nat.mod_eq_of_lt (by omega : 1 < period), hr_eq, Nat.mod_self]
            simp only [dite_eq_left hmod]
            have hstep2 := (hs₂ ⟨r - 1, by omega⟩).2.2
            have h1 : (⟨r - 1, by omega⟩ : Fin L₂).castSucc = ⟨r - 1, by omega⟩ := rfl
            have h2 : (⟨r - 1, by omega⟩ : Fin L₂).succ = Fin.last L₂ :=
              Fin.ext (by simp; omega)
            rw [h1, h2, hs₂l] at hstep2
            exact hstep2

/-- **Realizability lasso characterization over `δ`-configurations**: for a PTS `A` with fact-size
invariant `k` and numeric bound `Dmax`, `Realizable A CS S₀` holds iff `W₀ = δ(S₀)` is non-critical
and there exist valid `δ`-configurations `u, v` with a compliant lazy path `W₀ →* u` of length
`≤ L`, a compliant lazy edge `u → v`, and a compliant lazy path `v →* u` of length `≤ L`, where
`L = L_Σ(S₀.card, k, Dmax)`. -/
theorem realizable_iff_delta_lasso {sig : TypedSignature}
    [Fintype sig.PredSym] [Fintype sig.FunSym] [LinearOrder (GroundFact sig)]
    {Dmax k : ℕ} {A : TimedMSR sig} {CS : CriticalSpec sig}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    {S₀ : Configuration sig} (hfb₀ : S₀.FutureBounded Dmax) (hsz₀ : S₀.FactSizeBounded k)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k) :
    let W₀ : ValidDeltaConfig sig S₀.card k Dmax :=
      ⟨toDeltaConfig Dmax S₀, toDeltaConfig_valid hsz₀⟩
    let step : ValidDeltaConfig sig S₀.card k Dmax → ValidDeltaConfig sig S₀.card k Dmax → Prop :=
      fun u v => DeltaLazyStep A Dmax u.val v.val
    let bad : ValidDeltaConfig sig S₀.card k Dmax → Prop :=
      fun u => DeltaCritical CS Dmax u.val
    Realizable A CS S₀ ↔
      ¬ bad W₀ ∧ ∃ u v : ValidDeltaConfig sig S₀.card k Dmax,
        (∃ L₁ ≤ numDeltaConfigs sig S₀.card k Dmax,
          ∃ s₁ : Fin (L₁ + 1) → ValidDeltaConfig sig S₀.card k Dmax,
            s₁ 0 = W₀ ∧ s₁ (Fin.last L₁) = u ∧
            ∀ i : Fin L₁, ¬ bad (s₁ i.castSucc) ∧ ¬ bad (s₁ i.succ) ∧
              step (s₁ i.castSucc) (s₁ i.succ)) ∧
        (¬ bad u ∧ ¬ bad v ∧ step u v) ∧
        (∃ L₂ ≤ numDeltaConfigs sig S₀.card k Dmax,
          ∃ s₂ : Fin (L₂ + 1) → ValidDeltaConfig sig S₀.card k Dmax,
            s₂ 0 = v ∧ s₂ (Fin.last L₂) = u ∧
            ∀ i : Fin L₂, ¬ bad (s₂ i.castSucc) ∧ ¬ bad (s₂ i.succ) ∧
              step (s₂ i.castSucc) (s₂ i.succ)) := by
  intro W₀ step bad
  rw [progressive_realizable_iff hprog, ← exists_inf_compliant_iff_lasso (x₀ := W₀)]
  constructor
  · rintro ⟨P, hPlazy, hPcomp⟩
    have hPsz : ∀ n, (P.cfg n).FactSizeBounded k := by
      intro n
      induction n with
      | zero => simpa [P.start_eq] using hsz₀
      | succ n ih => exact hsz_inv _ _ ih (hPlazy n)
    have hPvalid : ∀ n, (toDeltaConfig Dmax (P.cfg n)).facts.length = S₀.card ∧
        ∀ F ∈ (toDeltaConfig Dmax (P.cfg n)).facts, GroundFact.WellTyped sig F ∧ F.size ≤ k := by
      intro n
      have hcard := balanced_infTrace_card hprog.1 P n
      simpa [hcard] using toDeltaConfig_valid (Dmax := Dmax) (hPsz n)
    refine ⟨fun n => ⟨toDeltaConfig Dmax (P.cfg n), hPvalid n⟩,
      Subtype.ext (by simp [W₀, P.start_eq]), fun n => ?_, fun n => ?_⟩
    · exact ⟨decide ((P.cfg n).globalTime < (P.cfg (n + 1)).globalTime),
        P.cfg n, P.cfg (n + 1), P.futureBounded hA hfb₀ n, rfl, rfl, hPlazy n, decide_eq_true_iff⟩
    · change ¬ DeltaCritical CS Dmax (toDeltaConfig Dmax (P.cfg n))
      rw [deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb₀ n)]
      exact hPcomp n
  · rintro ⟨inf, h0, hstep, hcomp⟩
    exact (compliant_infTrace_iff_deltaTrace hA hCS hfb₀).mpr
      ⟨⟨fun n => (inf n).val, congrArg Subtype.val h0, hstep⟩, hcomp⟩

/-- **Survivability bounded-reachability characterization over `δ`-configurations**: for a PTS `A`
with fact-size invariant `k` and numeric bound `Dmax`, `Survivable A CS S₀` holds iff no critical
valid `δ`-configuration is reachable from `δ(S₀)` in at most `L_Σ(S₀.card, k, Dmax)` lazy steps. -/
theorem survivable_iff_no_delta_critical_within_bound {sig : TypedSignature}
    [Fintype sig.PredSym] [Fintype sig.FunSym] [LinearOrder (GroundFact sig)]
    {Dmax k : ℕ} {A : TimedMSR sig} {CS : CriticalSpec sig}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    {S₀ : Configuration sig} (hfb₀ : S₀.FutureBounded Dmax) (hsz₀ : S₀.FactSizeBounded k)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k) :
    let W₀ : ValidDeltaConfig sig S₀.card k Dmax :=
      ⟨toDeltaConfig Dmax S₀, toDeltaConfig_valid hsz₀⟩
    let step : ValidDeltaConfig sig S₀.card k Dmax → ValidDeltaConfig sig S₀.card k Dmax → Prop :=
      fun u v => DeltaLazyStep A Dmax u.val v.val
    let bad : ValidDeltaConfig sig S₀.card k Dmax → Prop :=
      fun u => DeltaCritical CS Dmax u.val
    Survivable A CS S₀ ↔
      ¬ ∃ (L : ℕ) (seq : Fin (L + 1) → ValidDeltaConfig sig S₀.card k Dmax),
        L ≤ numDeltaConfigs sig S₀.card k Dmax ∧ seq 0 = W₀ ∧ bad (seq (Fin.last L)) ∧
        ∀ i : Fin L, step (seq i.castSucc) (seq i.succ) := by
  intro W₀ step bad
  rw [progressive_survivable_iff_no_critical_reachable hprog]
  apply not_congr
  constructor
  · rintro ⟨L, P, hPlazy, hPcrit⟩
    have hPsz : ∀ i : Fin (L + 1), (P.cfg i).FactSizeBounded k := by
      intro ⟨i, hi⟩
      induction i with
      | zero => simpa [P.start_eq] using hsz₀
      | succ i ih => exact hsz_inv _ _ (ih (by omega)) (hPlazy ⟨i, by omega⟩)
    have hPvalid : ∀ i : Fin (L + 1),
        (toDeltaConfig Dmax (P.cfg i)).facts.length = S₀.card ∧
        ∀ F ∈ (toDeltaConfig Dmax (P.cfg i)).facts, GroundFact.WellTyped sig F ∧ F.size ≤ k := by
      intro i
      have hcard := balanced_finiteTrace_card hprog.1 P i
      simpa [hcard] using toDeltaConfig_valid (Dmax := Dmax) (hPsz i)
    let u : ValidDeltaConfig sig S₀.card k Dmax :=
      ⟨toDeltaConfig Dmax (P.cfg (Fin.last L)), hPvalid (Fin.last L)⟩
    have hreach : Relation.ReflTransGen step W₀ u := by
      have haux : ∀ n (hn : n ≤ L),
          Relation.ReflTransGen step W₀ ⟨toDeltaConfig Dmax (P.cfg ⟨n, by omega⟩),
            hPvalid ⟨n, by omega⟩⟩ := by
        intro n
        induction n with
        | zero =>
          intro _
          have heqW₀ : (⟨toDeltaConfig Dmax (P.cfg ⟨0, by omega⟩), hPvalid ⟨0, by omega⟩⟩ :
              ValidDeltaConfig sig S₀.card k Dmax) = W₀ :=
            Subtype.ext (by simp [W₀, P.start_eq])
          exact heqW₀.symm ▸ .refl
        | succ n ih =>
          intro hn
          refine (ih (by omega)).tail ?_
          exact ⟨decide ((P.cfg ⟨n, by omega⟩).globalTime < (P.cfg ⟨n + 1, by omega⟩).globalTime),
            P.cfg ⟨n, by omega⟩, P.cfg ⟨n + 1, by omega⟩,
            P.futureBounded hA hfb₀ ⟨n, by omega⟩, rfl, rfl, hPlazy ⟨n, by omega⟩,
            decide_eq_true_iff⟩
      exact haux L le_rfl
    obtain ⟨L', seq, hL', h0, hlast, hsteps⟩ := reachable_within_card hreach
    refine ⟨L', seq, hL', h0, ?_, hsteps⟩
    rw [hlast]
    change DeltaCritical CS Dmax (toDeltaConfig Dmax (P.cfg (Fin.last L)))
    rw [deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb₀ (Fin.last L))]
    exact hPcrit
  · rintro ⟨L, seq, -, h0, hbad, hsteps⟩
    obtain ⟨P, hPlazy, hPcrit⟩ := (critical_reachable_iff_delta hA hCS hfb₀ L).mpr
      ⟨⟨fun i => (seq i).val, congrArg Subtype.val h0, hsteps⟩, hbad⟩
    exact ⟨L, P, hPlazy, hPcrit⟩

end Papers.arxiv_1606_07886
