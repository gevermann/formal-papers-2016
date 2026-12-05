module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Cuckoo Filter:
   Simplification and Analysis", arXiv:1604.06067v1, https://arxiv.org/abs/1604.06067v1. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_1604_06067.Defs
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blocked Cuckoo Hashing: Hall Criterion, Augmenting Paths, and Analytic Bounds

Combinatorial and analytic foundations supporting the first-principles proof of blocked cuckoo
hashing failure probability (`Papers.arxiv_1604_06067.BlockedCuckoo`, citing Section 2.3 and
Section 4.2 of David Eppstein's *"Cuckoo Filter: Simplification and Analysis"*,
`arXiv:1604.06067v1`, `main.tex:90-97, 181-197`).

## Main definitions

* `Papers.arxiv_1604_06067.CuckooStep`: one directed cuckoo eviction step between cells.
* `Papers.arxiv_1604_06067.Augmentable`: reachability of a non-full cell (`load < b`) via
  zero or more cuckoo eviction steps (`main.tex:94, 122`).

## Main results

* `Papers.arxiv_1604_06067.hasValidPlacement_iff_forall_card_le`: Hall's Marriage Theorem
  characterization of blocked cuckoo placements (`main.tex:84, 92-94`).
* `Papers.arxiv_1604_06067.augmentable_iff_hasValidPlacement_snoc`: augmenting-path soundness
  and completeness for element insertion (`main.tex:94, 122`).
* `Papers.arxiv_1604_06067.kmw_exponent_bound`: elementary analytic bound showing the tilted
  Hall union-bound exponent is strictly negative for `0 < δ ≤ 1 / 2` and
  `b ≥ 1 + ln (1 / δ) / (1 - ln 2)`.
* `Papers.arxiv_1604_06067.uniform_pi_count_ge_le_choose_pow` and
  `uniform_pi_count_ge_le_tilt`: binomial union-bound and tilted exponential Markov inequalities
  for i.i.d. uniform draws.
-/

public section

namespace Papers.arxiv_1604_06067

open Finset

/-! ### Part 1: Hall's Marriage Theorem characterization of blocked cuckoo placement -/

/-- **Hall criterion for blocked cuckoo hashing**: `r` elements with cell pairs `loc` admit a
valid placement into `m` cells of capacity `b` if and only if every cell subset `T ⊆ Fin m`
contains at most `b * #T` elements with both endpoints in `T` (`main.tex:84, 92-94`). -/
theorem hasValidPlacement_iff_forall_card_le {m r : ℕ} (b : ℕ) (loc : Fin r → Fin m × Fin m) :
    HasValidPlacement b loc ↔
      ∀ T : Finset (Fin m),
        (Finset.univ.filter fun i : Fin r => (loc i).1 ∈ T ∧ (loc i).2 ∈ T).card ≤ b * T.card := by
  let slots : Fin r → Finset (Fin m × Fin b) :=
    fun i => ({(loc i).1, (loc i).2} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin b))
  have hHall := Finset.all_card_le_biUnion_card_iff_existsInjective' slots
  have hInj : HasValidPlacement b loc ↔
      ∃ f : Fin r → Fin m × Fin b, Function.Injective f ∧ ∀ i, f i ∈ slots i := by
    rw [hasValidPlacement_iff]
    constructor
    · rintro ⟨assign, hmem, hcap⟩
      let rank : (c : Fin m) → { i : Fin r // assign i = c } ≃
          Fin (Finset.univ.filter fun i : Fin r => assign i = c).card :=
        fun c =>
          (Equiv.subtypeEquivRight fun i => by simp only [Finset.mem_filter, Finset.mem_univ,
            true_and]).symm.trans (Finset.equivFin _)
      refine ⟨fun i => (assign i, Fin.castLE (hcap (assign i)) (rank (assign i) ⟨i, rfl⟩)),
        ?_, ?_⟩
      · intro i j hij
        have hc : assign i = assign j := (Prod.mk.inj hij).1
        have hr : (Fin.castLE (hcap (assign i)) (rank (assign i) ⟨i, rfl⟩)).val =
            (Fin.castLE (hcap (assign j)) (rank (assign j) ⟨j, rfl⟩)).val :=
          congrArg Fin.val (Prod.mk.inj hij).2
        simp only [Fin.val_castLE] at hr
        have heq : rank (assign j) ⟨i, hc⟩ = rank (assign j) ⟨j, rfl⟩ := by
          apply Fin.ext
          have hsub : ∀ {c₁ c₂ : Fin m} (h : c₁ = c₂) (x : { k : Fin r // assign k = c₁ })
              (y : { k : Fin r // assign k = c₂ }), x.1 = y.1 →
              (rank c₁ x).val = (rank c₂ y).val := by
            rintro c₁ _ rfl ⟨x, hx⟩ ⟨y, hy⟩ rfl; rfl
          rw [← hsub hc ⟨i, rfl⟩ ⟨i, hc⟩ rfl]
          exact hr
        exact congrArg Subtype.val ((rank (assign j)).injective heq)
      · intro i
        simp only [slots, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_univ, and_true]
        exact hmem i
    · rintro ⟨f, hinj, hmem⟩
      refine ⟨fun i => (f i).1, ?_, ?_⟩
      · intro i
        have hi := hmem i
        simp only [slots, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_univ, and_true] at hi
        exact hi
      · intro c
        have hle :
            (Finset.univ.filter fun i : Fin r => (f i).1 = c).card ≤
            (Finset.univ : Finset (Fin b)).card := by
          refine Finset.card_le_card_of_injOn (fun i => (f i).2)
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
          intro i hi j hj h2
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          exact hinj (Prod.ext (hi.trans hj.symm) h2)
        simpa only [Finset.card_univ, Fintype.card_fin] using hle
  rw [hInj, ← hHall]
  have hbiUnion : ∀ K : Finset (Fin r),
      (K.biUnion slots).card =
        b * (K.biUnion fun i => ({(loc i).1, (loc i).2} : Finset (Fin m))).card := by
    intro K
    have hEq : K.biUnion slots =
        (K.biUnion fun i => ({(loc i).1, (loc i).2} : Finset (Fin m))) ×ˢ
          (Finset.univ : Finset (Fin b)) := by
      ext ⟨c, j⟩
      simp only [slots, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true]
    rw [hEq, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  constructor
  · intro hall T
    let K := Finset.univ.filter fun i : Fin r => (loc i).1 ∈ T ∧ (loc i).2 ∈ T
    have hsub : (K.biUnion fun i => ({(loc i).1, (loc i).2} : Finset (Fin m))) ⊆ T := by
      intro c hc
      obtain ⟨i, hiK, hic⟩ := Finset.mem_biUnion.mp hc
      have hi := (Finset.mem_filter.mp hiK).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hic
      rcases hic with rfl | rfl
      · exact hi.1
      · exact hi.2
    calc K.card ≤ (K.biUnion slots).card := hall K
      _ = b * (K.biUnion fun i => ({(loc i).1, (loc i).2} : Finset (Fin m))).card := hbiUnion K
      _ ≤ b * T.card := Nat.mul_le_mul_left b (Finset.card_le_card hsub)
  · intro hT K
    let T := K.biUnion fun i => ({(loc i).1, (loc i).2} : Finset (Fin m))
    have hsub : K ⊆ Finset.univ.filter fun i : Fin r => (loc i).1 ∈ T ∧ (loc i).2 ∈ T := by
      intro i hiK
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨i, hiK, Finset.mem_insert_self _ _⟩
      · exact Finset.mem_biUnion.mpr
          ⟨i, hiK, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    calc K.card ≤ (Finset.univ.filter fun i : Fin r => (loc i).1 ∈ T ∧ (loc i).2 ∈ T).card :=
          Finset.card_le_card hsub
      _ ≤ b * T.card := hT T
      _ = (K.biUnion slots).card := (hbiUnion K).symm

/-- Hall criterion specialized to ordered pairs of distinct cells (`DistinctPair m`). -/
theorem hasValidDistinctPlacement_iff_forall_card_le {m r : ℕ} (b : ℕ)
    (loc : Fin r → DistinctPair m) :
    HasValidDistinctPlacement b loc ↔
      ∀ T : Finset (Fin m),
        (Finset.univ.filter fun i : Fin r => (loc i).fst ∈ T ∧ (loc i).snd ∈ T).card ≤
          b * T.card := by
  rw [hasValidDistinctPlacement_iff, hasValidPlacement_iff_forall_card_le]
  rfl

/-- Failure of `HasValidDistinctPlacement` is equivalent to the existence of a violating cell
subset `T` of size `2 ≤ T.card` with `b * T.card + 1 ≤ r` and at least `b * T.card + 1` elements
having both endpoints in `T`. -/
theorem not_hasValidDistinctPlacement_iff_exists_violating {m r : ℕ} (b : ℕ)
    (loc : Fin r → DistinctPair m) :
    ¬ HasValidDistinctPlacement b loc ↔
      ∃ T : Finset (Fin m), 2 ≤ T.card ∧ b * T.card + 1 ≤ r ∧
        b * T.card + 1 ≤
          (Finset.univ.filter fun i : Fin r => (loc i).fst ∈ T ∧ (loc i).snd ∈ T).card := by
  rw [hasValidDistinctPlacement_iff_forall_card_le]
  push Not
  constructor
  · rintro ⟨T, hT⟩
    have hcard_le_r :
        (Finset.univ.filter fun i : Fin r => (loc i).fst ∈ T ∧ (loc i).snd ∈ T).card ≤ r := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_filter_le
        (Finset.univ : Finset (Fin r)) (fun i => (loc i).fst ∈ T ∧ (loc i).snd ∈ T)
    have hne : (Finset.univ.filter fun i : Fin r => (loc i).fst ∈ T ∧ (loc i).snd ∈ T).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hne
    have hmem := (Finset.mem_filter.mp hi₀).2
    have h2 : 2 ≤ T.card := by
      have hpair : ({(loc i₀).fst, (loc i₀).snd} : Finset (Fin m)) ⊆ T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact hmem.1; exact hmem.2]
      calc 2 = ({(loc i₀).fst, (loc i₀).snd} : Finset (Fin m)).card :=
            (Finset.card_pair (loc i₀).ne).symm
        _ ≤ T.card := Finset.card_le_card hpair
    exact ⟨T, h2, by omega, by omega⟩
  · rintro ⟨T, _, _, hT⟩
    exact ⟨T, by omega⟩

/-! ### Part 2: Augmenting-path insertion characterization (`main.tex:94, 122`) -/

/-- One directed relocation step in a blocked cuckoo placement: cell `c₁` can evict an element `i`
currently stored in `c₁` to its alternate cell `c₂` (`main.tex:94`). -/
def CuckooStep {m r : ℕ} (loc : Fin r → Fin m × Fin m) (assign : Fin r → Fin m)
    (c₁ c₂ : Fin m) : Prop :=
  ∃ i : Fin r, assign i = c₁ ∧ ((loc i).1 = c₂ ∨ (loc i).2 = c₂)

/-- An augmenting path exists from cell `c₀` if some non-full cell `c` (`load < b`) is reachable
from `c₀` via zero or more cuckoo relocation steps (`main.tex:94, 122`). -/
def Augmentable {m r : ℕ} (loc : Fin r → Fin m × Fin m) (assign : Fin r → Fin m)
    (b : ℕ) (c₀ : Fin m) : Prop :=
  ∃ c : Fin m, Relation.ReflTransGen (CuckooStep loc assign) c₀ c ∧
    (Finset.univ.filter fun i : Fin r => assign i = c).card < b

private def ValidAugPath {m r : ℕ} (loc : Fin r → Fin m × Fin m) (assign : Fin r → Fin m) :
    Fin m → List (Fin r × Fin m) → Fin m → Prop
  | c, [], c' => c = c'
  | c, (i, cNext) :: rest, cEnd =>
      assign i = c ∧ ((loc i).1 = cNext ∨ (loc i).2 = cNext) ∧
        ValidAugPath loc assign cNext rest cEnd

private theorem exists_validAugPath_of_reflTransGen {m r : ℕ}
    {loc : Fin r → Fin m × Fin m} {assign : Fin r → Fin m} {c₀ cEnd : Fin m}
    (h : Relation.ReflTransGen (CuckooStep loc assign) c₀ cEnd) :
    ∃ p : List (Fin r × Fin m), ValidAugPath loc assign c₀ p cEnd := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | @head a b hab _ ih =>
    obtain ⟨i, hi, hc⟩ := hab
    obtain ⟨p, hp⟩ := ih
    exact ⟨(i, b) :: p, hi, hc, hp⟩

private theorem validAugPath_end_mem {m r : ℕ} {loc : Fin r → Fin m × Fin m}
    {assign : Fin r → Fin m} :
    ∀ {c₀ cEnd : Fin m} (p : List (Fin r × Fin m)),
      ValidAugPath loc assign c₀ p cEnd → cEnd ∈ c₀ :: p.map Prod.snd
  | _, _, [], hp => by
      rcases hp with rfl
      exact List.mem_cons_self
  | _, _, (_, c₁) :: rest, hp => by
      exact List.mem_cons_of_mem _ (validAugPath_end_mem rest hp.2.2)

private theorem exists_nodup_validAugPath {m r : ℕ} {loc : Fin r → Fin m × Fin m}
    {assign : Fin r → Fin m} {c₀ cEnd : Fin m} (p : List (Fin r × Fin m))
    (hp : ValidAugPath loc assign c₀ p cEnd) :
    ∃ q : List (Fin r × Fin m),
      ValidAugPath loc assign c₀ q cEnd ∧
      (c₀ :: q.map Prod.snd).Nodup ∧
      ∀ c ∈ q.map Prod.snd, c ∈ p.map Prod.snd := by
  suffices ∀ (k : ℕ) (c₀ : Fin m) (p : List (Fin r × Fin m)),
      p.length ≤ k → ValidAugPath loc assign c₀ p cEnd →
      ∃ q : List (Fin r × Fin m),
        ValidAugPath loc assign c₀ q cEnd ∧
        (c₀ :: q.map Prod.snd).Nodup ∧
        ∀ c ∈ q.map Prod.snd, c ∈ p.map Prod.snd from
    this p.length c₀ p le_rfl hp
  intro k
  induction k with
  | zero =>
    intro c₀ p hlen hp
    cases p with
    | nil => exact ⟨[], hp, List.nodup_singleton c₀, fun _ h => by simp at h⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro c₀ p hlen hp
    cases p with
    | nil => exact ⟨[], hp, List.nodup_singleton c₀, fun _ h => by simp at h⟩
    | cons hd rest =>
      rcases hd with ⟨i₀, c₁⟩
      rcases hp with ⟨hi₀, hc₁, hrest⟩
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      by_cases hrevisit : c₀ = c₁ ∨ c₀ ∈ rest.map Prod.snd
      · rcases hrevisit with rfl | hmem_rest
        · obtain ⟨q, hq, hnd, hsub⟩ := ih c₀ rest hlen hrest
          exact ⟨q, hq, hnd, fun c hc => List.mem_cons_of_mem _ (hsub c hc)⟩
        · have hsuf : ∀ (c : Fin m) (r' : List (Fin r × Fin m)),
              ValidAugPath loc assign c r' cEnd → c₀ ∈ r'.map Prod.snd →
              ∃ s', s'.length < r'.length ∧ ValidAugPath loc assign c₀ s' cEnd ∧
                ∀ x ∈ s'.map Prod.snd, x ∈ r'.map Prod.snd := by
            intro c r' hr' hcin
            induction r' generalizing c with
            | nil => simp at hcin
            | cons step tail iht =>
              rcases step with ⟨j, cj⟩
              rcases hr' with ⟨_, _, htail⟩
              simp only [List.map_cons, List.mem_cons] at hcin
              rcases hcin with rfl | hct
              · exact ⟨tail, Nat.lt_succ_self _, htail, fun x hx => List.mem_cons_of_mem _ hx⟩
              · obtain ⟨s', hlt, hs', hsub'⟩ := iht cj htail hct
                exact ⟨s', Nat.lt_trans hlt (Nat.lt_succ_self _), hs',
                  fun x hx => List.mem_cons_of_mem _ (hsub' x hx)⟩
          obtain ⟨s', hlt, hs', hsub'⟩ := hsuf c₁ rest hrest hmem_rest
          obtain ⟨q, hq, hnd, hsubq⟩ := ih c₀ s' (by omega) hs'
          exact ⟨q, hq, hnd, fun c hc => List.mem_cons_of_mem _ (hsub' c (hsubq c hc))⟩
      · push Not at hrevisit
        obtain ⟨q', hq', hnd', hsub'⟩ := ih c₁ rest hlen hrest
        refine ⟨(i₀, c₁) :: q', ⟨hi₀, hc₁, hq'⟩, ?_, ?_⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd'⟩
          rw [List.mem_cons]
          rintro (rfl | hc)
          · exact hrevisit.1 rfl
          · exact hrevisit.2 (hsub' c₀ hc)
        · intro c hc
          simp only [List.map_cons, List.mem_cons] at hc ⊢
          rcases hc with rfl | hc
          · exact Or.inl rfl
          · exact Or.inr (hsub' c hc)

private theorem shift_nodup_validAugPath {m r : ℕ} {loc : Fin r → Fin m × Fin m}
    {assign : Fin r → Fin m}
    (hmem : ∀ i, assign i = (loc i).1 ∨ assign i = (loc i).2) :
    ∀ (q : List (Fin r × Fin m)) (cStart cEnd : Fin m),
      ValidAugPath loc assign cStart q cEnd →
      (cStart :: q.map Prod.snd).Nodup →
      ∃ assign' : Fin r → Fin m,
        (∀ i, assign' i = (loc i).1 ∨ assign' i = (loc i).2) ∧
        (∀ i, assign i ∉ cStart :: q.map Prod.snd → assign' i = assign i) ∧
        (cStart = cEnd → assign' = assign) ∧
        (cStart ≠ cEnd →
          (Finset.univ.filter fun i : Fin r => assign' i = cStart).card + 1 =
            (Finset.univ.filter fun i : Fin r => assign i = cStart).card ∧
          (Finset.univ.filter fun i : Fin r => assign' i = cEnd).card =
            (Finset.univ.filter fun i : Fin r => assign i = cEnd).card + 1 ∧
          ∀ c, c ≠ cStart → c ≠ cEnd →
            (Finset.univ.filter fun i : Fin r => assign' i = c).card =
              (Finset.univ.filter fun i : Fin r => assign i = c).card)
  | [], cStart, cEnd, hq, _ => by
      rcases hq with rfl
      exact ⟨assign, hmem, fun _ _ => rfl, fun _ => rfl, fun h => absurd rfl h⟩
  | (j, c₁) :: tail, cStart, cEnd, hq, hnodup => by
      rcases hq with ⟨hj, hcj, htail⟩
      have hnd_tail : (c₁ :: tail.map Prod.snd).Nodup := (List.nodup_cons.mp hnodup).2
      have hnotmem : cStart ∉ c₁ :: tail.map Prod.snd := (List.nodup_cons.mp hnodup).1
      have hne_c₁ : cStart ≠ c₁ := fun h => hnotmem (h ▸ List.mem_cons_self)
      have hcEnd_mem : cEnd ∈ c₁ :: tail.map Prod.snd := validAugPath_end_mem tail htail
      have hne_end : cStart ≠ cEnd := fun h => hnotmem (h ▸ hcEnd_mem)
      obtain ⟨assign₁, hmem₁, hfix₁, heq₁, hdiff₁⟩ :=
        shift_nodup_validAugPath hmem tail c₁ cEnd htail hnd_tail
      have hj₁ : assign₁ j = cStart := by
        rw [hfix₁ j (by rw [hj]; exact hnotmem), hj]
      let assign' : Fin r → Fin m := Function.update assign₁ j c₁
      have hcard_start :
          (Finset.univ.filter fun i : Fin r => assign' i = cStart).card + 1 =
            (Finset.univ.filter fun i : Fin r => assign₁ i = cStart).card := by
        have hEq : (Finset.univ.filter fun i : Fin r => assign' i = cStart) =
            (Finset.univ.filter fun i : Fin r => assign₁ i = cStart).erase j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, assign']
          by_cases hij : i = j
          · subst hij
            simp only [Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false]
            exact hne_c₁.symm
          · simp only [Function.update_of_ne hij, hij, ne_eq, not_false_eq_true, true_and]
        rw [hEq, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj₁⟩)]
      have hcard_c₁ :
          (Finset.univ.filter fun i : Fin r => assign' i = c₁).card =
            (Finset.univ.filter fun i : Fin r => assign₁ i = c₁).card + 1 := by
        have hEq : (Finset.univ.filter fun i : Fin r => assign' i = c₁) =
            insert j (Finset.univ.filter fun i : Fin r => assign₁ i = c₁) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, assign']
          by_cases hij : i = j
          · subst hij; simp only [Function.update_self, true_or]
          · simp only [Function.update_of_ne hij, hij, false_or]
        have hj_not : j ∉ Finset.univ.filter fun i : Fin r => assign₁ i = c₁ := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj₁]
          exact hne_c₁
        rw [hEq, Finset.card_insert_of_notMem hj_not]
      have hcard_other : ∀ c, c ≠ cStart → c ≠ c₁ →
          (Finset.univ.filter fun i : Fin r => assign' i = c).card =
            (Finset.univ.filter fun i : Fin r => assign₁ i = c).card := by
        intro c hcS hcc₁
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, assign']
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, hj₁, iff_iff_eq]
          exact propext ⟨fun h => absurd h.symm hcc₁, fun h => absurd h.symm hcS⟩
        · rw [Function.update_of_ne hij]
      refine ⟨assign', ?_, ?_, fun h => absurd h hne_end, fun _ => ?_⟩
      · intro i
        by_cases hij : i = j
        · subst hij; simpa only [assign', Function.update_self] using hcj.imp Eq.symm Eq.symm
        · simpa only [assign', Function.update_of_ne hij] using hmem₁ i
      · intro i hi
        have hij : i ≠ j := by
          rintro rfl
          exact hi (by rw [hj]; exact List.mem_cons_self)
        have hi' : assign i ∉ c₁ :: tail.map Prod.snd := fun h => hi (List.mem_cons_of_mem _ h)
        rw [show assign' i = assign₁ i from Function.update_of_ne hij _ _, hfix₁ i hi']
      · by_cases h1e : c₁ = cEnd
        · have heq := heq₁ h1e
          subst h1e
          refine ⟨by rw [hcard_start, heq], by rw [hcard_c₁, heq], fun c hcS hcE => ?_⟩
          rw [hcard_other c hcS hcE, heq]
        · obtain ⟨h1s, h1e', h1o⟩ := hdiff₁ h1e
          refine ⟨?_, ?_, ?_⟩
          · rw [hcard_start, h1o cStart hne_c₁ hne_end]
          · rw [hcard_other cEnd hne_end.symm (Ne.symm h1e), h1e']
          · intro c hcS hcE
            by_cases hcc₁ : c = c₁
            · subst hcc₁; omega
            · rw [hcard_other c hcS hcc₁, h1o c hcc₁ hcE]

private theorem apply_augPath {m r : ℕ} {loc : Fin r → Fin m × Fin m}
    {assign : Fin r → Fin m} {b : ℕ}
    (hmem : ∀ i, assign i = (loc i).1 ∨ assign i = (loc i).2)
    (hcap : ∀ c, (Finset.univ.filter fun i : Fin r => assign i = c).card ≤ b)
    {c₀ cEnd : Fin m} (p : List (Fin r × Fin m))
    (hp : ValidAugPath loc assign c₀ p cEnd)
    (hfree : (Finset.univ.filter fun i : Fin r => assign i = cEnd).card < b) :
    ∃ assign' : Fin r → Fin m,
      (∀ i, assign' i = (loc i).1 ∨ assign' i = (loc i).2) ∧
      (∀ c, (Finset.univ.filter fun i : Fin r => assign' i = c).card ≤ b) ∧
      (Finset.univ.filter fun i : Fin r => assign' i = c₀).card < b := by
  obtain ⟨q, hq, hnd, _⟩ := exists_nodup_validAugPath p hp
  obtain ⟨assign', hmem', _, _, hdiff⟩ := shift_nodup_validAugPath hmem q c₀ cEnd hq hnd
  by_cases h0e : c₀ = cEnd
  · subst h0e
    exact ⟨assign, hmem, hcap, hfree⟩
  · obtain ⟨hstart, hend, hother⟩ := hdiff h0e
    refine ⟨assign', hmem', ?_, ?_⟩
    · intro c
      by_cases hc0 : c = c₀
      · subst hc0; have := hcap c; omega
      · by_cases hce : c = cEnd
        · subst hce; omega
        · rw [hother c hc0 hce]; exact hcap c
    · have := hcap c₀; omega

/-- **Augmenting-path soundness and completeness (`main.tex:94, 122`)**: given any valid placement
`assign` of `r` elements `loc`, inserting a new element with cells `(u₀, v₀)` can be completed
(leaving a valid placement of all `r + 1` elements) if and only if an augmenting path exists from
`u₀` or `v₀` to a non-full cell. -/
theorem augmentable_iff_hasValidPlacement_snoc {m r : ℕ} {b : ℕ}
    {loc : Fin r → Fin m × Fin m} {assign : Fin r → Fin m}
    (hmem : ∀ i, assign i = (loc i).1 ∨ assign i = (loc i).2)
    (hcap : ∀ c, (Finset.univ.filter fun i : Fin r => assign i = c).card ≤ b)
    (u₀ v₀ : Fin m) :
    (Augmentable loc assign b u₀ ∨ Augmentable loc assign b v₀) ↔
      HasValidPlacement b (Fin.snoc loc (u₀, v₀)) := by
  classical
  constructor
  · intro haug
    have hplace : ∀ c₀, (c₀ = u₀ ∨ c₀ = v₀) → Augmentable loc assign b c₀ →
        HasValidPlacement b (Fin.snoc loc (u₀, v₀)) := by
      rintro c₀ hc₀ ⟨cEnd, hreach, hfree⟩
      obtain ⟨p, hp⟩ := exists_validAugPath_of_reflTransGen hreach
      obtain ⟨assign', hmem', hcap', hfree'⟩ := apply_augPath hmem hcap p hp hfree
      rw [hasValidPlacement_iff]
      let assignNew : Fin (r + 1) → Fin m := Fin.snoc assign' c₀
      refine ⟨assignNew, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [assignNew, Fin.snoc_last]; exact hc₀
        · intro j; simp only [assignNew, Fin.snoc_castSucc]; exact hmem' j
      · intro c
        have hcount :
            (Finset.univ.filter fun i : Fin (r + 1) => assignNew i = c).card =
            (Finset.univ.filter fun j : Fin r => assign' j = c).card +
              if c₀ = c then 1 else 0 := by
          have hsum := Fin.sum_univ_castSucc (n := r)
            (fun i => if assignNew i = c then (1 : ℕ) else 0)
          simp only [assignNew, Finset.sum_boole, Nat.cast_id, Fin.snoc_castSucc,
            Fin.snoc_last] at hsum
          exact hsum
        rw [hcount]
        by_cases hcc : c₀ = c
        · subst hcc; simp only [↓reduceIte]; omega
        · simp only [hcc, ↓reduceIte, add_zero]; exact hcap' c
    rcases haug with hu | hv
    · exact hplace u₀ (Or.inl rfl) hu
    · exact hplace v₀ (Or.inr rfl) hv
  · intro hvalid
    by_contra hno
    push Not at hno
    let R : Finset (Fin m) := Finset.univ.filter fun c =>
      Relation.ReflTransGen (CuckooStep loc assign) u₀ c ∨
      Relation.ReflTransGen (CuckooStep loc assign) v₀ c
    have huR : u₀ ∈ R :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl Relation.ReflTransGen.refl⟩
    have hvR : v₀ ∈ R :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr Relation.ReflTransGen.refl⟩
    have hfull : ∀ c ∈ R, (Finset.univ.filter fun i : Fin r => assign i = c).card = b := by
      intro c hcR
      have hle := hcap c
      have hnotlt : ¬ (Finset.univ.filter fun i : Fin r => assign i = c).card < b := by
        intro hlt
        rcases (Finset.mem_filter.mp hcR).2 with hru | hrv
        · exact hno.1 ⟨c, hru, hlt⟩
        · exact hno.2 ⟨c, hrv, hlt⟩
      omega
    have hclosed : ∀ i : Fin r, assign i ∈ R → (loc i).1 ∈ R ∧ (loc i).2 ∈ R := by
      intro i hiR
      have hreach := (Finset.mem_filter.mp hiR).2
      constructor
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hreach with hru | hrv
        · exact Or.inl (hru.tail ⟨i, rfl, Or.inl rfl⟩)
        · exact Or.inr (hrv.tail ⟨i, rfl, Or.inl rfl⟩)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hreach with hru | hrv
        · exact Or.inl (hru.tail ⟨i, rfl, Or.inr rfl⟩)
        · exact Or.inr (hrv.tail ⟨i, rfl, Or.inr rfl⟩)
    let locNew : Fin (r + 1) → Fin m × Fin m := Fin.snoc loc (u₀, v₀)
    have hHall := (hasValidPlacement_iff_forall_card_le b locNew).mp hvalid R
    have hcount_old : (Finset.univ.filter fun i : Fin r => assign i ∈ R).card = b * R.card := by
      have hpart : (Finset.univ.filter fun i : Fin r => assign i ∈ R).card =
          ∑ c ∈ R, (Finset.univ.filter fun i : Fin r => assign i = c).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : assign i ∈ R
        · simp only [Finset.sum_ite_eq, hi, ↓reduceIte]
        · simp only [Finset.sum_ite_eq, hi, ↓reduceIte]
      rw [hpart, Finset.sum_congr rfl hfull, Finset.sum_const, smul_eq_mul, mul_comm]
    have hge :
        b * R.card + 1 ≤
        (Finset.univ.filter fun i : Fin (r + 1) =>
          (locNew i).1 ∈ R ∧ (locNew i).2 ∈ R).card := by
      have hsum := Fin.sum_univ_castSucc (n := r)
        (fun i => if (locNew i).1 ∈ R ∧ (locNew i).2 ∈ R then (1 : ℕ) else 0)
      simp only [locNew, Finset.sum_boole, Nat.cast_id, Fin.snoc_castSucc, Fin.snoc_last] at hsum
      rw [hsum]
      simp only [huR, hvR, and_self, ↓reduceIte]
      have hsub : (Finset.univ.filter fun i : Fin r => assign i ∈ R) ⊆
          (Finset.univ.filter fun i : Fin r => (loc i).1 ∈ R ∧ (loc i).2 ∈ R) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclosed i (Finset.mem_filter.mp hi).2⟩
      have := Finset.card_le_card hsub
      omega
    omega

/-! ### Part 3: Analytic core of Kirsch–Mitzenmacher–Wieder Proposition 4.1 -/

/-- Lemma A: `x * ln x + (1 - x) * ln (1 + x) ≤ -(1 - ln 2) * x * (1 - x)` for all
`x ∈ (0, 1)`. -/
theorem x_mul_log_add_one_sub_mul_log_one_add_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * Real.log x + (1 - x) * Real.log (1 + x) ≤ -(1 - Real.log 2) * x * (1 - x) := by
  set c : ℝ := 1 - Real.log 2
  have hc_pos : 0 < c := by linarith [Real.log_two_lt_d9]
  let ψ : ℝ → ℝ := fun t => t * Real.log t + (1 - t) * Real.log (1 + t) + c * t * (1 - t)
  let ψ' : ℝ → ℝ := fun t =>
    Real.log t + 1 - Real.log (1 + t) + (1 - t) / (1 + t) + c * (1 - 2 * t)
  let ψ'' : ℝ → ℝ := fun t => (1 - t) / (t * (1 + t) ^ 2) - 2 * c
  have hderiv1 : ∀ t : ℝ, 0 < t → HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun s => s * Real.log s) (Real.log t + 1) t :=
      Real.hasDerivAt_mul_log ht.ne'
    have hsub1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hadd1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun s => (1 - s) * Real.log (1 + s))
        ((-1) * Real.log (1 + t) + (1 - t) * ((1 + t)⁻¹ * 1)) t :=
      hsub1.mul ((Real.hasDerivAt_log h1t.ne').comp t hadd1)
    have h3 : HasDerivAt (fun s => c * s * (1 - s)) (c * (1 - 2 * t)) t := by
      have ha : HasDerivAt (fun s => c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      convert ha.mul hsub1 using 1
      ring
    have hsum := (h1.add h2).add h3
    convert hsum using 1
    dsimp only [ψ']
    field_simp [ht.ne', h1t.ne']
    ring
  have hderiv2 : ∀ t : ℝ, 0 < t → HasDerivAt ψ' (ψ'' t) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun s => Real.log s + 1) t⁻¹ t :=
      (Real.hasDerivAt_log ht.ne').add_const 1
    have hsub1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hadd1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun s => Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log h1t.ne').comp t hadd1
    have h3 : HasDerivAt (fun s => (1 - s) / (1 + s))
        (((-1) * (1 + t) - (1 - t) * 1) / (1 + t) ^ 2) t :=
      hsub1.div hadd1 h1t.ne'
    have h4 : HasDerivAt (fun s => c * (1 - 2 * s)) (-2 * c) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) t := by
        have h2s : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        simpa using h2s.const_sub (1 : ℝ)
      convert ha.const_mul c using 1
      ring
    have hsum := ((h1.sub h2).add h3).add h4
    convert hsum using 1
    dsimp only [ψ'']
    field_simp [ht.ne', h1t.ne']
    ring
  have hψ''_anti : StrictAntiOn ψ'' (Set.Ioc 0 1) := by
    intro a ha b hb hab
    simp only [ψ'', sub_lt_sub_iff_right]
    have ha0 : 0 < a := ha.1
    have hb0 : 0 < b := hb.1
    have hden_a : 0 < a * (1 + a) ^ 2 := by positivity
    have hden_b : 0 < b * (1 + b) ^ 2 := by positivity
    rw [div_lt_div_iff₀ hden_b hden_a]
    have h1 : 1 - b < 1 - a := by linarith
    have hsq : (1 + a) ^ 2 < (1 + b) ^ 2 := by nlinarith
    have h2 : a * (1 + a) ^ 2 < b * (1 + b) ^ 2 := by nlinarith
    have h3 : 0 ≤ 1 - b := by linarith [hb.2]
    nlinarith
  have hψ''_low : 0 < ψ'' (1 / 10) := by
    have hlt := Real.log_two_gt_d9
    dsimp only [ψ'', c]
    norm_num at *
    linarith
  have hψ''_one : ψ'' 1 < 0 := by
    dsimp only [ψ'']
    linarith
  have hψ''_cont' : ContinuousOn ψ'' (Set.Icc (1 / 10 : ℝ) 1) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine ContinuousOn.div (continuousOn_const.sub continuousOn_id)
      (continuousOn_id.mul ((continuousOn_const.add continuousOn_id).pow 2)) ?_
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    positivity
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (ψ'' 1) (ψ'' (1 / 10)) := ⟨hψ''_one.le, hψ''_low.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := intermediate_value_Icc' (by norm_num) hψ''_cont' hzero_mem
  have hx₀_pos : 0 < x₀ := by linarith [hx₀_mem.1]
  have hx₀_lt1 : x₀ < 1 := by
    rcases lt_or_eq_of_le hx₀_mem.2 with h | rfl
    · exact h
    · linarith
  have hψ'1 : ψ' 1 = 0 := by
    dsimp only [ψ', c]
    rw [Real.log_one]
    norm_num
  have hψ1 : ψ 1 = 0 := by
    dsimp only [ψ]
    rw [Real.log_one]
    norm_num
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]
    rw [Real.log_zero, add_zero, Real.log_one]
    norm_num
  have hψ'_anti_hi : StrictAntiOn ψ' (Set.Icc x₀ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x₀ 1) ?_ ?_
    · intro t ht
      exact (hderiv2 t (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv2 t (by linarith [ht.1])).deriv, ← hx₀_zero]
      exact hψ''_anti ⟨hx₀_pos, hx₀_mem.2⟩ ⟨by linarith [ht.1], ht.2.le⟩ ht.1
  have hψ_mono_hi : StrictMonoOn ψ (Set.Icc x₀ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x₀ 1) ?_ ?_
    · intro t ht
      exact (hderiv1 t (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv1 t (by linarith [ht.1])).deriv, ← hψ'1]
      exact hψ'_anti_hi ⟨ht.1.le, ht.2.le⟩ ⟨hx₀_mem.2, le_rfl⟩ ht.2
  have hψ_neg_hi : ∀ t ∈ Set.Ico x₀ 1, ψ t < 0 := by
    intro t ht
    rw [← hψ1]
    exact hψ_mono_hi ⟨ht.1, ht.2.le⟩ ⟨hx₀_mem.2, le_rfl⟩ ht.2
  suffices hψ_le : ψ x ≤ 0 by
    dsimp only [ψ, c] at hψ_le
    linarith
  by_cases hx_hi : x₀ ≤ x
  · exact (hψ_neg_hi x ⟨hx_hi, hx1⟩).le
  · push Not at hx_hi
    by_contra hpos
    push Not at hpos
    have hψ_cont0 : ContinuousOn ψ (Set.Icc 0 x) := by
      refine ContinuousOn.add (ContinuousOn.add Real.continuous_mul_log.continuousOn ?_) ?_
      · refine (continuousOn_const.sub continuousOn_id).mul ?_
        refine ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_
        intro t ht
        linarith [ht.1]
      · exact (continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)
    have hψ_cont2 : ContinuousOn ψ (Set.Icc x x₀) := by
      intro t ht
      exact (hderiv1 t (by linarith [ht.1])).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' hx0 hψ_cont0
      (fun t ht => hderiv1 t ht.1)
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' hx_hi hψ_cont2
      (fun t ht => hderiv1 t (by linarith [ht.1]))
    have hc₁_pos : 0 < ψ' c₁ := by
      rw [hc₁_eq, hψ0, sub_zero, sub_zero]
      exact div_pos hpos hx0
    have hc₂_neg : ψ' c₂ < 0 := by
      rw [hc₂_eq]
      exact div_neg_of_neg_of_pos (by linarith [hψ_neg_hi x₀ ⟨le_rfl, hx₀_lt1⟩]) (by linarith)
    have hψ'_mono_lo : StrictMonoOn ψ' (Set.Icc c₁ x₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc c₁ x₀) ?_ ?_
      · intro t ht
        exact (hderiv2 t (by linarith [ht.1, hc₁_mem.1])).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv2 t (by linarith [ht.1, hc₁_mem.1])).deriv, ← hx₀_zero]
        exact hψ''_anti ⟨by linarith [ht.1, hc₁_mem.1], by linarith [ht.2, hx₀_mem.2]⟩
          ⟨hx₀_pos, hx₀_mem.2⟩ ht.2
    have hlt := hψ'_mono_lo ⟨le_rfl, by linarith [hc₁_mem.2, hx_hi]⟩
      ⟨by linarith [hc₁_mem.2, hc₂_mem.1], hc₂_mem.2.le⟩ (by linarith [hc₁_mem.2, hc₂_mem.1])
    linarith

/-- Lemma B: `t * ln (1 / t) ≤ ln (2 - t)` for all `t ∈ (0, 1)`. -/
theorem mul_log_inv_le_log_two_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t * Real.log (1 / t) ≤ Real.log (2 - t) := by
  let φ : ℝ → ℝ := fun s => Real.log (2 - s) + s * Real.log s
  let φ' : ℝ → ℝ := fun s => -(2 - s)⁻¹ + Real.log s + 1
  let φ'' : ℝ → ℝ := fun s => (1 - s) * (4 - s) / (s * (2 - s) ^ 2)
  have hderiv1 : ∀ s ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt φ (φ' s) s := by
    intro s hs
    have h2s : 0 < 2 - s := by linarith [hs.2]
    have hsub2 : HasDerivAt (fun u : ℝ => 2 - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (2 : ℝ)
    have h1 : HasDerivAt (fun u => Real.log (2 - u)) ((2 - s)⁻¹ * (-1)) s :=
      (Real.hasDerivAt_log h2s.ne').comp s hsub2
    have h2 : HasDerivAt (fun u => u * Real.log u) (Real.log s + 1) s :=
      Real.hasDerivAt_mul_log hs.1.ne'
    convert h1.add h2 using 1
    dsimp only [φ']
    field_simp [hs.1.ne', h2s.ne']
    ring
  have hderiv2 : ∀ s ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt φ' (φ'' s) s := by
    intro s hs
    have h2s : 0 < 2 - s := by linarith [hs.2]
    have hsub2 : HasDerivAt (fun u : ℝ => 2 - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (2 : ℝ)
    have h1 : HasDerivAt (fun u => -(2 - u)⁻¹) (-(-(-1) / (2 - s) ^ 2)) s :=
      (hsub2.inv h2s.ne').neg
    have h2 : HasDerivAt (fun u => Real.log u) s⁻¹ s := Real.hasDerivAt_log hs.1.ne'
    convert (h1.add h2).add_const 1 using 1
    dsimp only [φ'']
    field_simp [hs.1.ne', h2s.ne']
    ring
  have hφ'_mono : StrictMonoOn φ' (Set.Icc t 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t 1) ?_ ?_
    · intro s hs
      exact (hderiv2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).deriv]
      dsimp only [φ'']
      have hs0 : 0 < s := by linarith [hs.1]
      have h1s : 0 < 1 - s := by linarith [hs.2]
      have h4s : 0 < 4 - s := by linarith [hs.2]
      have h2s : 0 < 2 - s := by linarith [hs.2]
      positivity
  have hφ'1 : φ' 1 = 0 := by
    dsimp only [φ']
    rw [Real.log_one]
    norm_num
  have hφ_anti : StrictAntiOn φ (Set.Icc t 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t 1) ?_ ?_
    · intro s hs
      exact (hderiv1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).deriv, ← hφ'1]
      exact hφ'_mono ⟨hs.1.le, hs.2.le⟩ ⟨ht1.le, le_rfl⟩ hs.2
  have hφ1 : φ 1 = 0 := by
    dsimp only [φ]
    rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.log_one]
    norm_num
  have hgt : 0 < φ t := by
    rw [← hφ1]
    exact hφ_anti ⟨le_rfl, ht1.le⟩ ⟨ht1.le, le_rfl⟩ ht1
  dsimp only [φ] at hgt
  rw [one_div, Real.log_inv]
  linarith

/-- **Analytic core of Kirsch–Mitzenmacher–Wieder Proposition 4.1 (`main.tex:96, 185`)**:
for any `0 < δ ≤ 1 / 2`, any `b ≥ 1 + ln (1 / δ) / (1 - ln 2)`, and any `x ∈ (0, 1 - δ]`,
the tilted Hall union-bound exponent satisfies
`(b - 1) * x * ln x + b * (1 - δ - x) * ln (1 + x) - (1 - x) * ln (1 - x)
  ≤ -(1/200) * (1 - x) * ln (1 + x)`. -/
theorem kmw_exponent_bound {δ b x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hb : cuckooBlockThreshold δ ≤ b) (hx0 : 0 < x) (hx1 : x ≤ 1 - δ) :
    (b - 1) * x * Real.log x + b * (1 - δ - x) * Real.log (1 + x) - (1 - x) * Real.log (1 - x) ≤
      -(1 / 200 : ℝ) * (1 - x) * Real.log (1 + x) := by
  set c : ℝ := 1 - Real.log 2
  have hc_pos : 0 < c := by linarith [Real.log_two_lt_d9]
  have hln2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hratio_gt : (9 / 4 : ℝ) < Real.log 2 / c := by
    rw [lt_div_iff₀ hc_pos]
    dsimp only [c]
    linarith
  have hx_lt1 : x < 1 := by linarith
  set t : ℝ := 1 - x
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  have hδ_le_t : δ ≤ t := by linarith
  set lam : ℝ := δ / t
  have hlam0 : 0 < lam := div_pos hδ0 ht0
  have hlam1 : lam ≤ 1 := (div_le_one ht0).mpr hδ_le_t
  set B : ℝ := Real.log (1 + x)
  have hB0 : 0 < B := Real.log_pos (by linarith)
  have hB_le : B ≤ x := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith)
    linarith
  have hLt_le : t * Real.log (1 / t) ≤ B := by
    have h := mul_log_inv_le_log_two_sub ht0 ht1
    simpa only [t, B, show (2 - (1 - x) : ℝ) = 1 + x by ring] using h
  have hA := x_mul_log_add_one_sub_mul_log_one_add_le hx0 hx_lt1
  have hbm1 : Real.log (1 / δ) / c ≤ b - 1 := by
    rw [cuckooBlockThreshold_eq] at hb
    linarith
  have hneg_coeff : x * Real.log x + (1 - δ - x) * B ≤ -c * x * t - δ * B := by
    have : x * Real.log x + (1 - δ - x) * B = (x * Real.log x + (1 - x) * B) - δ * B := by ring
    rw [this]
    have : -c * x * t = -(1 - Real.log 2) * x * (1 - x) := by ring
    linarith
  have hneg_coeff_nonpos : x * Real.log x + (1 - δ - x) * B ≤ 0 := by
    have h1 : 0 ≤ c * x * t := by positivity
    have h2 : 0 ≤ δ * B := by positivity
    linarith
  have hstep1 :
      (b - 1) * x * Real.log x + b * (1 - δ - x) * B - t * Real.log t ≤
      (Real.log (1 / δ) / c) * (-c * x * t - δ * B) + (1 - δ - x) * B - t * Real.log t := by
    have hlhs :
        (b - 1) * x * Real.log x + b * (1 - δ - x) * B - t * Real.log t =
        (b - 1) * (x * Real.log x + (1 - δ - x) * B) + (1 - δ - x) * B - t * Real.log t := by ring
    rw [hlhs]
    have hLpos : 0 ≤ Real.log (1 / δ) / c :=
      div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)) hc_pos.le
    have hmono1 : (b - 1) * (x * Real.log x + (1 - δ - x) * B) ≤
        (Real.log (1 / δ) / c) * (x * Real.log x + (1 - δ - x) * B) :=
      mul_le_mul_of_nonpos_right hbm1 hneg_coeff_nonpos
    have hmono2 : (Real.log (1 / δ) / c) * (x * Real.log x + (1 - δ - x) * B) ≤
        (Real.log (1 / δ) / c) * (-c * x * t - δ * B) :=
      mul_le_mul_of_nonneg_left hneg_coeff hLpos
    linarith
  set Lt : ℝ := Real.log (1 / t)
  set Llam : ℝ := Real.log (1 / lam)
  have hL_split : Real.log (1 / δ) = Lt + Llam := by
    dsimp only [Lt, Llam, lam]
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [hδ0.ne', ht0.ne']
  have hLt_nonneg : 0 ≤ Lt := Real.log_nonneg ((one_le_div ht0).mpr ht1.le)
  have hLlam_nonneg : 0 ≤ Llam := Real.log_nonneg ((one_le_div hlam0).mpr hlam1)
  have hL_ge_ln2 : Real.log 2 ≤ Lt + Llam := by
    rw [← hL_split]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hL_ge_max : max Llam (Real.log 2) ≤ Lt + Llam := max_le (by linarith) hL_ge_ln2
  have hLemmaC : (1 / 200 : ℝ) ≤ Llam + lam * max Llam (Real.log 2) / c + lam - 2 := by
    by_cases h1 : (1 / 2 : ℝ) ≤ lam
    · have hlog : 1 - lam ≤ Llam := by
        have h := Real.log_le_sub_one_of_pos hlam0
        dsimp only [Llam]
        rw [one_div, Real.log_inv]
        linarith
      have hmax : Real.log 2 ≤ max Llam (Real.log 2) := le_max_right _ _
      have hterm : (9 / 4 : ℝ) * lam ≤ lam * max Llam (Real.log 2) / c := by
        calc (9 / 4 : ℝ) * lam ≤ (Real.log 2 / c) * lam := by gcongr
          _ = lam * Real.log 2 / c := by ring
          _ ≤ lam * max Llam (Real.log 2) / c := by gcongr
      linarith
    · push Not at h1
      by_cases h2 : (1 / 4 : ℝ) ≤ lam
      · have hlog : Real.log 2 + 1 - 2 * lam ≤ Llam := by
          have h2lam : 0 < 2 * lam := by linarith
          have h := Real.log_le_sub_one_of_pos h2lam
          have hsplit : Real.log (2 * lam) = Real.log 2 + Real.log lam :=
            Real.log_mul (by norm_num) hlam0.ne'
          dsimp only [Llam]
          rw [one_div, Real.log_inv]
          linarith
        have hmax : Real.log 2 ≤ max Llam (Real.log 2) := le_max_right _ _
        have hterm : (9 / 4 : ℝ) * lam ≤ lam * max Llam (Real.log 2) / c := by
          calc (9 / 4 : ℝ) * lam ≤ (Real.log 2 / c) * lam := by gcongr
            _ = lam * Real.log 2 / c := by ring
            _ ≤ lam * max Llam (Real.log 2) / c := by gcongr
        linarith
      · push Not at h2
        by_cases h3 : (1 / 8 : ℝ) ≤ lam
        · have hlog : 2 * Real.log 2 ≤ Llam := by
            have h4 : (2 ^ 2 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam0]; linarith
            have hlog4 : Real.log (2 ^ 2 : ℝ) ≤ Real.log (1 / lam) :=
              Real.log_le_log (by norm_num) h4
            rw [Real.log_pow] at hlog4
            simpa only [Nat.cast_ofNat] using hlog4
          have hmax : 2 * Real.log 2 ≤ max Llam (Real.log 2) := hlog.trans (le_max_left _ _)
          have hterm : (9 / 2 : ℝ) * lam ≤ lam * max Llam (Real.log 2) / c := by
            calc (9 / 2 : ℝ) * lam = 2 * ((9 / 4 : ℝ) * lam) := by ring
              _ ≤ 2 * ((Real.log 2 / c) * lam) := by gcongr
              _ = lam * (2 * Real.log 2) / c := by ring
              _ ≤ lam * max Llam (Real.log 2) / c := by gcongr
          linarith
        · push Not at h3
          have hlog : 3 * Real.log 2 ≤ Llam := by
            have h8 : (2 ^ 3 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam0]; linarith
            have hlog8 : Real.log (2 ^ 3 : ℝ) ≤ Real.log (1 / lam) :=
              Real.log_le_log (by norm_num) h8
            rw [Real.log_pow] at hlog8
            simpa only [Nat.cast_ofNat] using hlog8
          have hterm : 0 ≤ lam * max Llam (Real.log 2) / c := by
            have : 0 ≤ max Llam (Real.log 2) := (by linarith : (0 : ℝ) ≤ Real.log 2).trans
              (le_max_right _ _)
            positivity
          linarith
  have hfinal :
      (Real.log (1 / δ) / c) * (-c * x * t - δ * B) + (1 - δ - x) * B - t * Real.log t ≤
      -(1 / 200 : ℝ) * t * B := by
    have hlogt : t * Real.log t = -(t * Lt) := by
      dsimp only [Lt]
      rw [one_div, Real.log_inv]
      ring
    have hδ_eq : δ = lam * t := (div_mul_cancel₀ δ ht0.ne').symm
    have h1x : 1 - δ - x = (1 - lam) * t := by rw [hδ_eq]; dsimp only [t]; ring
    have hsimp :
        (Real.log (1 / δ) / c) * (-c * x * t - δ * B) + (1 - δ - x) * B - t * Real.log t =
        t * (t * Lt - x * Llam - (Lt + Llam) * lam * B / c + (1 - lam) * B) := by
      rw [hL_split, hlogt, h1x, hδ_eq]
      field_simp [hc_pos.ne']
      dsimp only [t]
      ring
    rw [hsimp]
    have hbracket :
        t * Lt - x * Llam - (Lt + Llam) * lam * B / c + (1 - lam) * B ≤ -(1 / 200 : ℝ) * B := by
      have h1 : B * Llam ≤ x * Llam := mul_le_mul_of_nonneg_right hB_le hLlam_nonneg
      have h2 : lam * max Llam (Real.log 2) / c * B ≤ (Lt + Llam) * lam * B / c := by
        have hnum : lam * max Llam (Real.log 2) * B ≤ (Lt + Llam) * lam * B := by
          have : lam * max Llam (Real.log 2) ≤ (Lt + Llam) * lam := by
            rw [mul_comm (Lt + Llam) lam]
            exact mul_le_mul_of_nonneg_left hL_ge_max hlam0.le
          exact mul_le_mul_of_nonneg_right this hB0.le
        have hdiv := div_le_div_of_nonneg_right hnum hc_pos.le
        simpa only [div_mul_eq_mul_div] using hdiv
      have h3 : (1 / 200 : ℝ) * B ≤
          (Llam + lam * max Llam (Real.log 2) / c + lam - 2) * B :=
        mul_le_mul_of_nonneg_right hLemmaC hB0.le
      nlinarith
    have := mul_le_mul_of_nonneg_left hbracket ht0.le
    linarith
  exact hstep1.trans hfinal

/-! ### Part 4: Discrete binomial bounds and tilted tail inequalities -/

/-- Standard binary-entropy upper bound on `m.choose k` (`0 < k < m`):
`m.choose k ≤ exp (m * (-x * ln x - (1 - x) * ln (1 - x)))` where `x = k / m`. -/
theorem nat_choose_le_exp_entropy {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    (m.choose k : ℝ) ≤
      Real.exp ((m : ℝ) * (-((k : ℝ) / m) * Real.log ((k : ℝ) / m) -
        (1 - (k : ℝ) / m) * Real.log (1 - (k : ℝ) / m))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_trans hk0 hkm)
  set x : ℝ := (k : ℝ) / m
  have hx0 : 0 < x := div_pos (by exact_mod_cast hk0) hm0
  have hx1 : x < 1 := (div_lt_one hm0).mpr (by exact_mod_cast hkm)
  have h1x : 0 < 1 - x := by linarith
  have hbinom : (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k) ≤ 1 := by
    have hsum : (x + (1 - x)) ^ m =
        ∑ j ∈ Finset.range (m + 1), x ^ j * (1 - x) ^ (m - j) * (m.choose j : ℝ) :=
      add_pow x (1 - x) m
    have h1 : (x + (1 - x)) ^ m = 1 := by ring_nf
    rw [h1] at hsum
    have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have hterm := Finset.single_le_sum (s := Finset.range (m + 1))
      (f := fun j => x ^ j * (1 - x) ^ (m - j) * (m.choose j : ℝ))
      (fun j _ => by positivity) hmem
    linarith
  have hpos : 0 < x ^ k * (1 - x) ^ (m - k) := by positivity
  have hdiv : (m.choose k : ℝ) ≤ 1 / (x ^ k * (1 - x) ^ (m - k)) := by
    rw [le_div_iff₀ hpos]
    linarith
  have hexp : 1 / (x ^ k * (1 - x) ^ (m - k)) =
      Real.exp ((m : ℝ) * (-x * Real.log x - (1 - x) * Real.log (1 - x))) := by
    rw [one_div, ← Real.exp_log hpos, ← Real.exp_neg]
    congr 1
    rw [Real.log_mul (pow_pos hx0 k).ne' (pow_pos h1x (m - k)).ne',
      Real.log_pow, Real.log_pow, Nat.cast_sub hkm.le]
    have hkx : (m : ℝ) * x = k := mul_div_cancel₀ (k : ℝ) hm0.ne'
    have h1mx : (m : ℝ) * (1 - x) = (m : ℝ) - k := by
      rw [mul_sub, mul_one, hkx]
    calc -((k : ℝ) * Real.log x + ((m : ℝ) - k) * Real.log (1 - x))
        = -((m : ℝ) * x * Real.log x + (m : ℝ) * (1 - x) * Real.log (1 - x)) := by
            rw [hkx, h1mx]
      _ = (m : ℝ) * (-x * Real.log x - (1 - x) * Real.log (1 - x)) := by ring
  exact hdiv.trans_eq hexp

/-- Elementary Stirling-type upper bound `n.choose k ≤ (e * n / k) ^ k` (`0 < k`). -/
theorem nat_choose_le_e_div_pow (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfact : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
  have hch_mul : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    norm_cast
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hkf).mpr hch_mul
  have h2 : (1 : ℝ) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hkf (by positivity), one_mul]
    exact (div_le_iff₀ hkf).mp hfact
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k * (1 / (k.factorial : ℝ)) := by
        simpa [div_eq_mul_inv] using h1
    _ ≤ (n : ℝ) ^ k * (Real.exp (k : ℝ) / (k : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [hexp, div_pow, mul_pow]
        ring

/-- For any cell subset `T ⊆ Fin m` (`2 ≤ m`), the probability that a uniformly random distinct
cell pair `(u, v)` has both endpoints in `T` is at most `(#T / m) ^ 2`. -/
theorem distinctPair_subset_prob_le {m : ℕ} (hm : 2 ≤ m) (T : Finset (Fin m)) :
    have : Nonempty (DistinctPair m) := nonempty_distinctPair hm
    ((Cslib.Probability.PMF.uniformOfFintype (DistinctPair m)).toOuterMeasure
      { p | p.fst ∈ T ∧ p.snd ∈ T }).toReal ≤ ((T.card : ℝ) / (m : ℝ)) ^ 2 := by
  intro hne
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, card_distinctPair]
  simp only [Set.mem_ofPred_eq]
  have hcard :
      (Finset.univ.filter fun p : DistinctPair m => p.fst ∈ T ∧ p.snd ∈ T).card =
        T.card * (T.card - 1) := by
    let S := (T ×ˢ T).filter fun q : Fin m × Fin m => q.1 ≠ q.2
    have hbij : (Finset.univ.filter fun p : DistinctPair m => p.fst ∈ T ∧ p.snd ∈ T).card =
        S.card := by
      refine Finset.card_nbij (fun p => (p.fst, p.snd)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp, p.ne⟩)
      · intro a _ b _ h
        exact DistinctPair.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
      · rintro ⟨a, b⟩ hab
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product] at hab
        exact ⟨⟨a, b, hab.2⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.1⟩), rfl⟩
    rw [hbij]
    have hpart := Finset.card_filter_add_card_filter_not (s := T ×ˢ T)
      (p := fun q : Fin m × Fin m => q.1 = q.2)
    have hdiag : ((T ×ˢ T).filter fun q : Fin m × Fin m => q.1 = q.2).card = T.card := by
      have hEq : ((T ×ˢ T).filter fun q : Fin m × Fin m => q.1 = q.2) =
          T.image (fun x => (x, x)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    rw [hdiag, Finset.card_product] at hpart
    have hS : S.card = ((T ×ˢ T).filter fun q : Fin m × Fin m => ¬(q.1 = q.2)).card := rfl
    rw [hS]
    cases hTc : T.card with
    | zero => rw [hTc] at hpart; omega
    | succ k =>
      have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      rw [hTc] at hpart
      rw [Nat.add_sub_cancel]
      omega
  rw [hcard]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m - 1 : ℕ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hTm : T.card ≤ m := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ T
  rw [div_pow, Nat.cast_mul, Nat.cast_mul, div_le_div_iff₀ (mul_pos hm0 hm1) (by positivity)]
  cases hTc : T.card with
  | zero => simp
  | succ k =>
    have hkm : (k + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hTc ▸ hTm)
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hm_sub, Nat.add_sub_cancel]
    push_cast
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdiff : ((k : ℝ) + 1) ^ 2 * ((m : ℝ) * ((m : ℝ) - 1)) -
        ((k : ℝ) + 1) * (k : ℝ) * (m : ℝ) ^ 2 =
        ((k : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - ((k : ℝ) + 1)) := by ring
    have hprod_nonneg : 0 ≤ ((k : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - ((k : ℝ) + 1)) := by
      have : 0 ≤ (m : ℝ) - ((k : ℝ) + 1) := by linarith
      positivity
    linarith

/-- Union-bound binomial tail: for `r` i.i.d. uniform draws from `α` and a predicate `A` of
probability `p`, `Pr[#{i | x i ∈ A} ≥ t] ≤ r.choose t * p ^ t`. -/
theorem uniform_pi_count_ge_le_choose_pow {α : Type*} [Fintype α] [Nonempty α]
    (r t : ℕ) (A : Set α) [DecidablePred (· ∈ A)] :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin r → α)).toOuterMeasure
      { x | t ≤ (Finset.univ.filter fun i : Fin r => x i ∈ A).card }).toReal ≤
      (r.choose t : ℝ) *
        (((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure A).toReal) ^ t := by
  let μ := Cslib.Probability.PMF.uniformOfFintype (Fin r → α)
  let E : Finset (Fin r) → Set (Fin r → α) := fun S => { x | ∀ i ∈ S, x i ∈ A }
  have hsub : { x : Fin r → α | t ≤ (Finset.univ.filter fun i => x i ∈ A).card } ⊆
      ⋃ S ∈ (Finset.univ : Finset (Fin r)).powersetCard t, E S := by
    intro x hx
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hx
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩) ?_
    intro i hiS
    exact (Finset.mem_filter.mp (hSsub hiS)).2
  have hunion :
      (μ.toOuterMeasure { x | t ≤ (Finset.univ.filter fun i => x i ∈ A).card }).toReal ≤
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard t, (μ.toOuterMeasure (E S)).toReal := by
    have h1 : μ.toOuterMeasure { x | t ≤ (Finset.univ.filter fun i => x i ∈ A).card } ≤
        ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard t, μ.toOuterMeasure (E S) :=
      (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub).trans
        (MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure)
          ((Finset.univ : Finset (Fin r)).powersetCard t) E)
    have htop : (∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard t, μ.toOuterMeasure (E S)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun S _ => Cslib.Probability.PMF.toOuterMeasure_ne_top μ (E S)
    calc (μ.toOuterMeasure _).toReal
        ≤ (∑ S ∈ _, μ.toOuterMeasure (E S)).toReal := ENNReal.toReal_mono htop h1
      _ = ∑ S ∈ _, (μ.toOuterMeasure (E S)).toReal :=
          ENNReal.toReal_sum fun S _ => Cslib.Probability.PMF.toOuterMeasure_ne_top μ (E S)
  have heach : ∀ S ∈ (Finset.univ : Finset (Fin r)).powersetCard t,
      (μ.toOuterMeasure (E S)).toReal =
        (((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure A).toReal) ^ t := by
    intro S hS
    have hScard : S.card = t := (Finset.mem_powersetCard.mp hS).2
    let f : (Fin r → α) → ℝ := fun x => ∏ i : Fin r, if i ∈ S then (if x i ∈ A then 1 else 0) else 1
    have hind : ∀ x : Fin r → α, (if x ∈ E S then (1 : ℝ) else 0) = f x := by
      intro x
      by_cases hx : x ∈ E S
      · simp only [hx, ↓reduceIte]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hiS : i ∈ S
        · simp [hiS, hx i hiS]
        · simp [hiS]
      · simp only [hx, ↓reduceIte]
        dsimp only [E, Set.mem_ofPred_eq] at hx
        push Not at hx
        obtain ⟨i₀, hi₀S, hi₀A⟩ := hx
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀S, hi₀A])
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    simp_rw [hind, f]
    have hpi : ∀ x : Fin r → α,
        (μ x).toReal =
          ∏ _i : Fin r, ((Cslib.Probability.PMF.uniformOfFintype α) (x _i)).toReal := by
      intro x
      dsimp only [μ]
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_apply,
        ENNReal.toReal_prod]
    simp_rw [hpi, ← Finset.prod_mul_distrib]
    have hswap := (Fintype.prod_sum
      (fun (i : Fin r) (a : α) =>
        ((Cslib.Probability.PMF.uniformOfFintype α) a).toReal *
          if i ∈ S then (if a ∈ A then (1 : ℝ) else 0) else 1)).symm
    rw [hswap]
    have hfactor : ∀ i : Fin r,
        (∑ a : α, ((Cslib.Probability.PMF.uniformOfFintype α) a).toReal *
          if i ∈ S then (if a ∈ A then (1 : ℝ) else 0) else 1) =
        if i ∈ S then ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure A).toReal
        else 1 := by
      intro i
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte]
        rw [← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      · simp only [hiS, ↓reduceIte, mul_one]
        exact Cslib.Probability.PMF.sum_toReal _
    simp_rw [hfactor, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter, hScard]
  calc (μ.toOuterMeasure _).toReal
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard t, (μ.toOuterMeasure (E S)).toReal :=
        hunion
    _ = ∑ _S ∈ (Finset.univ : Finset (Fin r)).powersetCard t,
          (((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure A).toReal) ^ t :=
        Finset.sum_congr rfl heach
    _ = (r.choose t : ℝ) *
          (((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure A).toReal) ^ t := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- Tilted exponential Markov bound: for `r` i.i.d. uniform draws from `α`, event `A` of
probability `p`, threshold `K : ℕ`, and any tilting factor `s ≥ 1`,
`Pr[#{i | x i ∈ A} ≥ K] ≤ (1 / s) ^ K * (1 - p + p * s) ^ r`. -/
theorem uniform_pi_count_ge_le_tilt {α : Type*} [Fintype α] [Nonempty α]
    (r K : ℕ) (A : Set α) [DecidablePred (· ∈ A)] {s : ℝ} (hs : 1 ≤ s) :
    let p := ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure A).toReal
    ((Cslib.Probability.PMF.uniformOfFintype (Fin r → α)).toOuterMeasure
      { x | K ≤ (Finset.univ.filter fun i : Fin r => x i ∈ A).card }).toReal ≤
      (1 / s) ^ K * (1 - p + p * s) ^ r := by
  intro p
  let μ := Cslib.Probability.PMF.uniformOfFintype (Fin r → α)
  have hs0 : 0 < s := by linarith
  have hmarkov :
      s ^ K * (μ.toOuterMeasure { x | K ≤ (Finset.univ.filter fun i => x i ∈ A).card }).toReal ≤
      ∑ x : Fin r → α, (μ x).toReal * ∏ i : Fin r, if x i ∈ A then s else 1 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hprod : (∏ i : Fin r, if x i ∈ A then s else 1) =
        s ^ (Finset.univ.filter fun i : Fin r => x i ∈ A).card := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [hprod]
    by_cases hx : K ≤ (Finset.univ.filter fun i : Fin r => x i ∈ A).card
    · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, mul_one]
      rw [mul_comm (s ^ K)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hx) ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, mul_zero]
      positivity
  have hmgf :
      (∑ x : Fin r → α, (μ x).toReal * ∏ i : Fin r, if x i ∈ A then s else 1) =
      (1 - p + p * s) ^ r := by
    have hpi : ∀ x : Fin r → α,
        (μ x).toReal =
          ∏ _i : Fin r, ((Cslib.Probability.PMF.uniformOfFintype α) (x _i)).toReal := by
      intro x
      dsimp only [μ]
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_apply,
        ENNReal.toReal_prod]
    simp_rw [hpi, ← Finset.prod_mul_distrib]
    have hswap := (Fintype.prod_sum
      (fun (_ : Fin r) (a : α) =>
        ((Cslib.Probability.PMF.uniformOfFintype α) a).toReal *
          if a ∈ A then s else 1)).symm
    rw [hswap]
    have hfactor :
        (∑ a : α, ((Cslib.Probability.PMF.uniformOfFintype α) a).toReal *
          if a ∈ A then s else 1) = 1 - p + p * s := by
      have hsplit : ∀ a : α,
          ((Cslib.Probability.PMF.uniformOfFintype α) a).toReal * (if a ∈ A then s else 1) =
          ((Cslib.Probability.PMF.uniformOfFintype α) a).toReal +
            (s - 1) * (((Cslib.Probability.PMF.uniformOfFintype α) a).toReal *
              if a ∈ A then 1 else 0) := by
        intro a
        by_cases ha : a ∈ A
        · simp [ha]; ring
        · simp [ha]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
        Cslib.Probability.PMF.sum_toReal,
        ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      dsimp only [p]
      ring
    simp_rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hmgf] at hmarkov
  rw [one_div, inv_pow, ← div_eq_inv_mul]
  exact (le_div_iff₀' (by positivity)).mpr hmarkov

/-- Elementary inverse-polynomial decay bound `exp (-y) ≤ K! / y ^ K` for `y > 0`. -/
theorem exp_neg_le_factorial_div_pow {y : ℝ} (hy : 0 < y) (K : ℕ) :
    Real.exp (-y) ≤ (K.factorial : ℝ) / y ^ K := by
  have h := Real.pow_div_factorial_le_exp y hy.le K
  rw [Real.exp_neg]
  rw [le_div_iff₀ (by positivity)]
  have hfact : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  have h1 : y ^ K ≤ Real.exp y * (K.factorial : ℝ) := by
    have := (div_le_iff₀ hfact).mp h
    linarith
  calc (Real.exp y)⁻¹ * y ^ K ≤ (Real.exp y)⁻¹ * (Real.exp y * (K.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (K.factorial : ℝ) := by field_simp [(Real.exp_pos y).ne']

/-- Any block size `b` satisfying `1 + ln (1 / δ) / (1 - ln 2) ≤ b` with `0 < δ ≤ 1 / 2` satisfies
`4 ≤ b`. -/
theorem block_size_ge_four {δ : ℝ} {b : ℕ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hb : cuckooBlockThreshold δ ≤ (b : ℝ)) : 4 ≤ b := by
  have hln2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hc_pos : 0 < 1 - Real.log 2 := by linarith
  have hL : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have h3 : (3 : ℝ) < cuckooBlockThreshold δ := by
    rw [cuckooBlockThreshold_eq]
    have h2 : (2 : ℝ) < Real.log (1 / δ) / (1 - Real.log 2) := by
      rw [lt_div_iff₀ hc_pos]
      linarith
    linarith
  have h3b : (3 : ℝ) < (b : ℝ) := lt_of_lt_of_le h3 hb
  have h3nat : 3 < b := by exact_mod_cast h3b
  omega

end Papers.arxiv_1604_06067
