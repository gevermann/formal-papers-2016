module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Färber, Chad Brown, "Internal
   Guidance for Satallax", arXiv:1605.09293, https://arxiv.org/abs/1605.09293. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Set.Function
public import Papers.arxiv_1605_09293.NaiveBayes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Internal Guidance for Given-Clause Provers

This module formalizes Section 4 of
Michael Färber and Chad Brown, "Internal Guidance for Satallax" (`arXiv:1605.09293`,
`main.tex:351-493`).

## Main definitions

- `Papers.arxiv_1605_09293.ClauseTerm` and `ClauseExpr`: concrete first-order/higher-order
  term and clause/equation syntax supporting Skolem symbols and symbol renamings
  (`main.tex:421-434`).
- `Papers.arxiv_1605_09293.firstAppear`, `consistentNormalise`, `consistentSkolemise`,
  `hasSkolem`: canonical first-appearance normalisation, consistent Skolemisation, and Skolem
  detection (`main.tex:418-442`).
- `Papers.arxiv_1605_09293.ClausePartition`, `givenClauseInit`, `givenClauseStep`,
  `isTerminal`: the simple given-clause algorithm (`main.tex:362-370`).
- `Papers.arxiv_1605_09293.ProofRecord`, `skolemFilterRecord`, `inferenceFilterRecord`:
  post-mortem training datum `(conjecture, A, C, C_+)` with `C_+ ⊆ C` and postprocessing filters
  (`main.tex:400-439`).
- `Papers.arxiv_1605_09293.proofRecordToExamples`, `proofRecordsToExamples`, `clauseRank`:
  transformation of training data to positive/negative classification data and combined clause
  ranking `R(c, F) = r_ATP(c) + r(N(c), F)` (`main.tex:444-492`).

## Main results

- `consistentNormalise_map`, `consistentNormalise_idem`, `consistentNormalise_eq_iff`:
  renaming invariance, idempotence, and exact injective-renaming equivalence characterization of
  consistent normalisation (`main.tex:426-435`).
- `consistentSkolemise_map`, `consistentSkolemise_idem`, `consistentSkolemise_eq_iff`:
  Skolem-renaming invariance, idempotence, and exact characterization of consistent Skolemisation
  (`main.tex:421-425`).
- Concrete verified paper examples: `example_consistentSkolemise_Pxyx`,
  `example_consistentNormalise_Pxyx`, `example_consistentNormalise_comm_add_mul`,
  `example_consistentNormalise_Px_Qz` (`main.tex:423-433`).
- `card_proofRecordToExamples`, `labelOcc_proofRecordToExamples_proof`,
  `labelOcc_proofRecordToExamples_nonproof`, `labelOcc_proofRecordToExamples_not_mem`,
  `labelOcc_proofRecordsToExamples_fst`, `labelOcc_proofRecordsToExamples_snd`,
  `labelOcc_proofRecordsToExamples_total`: exact multiset occurrence accounting when transforming
  proof records into `PosNegCount` classification data (`main.tex:447-455`).
- `exists_max_clauseRank` and `clauseRank_guidance_congr`: existence of a rank-maximizing given
  clause and normalisation invariance of the guidance term (`main.tex:471-492`).
-/

public section

namespace Papers.arxiv_1605_09293

/-! ### First-Appearance Canonical Table -/

section FirstAppear

variable {α β : Type*}

/-- Canonical list of distinct elements of `l` ordered by their first left-to-right appearance
(`main.tex:421-434`). -/
def firstAppear [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => a :: (firstAppear as).filter (fun x ↦ decide (x ≠ a))

@[simp]
theorem firstAppear_nil [DecidableEq α] : firstAppear ([] : List α) = [] := by
  unfold firstAppear
  rfl

@[simp]
theorem firstAppear_cons [DecidableEq α] (a : α) (as : List α) :
    firstAppear (a :: as) = a :: (firstAppear as).filter (fun x ↦ decide (x ≠ a)) := by
  conv_lhs => unfold firstAppear

/-- An element belongs to `firstAppear l` if and only if it belongs to `l`. -/
theorem mem_firstAppear [DecidableEq α] {l : List α} {x : α} :
    x ∈ firstAppear l ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [firstAppear_cons, List.mem_cons, List.mem_filter, decide_eq_true_eq, ih]
    by_cases hx : x = a
    · simp [hx]
    · simp [hx]

/-- `firstAppear l` contains no duplicate elements. -/
theorem firstAppear_nodup [DecidableEq α] (l : List α) : (firstAppear l).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [firstAppear_cons, List.nodup_cons]
    refine ⟨?_, ih.filter _⟩
    simp

/-- `firstAppear` is nonempty whenever `l` is nonempty. -/
theorem firstAppear_ne_nil [DecidableEq α] {l : List α} (hl : l ≠ []) :
    firstAppear l ≠ [] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a as => simp

/-- `firstAppear` commutes with any map `f` injective on the elements of `l`. -/
theorem firstAppear_map_of_injOn [DecidableEq α] [DecidableEq β]
    {l : List α} {f : α → β} (hinj : Set.InjOn f {x | x ∈ l}) :
    firstAppear (l.map f) = (firstAppear l).map f := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hinj_as : Set.InjOn f {x | x ∈ as} :=
      hinj.mono (fun _ hx ↦ List.mem_cons_of_mem a hx)
    simp only [List.map_cons, firstAppear_cons, ih hinj_as, List.filter_map]
    congr 1
    rw [List.map_congr_left (fun _ _ ↦ rfl)]
    congr 1
    refine List.filter_congr fun x hx ↦ ?_
    have hx_as : x ∈ as := mem_firstAppear.mp hx
    have hiff : f x = f a ↔ x = a :=
      ⟨fun hfx ↦ hinj (List.mem_cons_of_mem a hx_as) (List.mem_cons_self) hfx,
       fun hxa ↦ congrArg f hxa⟩
    simp [hiff]

/-- Mapping a list by a function injective on its elements preserves `List.idxOf`. -/
theorem idxOf_map_of_injOn [DecidableEq α] [DecidableEq β]
    {l : List α} {f : α → β} (hinj : Set.InjOn f {x | x ∈ l}) {x : α} (hx : x ∈ l) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    by_cases hxa : x = a
    · subst hxa
      simp
    · have hx_as : x ∈ as := (List.mem_cons.mp hx).resolve_left hxa
      have hfx : f x ≠ f a := fun heq ↦
        hxa (hinj (List.mem_cons_of_mem a hx_as) List.mem_cons_self heq)
      have hinj_as : Set.InjOn f {y | y ∈ as} :=
        hinj.mono (fun _ hy ↦ List.mem_cons_of_mem a hy)
      rw [List.map_cons, List.idxOf_cons_ne _ (Ne.symm hfx), List.idxOf_cons_ne _ (Ne.symm hxa),
        ih hinj_as hx_as]

/-- Injective renaming preserves first-appearance indices. -/
theorem idxOf_firstAppear_map [DecidableEq α] [DecidableEq β]
    {l : List α} {f : α → β} (hinj : Set.InjOn f {x | x ∈ l}) {x : α} (hx : x ∈ l) :
    (firstAppear (l.map f)).idxOf (f x) = (firstAppear l).idxOf x := by
  rw [firstAppear_map_of_injOn hinj]
  have hinj' : Set.InjOn f {y | y ∈ firstAppear l} :=
    hinj.mono (fun _ hy ↦ mem_firstAppear.mp hy)
  exact idxOf_map_of_injOn hinj' (mem_firstAppear.mpr hx)

/-- `l.idxOf` is injective on the elements of `l`. -/
theorem idxOf_injOn [DecidableEq α] (l : List α) : Set.InjOn l.idxOf {x | x ∈ l} := by
  intro x hx y hy hxy
  have hx' : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
  have hy' : l.idxOf y < l.length := List.idxOf_lt_length_of_mem hy
  have h1 : l[l.idxOf x]'hx' = x := List.getElem_idxOf hx'
  have h2 : l[l.idxOf y]'hy' = y := List.getElem_idxOf hy'
  rw [← h1, ← h2]
  congr 1

/-- Mapping a duplicate-free list by its own `idxOf` produces `List.range l.length`. -/
theorem map_idxOf_eq_range_of_nodup [DecidableEq α] {l : List α} (hnd : l.Nodup) :
    l.map l.idxOf = List.range l.length := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i < l.length := by simpa using hi₁
  rw [List.getElem_map, List.getElem_range]
  exact hnd.idxOf_getElem i hi

/-- The first-appearance table of `l.map (firstAppear l).idxOf` is
`List.range (firstAppear l).length`. -/
theorem firstAppear_map_idxOf [DecidableEq α] (l : List α) :
    firstAppear (l.map (firstAppear l).idxOf) = List.range (firstAppear l).length := by
  have hinj : Set.InjOn (firstAppear l).idxOf {x | x ∈ l} :=
    (idxOf_injOn (firstAppear l)).mono (fun _ hx ↦ mem_firstAppear.mpr hx)
  rw [firstAppear_map_of_injOn hinj, map_idxOf_eq_range_of_nodup (firstAppear_nodup l)]

/-- For `i < n`, the index of `i` in `List.range n` is `i`. -/
theorem idxOf_range {n i : ℕ} (hi : i < n) : (List.range n).idxOf i = i := by
  have hnd : (List.range n).Nodup := List.nodup_range
  have hi' : i < (List.range n).length := by simpa using hi
  have hget : (List.range n)[i]'hi' = i := List.getElem_range hi'
  simpa [hget] using hnd.idxOf_getElem i hi'

end FirstAppear

/-! ### Section 4.2: Clause Syntax, Consistent Normalisation, and Consistent Skolemisation -/

/-- A structured term over symbol type `Sym`, built from symbol applications `app head args`
(`main.tex:421-434`). -/
inductive ClauseTerm (Sym : Type*) : Type _
  | app (head : Sym) (args : List (ClauseTerm Sym))

section ClauseTermDecEq

mutual
  /-- Computable decidable equality for `ClauseTerm`. -/
  def ClauseTerm.decEq {Sym : Type*} [DecidableEq Sym] :
      (t₁ t₂ : ClauseTerm Sym) → Decidable (t₁ = t₂)
    | .app h₁ a₁, .app h₂ a₂ =>
      match _root_.decEq h₁ h₂ with
      | isFalse hh => isFalse fun h ↦ by cases h; exact hh rfl
      | isTrue hh =>
        match ClauseTerm.decEqList a₁ a₂ with
        | isFalse ha => isFalse fun h ↦ by cases h; exact ha rfl
        | isTrue ha => isTrue (by subst hh; subst ha; rfl)

  /-- Computable decidable equality for lists of `ClauseTerm`s. -/
  def ClauseTerm.decEqList {Sym : Type*} [DecidableEq Sym] :
      (l₁ l₂ : List (ClauseTerm Sym)) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse fun h ↦ by cases h
    | _ :: _, [] => isFalse fun h ↦ by cases h
    | t₁ :: ts₁, t₂ :: ts₂ =>
      match ClauseTerm.decEq t₁ t₂ with
      | isFalse ht => isFalse fun h ↦ by cases h; exact ht rfl
      | isTrue ht =>
        match ClauseTerm.decEqList ts₁ ts₂ with
        | isFalse hts => isFalse fun h ↦ by cases h; exact hts rfl
        | isTrue hts => isTrue (by subst ht; subst hts; rfl)
end

/-- Computable decidable equality on `ClauseTerm`. -/
instance {Sym : Type*} [DecidableEq Sym] : DecidableEq (ClauseTerm Sym) :=
  ClauseTerm.decEq

end ClauseTermDecEq

/-- A clause or equation over symbol type `Sym`: either an atomic formula `atom t`
(such as `P(x, y, x)`) or an equality `eq lhs rhs` (such as `a + b = b + a`)
(`main.tex:423-433`). -/
inductive ClauseExpr (Sym : Type*) : Type _
  | atom (t : ClauseTerm Sym)
  | eq (lhs rhs : ClauseTerm Sym)
  deriving DecidableEq

section ClauseTermAPI

variable {α β γ : Type*}

mutual
  /-- Rename every symbol in a `ClauseTerm` via `f`. -/
  def ClauseTerm.map (f : α → β) : ClauseTerm α → ClauseTerm β
    | .app h args => .app (f h) (ClauseTerm.mapList f args)

  /-- Rename every symbol across a list of `ClauseTerm` arguments. -/
  def ClauseTerm.mapList (f : α → β) : List (ClauseTerm α) → List (ClauseTerm β)
    | [] => []
    | t :: ts => t.map f :: ClauseTerm.mapList f ts
end

mutual
  /-- Left-to-right preorder list of all symbols occurring in a `ClauseTerm`. -/
  def ClauseTerm.symbols : ClauseTerm α → List α
    | .app h args => h :: ClauseTerm.symbolsList args

  /-- Left-to-right concatenation of symbols across a list of `ClauseTerm`s. -/
  def ClauseTerm.symbolsList : List (ClauseTerm α) → List α
    | [] => []
    | t :: ts => t.symbols ++ ClauseTerm.symbolsList ts
end

@[simp]
theorem ClauseTerm.map_app (f : α → β) (h : α) (args : List (ClauseTerm α)) :
    (ClauseTerm.app h args).map f = .app (f h) (ClauseTerm.mapList f args) := by
  unfold ClauseTerm.map
  rfl

@[simp]
theorem ClauseTerm.mapList_nil (f : α → β) : ClauseTerm.mapList f [] = [] := by
  unfold ClauseTerm.mapList
  rfl

@[simp]
theorem ClauseTerm.mapList_cons (f : α → β) (t : ClauseTerm α) (ts : List (ClauseTerm α)) :
    ClauseTerm.mapList f (t :: ts) = t.map f :: ClauseTerm.mapList f ts := by
  conv_lhs => unfold ClauseTerm.mapList

@[simp]
theorem ClauseTerm.symbols_app (h : α) (args : List (ClauseTerm α)) :
    (ClauseTerm.app h args).symbols = h :: ClauseTerm.symbolsList args := by
  unfold ClauseTerm.symbols
  rfl

@[simp]
theorem ClauseTerm.symbolsList_nil : ClauseTerm.symbolsList ([] : List (ClauseTerm α)) = [] := by
  unfold ClauseTerm.symbolsList
  rfl

@[simp]
theorem ClauseTerm.symbolsList_cons (t : ClauseTerm α) (ts : List (ClauseTerm α)) :
    ClauseTerm.symbolsList (t :: ts) = t.symbols ++ ClauseTerm.symbolsList ts := by
  conv_lhs => unfold ClauseTerm.symbolsList

/-- Every `ClauseTerm` contains at least one symbol (its head symbol). -/
theorem ClauseTerm.symbols_ne_nil (t : ClauseTerm α) : t.symbols ≠ [] := by
  cases t
  simp

mutual
  /-- Mapping by `id` fixes every `ClauseTerm`. -/
  theorem ClauseTerm.map_id : ∀ t : ClauseTerm α, t.map id = t
    | .app h args => by simp [ClauseTerm.mapList_id args]

  /-- Mapping by `id` fixes every list of `ClauseTerm`s. -/
  theorem ClauseTerm.mapList_id : ∀ ts : List (ClauseTerm α), ClauseTerm.mapList id ts = ts
    | [] => rfl
    | t :: ts => by simp [ClauseTerm.map_id t, ClauseTerm.mapList_id ts]
end

mutual
  /-- Functoriality of `ClauseTerm.map`. -/
  theorem ClauseTerm.map_comp (g : β → γ) (f : α → β) :
      ∀ t : ClauseTerm α, (t.map f).map g = t.map (g ∘ f)
    | .app h args => by simp [ClauseTerm.mapList_comp g f args]

  /-- Functoriality of `ClauseTerm.mapList`. -/
  theorem ClauseTerm.mapList_comp (g : β → γ) (f : α → β) :
      ∀ ts : List (ClauseTerm α),
        ClauseTerm.mapList g (ClauseTerm.mapList f ts) = ClauseTerm.mapList (g ∘ f) ts
    | [] => rfl
    | t :: ts => by simp [ClauseTerm.map_comp g f t, ClauseTerm.mapList_comp g f ts]
end

mutual
  /-- `ClauseTerm.map` depends only on the values of `f` on symbols appearing in `t`. -/
  theorem ClauseTerm.map_congr {f g : α → β} :
      ∀ {t : ClauseTerm α}, (∀ s ∈ t.symbols, f s = g s) → t.map f = t.map g
    | .app h args, hfg => by
      simp only [ClauseTerm.map_app]
      refine congrArg₂ ClauseTerm.app (hfg h (by simp)) ?_
      exact ClauseTerm.mapList_congr (fun s hs ↦ hfg s (by simp [hs]))

  /-- `ClauseTerm.mapList` depends only on the values of `f` on symbols appearing in `ts`. -/
  theorem ClauseTerm.mapList_congr {f g : α → β} :
      ∀ {ts : List (ClauseTerm α)},
        (∀ s ∈ ClauseTerm.symbolsList ts, f s = g s) →
        ClauseTerm.mapList f ts = ClauseTerm.mapList g ts
    | [], _ => rfl
    | t :: ts, hfg => by
      simp only [ClauseTerm.mapList_cons]
      refine congrArg₂ List.cons ?_ ?_
      · exact ClauseTerm.map_congr (fun s hs ↦ hfg s (by simp [hs]))
      · exact ClauseTerm.mapList_congr (fun s hs ↦ hfg s (by simp [hs]))
end

mutual
  /-- Preorder symbols of `t.map f` equal `(t.symbols).map f`. -/
  theorem ClauseTerm.symbols_map (f : α → β) :
      ∀ t : ClauseTerm α, (t.map f).symbols = t.symbols.map f
    | .app h args => by simp [ClauseTerm.symbolsList_map f args]

  /-- Preorder symbols of `mapList f ts` equal `(symbolsList ts).map f`. -/
  theorem ClauseTerm.symbolsList_map (f : α → β) :
      ∀ ts : List (ClauseTerm α),
        ClauseTerm.symbolsList (ClauseTerm.mapList f ts) = (ClauseTerm.symbolsList ts).map f
    | [] => rfl
    | t :: ts => by simp [ClauseTerm.symbols_map f t, ClauseTerm.symbolsList_map f ts]
end

/-- Rename every symbol in a `ClauseExpr` via `f`. -/
def ClauseExpr.map (f : α → β) : ClauseExpr α → ClauseExpr β
  | .atom t => .atom (t.map f)
  | .eq l r => .eq (l.map f) (r.map f)

/-- Left-to-right preorder list of all symbols occurring in a `ClauseExpr`. -/
def ClauseExpr.symbols : ClauseExpr α → List α
  | .atom t => t.symbols
  | .eq l r => l.symbols ++ r.symbols

@[simp]
theorem ClauseExpr.map_atom (f : α → β) (t : ClauseTerm α) :
    (ClauseExpr.atom t).map f = .atom (t.map f) := by
  unfold ClauseExpr.map
  rfl

@[simp]
theorem ClauseExpr.map_eq (f : α → β) (l r : ClauseTerm α) :
    (ClauseExpr.eq l r).map f = .eq (l.map f) (r.map f) := by
  unfold ClauseExpr.map
  rfl

@[simp]
theorem ClauseExpr.symbols_atom (t : ClauseTerm α) :
    (ClauseExpr.atom t).symbols = t.symbols := by
  unfold ClauseExpr.symbols
  rfl

@[simp]
theorem ClauseExpr.symbols_eq (l r : ClauseTerm α) :
    (ClauseExpr.eq l r).symbols = l.symbols ++ r.symbols := by
  unfold ClauseExpr.symbols
  rfl

/-- Every `ClauseExpr` contains at least one symbol. -/
theorem ClauseExpr.symbols_ne_nil (φ : ClauseExpr α) : φ.symbols ≠ [] := by
  cases φ with
  | atom t => exact t.symbols_ne_nil
  | eq l r =>
    simp only [ClauseExpr.symbols_eq, ne_eq, List.append_eq_nil_iff, not_and]
    intro hl
    exact absurd hl l.symbols_ne_nil

/-- Mapping by `id` fixes every `ClauseExpr`. -/
theorem ClauseExpr.map_id (φ : ClauseExpr α) : φ.map id = φ := by
  cases φ with
  | atom t => simp [ClauseTerm.map_id]
  | eq l r => simp [ClauseTerm.map_id]

/-- Functoriality of `ClauseExpr.map`. -/
theorem ClauseExpr.map_comp (g : β → γ) (f : α → β) (φ : ClauseExpr α) :
    (φ.map f).map g = φ.map (g ∘ f) := by
  cases φ with
  | atom t => simp [ClauseTerm.map_comp]
  | eq l r => simp [ClauseTerm.map_comp]

/-- `ClauseExpr.map` depends only on the values of `f` on symbols appearing in `φ`. -/
theorem ClauseExpr.map_congr {f g : α → β} {φ : ClauseExpr α}
    (h : ∀ s ∈ φ.symbols, f s = g s) : φ.map f = φ.map g := by
  cases φ with
  | atom t =>
    exact congrArg ClauseExpr.atom (ClauseTerm.map_congr h)
  | eq l r =>
    refine congrArg₂ ClauseExpr.eq ?_ ?_
    · exact ClauseTerm.map_congr (fun s hs ↦ h s (by simp [hs]))
    · exact ClauseTerm.map_congr (fun s hs ↦ h s (by simp [hs]))

/-- Preorder symbols of `φ.map f` equal `(φ.symbols).map f`. -/
theorem ClauseExpr.symbols_map (f : α → β) (φ : ClauseExpr α) :
    (φ.map f).symbols = φ.symbols.map f := by
  cases φ with
  | atom t => exact ClauseTerm.symbols_map f t
  | eq l r => simp [ClauseTerm.symbols_map]

end ClauseTermAPI

section NormalisationAndSkolemisation

/-- Consistent normalisation `𝒩(φ)`: renames every symbol of `φ` in left-to-right first-appearance
order to canonical indices `0, 1, 2, ...` (`main.tex:426-435`, `main.tex:441-442`). -/
def consistentNormalise {Sym : Type*} [DecidableEq Sym] (φ : ClauseExpr Sym) : ClauseExpr ℕ :=
  φ.map (firstAppear φ.symbols).idxOf

/-- Injective renaming invariance: renaming all symbols of `φ` by a map `σ` injective on the
symbols occurring in `φ` preserves `consistentNormalise` (`main.tex:426-434`). -/
theorem consistentNormalise_map {Sym₁ Sym₂ : Type*} [DecidableEq Sym₁] [DecidableEq Sym₂]
    {φ : ClauseExpr Sym₁} {σ : Sym₁ → Sym₂} (hinj : Set.InjOn σ {s | s ∈ φ.symbols}) :
    consistentNormalise (φ.map σ) = consistentNormalise φ := by
  unfold consistentNormalise
  rw [ClauseExpr.map_comp, ClauseExpr.symbols_map]
  refine ClauseExpr.map_congr fun s hs ↦ ?_
  exact idxOf_firstAppear_map hinj hs

/-- Consistent normalisation is idempotent: `𝒩(𝒩(φ)) = 𝒩(φ)` (`main.tex:426-442`). -/
theorem consistentNormalise_idem {Sym : Type*} [DecidableEq Sym] (φ : ClauseExpr Sym) :
    consistentNormalise (consistentNormalise φ) = consistentNormalise φ := by
  have hinj : Set.InjOn (firstAppear φ.symbols).idxOf {s | s ∈ φ.symbols} :=
    (idxOf_injOn (firstAppear φ.symbols)).mono (fun _ hs ↦ mem_firstAppear.mpr hs)
  exact consistentNormalise_map hinj

/-- Exact characterization of consistent normalisation: two clauses have the same consistent
normalisation if and only if one is obtained from the other by a symbol renaming injective on its
occurring symbols (`main.tex:426-435`). -/
theorem consistentNormalise_eq_iff {Sym₁ Sym₂ : Type*} [DecidableEq Sym₁] [DecidableEq Sym₂]
    (φ₁ : ClauseExpr Sym₁) (φ₂ : ClauseExpr Sym₂) :
    consistentNormalise φ₁ = consistentNormalise φ₂ ↔
      ∃ σ : Sym₁ → Sym₂, Set.InjOn σ {s | s ∈ φ₁.symbols} ∧ φ₁.map σ = φ₂ := by
  constructor
  · intro heq
    let L₁ := firstAppear φ₁.symbols
    let L₂ := firstAppear φ₂.symbols
    have hsyms : (consistentNormalise φ₁).symbols = (consistentNormalise φ₂).symbols :=
      congrArg ClauseExpr.symbols heq
    have hfa : firstAppear (consistentNormalise φ₁).symbols =
        firstAppear (consistentNormalise φ₂).symbols :=
      congrArg firstAppear hsyms
    have hrange : List.range L₁.length = List.range L₂.length := by
      simpa [consistentNormalise, ClauseExpr.symbols_map, L₁, L₂, firstAppear_map_idxOf] using hfa
    have hlen : L₁.length = L₂.length := by
      simpa using congrArg List.length hrange
    have hL₂_ne : L₂ ≠ [] := firstAppear_ne_nil φ₂.symbols_ne_nil
    have hL₂_pos : 0 < L₂.length := List.length_pos_of_ne_nil hL₂_ne
    let s₀ : Sym₂ := L₂[0]'hL₂_pos
    let back : ℕ → Sym₂ := fun i ↦ if hi : i < L₂.length then L₂[i]'hi else s₀
    let σ : Sym₁ → Sym₂ := fun s ↦ back (L₁.idxOf s)
    refine ⟨σ, ?_, ?_⟩
    · intro x hx y hy hxy
      have hx_mem : x ∈ L₁ := mem_firstAppear.mpr hx
      have hy_mem : y ∈ L₁ := mem_firstAppear.mpr hy
      have hx_lt : L₁.idxOf x < L₂.length := hlen ▸ List.idxOf_lt_length_of_mem hx_mem
      have hy_lt : L₁.idxOf y < L₂.length := hlen ▸ List.idxOf_lt_length_of_mem hy_mem
      have hget : L₂[L₁.idxOf x]'hx_lt = L₂[L₁.idxOf y]'hy_lt := by
        simpa [σ, back, hx_lt, hy_lt] using hxy
      have hidx : L₁.idxOf x = L₁.idxOf y :=
        (List.Nodup.getElem_inj_iff (firstAppear_nodup φ₂.symbols)).mp hget
      exact idxOf_injOn L₁ hx_mem hy_mem hidx
    · calc
        φ₁.map σ = (consistentNormalise φ₁).map back := by
          unfold consistentNormalise
          rw [ClauseExpr.map_comp]
          rfl
        _ = (consistentNormalise φ₂).map back := by rw [heq]
        _ = φ₂.map (back ∘ L₂.idxOf) := by
          unfold consistentNormalise
          rw [ClauseExpr.map_comp]
        _ = φ₂.map id := by
          refine ClauseExpr.map_congr fun s hs ↦ ?_
          have hs_mem : s ∈ L₂ := mem_firstAppear.mpr hs
          have hs_lt : L₂.idxOf s < L₂.length := List.idxOf_lt_length_of_mem hs_mem
          simp only [Function.comp_def, back, id_eq, hs_lt, ↓reduceDIte]
          exact List.getElem_idxOf hs_lt
        _ = φ₂ := φ₂.map_id
  · rintro ⟨σ, hinj, rfl⟩
    exact (consistentNormalise_map hinj).symm

/-- Extract the left-to-right list of Skolem constants occurring in a clause over `Reg ⊕ Sk`,
where `Sum.inl` represents regular symbols and `Sum.inr` represents Skolem constants
(`main.tex:418-425`). -/
def skolemList {Reg Sk : Type*} (φ : ClauseExpr (Reg ⊕ Sk)) : List Sk :=
  φ.symbols.filterMap fun s ↦
    match s with
    | .inl _ => none
    | .inr k => some k

/-- Predicate indicating whether a clause contains any Skolem constant (`main.tex:418-419`). -/
def hasSkolem {Reg Sk : Type*} (φ : ClauseExpr (Reg ⊕ Sk)) : Bool :=
  !(skolemList φ).isEmpty

/-- A Skolem constant `k` belongs to `skolemList φ` iff `Sum.inr k ∈ φ.symbols`. -/
theorem mem_skolemList {Reg Sk : Type*} {φ : ClauseExpr (Reg ⊕ Sk)} {k : Sk} :
    k ∈ skolemList φ ↔ Sum.inr k ∈ φ.symbols := by
  unfold skolemList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, hsome⟩
    cases s with
    | inl r => cases hsome
    | inr k' =>
      cases hsome
      exact hs
  · intro hmem
    exact ⟨Sum.inr k, hmem, rfl⟩

/-- `hasSkolem φ = true` iff `φ` contains at least one Skolem constant (`main.tex:418-419`). -/
theorem hasSkolem_eq_true_iff {Reg Sk : Type*} {φ : ClauseExpr (Reg ⊕ Sk)} :
    hasSkolem φ = true ↔ ∃ k : Sk, Sum.inr k ∈ φ.symbols := by
  unfold hasSkolem
  rw [Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · intro hne
    cases hsk : skolemList φ with
    | nil => exact absurd hsk hne
    | cons k ks =>
      have hk : k ∈ skolemList φ := by rw [hsk]; exact List.mem_cons_self
      exact ⟨k, mem_skolemList.mp hk⟩
  · rintro ⟨k, hk⟩ hnil
    have hmem : k ∈ skolemList φ := mem_skolemList.mpr hk
    rw [hnil] at hmem
    cases hmem

/-- Mapping Skolem symbols by `τ` while fixing regular symbols maps `skolemList` by `τ`. -/
theorem skolemList_map_skolem {Reg Sk₁ Sk₂ : Type*} (τ : Sk₁ → Sk₂)
    (φ : ClauseExpr (Reg ⊕ Sk₁)) :
    skolemList (φ.map (Sum.map id τ)) = (skolemList φ).map τ := by
  unfold skolemList
  rw [ClauseExpr.symbols_map]
  induction φ.symbols with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | inl r => simpa using ih
    | inr k => simpa using ih

/-- Consistent Skolemisation: normalises Skolem constants in left-to-right first-appearance order
to `0, 1, 2, ...` while leaving all non-Skolem symbols unchanged (`main.tex:421-425`). -/
def consistentSkolemise {Reg Sk : Type*} [DecidableEq Sk] (φ : ClauseExpr (Reg ⊕ Sk)) :
    ClauseExpr (Reg ⊕ ℕ) :=
  φ.map (Sum.map id (firstAppear (skolemList φ)).idxOf)

/-- Consistent Skolemisation is invariant under any renaming `τ` of Skolem constants that is
injective on the Skolem constants occurring in `φ` (`main.tex:421-425`). -/
theorem consistentSkolemise_map {Reg Sk₁ Sk₂ : Type*} [DecidableEq Sk₁] [DecidableEq Sk₂]
    {φ : ClauseExpr (Reg ⊕ Sk₁)} {τ : Sk₁ → Sk₂}
    (hinj : Set.InjOn τ {k | k ∈ skolemList φ}) :
    consistentSkolemise (φ.map (Sum.map id τ)) = consistentSkolemise φ := by
  unfold consistentSkolemise
  rw [ClauseExpr.map_comp, skolemList_map_skolem]
  refine ClauseExpr.map_congr fun s hs ↦ ?_
  cases s with
  | inl r => rfl
  | inr k =>
    simp only [Function.comp_def, Sum.map_inr]
    exact congrArg Sum.inr (idxOf_firstAppear_map hinj (mem_skolemList.mpr hs))

/-- Consistent Skolemisation is idempotent (`main.tex:421-425`). -/
theorem consistentSkolemise_idem {Reg Sk : Type*} [DecidableEq Sk]
    (φ : ClauseExpr (Reg ⊕ Sk)) :
    consistentSkolemise (consistentSkolemise φ) = consistentSkolemise φ := by
  have hinj : Set.InjOn (firstAppear (skolemList φ)).idxOf {k | k ∈ skolemList φ} :=
    (idxOf_injOn (firstAppear (skolemList φ))).mono (fun _ hk ↦ mem_firstAppear.mpr hk)
  exact consistentSkolemise_map hinj

/-- Exact characterization of consistent Skolemisation: two clauses over `Reg ⊕ Sk₁` and
`Reg ⊕ Sk₂` (with `Nonempty Sk₂`) have the same consistent Skolemisation iff one is obtained
from the other by an injective renaming of its occurring Skolem constants fixing regular symbols
(`main.tex:421-425`). -/
theorem consistentSkolemise_eq_iff {Reg Sk₁ Sk₂ : Type*} [DecidableEq Sk₁] [DecidableEq Sk₂]
    [Nonempty Sk₂] (φ₁ : ClauseExpr (Reg ⊕ Sk₁)) (φ₂ : ClauseExpr (Reg ⊕ Sk₂)) :
    consistentSkolemise φ₁ = consistentSkolemise φ₂ ↔
      ∃ τ : Sk₁ → Sk₂, Set.InjOn τ {k | k ∈ skolemList φ₁} ∧
        φ₁.map (Sum.map id τ) = φ₂ := by
  constructor
  · intro heq
    let L₁ := firstAppear (skolemList φ₁)
    let L₂ := firstAppear (skolemList φ₂)
    have hsk : skolemList (consistentSkolemise φ₁) = skolemList (consistentSkolemise φ₂) :=
      congrArg skolemList heq
    have hfa : firstAppear (skolemList (consistentSkolemise φ₁)) =
        firstAppear (skolemList (consistentSkolemise φ₂)) :=
      congrArg firstAppear hsk
    have hrange : List.range L₁.length = List.range L₂.length := by
      simpa [consistentSkolemise, skolemList_map_skolem, L₁, L₂, firstAppear_map_idxOf] using hfa
    have hlen : L₁.length = L₂.length := by
      simpa using congrArg List.length hrange
    let s₀ : Sk₂ := Classical.arbitrary Sk₂
    let back : ℕ → Sk₂ := fun i ↦ if hi : i < L₂.length then L₂[i]'hi else s₀
    let τ : Sk₁ → Sk₂ := fun k ↦ back (L₁.idxOf k)
    refine ⟨τ, ?_, ?_⟩
    · intro x hx y hy hxy
      have hx_mem : x ∈ L₁ := mem_firstAppear.mpr hx
      have hy_mem : y ∈ L₁ := mem_firstAppear.mpr hy
      have hx_lt : L₁.idxOf x < L₂.length := hlen ▸ List.idxOf_lt_length_of_mem hx_mem
      have hy_lt : L₁.idxOf y < L₂.length := hlen ▸ List.idxOf_lt_length_of_mem hy_mem
      have hget : L₂[L₁.idxOf x]'hx_lt = L₂[L₁.idxOf y]'hy_lt := by
        simpa [τ, back, hx_lt, hy_lt] using hxy
      have hidx : L₁.idxOf x = L₁.idxOf y :=
        (List.Nodup.getElem_inj_iff (firstAppear_nodup (skolemList φ₂))).mp hget
      exact idxOf_injOn L₁ hx_mem hy_mem hidx
    · calc
        φ₁.map (Sum.map id τ) = (consistentSkolemise φ₁).map (Sum.map id back) := by
          unfold consistentSkolemise
          rw [ClauseExpr.map_comp]
          refine ClauseExpr.map_congr fun s _ ↦ ?_
          cases s <;> rfl
        _ = (consistentSkolemise φ₂).map (Sum.map id back) := by rw [heq]
        _ = φ₂.map (Sum.map id (back ∘ L₂.idxOf)) := by
          unfold consistentSkolemise
          rw [ClauseExpr.map_comp]
          refine ClauseExpr.map_congr fun s _ ↦ ?_
          cases s <;> rfl
        _ = φ₂.map id := by
          refine ClauseExpr.map_congr fun s hs ↦ ?_
          cases s with
          | inl r => rfl
          | inr k =>
            have hk_mem : k ∈ L₂ := mem_firstAppear.mpr (mem_skolemList.mpr hs)
            have hk_lt : L₂.idxOf k < L₂.length := List.idxOf_lt_length_of_mem hk_mem
            simp only [Sum.map_inr, Function.comp_def, back, id_eq, hk_lt, ↓reduceDIte]
            exact congrArg Sum.inr (List.getElem_idxOf hk_lt)
        _ = φ₂ := φ₂.map_id
  · rintro ⟨τ, hinj, rfl⟩
    exact (consistentSkolemise_map hinj).symm

/-! ### Verified Concrete Examples from Section 4.2 (`main.tex:423-433`) -/

/-- Paper example (`main.tex:423-424`): under consistent Skolemisation, `P(x, y, x)` (with Skolem
constants `x, y`) normalises to `P(c₀, c₁, c₀)`. -/
theorem example_consistentSkolemise_Pxyx :
    consistentSkolemise
      (ClauseExpr.atom (.app (Sum.inl "P")
        [.app (Sum.inr "x") [], .app (Sum.inr "y") [], .app (Sum.inr "x") []])) =
      ClauseExpr.atom (.app (Sum.inl "P")
        [.app (Sum.inr 0) [], .app (Sum.inr 1) [], .app (Sum.inr 0) []]) := by
  decide

/-- Paper example (`main.tex:428`): under consistent normalisation, `P(x, y, x)` normalises to
`c₀(c₁, c₂, c₁)`. -/
theorem example_consistentNormalise_Pxyx :
    consistentNormalise
      (ClauseExpr.atom (.app "P" [.app "x" [], .app "y" [], .app "x" []])) =
      ClauseExpr.atom (.app 0 [.app 1 [], .app 2 [], .app 1 []]) := by
  decide

/-- Paper example (`main.tex:430-431`): under consistent normalisation, `a + b = b + a` and
`a * b = b * a` both map to `c₀(c₁, c₂) = c₀(c₂, c₁)`. -/
theorem example_consistentNormalise_comm_add_mul :
    consistentNormalise
        (ClauseExpr.eq (.app "+" [.app "a" [], .app "b" []])
          (.app "+" [.app "b" [], .app "a" []])) =
      consistentNormalise
        (ClauseExpr.eq (.app "*" [.app "a" [], .app "b" []])
          (.app "*" [.app "b" [], .app "a" []])) := by
  decide

/-- Paper example (`main.tex:432-433`): under consistent normalisation, `P(x)` and `Q(z)` map to
the same normalised clause `c₀(c₁)`. -/
theorem example_consistentNormalise_Px_Qz :
    consistentNormalise (ClauseExpr.atom (.app "P" [.app "x" []])) =
      consistentNormalise (ClauseExpr.atom (.app "Q" [.app "z" []])) := by
  decide

end NormalisationAndSkolemisation

/-! ### Sections 4.1, 4.3, 4.4: Given-Clause Algorithm, Proof Records, and Clause Ranking -/

section GivenClauseAlgorithm

/-- State of the simple given-clause algorithm: sets of unprocessed and processed clauses
(`main.tex:362-370`). -/
@[ext]
structure ClausePartition (Clause : Type*) where
  /-- Set of unprocessed clauses awaiting selection. -/
  unprocessed : Finset Clause
  /-- Set of already-processed clauses. -/
  processed : Finset Clause

/-- Initial partition for the given-clause algorithm: all initial clauses `C₀` are unprocessed
and the processed set is empty (`main.tex:363-365`). -/
def givenClauseInit {Clause : Type*} (C₀ : Finset Clause) : ClausePartition Clause :=
  ⟨C₀, ∅⟩

/-- One iteration of the given-clause algorithm selecting given clause `g`: move `g` from
`unprocessed` to `processed` and add generated clauses `gen g (insert g processed)` to
`unprocessed` (`main.tex:366-368`). -/
def givenClauseStep {Clause : Type*} [DecidableEq Clause]
    (gen : Clause → Finset Clause → Finset Clause)
    (st : ClausePartition Clause) (g : Clause) : ClausePartition Clause :=
  ⟨st.unprocessed.erase g ∪ gen g (insert g st.processed), insert g st.processed⟩

/-- Termination condition of the given-clause algorithm: either the unprocessed set is empty or
the empty clause has been generated (`main.tex:368-370`). -/
def isTerminal {Clause : Type*} (emptyClause : Clause) (st : ClausePartition Clause) : Prop :=
  st.unprocessed = ∅ ∨ emptyClause ∈ st.unprocessed ∨ emptyClause ∈ st.processed

/-- The processed clause set grows monotonically at every given-clause step
(`main.tex:366-368`, `main.tex:634-635`). -/
theorem givenClauseStep_processed_subset {Clause : Type*} [DecidableEq Clause]
    (gen : Clause → Finset Clause → Finset Clause)
    (st : ClausePartition Clause) (g : Clause) :
    st.processed ⊆ (givenClauseStep gen st g).processed :=
  Finset.subset_insert g st.processed

/-- The selected given clause belongs to `processed` after the step (`main.tex:366-367`). -/
theorem mem_givenClauseStep_processed {Clause : Type*} [DecidableEq Clause]
    (gen : Clause → Finset Clause → Finset Clause)
    (st : ClausePartition Clause) (g : Clause) :
    g ∈ (givenClauseStep gen st g).processed :=
  Finset.mem_insert_self g st.processed

/-- Combined clause ranking function `R(c, F) = r_ATP(c) + r(𝒩(c), F)` combining traditional ATP
relevance `r_ATP` with Naive Bayesian guidance `r` on the normalised clause `𝒩(c)`
(`main.tex:475-492`). -/
def clauseRank {Clause NormClause Feat : Type*}
    (rATP : Clause → ℝ) (nbRank : NormClause → Finset Feat → ℝ)
    (norm : Clause → NormClause) (c : Clause) (F : Finset Feat) : ℝ :=
  rATP c + nbRank (norm c) F

/-- At every non-terminal choice point with nonempty unprocessed set `U`, there exists a clause
`g ∈ U` maximising `R(c, F)` (`main.tex:471-475`). -/
theorem exists_max_clauseRank {Clause NormClause Feat : Type*}
    {U : Finset Clause} (hU : U.Nonempty)
    (rATP : Clause → ℝ) (nbRank : NormClause → Finset Feat → ℝ)
    (norm : Clause → NormClause) (F : Finset Feat) :
    ∃ g ∈ U, ∀ c ∈ U,
      clauseRank rATP nbRank norm c F ≤ clauseRank rATP nbRank norm g F :=
  Finset.exists_max_image U (fun c ↦ clauseRank rATP nbRank norm c F) hU

/-- Clauses with identical normalisation `𝒩(c₁) = 𝒩(c₂)` receive the exact same Naive Bayesian
guidance contribution (`main.tex:475-492`). -/
theorem clauseRank_guidance_congr {Clause NormClause Feat : Type*}
    (rATP : Clause → ℝ) (nbRank : NormClause → Finset Feat → ℝ)
    (norm : Clause → NormClause) {c₁ c₂ : Clause} (hnorm : norm c₁ = norm c₂)
    (F : Finset Feat) :
    clauseRank rATP nbRank norm c₁ F - rATP c₁ =
      clauseRank rATP nbRank norm c₂ F - rATP c₂ := by
  simp [clauseRank, hnorm]

/-- With zero Naive Bayesian guidance, `clauseRank` recovers `r_ATP` (`main.tex:475`). -/
@[simp]
theorem clauseRank_zero_guidance {Clause NormClause Feat : Type*}
    (rATP : Clause → ℝ) (norm : Clause → NormClause) (c : Clause) (F : Finset Feat) :
    clauseRank rATP (fun _ _ ↦ 0) norm c F = rATP c := by
  simp [clauseRank]

/-- A post-mortem training datum recorded from a successful proof search: optional conjecture,
problem axioms `A`, processed clauses `C`, and proof clauses `C_+ ⊆ C` (`main.tex:400-405`). -/
@[ext]
structure ProofRecord (Clause : Type*) where
  /-- Optional problem conjecture. -/
  conjecture : Option Clause
  /-- Problem axioms `A`. -/
  axioms : Finset Clause
  /-- Processed clauses `C` during proof search. -/
  processed : Finset Clause
  /-- Proof-contributing clauses `C_+ ⊆ C`. -/
  proofClauses : Finset Clause
  /-- Proof clauses are a subset of processed clauses. -/
  proofClauses_subset : proofClauses ⊆ processed

/-- Skolem filtering postprocessing: discard all clauses containing any Skolem constant
(`main.tex:418-419`). -/
def skolemFilterRecord {Reg Sk : Type*} (rec : ProofRecord (ClauseExpr (Reg ⊕ Sk))) :
    ProofRecord (ClauseExpr (Reg ⊕ Sk)) where
  conjecture := rec.conjecture
  axioms := rec.axioms
  processed := rec.processed.filter fun c ↦ !hasSkolem c
  proofClauses := rec.proofClauses.filter fun c ↦ !hasSkolem c
  proofClauses_subset := Finset.filter_subset_filter _ rec.proofClauses_subset

/-- Inference filtering postprocessing: keep only clauses belonging to the initial clause set `C₀`
(`main.tex:436-438`). -/
def inferenceFilterRecord {Clause : Type*} [DecidableEq Clause]
    (C₀ : Finset Clause) (rec : ProofRecord Clause) : ProofRecord Clause where
  conjecture := rec.conjecture
  axioms := rec.axioms
  processed := rec.processed.filter fun c ↦ c ∈ C₀
  proofClauses := rec.proofClauses.filter fun c ↦ c ∈ C₀
  proofClauses_subset := Finset.filter_subset_filter _ rec.proofClauses_subset

/-- Every clause surviving `skolemFilterRecord` is free of Skolem constants (`main.tex:418-419`). -/
theorem skolemFilterRecord_no_skolem {Reg Sk : Type*}
    (rec : ProofRecord (ClauseExpr (Reg ⊕ Sk))) {c : ClauseExpr (Reg ⊕ Sk)}
    (hc : c ∈ (skolemFilterRecord rec).processed) :
    hasSkolem c = false := by
  have h := (Finset.mem_filter.mp hc).2
  simpa using h

/-- Every clause surviving `inferenceFilterRecord C₀` belongs to `C₀` (`main.tex:436-438`). -/
theorem inferenceFilterRecord_subset_init {Clause : Type*} [DecidableEq Clause]
    (C₀ : Finset Clause) (rec : ProofRecord Clause) :
    (inferenceFilterRecord C₀ rec).processed ⊆ C₀ := by
  intro c hc
  exact (Finset.mem_filter.mp hc).2

/-- Transform a single proof record `(C, C_+)` into classification examples over `PosNegCount`:
`{(ℱ(c), c, (1, 0)) | c ∈ C_+} ∪ {(ℱ(c), c, (0, 1)) | c ∈ C \ C_+}` (`main.tex:447-451`). -/
def proofRecordToExamples {Clause Feat : Type*} [DecidableEq Clause]
    (featFn : Clause → Finset Feat) (rec : ProofRecord Clause) :
    Multiset (Example Feat Clause PosNegCount) :=
  (rec.proofClauses.val.map fun c ↦ ⟨featFn c, c, (1, 0)⟩) +
    ((rec.processed \ rec.proofClauses).val.map fun c ↦ ⟨featFn c, c, (0, 1)⟩)

/-- The number of classification examples produced from a proof record equals `|C|`
(`main.tex:449-450`). -/
theorem card_proofRecordToExamples {Clause Feat : Type*} [DecidableEq Clause]
    (featFn : Clause → Finset Feat) (rec : ProofRecord Clause) :
    (proofRecordToExamples featFn rec).card = rec.processed.card := by
  unfold proofRecordToExamples
  rw [Multiset.card_add, Multiset.card_map, Multiset.card_map]
  change rec.proofClauses.card + (rec.processed \ rec.proofClauses).card = rec.processed.card
  rw [add_comm]
  exact Finset.card_sdiff_add_card_eq_card rec.proofClauses_subset

private theorem labelOcc_finset_map_eq {Clause Feat M : Type*} [DecidableEq Clause]
    [AddCommMonoid M] (featFn : Clause → Finset Feat) (s : Finset Clause) (o : M) (c : Clause) :
    labelOcc (s.val.map fun x ↦ (⟨featFn x, x, o⟩ : Example Feat Clause M)) c =
      if c ∈ s then o else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hval : (insert a s).val = a ::ₘ s.val := Finset.insert_val_of_notMem ha
    rw [hval, Multiset.map_cons, ← Multiset.singleton_add, labelOcc_add, labelOcc_singleton, ih]
    by_cases hca : a = c
    · subst hca
      simp [ha]
    · have hne : c ≠ a := Ne.symm hca
      simp [hca, hne]

/-- Exact label occurrence for a single proof record: `D_c = (1, 0)` for `c ∈ C_+`,
`(0, 1)` for `c ∈ C \ C_+`, and `(0, 0)` for `c ∉ C` (`main.tex:447-455`). -/
theorem labelOcc_proofRecordToExamples {Clause Feat : Type*} [DecidableEq Clause]
    (featFn : Clause → Finset Feat) (rec : ProofRecord Clause) (c : Clause) :
    labelOcc (proofRecordToExamples featFn rec) c =
      if c ∈ rec.proofClauses then (1, 0)
      else if c ∈ rec.processed then (0, 1)
      else (0, 0) := by
  unfold proofRecordToExamples
  rw [labelOcc_add, labelOcc_finset_map_eq, labelOcc_finset_map_eq]
  by_cases hp : c ∈ rec.proofClauses
  · have hns : c ∉ rec.processed \ rec.proofClauses := by simp [hp]
    simp [hp, hns]
  · by_cases hc : c ∈ rec.processed
    · have hs : c ∈ rec.processed \ rec.proofClauses := Finset.mem_sdiff.mpr ⟨hc, hp⟩
      simp [hp, hc, hs]
    · have hns : c ∉ rec.processed \ rec.proofClauses := by simp [hc]
      simp [hp, hc, hns, posNeg_zero_eq]

/-- In any single proof record, every processed clause `c ∈ C` occurs either exclusively
positively or exclusively negatively, and hence has confidence `1` (`main.tex:301-303`,
`main.tex:449-450`). -/
theorem confidence_proofRecordToExamples_eq_one {Clause Feat : Type*} [DecidableEq Clause]
    (featFn : Clause → Finset Feat) (rec : ProofRecord Clause) {c : Clause}
    (hc : c ∈ rec.processed) :
    confidence
      (labelOcc (proofRecordToExamples featFn rec) c).1
      (labelOcc (proofRecordToExamples featFn rec) c).2 = 1 := by
  rw [labelOcc_proofRecordToExamples]
  by_cases hp : c ∈ rec.proofClauses
  · simp only [hp, ↓reduceIte]
    exact (confidence_eq_one_iff (by omega)).mpr (Or.inr rfl)
  · simp only [hp, ↓reduceIte, hc]
    exact (confidence_eq_one_iff (by omega)).mpr (Or.inl rfl)

/-- Multiset union of classification data across a collection `𝒟` of training records
(`main.tex:453-455`). -/
def proofRecordsToExamples {Clause Feat : Type*} [DecidableEq Clause]
    (featFn : Clause → Finset Feat) (𝒟 : Multiset (ProofRecord Clause)) :
    Multiset (Example Feat Clause PosNegCount) :=
  𝒟.bind (proofRecordToExamples featFn)

/-- `proofRecordsToExamples` is additive over multiset union of training collections
(`main.tex:453-455`). -/
@[simp]
theorem proofRecordsToExamples_add {Clause Feat : Type*} [DecidableEq Clause]
    (featFn : Clause → Finset Feat) (𝒟₁ 𝒟₂ : Multiset (ProofRecord Clause)) :
    proofRecordsToExamples featFn (𝒟₁ + 𝒟₂) =
      proofRecordsToExamples featFn 𝒟₁ + proofRecordsToExamples featFn 𝒟₂ :=
  Multiset.add_bind _ _ _

private theorem card_filter_singleton {α : Type*} (p : α → Prop) [DecidablePred p] (x : α) :
    (Multiset.filter p ({x} : Multiset α)).card = if p x then 1 else 0 := by
  have hcons : ({x} : Multiset α) = x ::ₘ 0 := rfl
  rw [hcons]
  by_cases h : p x
  · rw [Multiset.filter_cons_of_pos _ h]
    simp [h]
  · rw [Multiset.filter_cons_of_neg _ h]
    simp [h]

/-- Positive count `(D_c).1` across a collection `𝒟` of proof records equals the number of
proofs in which `c` contributed to the proof (`main.tex:449-455`). -/
theorem labelOcc_proofRecordsToExamples_fst {Clause Feat : Type*} [DecidableEq Clause]
    (featFn : Clause → Finset Feat) (𝒟 : Multiset (ProofRecord Clause)) (c : Clause) :
    (labelOcc (proofRecordsToExamples featFn 𝒟) c).1 =
      (𝒟.filter fun r ↦ c ∈ r.proofClauses).card := by
  induction 𝒟 using Multiset.induction_on with
  | empty => simp [proofRecordsToExamples]
  | cons r 𝒟 ih =>
    rw [← Multiset.singleton_add, proofRecordsToExamples_add, labelOcc_add, posNeg_add_eq,
      Multiset.filter_add, Multiset.card_add, ih,
      card_filter_singleton (fun x : ProofRecord Clause ↦ c ∈ x.proofClauses)]
    have hsingle : proofRecordsToExamples featFn {r} = proofRecordToExamples featFn r := by
      simp [proofRecordsToExamples]
    rw [hsingle, labelOcc_proofRecordToExamples]
    by_cases hp : c ∈ r.proofClauses
    · simp [hp]
    · by_cases hc : c ∈ r.processed <;> simp [hp, hc]

/-- Negative count `(D_c).2` across a collection `𝒟` of proof records equals the number of
proofs in which `c` was processed without contributing to the proof (`main.tex:449-455`). -/
theorem labelOcc_proofRecordsToExamples_snd {Clause Feat : Type*} [DecidableEq Clause]
    (featFn : Clause → Finset Feat) (𝒟 : Multiset (ProofRecord Clause)) (c : Clause) :
    (labelOcc (proofRecordsToExamples featFn 𝒟) c).2 =
      (𝒟.filter fun r ↦ c ∈ r.processed \ r.proofClauses).card := by
  induction 𝒟 using Multiset.induction_on with
  | empty => simp [proofRecordsToExamples]
  | cons r 𝒟 ih =>
    rw [← Multiset.singleton_add, proofRecordsToExamples_add, labelOcc_add, posNeg_add_eq,
      Multiset.filter_add, Multiset.card_add, ih,
      card_filter_singleton (fun x : ProofRecord Clause ↦ c ∈ x.processed \ x.proofClauses)]
    have hsingle : proofRecordsToExamples featFn {r} = proofRecordToExamples featFn r := by
      simp [proofRecordsToExamples]
    rw [hsingle, labelOcc_proofRecordToExamples]
    by_cases hp : c ∈ r.proofClauses
    · have hns : c ∉ r.processed \ r.proofClauses := by simp [hp]
      simp [hp, hns]
    · by_cases hc : c ∈ r.processed
      · have hs : c ∈ r.processed \ r.proofClauses := Finset.mem_sdiff.mpr ⟨hc, hp⟩
        simp [hp, hc, hs]
      · have hns : c ∉ r.processed \ r.proofClauses := by simp [hc]
        simp [hp, hc, hns]

/-- Total positive plus negative occurrences `(D_c).1 + (D_c).2` across `𝒟` equals the number of
proof records in which `c` was processed (`main.tex:449-455`). -/
theorem labelOcc_proofRecordsToExamples_total {Clause Feat : Type*} [DecidableEq Clause]
    (featFn : Clause → Finset Feat) (𝒟 : Multiset (ProofRecord Clause)) (c : Clause) :
    (labelOcc (proofRecordsToExamples featFn 𝒟) c).1 +
        (labelOcc (proofRecordsToExamples featFn 𝒟) c).2 =
      (𝒟.filter fun r ↦ c ∈ r.processed).card := by
  rw [labelOcc_proofRecordsToExamples_fst, labelOcc_proofRecordsToExamples_snd]
  induction 𝒟 using Multiset.induction_on with
  | empty => simp
  | cons r 𝒟 ih =>
    rw [← Multiset.singleton_add, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      Multiset.card_add, Multiset.card_add, Multiset.card_add,
      card_filter_singleton (fun x : ProofRecord Clause ↦ c ∈ x.proofClauses),
      card_filter_singleton (fun x : ProofRecord Clause ↦ c ∈ x.processed \ x.proofClauses),
      card_filter_singleton (fun x : ProofRecord Clause ↦ c ∈ x.processed)]
    by_cases hp : c ∈ r.proofClauses
    · have hc : c ∈ r.processed := r.proofClauses_subset hp
      have hns : c ∉ r.processed \ r.proofClauses := by simp [hp]
      simp only [hp, hc, hns, ↓reduceIte]
      omega
    · by_cases hc : c ∈ r.processed
      · have hs : c ∈ r.processed \ r.proofClauses := Finset.mem_sdiff.mpr ⟨hc, hp⟩
        simp only [hp, hc, hs, ↓reduceIte]
        omega
      · have hns : c ∉ r.processed \ r.proofClauses := by simp [hc]
        simp only [hp, hc, hns, ↓reduceIte]
        omega

end GivenClauseAlgorithm

/-! ### Non-Vacuity Witness -/

/-- Joint non-vacuity witness for Section 4: two concrete proof records on Skolemised clauses
producing mixed positive/negative counts `(1, 1)` and pure positive counts `(2, 0)`, along with
Skolem filtering and a rank-maximising given clause. -/
theorem givenClause_nonvacuity :
    ∃ (c₁ c₂ : ClauseExpr (String ⊕ String))
      (r₁ r₂ : ProofRecord (ClauseExpr (String ⊕ String))),
      hasSkolem c₁ = false ∧
      hasSkolem c₂ = true ∧
      (labelOcc (proofRecordsToExamples (fun _ ↦ (∅ : Finset ℕ)) {r₁, r₂}) c₁) = (2, 0) ∧
      (labelOcc (proofRecordsToExamples (fun _ ↦ (∅ : Finset ℕ)) {r₁, r₂}) c₂) = (1, 1) ∧
      (skolemFilterRecord r₁).processed = {c₁} := by
  let c₁ : ClauseExpr (String ⊕ String) := .atom (.app (Sum.inl "P") [.app (Sum.inl "a") []])
  let c₂ : ClauseExpr (String ⊕ String) := .atom (.app (Sum.inl "Q") [.app (Sum.inr "sk1") []])
  have hcne : c₁ ≠ c₂ := by decide
  let r₁ : ProofRecord (ClauseExpr (String ⊕ String)) :=
    ⟨none, {c₁}, {c₁, c₂}, {c₁, c₂}, Finset.Subset.refl _⟩
  let r₂ : ProofRecord (ClauseExpr (String ⊕ String)) :=
    ⟨none, {c₁}, {c₁, c₂}, {c₁},
      by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; exact Or.inl hx⟩
  refine ⟨c₁, c₂, r₁, r₂, by decide, by decide, ?_, ?_, ?_⟩
  · have hD : ({r₁, r₂} : Multiset _) = {r₁} + {r₂} := rfl
    rw [hD, proofRecordsToExamples_add, labelOcc_add]
    have h1 : proofRecordsToExamples (fun _ ↦ (∅ : Finset ℕ)) {r₁} =
        proofRecordToExamples (fun _ ↦ (∅ : Finset ℕ)) r₁ := by simp [proofRecordsToExamples]
    have h2 : proofRecordsToExamples (fun _ ↦ (∅ : Finset ℕ)) {r₂} =
        proofRecordToExamples (fun _ ↦ (∅ : Finset ℕ)) r₂ := by simp [proofRecordsToExamples]
    rw [h1, h2, labelOcc_proofRecordToExamples, labelOcc_proofRecordToExamples]
    simp [r₁, r₂]
  · have hD : ({r₁, r₂} : Multiset _) = {r₁} + {r₂} := rfl
    rw [hD, proofRecordsToExamples_add, labelOcc_add]
    have h1 : proofRecordsToExamples (fun _ ↦ (∅ : Finset ℕ)) {r₁} =
        proofRecordToExamples (fun _ ↦ (∅ : Finset ℕ)) r₁ := by simp [proofRecordsToExamples]
    have h2 : proofRecordsToExamples (fun _ ↦ (∅ : Finset ℕ)) {r₂} =
        proofRecordToExamples (fun _ ↦ (∅ : Finset ℕ)) r₂ := by simp [proofRecordsToExamples]
    rw [h1, h2, labelOcc_proofRecordToExamples, labelOcc_proofRecordToExamples]
    simp [r₁, r₂, hcne.symm]
  · ext x
    simp only [skolemFilterRecord, r₁, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hsk⟩
      · rfl
      · exfalso
        have htrue : hasSkolem c₂ = true := by decide
        simp [htrue] at hsk
    · rintro rfl
      exact ⟨Or.inl rfl, by decide⟩

end Papers.arxiv_1605_09293

end
