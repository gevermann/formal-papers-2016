module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Angluin, Udi Boker, Dana Fisman,
   "Families of DFAs as Acceptors of $\omega$-Regular Languages", arXiv:1612.08154,
   https://arxiv.org/abs/1612.08154, DOI: https://doi.org/10.23638/LMCS-14(1:15)2018. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1612_08154.Translations
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Piterman Trees and Automaton Construction

State space, structural invariants, $2^{O(n \log n)}$ state-count bound, and single-step
transition function for Piterman's NBA-to-DPA determinization construction (Piterman 2006),
used by `Papers.arxiv_1612_08154.Determinization` to prove Theorem 5, Proposition 3, and
Proposition 4 of `arXiv:1612.08154`.
-/

public section

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata

section PitermanTree

variable {Q Symbol : Type*}

/-- Raw Piterman tree over state space `Q` with capacity `n`: active nodes are `0, ..., size - 1`
(as elements of `Fin n`), each carrying a parent pointer (`parent v < v` for non-root active `v`)
and a nonempty subset of `Q`, together with the parity color emitted upon entering the state. -/
@[ext]
structure PTree (Q : Type*) (n : ℕ) where
  /-- Number of active tree nodes (`≤ n`). -/
  size : ℕ
  /-- Parent pointer for each node index (`none` for root `0` and inactive nodes). -/
  parent : Fin n → Option (Fin n)
  /-- Subset of NBA states labelling each node (`∅` for inactive nodes). -/
  label : Fin n → Finset Q
  /-- Parity color emitted upon entering this state (`1 ≤ color ≤ 2 * n + 2`). -/
  color : ℕ

/-- Structural validity invariant for a Piterman tree over `Q` of capacity `n`. -/
structure IsValidPTree {n : ℕ} (T : PTree Q n) : Prop where
  /-- At most `n` active nodes. -/
  size_le : T.size ≤ n
  /-- Parity color is at least `1`. -/
  color_pos : 1 ≤ T.color
  /-- Parity color is at most `2 * n + 2`. -/
  color_le : T.color ≤ 2 * n + 2
  /-- Inactive nodes carry empty label and no parent. -/
  inactive_empty : ∀ v : Fin n, T.size ≤ v.val → T.label v = ∅ ∧ T.parent v = none
  /-- Active nodes carry nonempty labels. -/
  active_nonempty : ∀ v : Fin n, v.val < T.size → (T.label v).Nonempty
  /-- Among active nodes, exactly index `0` is the root. -/
  root_parent : ∀ v : Fin n, v.val < T.size → (T.parent v = none ↔ v.val = 0)
  /-- Every parent index is strictly smaller than its child's index. -/
  parent_lt : ∀ v p : Fin n, T.parent v = some p → p.val < v.val
  /-- Every child's label is a subset of its parent's label. -/
  child_subset : ∀ v p : Fin n, T.parent v = some p → T.label v ⊆ T.label p
  /-- Distinct siblings carry pairwise disjoint labels. -/
  siblings_disjoint : ∀ u v : Fin n, u ≠ v → T.parent u = T.parent v →
    Disjoint (T.label u) (T.label v)
  /-- Every active node holds a state not contained in any of its children's labels. -/
  strict_super : ∀ p : Fin n, p.val < T.size →
    ∃ q ∈ T.label p, ∀ c : Fin n, T.parent c = some p → q ∉ T.label c

/-- State space of Piterman's DPA for an NBA with state space `Q`: valid Piterman trees of
capacity `Fintype.card Q`. -/
abbrev PitermanState (Q : Type*) [Fintype Q] :=
  {T : PTree Q (Fintype.card Q) // IsValidPTree T}

/-! ### Ancestor Relation and Tree Cardinality Bounds -/

/-- Reflexive-transitive ancestor relation under a partial parent map `par : ℕ → Option ℕ`. -/
inductive IsAncNat (par : ℕ → Option ℕ) : ℕ → ℕ → Prop
  | refl (v : ℕ) : IsAncNat par v v
  | step {a p v : ℕ} : par v = some p → IsAncNat par a p → IsAncNat par a v

/-- Proper ancestor relation under `par : ℕ → Option ℕ`. -/
def IsProperAncNat (par : ℕ → Option ℕ) (a v : ℕ) : Prop :=
  ∃ p, par v = some p ∧ IsAncNat par a p

theorem isProperAncNat_iff {par : ℕ → Option ℕ} {a v : ℕ} :
    IsProperAncNat par a v ↔ ∃ p, par v = some p ∧ IsAncNat par a p := Iff.rfl

theorem isAncNat_le {par : ℕ → Option ℕ}
    (hlt : ∀ v p, par v = some p → p < v) {a v : ℕ} (h : IsAncNat par a v) : a ≤ v := by
  induction h with
  | refl => exact le_rfl
  | step hp _ ih => exact le_trans ih (le_of_lt (hlt _ _ hp))

theorem isProperAncNat_lt {par : ℕ → Option ℕ}
    (hlt : ∀ v p, par v = some p → p < v) {a v : ℕ} (h : IsProperAncNat par a v) : a < v := by
  obtain ⟨p, hp, hanc⟩ := h
  exact lt_of_le_of_lt (isAncNat_le hlt hanc) (hlt _ _ hp)

private theorem isProperAncNat_exists_child {par : ℕ → Option ℕ} {a v : ℕ}
    (h : IsProperAncNat par a v) : ∃ c, par c = some a ∧ IsAncNat par c v := by
  obtain ⟨p, hp, hanc⟩ := h
  induction hanc generalizing v with
  | refl => exact ⟨v, hp, IsAncNat.refl v⟩
  | step hp2 _ ih =>
    obtain ⟨c, hc1, hc2⟩ := ih hp2
    exact ⟨c, hc1, IsAncNat.step hp hc2⟩

private theorem isAncNat_label_subset {par : ℕ → Option ℕ} {lbl : ℕ → Finset Q}
    (hsub : ∀ v p, par v = some p → lbl v ⊆ lbl p) {a v : ℕ} (h : IsAncNat par a v) :
    lbl v ⊆ lbl a := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step hp _ ih => exact Finset.Subset.trans (hsub _ _ hp) ih

/-- If `u ≠ v` share a state `q ∈ lbl u ∩ lbl v` in a valid labelled tree, then one is a proper
ancestor of the other. -/
private theorem anc_or_anc_of_mem_inter {par : ℕ → Option ℕ} {lbl : ℕ → Finset Q}
    (hlt : ∀ v p, par v = some p → p < v)
    (hroot : ∀ u v, par u = none → par v = none → (lbl u).Nonempty → (lbl v).Nonempty → u = v)
    (hsub : ∀ v p, par v = some p → lbl v ⊆ lbl p)
    (hdisj : ∀ u v p, u ≠ v → par u = some p → par v = some p → Disjoint (lbl u) (lbl v))
    {q : Q} :
    ∀ {u v : ℕ}, u ≠ v → q ∈ lbl u → q ∈ lbl v →
      IsProperAncNat par u v ∨ IsProperAncNat par v u := by
  -- Prove the ordered version `u < v → ...` by strong induction on `v`
  have hord : ∀ v u, u < v → q ∈ lbl u → q ∈ lbl v →
      IsProperAncNat par u v ∨ IsProperAncNat par v u := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro u huv hu hv
      cases hpv : par v with
      | none =>
        -- `v` is the unique nonempty root; walk up from `u` impossible since `par` decreases!
        cases hpu : par u with
        | none => exact absurd (hroot u v hpu hpv ⟨q, hu⟩ ⟨q, hv⟩) (ne_of_lt huv)
        | some pu =>
          -- Every node with nonempty label has root `v` as ancestor, contradiction since `u < v`!
          have hreach_root : ∀ w, q ∈ lbl w → IsAncNat par v w := by
            intro w
            induction w using Nat.strong_induction_on with
            | _ w ihw =>
              intro hw
              cases hpw : par w with
              | none =>
                have hwv := hroot w v hpw hpv ⟨q, hw⟩ ⟨q, hv⟩
                subst hwv; exact IsAncNat.refl w
              | some pw =>
                exact IsAncNat.step hpw (ihw pw (hlt w pw hpw) (hsub w pw hpw hw))
          have hle := isAncNat_le hlt (hreach_root u hu)
          omega
      | some pv =>
        have hpv_lt := hlt v pv hpv
        have hqpv : q ∈ lbl pv := hsub v pv hpv hv
        rcases eq_or_ne u pv with rfl | hne
        · exact Or.inl ⟨u, hpv, IsAncNat.refl u⟩
        · rcases lt_or_gt_of_ne hne with h1 | h2
          · rcases ih pv hpv_lt u h1 hu hqpv with ⟨p', hp', hanc⟩ | hbad
            · exact Or.inl ⟨pv, hpv, IsAncNat.step hp' hanc⟩
            · have := isProperAncNat_lt hlt hbad; omega
          · -- `pv < u < v`: if `pv` is a proper ancestor of `u`, its child `c` on the path to `u`
            -- collides with sibling `v` at `q`, forcing `c = v`, contradicting `c ≤ u < v`!
            have hreach : ∀ a b, a < b → b < v → q ∈ lbl a → q ∈ lbl b →
                IsProperAncNat par a b := by
              intro a b hab hbv ha hb
              rcases ih b hbv a hab ha hb with hok | hbad
              · exact hok
              · have := isProperAncNat_lt hlt hbad; omega
            have hanc_pvu : IsProperAncNat par pv u := hreach pv u h2 huv hqpv hu
            obtain ⟨c, hpc, hcu⟩ := isProperAncNat_exists_child hanc_pvu
            have hqc : q ∈ lbl c := isAncNat_label_subset hsub hcu hu
            have hcv : c = v := by
              by_contra hcv_ne
              exact Finset.disjoint_left.mp (hdisj c v pv hcv_ne hpc hpv) hqc hv
            have hc_le_u : c ≤ u := isAncNat_le hlt hcu
            omega
  intro u v hne hu hv
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact hord v u h1 hu hv
  · exact (hord u v h2 hv hu).symm

/-- **Tree-size bound**: in any finite tree over `Q` where every active node holds a state not
present in any of its active children, the number of active nodes is at most `Fintype.card Q`. -/
private theorem card_active_le [Fintype Q] {S : Finset ℕ} {par : ℕ → Option ℕ}
    {lbl : ℕ → Finset Q}
    (hlt : ∀ v p, par v = some p → p < v)
    (hroot : ∀ u v, u ∈ S → v ∈ S → par u = none → par v = none → u = v)
    (hpar_mem : ∀ v p, v ∈ S → par v = some p → p ∈ S)
    (hsub : ∀ v p, v ∈ S → par v = some p → lbl v ⊆ lbl p)
    (hdisj : ∀ u v p, u ∈ S → v ∈ S → u ≠ v → par u = some p → par v = some p →
      Disjoint (lbl u) (lbl v))
    (hstrict : ∀ v ∈ S, ∃ q ∈ lbl v, ∀ c ∈ S, par c = some v → q ∉ lbl c) :
    S.card ≤ Fintype.card Q := by
  classical
  let parS : ℕ → Option ℕ := fun v => if v ∈ S then par v else none
  let lblS : ℕ → Finset Q := fun v => if v ∈ S then lbl v else ∅
  have hltS : ∀ v p, parS v = some p → p < v := by
    intro v p h
    dsimp only [parS] at h
    split_ifs at h with hv
    exact hlt v p h
  have hrootS : ∀ u v, parS u = none → parS v = none →
      (lblS u).Nonempty → (lblS v).Nonempty → u = v := by
    intro u v hu hv hlu hlv
    have huS : u ∈ S := by by_contra h; simp [lblS, h] at hlu
    have hvS : v ∈ S := by by_contra h; simp [lblS, h] at hlv
    simp only [parS, huS, hvS, ↓reduceIte] at hu hv
    exact hroot u v huS hvS hu hv
  have hsubS : ∀ v p, parS v = some p → lblS v ⊆ lblS p := by
    intro v p h
    dsimp only [parS] at h
    split_ifs at h with hv
    have hpS := hpar_mem v p hv h
    simp only [lblS, hv, hpS, ↓reduceIte]
    exact hsub v p hv h
  have hdisjS : ∀ u v p, u ≠ v → parS u = some p → parS v = some p →
      Disjoint (lblS u) (lblS v) := by
    intro u v p hne hu hv
    dsimp only [parS] at hu hv
    split_ifs at hu with huS
    split_ifs at hv with hvS
    simp only [lblS, huS, hvS, ↓reduceIte]
    exact hdisj u v p huS hvS hne hu hv
  have hpick : ∀ v : S, ∃ q ∈ lbl v.1, ∀ c ∈ S, par c = some v.1 → q ∉ lbl c :=
    fun v => hstrict v.1 v.2
  choose f hf_mem hf_not_child using hpick
  have hinj : Function.Injective f := by
    intro u v huv
    by_contra hne
    have hne_val : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
    have hqu : f u ∈ lblS u.1 := by simp [lblS, u.2, hf_mem u]
    have hqv : f u ∈ lblS v.1 := by rw [huv]; simp [lblS, v.2, hf_mem v]
    rcases anc_or_anc_of_mem_inter hltS hrootS hsubS hdisjS hne_val hqu hqv with h1 | h2
    · obtain ⟨c, hpc, hcv⟩ := isProperAncNat_exists_child h1
      have hqc : f u ∈ lblS c := isAncNat_label_subset hsubS hcv hqv
      have hcS : c ∈ S := by
        dsimp only [parS] at hpc
        split_ifs at hpc with hc
        exact hc
      simp only [parS, lblS, hcS, ↓reduceIte] at hpc hqc
      exact hf_not_child u c hcS hpc hqc
    · obtain ⟨c, hpc, hcu⟩ := isProperAncNat_exists_child h2
      have hqc : f v ∈ lblS c := by rw [← huv]; exact isAncNat_label_subset hsubS hcu hqu
      have hcS : c ∈ S := by
        dsimp only [parS] at hpc
        split_ifs at hpc with hc
        exact hc
      simp only [parS, lblS, hcS, ↓reduceIte] at hpc hqc
      exact hf_not_child v c hcS hpc hqc
  have := Fintype.card_le_of_injective f hinj
  simpa using this

/-- Deepest owner of a state `q : Q` in a valid Piterman tree `T`: the maximum-index active node
containing `q` (or `none` if `q` is not in any active node). -/
private noncomputable def treeOwner {n : ℕ} (T : PTree Q n) (q : Q) : Option (Fin n) := by
  classical
  exact
    let S := Finset.univ.filter (fun v : Fin n => q ∈ T.label v)
    if h : S.Nonempty then some (S.max' h) else none

/-- For a valid Piterman tree `T`, `q ∈ T.label v` iff `treeOwner T q = some u` for some `u`
having `v` as an ancestor under `T.parent`. -/
private theorem mem_label_iff_owner_anc {n : ℕ} {T : PTree Q n} (hT : IsValidPTree T)
    (v : Fin n) (q : Q) :
    q ∈ T.label v ↔
      ∃ u : Fin n, treeOwner T q = some u ∧
        IsAncNat (fun x => if hx : x < n then (T.parent ⟨x, hx⟩).map Fin.val else none)
          v.val u.val := by
  classical
  let par : ℕ → Option ℕ := fun x => if hx : x < n then (T.parent ⟨x, hx⟩).map Fin.val else none
  let lbl : ℕ → Finset Q := fun x => if hx : x < n then T.label ⟨x, hx⟩ else ∅
  have hltP : ∀ x p, par x = some p → p < x := by
    intro x p h
    dsimp only [par] at h
    split_ifs at h with hx
    cases hp : T.parent ⟨x, hx⟩ with
    | none => simp [hp] at h
    | some p' =>
      simp only [hp, Option.map_some, Option.some.injEq] at h
      rw [← h]
      exact hT.parent_lt ⟨x, hx⟩ p' hp
  have hrootP : ∀ x y, par x = none → par y = none →
      (lbl x).Nonempty → (lbl y).Nonempty → x = y := by
    intro x y hx hy hlx hly
    have hxn : x < n := by by_contra h; simp [lbl, h] at hlx
    have hyn : y < n := by by_contra h; simp [lbl, h] at hly
    simp only [par, hxn, hyn, ↓reduceDIte, Option.map_eq_none_iff] at hx hy
    simp only [lbl, hxn, hyn, ↓reduceDIte] at hlx hly
    have hxsz : x < T.size := by
      by_contra h; exact hlx.ne_empty (hT.inactive_empty ⟨x, hxn⟩ (Nat.le_of_not_lt h)).1
    have hysz : y < T.size := by
      by_contra h; exact hly.ne_empty (hT.inactive_empty ⟨y, hyn⟩ (Nat.le_of_not_lt h)).1
    have hx0 : x = 0 := (hT.root_parent ⟨x, hxn⟩ hxsz).mp hx
    have hy0 : y = 0 := (hT.root_parent ⟨y, hyn⟩ hysz).mp hy
    omega
  have hsubP : ∀ x p, par x = some p → lbl x ⊆ lbl p := by
    intro x p h
    dsimp only [par] at h
    split_ifs at h with hx
    cases hp : T.parent ⟨x, hx⟩ with
    | none => simp [hp] at h
    | some p' =>
      simp only [hp, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [lbl, hx, p'.isLt, ↓reduceDIte]
      exact hT.child_subset ⟨x, hx⟩ p' hp
  have hdisjP : ∀ x y p, x ≠ y → par x = some p → par y = some p → Disjoint (lbl x) (lbl y) := by
    intro x y p hne hx hy
    dsimp only [par] at hx hy
    split_ifs at hx with hxn
    split_ifs at hy with hyn
    cases hpx : T.parent ⟨x, hxn⟩ with
    | none => simp [hpx] at hx
    | some px =>
      cases hpy : T.parent ⟨y, hyn⟩ with
      | none => simp [hpy] at hy
      | some py =>
        simp only [hpx, Option.map_some, Option.some.injEq] at hx
        simp only [hpy, Option.map_some, Option.some.injEq] at hy
        have hpxpy : px = py := Fin.ext (hx.trans hy.symm)
        subst hpxpy
        simp only [lbl, hxn, hyn, ↓reduceDIte]
        exact hT.siblings_disjoint ⟨x, hxn⟩ ⟨y, hyn⟩ (fun h => hne (congrArg Fin.val h))
          (hpx.trans hpy.symm)
  set S := Finset.univ.filter (fun w : Fin n => q ∈ T.label w)
  constructor
  · intro hqv
    have hS : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hqv⟩⟩
    set u := S.max' hS
    have huS : u ∈ S := Finset.max'_mem S hS
    have hqu : q ∈ T.label u := (Finset.mem_filter.mp huS).2
    have hvu : v ≤ u := Finset.le_max' S v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hqv⟩)
    refine ⟨u, ?_, ?_⟩
    · simp only [treeOwner, S, hS, ↓reduceDIte, u]
    · rcases eq_or_ne v u with rfl | hne
      · exact IsAncNat.refl u.val
      · have hne_val : v.val ≠ u.val := fun h => hne (Fin.ext h)
        have hqv' : q ∈ lbl v.val := by simp [lbl, v.isLt, hqv]
        have hqu' : q ∈ lbl u.val := by simp [lbl, u.isLt, hqu]
        rcases anc_or_anc_of_mem_inter hltP hrootP hsubP hdisjP hne_val hqv' hqu' with
            ⟨p, hp, hanc⟩ | hbad
        · exact IsAncNat.step hp hanc
        · have hlt := isProperAncNat_lt hltP hbad
          have : v.val ≤ u.val := hvu
          omega
  · rintro ⟨u, hown, hanc⟩
    have hS : S.Nonempty := by
      by_contra h
      simp only [treeOwner, S, h, ↓reduceDIte] at hown
      exact nomatch hown
    simp only [treeOwner, S, hS, ↓reduceDIte, Option.some.injEq] at hown
    have hqu : q ∈ T.label u := by
      rw [← hown]
      exact (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hqu' : q ∈ lbl u.val := by simp [lbl, u.isLt, hqu]
    have hqv' : q ∈ lbl v.val := isAncNat_label_subset hsubP hanc hqu'
    simpa [lbl, v.isLt] using hqv'

/-- `PitermanState Q` is finite. -/
theorem finite_pitermanState [Fintype Q] : Finite (PitermanState Q) := by
  classical
  set n := Fintype.card Q
  let f : PitermanState Q →
      Fin (2 * n + 2) × Fin (n + 1) × (Fin n → Option (Fin n)) × (Q → Option (Fin n)) :=
    fun ⟨T, hT⟩ =>
      (⟨T.color - 1, by have := hT.color_pos; have := hT.color_le; omega⟩,
       ⟨T.size, Nat.lt_succ_of_le hT.size_le⟩,
       T.parent,
       treeOwner T)
  have hinj : Function.Injective f := by
    rintro ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ heq
    have hc : T₁.color - 1 = T₂.color - 1 := congrArg (fun x => x.1.val) heq
    have hsz : T₁.size = T₂.size := congrArg (fun x => x.2.1.val) heq
    have hpar : T₁.parent = T₂.parent := congrArg (fun x => x.2.2.1) heq
    have hown : treeOwner T₁ = treeOwner T₂ := congrArg (fun x => x.2.2.2) heq
    have hcol : T₁.color = T₂.color := by
      have := hT₁.color_pos; have := hT₂.color_pos; omega
    have hlbl : T₁.label = T₂.label := by
      funext v
      ext q
      rw [mem_label_iff_owner_anc hT₁ v q, mem_label_iff_owner_anc hT₂ v q, hpar, hown]
    exact Subtype.ext (PTree.ext hsz hpar hlbl hcol)
  exact Finite.of_injective f hinj

/-- `PitermanState Q` is finite (`Fintype`). -/
noncomputable instance instFintypePitermanState [Fintype Q] : Fintype (PitermanState Q) :=
  @Fintype.ofFinite _ finite_pitermanState

/-- Exact state-count upper bound on `PitermanState Q`: `(2 * n + 2) * (n + 1)^(2 * n + 1)`. -/
theorem card_pitermanState_le [Fintype Q] :
    Fintype.card (PitermanState Q) ≤
      (2 * Fintype.card Q + 2) * (Fintype.card Q + 1) ^ (2 * Fintype.card Q + 1) := by
  classical
  set n := Fintype.card Q
  let f : PitermanState Q →
      Fin (2 * n + 2) × Fin (n + 1) × (Fin n → Option (Fin n)) × (Q → Option (Fin n)) :=
    fun ⟨T, hT⟩ =>
      (⟨T.color - 1, by have := hT.color_pos; have := hT.color_le; omega⟩,
       ⟨T.size, Nat.lt_succ_of_le hT.size_le⟩,
       T.parent,
       treeOwner T)
  have hinj : Function.Injective f := by
    rintro ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ heq
    have hc : T₁.color - 1 = T₂.color - 1 := congrArg (fun x => x.1.val) heq
    have hsz : T₁.size = T₂.size := congrArg (fun x => x.2.1.val) heq
    have hpar : T₁.parent = T₂.parent := congrArg (fun x => x.2.2.1) heq
    have hown : treeOwner T₁ = treeOwner T₂ := congrArg (fun x => x.2.2.2) heq
    have hcol : T₁.color = T₂.color := by
      have := hT₁.color_pos; have := hT₂.color_pos; omega
    have hlbl : T₁.label = T₂.label := by
      funext v
      ext q
      rw [mem_label_iff_owner_anc hT₁ v q, mem_label_iff_owner_anc hT₂ v q, hpar, hown]
    exact Subtype.ext (PTree.ext hsz hpar hlbl hcol)
  calc Fintype.card (PitermanState Q)
      ≤ Fintype.card (Fin (2 * n + 2) × Fin (n + 1) ×
          (Fin n → Option (Fin n)) × (Q → Option (Fin n))) :=
        Fintype.card_le_of_injective f hinj
    _ = (2 * n + 2) * ((n + 1) * ((n + 1) ^ n * (n + 1) ^ n)) := by
        simp [Fintype.card_prod, Fintype.card_option, n]
    _ = (2 * n + 2) * (n + 1) ^ (2 * n + 1) := by
        rw [← Nat.pow_add, ← Nat.pow_succ', two_mul]

/-! ### Piterman Five-Step Transition -/

/-- Image of a finite set of NBA states under a symbol `a`. -/
noncomputable def stepSet [Fintype Q] (B : NA.Buchi Q Symbol) (S : Finset Q) (a : Symbol) :
    Finset Q := by
  classical
  exact Finset.univ.filter fun q' => ∃ q ∈ S, B.Tr q a q'

theorem mem_stepSet [Fintype Q] {B : NA.Buchi Q Symbol} {S : Finset Q} {a : Symbol}
    {q' : Q} : q' ∈ stepSet B S a ↔ ∃ q ∈ S, B.Tr q a q' := by
  classical
  simp [stepSet]

theorem stepSet_mono [Fintype Q] {B : NA.Buchi Q Symbol} {S₁ S₂ : Finset Q} {a : Symbol}
    (h : S₁ ⊆ S₂) : stepSet B S₁ a ⊆ stepSet B S₂ a := by
  intro q' hq'
  rw [mem_stepSet] at hq' ⊢
  obtain ⟨q, hq, htr⟩ := hq'
  exact ⟨q, h hq, htr⟩

/-- Accepting states in `S`. -/
noncomputable def accSet (B : NA.Buchi Q Symbol) (S : Finset Q) : Finset Q := by
  classical
  exact S.filter (· ∈ B.accept)

theorem mem_accSet {B : NA.Buchi Q Symbol} {S : Finset Q} {q : Q} :
    q ∈ accSet B S ↔ q ∈ S ∧ q ∈ B.accept := by
  classical
  simp [accSet]

/-- Step 1 parent map on `ℕ` (old nodes `0 .. s - 1`, newly spawned children `s .. 2 * s - 1`). -/
def parent1Nat {n : ℕ} (T : PTree Q n) (u : ℕ) : Option ℕ :=
  if u < T.size then
    if hlt : u < n then (T.parent ⟨u, hlt⟩).map Fin.val else none
  else if u < 2 * T.size then
    some (u - T.size)
  else
    none

theorem parent1Nat_lt {n : ℕ} {T : PTree Q n} (hT : IsValidPTree T) {u p : ℕ}
    (hp : parent1Nat T u = some p) : p < u := by
  dsimp only [parent1Nat] at hp
  split_ifs at hp with hu hlt hu2
  · cases hpar : T.parent ⟨u, hlt⟩ with
    | none => simp [hpar] at hp
    | some p' =>
      simp only [hpar, Option.map_some, Option.some.injEq] at hp
      rw [← hp]
      exact hT.parent_lt ⟨u, hlt⟩ p' hpar
  · simp only [Option.some.injEq] at hp
    omega

/-- Step 1 label on `ℕ`: old node `u < s` gets `stepSet (T.label u) a`; new child `s + i` gets
`accSet (stepSet (T.label i) a)`. -/
noncomputable def label1 [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) (u : ℕ) : Finset Q :=
  if u < T.size then
    if hlt : u < Fintype.card Q then stepSet B (T.label ⟨u, hlt⟩) a else ∅
  else if u < 2 * T.size then
    if hlt : u - T.size < Fintype.card Q then
      accSet B (stepSet B (T.label ⟨u - T.size, hlt⟩) a)
    else ∅
  else
    ∅

/-- Step 2 label `label2`: top-down horizontal left-to-right deduplication among siblings. -/
noncomputable def label2 [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) (u : ℕ) : Finset Q := by
  classical
  exact
    if u < 2 * T.size then
      match parent1Nat T u with
      | none => label1 B T a u
      | some p =>
        if hp : p < u then
          (label1 B T a u ∩ label2 B T a p) \
            ((Finset.range u).filter (fun w => parent1Nat T w = some p)).biUnion
              (fun w => label1 B T a w)
        else ∅
    else ∅
termination_by u
decreasing_by exact hp

theorem label2_subset_label1 [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (a : Symbol) (u : ℕ) :
    label2 B T a u ⊆ label1 B T a u := by
  classical
  rw [label2]
  split_ifs with hu
  · cases parent1Nat T u with
    | none => exact Finset.Subset.refl _
    | some p =>
      dsimp only
      split_ifs with hp
      · intro q hq
        exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).1
      · exact Finset.empty_subset _
  · exact Finset.empty_subset _

theorem label2_root [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (hT : IsValidPTree T) (a : Symbol) (hpos : 0 < T.size) :
    label2 B T a 0 = label1 B T a 0 := by
  classical
  rw [label2]
  have h0lt : 0 < 2 * T.size := by omega
  have h0n : 0 < Fintype.card Q := lt_of_lt_of_le hpos hT.size_le
  have hpar0 : parent1Nat T 0 = none := by
    simp only [parent1Nat, hpos, h0n, ↓reduceIte, ↓reduceDIte, Option.map_eq_none_iff]
    exact (hT.root_parent ⟨0, h0n⟩ hpos).mpr rfl
  simp only [h0lt, ↓reduceIte, hpar0]

theorem label2_eq_of_parent [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (hT : IsValidPTree T) (a : Symbol) {u p : ℕ}
    (hu : u < 2 * T.size) (hp : parent1Nat T u = some p) :
    let : DecidableEq Q := Classical.decEq Q
    label2 B T a u =
      (label1 B T a u ∩ label2 B T a p) \
        ((Finset.range u).filter (fun w => parent1Nat T w = some p)).biUnion
          (fun w => label1 B T a w) := by
  classical
  have hplt : p < u := parent1Nat_lt hT hp
  rw [label2]
  simp only [hu, ↓reduceIte, hp, hplt, ↓reduceDIte]

theorem label2_subset_parent [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (hT : IsValidPTree T) (a : Symbol) {u p : ℕ}
    (hp : parent1Nat T u = some p) : label2 B T a u ⊆ label2 B T a p := by
  classical
  by_cases hu : u < 2 * T.size
  · rw [label2_eq_of_parent hT a hu hp]
    intro q hq
    exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2
  · rw [label2]
    simp only [hu, ↓reduceIte]
    exact Finset.empty_subset _

theorem label2_disjoint_siblings [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (hT : IsValidPTree T) (a : Symbol) {u v p : ℕ}
    (hne : u ≠ v) (hu : parent1Nat T u = some p) (hv : parent1Nat T v = some p) :
    Disjoint (label2 B T a u) (label2 B T a v) := by
  classical
  rw [Finset.disjoint_left]
  intro q hqu hqv
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hv_lt : v < 2 * T.size
    · rw [label2_eq_of_parent hT a hv_lt hv] at hqv
      have hnot := (Finset.mem_sdiff.mp hqv).2
      apply hnot
      rw [Finset.mem_biUnion]
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hu⟩,
        label2_subset_label1 a u hqu⟩
    · rw [label2] at hqv; simp only [hv_lt, ↓reduceIte] at hqv
      exact Finset.notMem_empty q hqv
  · by_cases hu_lt : u < 2 * T.size
    · rw [label2_eq_of_parent hT a hu_lt hu] at hqu
      have hnot := (Finset.mem_sdiff.mp hqu).2
      apply hnot
      rw [Finset.mem_biUnion]
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgt, hv⟩,
        label2_subset_label1 a v hqv⟩
    · rw [label2] at hqu; simp only [hu_lt, ↓reduceIte] at hqu
      exact Finset.notMem_empty q hqu

/-- **Step 2 union preservation**: if `q ∈ label2 B T a p` and `q ∈ label1 B T a u` for some
child `u` of `p`, then `q ∈ label2 B T a c` for a child `c ≤ u` of `p`. -/
theorem exists_child_le_mem_label2 [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (hT : IsValidPTree T) (a : Symbol) {u p : ℕ} {q : Q}
    (hu : u < 2 * T.size) (hp : parent1Nat T u = some p)
    (hqp : q ∈ label2 B T a p) (hqu : q ∈ label1 B T a u) :
    ∃ c ≤ u, c < 2 * T.size ∧ parent1Nat T c = some p ∧ q ∈ label2 B T a c := by
  classical
  have hex : ∃ w, parent1Nat T w = some p ∧ q ∈ label1 B T a w := ⟨u, hp, hqu⟩
  set c := Nat.find hex
  have hc_spec : parent1Nat T c = some p ∧ q ∈ label1 B T a c := Nat.find_spec hex
  have hc_le : c ≤ u := Nat.find_min' hex ⟨hp, hqu⟩
  have hc_lt : c < 2 * T.size := lt_of_le_of_lt hc_le hu
  refine ⟨c, hc_le, hc_lt, hc_spec.1, ?_⟩
  rw [label2_eq_of_parent hT a hc_lt hc_spec.1, Finset.mem_sdiff]
  refine ⟨Finset.mem_inter.mpr ⟨hc_spec.2, hqp⟩, ?_⟩
  rw [Finset.mem_biUnion]
  rintro ⟨w, hw, hqw⟩
  obtain ⟨hw_lt, hw_par⟩ := Finset.mem_filter.mp hw
  exact Nat.find_min hex (Finset.mem_range.mp hw_lt) ⟨hw_par, hqw⟩

/-- Step 3 green predicate on `ℕ`: `v` is nonempty in `label2` and covered by its children in
`label2`. -/
noncomputable def isGreen1 [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) (v : ℕ) : Prop :=
  v < 2 * T.size ∧
  (label2 B T a v).Nonempty ∧
  ∀ q ∈ label2 B T a v, ∃ c < 2 * T.size, parent1Nat T c = some v ∧ q ∈ label2 B T a c

/-- Step 3 survival predicate: `v < 2 * T.size`, `label2 v` is nonempty, and no proper ancestor
of `v` is green. -/
noncomputable def alive1 [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) (v : ℕ) : Prop :=
  v < 2 * T.size ∧
  (label2 B T a v).Nonempty ∧
  ¬ ∃ g, IsProperAncNat (parent1Nat T) g v ∧ isGreen1 B T a g

theorem alive1_parent [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (hT : IsValidPTree T) (a : Symbol) {v p : ℕ}
    (hv : alive1 B T a v) (hp : parent1Nat T v = some p) : alive1 B T a p := by
  obtain ⟨hv_lt, ⟨q, hqv⟩, hno_anc⟩ := hv
  have hplt := parent1Nat_lt hT hp
  refine ⟨lt_trans hplt hv_lt, ⟨q, label2_subset_parent hT a hp hqv⟩, ?_⟩
  rintro ⟨g, ⟨gp, hgp, hanc⟩, hg⟩
  exact hno_anc ⟨g, ⟨p, hp, IsAncNat.step hgp hanc⟩, hg⟩

private noncomputable def aliveFinset [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) : Finset ℕ := by
  classical
  exact (Finset.range (2 * T.size)).filter (fun v => alive1 B T a v)

private theorem mem_aliveFinset [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} {a : Symbol} {v : ℕ} :
    v ∈ aliveFinset B T a ↔ alive1 B T a v := by
  classical
  simp only [aliveFinset, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h => h.1

private theorem card_aliveFinset_le [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (hT : IsValidPTree T) (a : Symbol) :
    (aliveFinset B T a).card ≤ Fintype.card Q := by
  refine card_active_le (S := aliveFinset B T a) (par := parent1Nat T) (lbl := label2 B T a)
    (fun v p h => parent1Nat_lt hT h) ?_ ?_ ?_ ?_ ?_
  · intro u v hu hv hpu hpv
    have hu1 := mem_aliveFinset.mp hu
    have hv1 := mem_aliveFinset.mp hv
    have hroot0 : ∀ w, w < 2 * T.size → parent1Nat T w = none → w = 0 := by
      intro w hw hpw
      dsimp only [parent1Nat] at hpw
      split_ifs at hpw with hws hwn
      · simp only [Option.map_eq_none_iff] at hpw
        exact (hT.root_parent ⟨w, hwn⟩ hws).mp hpw
      · have := hT.size_le; omega
    exact (hroot0 u hu1.1 hpu).trans (hroot0 v hv1.1 hpv).symm
  · intro v p hv hp
    exact mem_aliveFinset.mpr (alive1_parent hT a (mem_aliveFinset.mp hv) hp)
  · intro v p _ hp
    exact label2_subset_parent hT a hp
  · intro u v p _ _ hne hu hv
    exact label2_disjoint_siblings hT a hne hu hv
  · intro v hv
    have hv1 := mem_aliveFinset.mp hv
    by_cases hg : isGreen1 B T a v
    · obtain ⟨q, hqv⟩ := hv1.2.1
      refine ⟨q, hqv, fun c hc hpc _ => ?_⟩
      have hc1 := mem_aliveFinset.mp hc
      exact hc1.2.2 ⟨v, ⟨v, hpc, IsAncNat.refl v⟩, hg⟩
    · simp only [isGreen1, hv1.1, hv1.2.1, true_and, not_forall, not_exists, not_and] at hg
      obtain ⟨q, hqv, hnot⟩ := hg
      exact ⟨q, hqv, fun c hc hpc => hnot c (mem_aliveFinset.mp hc).1 hpc⟩

/-- Sorted list of surviving node indices in Step 5 compaction. -/
noncomputable def aliveList [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) : List ℕ := by
  classical
  exact (List.range (2 * T.size)).filter (fun v => decide (alive1 B T a v))

theorem aliveList_pairwise_lt [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) :
    (aliveList B T a).Pairwise (· < ·) := by
  classical
  exact (List.pairwise_lt_range (n := 2 * T.size)).filter _

theorem mem_aliveList [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} {a : Symbol} {v : ℕ} :
    v ∈ aliveList B T a ↔ alive1 B T a v := by
  classical
  simp only [aliveList, List.mem_filter, List.mem_range, decide_eq_true_eq,
    and_iff_right_iff_imp]
  exact fun h => h.1

theorem aliveList_length_le [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (hT : IsValidPTree T) (a : Symbol) :
    (aliveList B T a).length ≤ Fintype.card Q := by
  classical
  have hnd : (aliveList B T a).Nodup :=
    (aliveList_pairwise_lt B T a).imp fun h => ne_of_lt h
  have hlen : (aliveList B T a).length = (aliveFinset B T a).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext v
    simp [List.mem_toFinset, mem_aliveList, mem_aliveFinset]
  rw [hlen]
  exact card_aliveFinset_le hT a

/-- Compaction rank of an alive node `v`: count of alive nodes strictly smaller than `v`. -/
noncomputable def aliveRank [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) (v : ℕ) : ℕ := by
  classical
  exact ((aliveFinset B T a).filter (· < v)).card

theorem aliveRank_le [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) (v : ℕ) :
    aliveRank B T a v ≤ v := by
  classical
  calc ((aliveFinset B T a).filter (· < v)).card
      ≤ (Finset.range v).card := Finset.card_le_card fun x hx =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    _ = v := Finset.card_range v

theorem aliveRank_lt_len [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} {a : Symbol} {v : ℕ} (hv : alive1 B T a v) :
    aliveRank B T a v < (aliveList B T a).length := by
  classical
  have hnd : (aliveList B T a).Nodup :=
    (aliveList_pairwise_lt B T a).imp fun h => ne_of_lt h
  have hlen : (aliveList B T a).length = (aliveFinset B T a).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp [List.mem_toFinset, mem_aliveList, mem_aliveFinset]
  rw [hlen]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨v, mem_aliveFinset.mpr hv, by simp⟩

theorem aliveRank_strictMono [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} {a : Symbol} {u v : ℕ}
    (hu : alive1 B T a u) (huv : u < v) :
    aliveRank B T a u < aliveRank B T a v := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u, Finset.mem_filter.mpr ⟨mem_aliveFinset.mpr hu, huv⟩, by simp⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx1, lt_trans hx2 huv⟩

theorem aliveList_getElem_rank [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} {a : Symbol} {v : ℕ} (hv : alive1 B T a v) :
    (aliveList B T a)[aliveRank B T a v]'(aliveRank_lt_len hv) = v := by
  classical
  have hpw := aliveList_pairwise_lt B T a
  have hmem : v ∈ aliveList B T a := mem_aliveList.mpr hv
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  let getL : ℕ → ℕ := fun j =>
    if hj : j < (aliveList B T a).length then (aliveList B T a)[j]'hj else 0
  have hcard : aliveRank B T a v = i := by
    have hbij : (aliveFinset B T a).filter (· < v) = (Finset.range i).image getL := by
      ext x
      simp only [Finset.mem_filter, mem_aliveFinset, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hx_alive, hxv⟩
        obtain ⟨j, hj, hj_get⟩ := List.getElem_of_mem (mem_aliveList.mpr hx_alive)
        have hji : j < i := by
          by_contra hge
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hij
          · omega
          · have := List.pairwise_iff_getElem.mp hpw i j hi hj hij
            omega
        exact ⟨j, hji, by simp [getL, hj, hj_get]⟩
      · rintro ⟨j, hji, rfl⟩
        have hj : j < (aliveList B T a).length := lt_trans hji hi
        simp only [getL, hj, ↓reduceDIte]
        exact ⟨mem_aliveList.mp (List.getElem_mem hj),
          hget ▸ List.pairwise_iff_getElem.mp hpw j i hj hi hji⟩
    rw [aliveRank, hbij, Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    have hj₁' : j₁ < (aliveList B T a).length := lt_trans (Finset.mem_range.mp hj₁) hi
    have hj₂' : j₂ < (aliveList B T a).length := lt_trans (Finset.mem_range.mp hj₂) hi
    simp only [getL, hj₁', hj₂', ↓reduceDIte] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have := List.pairwise_iff_getElem.mp hpw j₁ j₂ hj₁' hj₂' h12; omega
    · have := List.pairwise_iff_getElem.mp hpw j₂ j₁ hj₂' hj₁' h21; omega
  have hconv : ∀ (h1 h2 : _),
      (aliveList B T a)[aliveRank B T a v]'h1 = (aliveList B T a)[i]'h2 := by
    intro h1 h2; congr 1
  exact (hconv (aliveRank_lt_len hv) hi).trans hget

theorem aliveRank_getElem [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} {a : Symbol} {j : ℕ} (hj : j < (aliveList B T a).length) :
    aliveRank B T a ((aliveList B T a)[j]'hj) = j := by
  have hpw := aliveList_pairwise_lt B T a
  have ha : alive1 B T a ((aliveList B T a)[j]'hj) := mem_aliveList.mp (List.getElem_mem hj)
  have h1 := aliveList_getElem_rank ha
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := List.pairwise_iff_getElem.mp hpw _ j (aliveRank_lt_len ha) hj hlt; omega
  · have := List.pairwise_iff_getElem.mp hpw j _ hj (aliveRank_lt_len ha) hgt; omega

theorem aliveRank_eq_self_iff [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} {a : Symbol} {v : ℕ} :
    aliveRank B T a v = v ↔ ∀ i < v, alive1 B T a i := by
  classical
  have hsub : (aliveFinset B T a).filter (· < v) ⊆ Finset.range v := fun x hx =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  constructor
  · intro heq i hi
    have hEqSet : (aliveFinset B T a).filter (· < v) = Finset.range v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range]; exact le_of_eq heq.symm)
    have : i ∈ (aliveFinset B T a).filter (· < v) := hEqSet ▸ Finset.mem_range.mpr hi
    exact mem_aliveFinset.mp (Finset.mem_filter.mp this).1
  · intro hall
    have hEqSet : (aliveFinset B T a).filter (· < v) = Finset.range v := by
      ext x
      simp only [Finset.mem_filter, mem_aliveFinset, Finset.mem_range, and_iff_right_iff_imp]
      exact hall x
    rw [aliveRank, hEqSet, Finset.card_range]

/-- Step 4 minimum deleted old index `e ∈ [0..n]` (`n` if all old nodes `< T.size` survive). -/
noncomputable def minDeleted [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) : ℕ := by
  classical
  exact
    if h : ∃ i < T.size, ¬ alive1 B T a i then Nat.find h else Fintype.card Q

/-- Step 4 minimum surviving green old index `f ∈ [0..n]` (`n` if none). -/
noncomputable def minGreen [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) : ℕ := by
  classical
  exact
    if h : ∃ i < T.size, alive1 B T a i ∧ isGreen1 B T a i then Nat.find h else Fintype.card Q

/-- Step 4 emitted parity color in `[2 .. 2 * n + 2]`. -/
noncomputable def emittedColor [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) : ℕ :=
  let e := minDeleted B T a
  let f := minGreen B T a
  min (2 * e + 2) (if f < T.size then 2 * f + 3 else 2 * Fintype.card Q + 2)

theorem emittedColor_bounds [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (hT : IsValidPTree T) (a : Symbol) :
    1 ≤ emittedColor B T a ∧ emittedColor B T a ≤ 2 * Fintype.card Q + 2 := by
  classical
  have hsz : T.size ≤ Fintype.card Q := hT.size_le
  have he : minDeleted B T a ≤ Fintype.card Q := by
    dsimp only [minDeleted]
    split_ifs with h
    · exact le_of_lt (lt_of_lt_of_le (Nat.find_spec h).1 hsz)
    · exact le_rfl
  dsimp only [emittedColor]
  split_ifs with hf <;> constructor <;> omega

/-- Piterman single-step transition `pStep B T a` on valid Piterman trees. -/
noncomputable def pStep [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) : PTree Q (Fintype.card Q) :=
  if T.size = 0 then
    { size := 0
      parent := fun _ => none
      label := fun _ => ∅
      color := 2 * Fintype.card Q + 2 }
  else
    let L := aliveList B T a
    { size := L.length
      parent := fun j =>
        if hj : j.val < L.length then
          match parent1Nat T (L[j.val]'hj) with
          | none => none
          | some p =>
            if hp : aliveRank B T a p < Fintype.card Q then
              some ⟨aliveRank B T a p, hp⟩
            else none
        else none
      label := fun j =>
        if hj : j.val < L.length then label2 B T a (L[j.val]'hj) else ∅
      color := emittedColor B T a }

theorem isValid_pStep [Fintype Q] (B : NA.Buchi Q Symbol)
    {T : PTree Q (Fintype.card Q)} (hT : IsValidPTree T) (a : Symbol) :
    IsValidPTree (pStep B T a) := by
  classical
  dsimp only [pStep]
  split_ifs with h0
  · exact
      { size_le := Nat.zero_le _
        color_pos := by dsimp only; omega
        color_le := le_rfl
        inactive_empty := fun _ _ => ⟨rfl, rfl⟩
        active_nonempty := fun _ hv => by dsimp only at hv; omega
        root_parent := fun _ hv => by dsimp only at hv; omega
        parent_lt := fun _ _ h => nomatch h
        child_subset := fun _ _ h => nomatch h
        siblings_disjoint := fun _ _ _ _ => Finset.disjoint_empty_left _
        strict_super := fun _ hv => by dsimp only at hv; omega }
  · have hL_le : (aliveList B T a).length ≤ Fintype.card Q := aliveList_length_le hT a
    have hpw := aliveList_pairwise_lt B T a
    have hcol := emittedColor_bounds (B := B) hT a
    have hget_alive : ∀ (j : Fin (Fintype.card Q)) (hj : j.val < (aliveList B T a).length),
        alive1 B T a ((aliveList B T a)[j.val]'hj) :=
      fun _ hj => mem_aliveList.mp (List.getElem_mem hj)
    have hroot0 : ∀ w, w < 2 * T.size → parent1Nat T w = none → w = 0 := by
      intro w hw hpw0
      dsimp only [parent1Nat] at hpw0
      split_ifs at hpw0 with hws hwn
      · simp only [Option.map_eq_none_iff] at hpw0
        exact (hT.root_parent ⟨w, hwn⟩ hws).mp hpw0
      · have := hT.size_le; omega
    refine
      { size_le := hL_le
        color_pos := hcol.1
        color_le := hcol.2
        inactive_empty := fun v hv => by
          dsimp only at hv
          have hnv : ¬ v.val < (aliveList B T a).length := by omega
          simp [hnv]
        active_nonempty := fun v hv => by
          simp only [hv, ↓reduceDIte]
          exact (hget_alive v hv).2.1
        root_parent := fun v hv => by
          simp only [hv, ↓reduceDIte]
          cases hpar : parent1Nat T ((aliveList B T a)[v.val]'hv) with
          | none =>
            simp only [true_iff]
            have hLv0 : (aliveList B T a)[v.val]'hv = 0 := hroot0 _ (hget_alive v hv).1 hpar
            by_contra hne0
            have h0lt : 0 < v.val := Nat.pos_of_ne_zero hne0
            have := List.pairwise_iff_getElem.mp hpw 0 v.val (lt_trans h0lt hv) hv h0lt
            omega
          | some p =>
            have hp_alive := alive1_parent hT a (hget_alive v hv) hpar
            have hp_lt : aliveRank B T a p < Fintype.card Q :=
              lt_of_lt_of_le (aliveRank_lt_len hp_alive) hL_le
            simp only [hp_lt, ↓reduceDIte, reduceCtorEq, false_iff]
            have hr := aliveRank_strictMono hp_alive (parent1Nat_lt hT hpar)
            rw [aliveRank_getElem hv] at hr
            omega
        parent_lt := fun v p hp => by
          dsimp only at hp
          split_ifs at hp with hv
          cases hpar : parent1Nat T ((aliveList B T a)[v.val]'hv) with
          | none => simp [hpar] at hp
          | some p₀ =>
            simp only [hpar] at hp
            split_ifs at hp with hpr
            simp only [Option.some.injEq] at hp
            subst hp
            have hp₀_alive := alive1_parent hT a (hget_alive v hv) hpar
            have hr := aliveRank_strictMono hp₀_alive (parent1Nat_lt hT hpar)
            rwa [aliveRank_getElem hv] at hr
        child_subset := fun v p hp => by
          dsimp only at hp ⊢
          split_ifs at hp with hv
          cases hpar : parent1Nat T ((aliveList B T a)[v.val]'hv) with
          | none => simp [hpar] at hp
          | some p₀ =>
            simp only [hpar] at hp
            split_ifs at hp with hpr
            simp only [Option.some.injEq] at hp
            subst hp
            have hp₀_alive := alive1_parent hT a (hget_alive v hv) hpar
            have hp_lt_L : aliveRank B T a p₀ < (aliveList B T a).length :=
              aliveRank_lt_len hp₀_alive
            simp only [hv, hp_lt_L, ↓reduceDIte]
            rw [aliveList_getElem_rank hp₀_alive]
            exact label2_subset_parent hT a hpar
        siblings_disjoint := fun u v hne heq => by
          dsimp only at heq ⊢
          by_cases hu : u.val < (aliveList B T a).length
          · by_cases hv : v.val < (aliveList B T a).length
            · simp only [hu, hv, ↓reduceDIte] at heq ⊢
              cases hpu : parent1Nat T ((aliveList B T a)[u.val]'hu) with
              | none =>
                cases hpv : parent1Nat T ((aliveList B T a)[v.val]'hv) with
                | none =>
                  have hLu := hroot0 _ (hget_alive u hu).1 hpu
                  have hLv := hroot0 _ (hget_alive v hv).1 hpv
                  have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
                  rcases lt_or_gt_of_ne hne_val with h1 | h2
                  · have := List.pairwise_iff_getElem.mp hpw u.val v.val hu hv h1; omega
                  · have := List.pairwise_iff_getElem.mp hpw v.val u.val hv hu h2; omega
                | some pv =>
                  have hpv_alive := alive1_parent hT a (hget_alive v hv) hpv
                  have hpv_lt : aliveRank B T a pv < Fintype.card Q :=
                    lt_of_lt_of_le (aliveRank_lt_len hpv_alive) hL_le
                  simp [hpu, hpv, hpv_lt] at heq
              | some pu =>
                have hpu_alive := alive1_parent hT a (hget_alive u hu) hpu
                have hpu_lt : aliveRank B T a pu < Fintype.card Q :=
                  lt_of_lt_of_le (aliveRank_lt_len hpu_alive) hL_le
                cases hpv : parent1Nat T ((aliveList B T a)[v.val]'hv) with
                | none => simp [hpu, hpv, hpu_lt] at heq
                | some pv =>
                  have hpv_alive := alive1_parent hT a (hget_alive v hv) hpv
                  have hpv_lt : aliveRank B T a pv < Fintype.card Q :=
                    lt_of_lt_of_le (aliveRank_lt_len hpv_alive) hL_le
                  simp only [hpu, hpv, hpu_lt, hpv_lt, ↓reduceDIte, Option.some.injEq,
                    Fin.mk.injEq] at heq
                  have hpupv : pu = pv := by
                    rw [← aliveList_getElem_rank hpu_alive, ← aliveList_getElem_rank hpv_alive]
                    simp [heq]
                  subst hpupv
                  have hne_L : (aliveList B T a)[u.val]'hu ≠ (aliveList B T a)[v.val]'hv := by
                    have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
                    rcases lt_or_gt_of_ne hne_val with h1 | h2
                    · exact ne_of_lt (List.pairwise_iff_getElem.mp hpw u.val v.val hu hv h1)
                    · exact ne_of_gt (List.pairwise_iff_getElem.mp hpw v.val u.val hv hu h2)
                  exact label2_disjoint_siblings hT a hne_L hpu hpv
            · simp only [hv, ↓reduceDIte]; exact Finset.disjoint_empty_right _
          · simp only [hu, ↓reduceDIte]; exact Finset.disjoint_empty_left _
        strict_super := fun p hp => by
          simp only [hp, ↓reduceDIte]
          set v := (aliveList B T a)[p.val]'hp
          have hv_alive : alive1 B T a v := hget_alive p hp
          have hrv : aliveRank B T a v = p.val := aliveRank_getElem hp
          by_cases hg : isGreen1 B T a v
          · obtain ⟨q, hqv⟩ := hv_alive.2.1
            refine ⟨q, hqv, fun c hc => ?_⟩
            split_ifs at hc with hcl
            cases hpc : parent1Nat T ((aliveList B T a)[c.val]'hcl) with
            | none => simp [hpc] at hc
            | some p₀ =>
              simp only [hpc] at hc
              split_ifs at hc with hpr
              simp only [Option.some.injEq] at hc
              have hp₀_alive := alive1_parent hT a (hget_alive c hcl) hpc
              have hp₀v : p₀ = v := by
                have hreq : aliveRank B T a p₀ = aliveRank B T a v := by
                  rw [hrv]; exact congrArg Fin.val hc
                rw [← aliveList_getElem_rank hp₀_alive, ← aliveList_getElem_rank hv_alive]
                simp [hreq]
              subst hp₀v
              exact absurd ⟨v, ⟨v, hpc, IsAncNat.refl v⟩, hg⟩ (hget_alive c hcl).2.2
          · simp only [isGreen1, hv_alive.1, hv_alive.2.1, true_and, not_forall, not_exists,
              not_and] at hg
            obtain ⟨q, hqv, hnot⟩ := hg
            refine ⟨q, hqv, fun c hc => ?_⟩
            split_ifs at hc with hcl
            simp only [hcl, ↓reduceDIte]
            cases hpc : parent1Nat T ((aliveList B T a)[c.val]'hcl) with
            | none => simp [hpc] at hc
            | some p₀ =>
              simp only [hpc] at hc
              split_ifs at hc with hpr
              simp only [Option.some.injEq] at hc
              have hp₀_alive := alive1_parent hT a (hget_alive c hcl) hpc
              have hp₀v : p₀ = v := by
                have hreq : aliveRank B T a p₀ = aliveRank B T a v := by
                  rw [hrv]; exact congrArg Fin.val hc
                rw [← aliveList_getElem_rank hp₀_alive, ← aliveList_getElem_rank hv_alive]
                simp [hreq]
              subst hp₀v
              exact hnot ((aliveList B T a)[c.val]'hcl) (hget_alive c hcl).1 hpc }

/-- Initial Piterman tree for an NBA `B`. -/
noncomputable def pInit [Fintype Q] (B : NA.Buchi Q Symbol) :
    PTree Q (Fintype.card Q) := by
  classical
  exact
    let S₀ : Finset Q := Finset.univ.filter (· ∈ B.start)
    if S₀.Nonempty then
      { size := 1
        parent := fun _ => none
        label := fun v => if v.val = 0 then S₀ else ∅
        color := 2 * Fintype.card Q + 2 }
    else
      { size := 0
        parent := fun _ => none
        label := fun _ => ∅
        color := 2 * Fintype.card Q + 2 }

theorem isValid_pInit [Fintype Q] (B : NA.Buchi Q Symbol) :
    IsValidPTree (pInit B) := by
  classical
  dsimp only [pInit]
  split_ifs with hne
  · have h1le : 1 ≤ Fintype.card Q := by
      obtain ⟨q, _⟩ := hne
      exact Fintype.card_pos_iff.mpr ⟨q⟩
    exact
      { size_le := h1le
        color_pos := by dsimp only; omega
        color_le := le_rfl
        inactive_empty := fun v hv => by
          dsimp only at hv
          have : v.val ≠ 0 := by omega
          simp [this]
        active_nonempty := fun v hv => by
          dsimp only at hv
          have : v.val = 0 := by omega
          simpa [this] using hne
        root_parent := fun v hv => by
          dsimp only at hv
          have : v.val = 0 := by omega
          simp [this]
        parent_lt := fun _ _ h => nomatch h
        child_subset := fun _ _ h => nomatch h
        siblings_disjoint := fun u v hne_uv _ => by
          by_cases hu : u.val = 0
          · have hv : v.val ≠ 0 := fun h => hne_uv (Fin.ext (hu.trans h.symm))
            simp [hv]
          · simp [hu]
        strict_super := fun p hp => by
          dsimp only at hp
          have : p.val = 0 := by omega
          obtain ⟨q, hq⟩ := hne
          exact ⟨q, by simpa [this] using hq, fun _ h => nomatch h⟩ }
  · exact
      { size_le := Nat.zero_le _
        color_pos := by dsimp only; omega
        color_le := le_rfl
        inactive_empty := fun _ _ => ⟨rfl, rfl⟩
        active_nonempty := fun _ hv => by dsimp only at hv; omega
        root_parent := fun _ hv => by dsimp only at hv; omega
        parent_lt := fun _ _ h => nomatch h
        child_subset := fun _ _ h => nomatch h
        siblings_disjoint := fun _ _ _ _ => Finset.disjoint_empty_left _
        strict_super := fun _ hv => by dsimp only at hv; omega }

/-- **Piterman's NBA-to-DPA determinization** (`Piterman 2006`, cited at `main.tex:567, 635`):
maps any finite-state NBA `B` to an equivalent deterministic parity automaton with
`2 * |Q| + 2` colors and at most `(2 * |Q| + 2) * (|Q| + 1)^(2 * |Q| + 1)` states. -/
noncomputable def nbaToDPA [Fintype Q] (B : NA.Buchi Q Symbol) :
    ParityDA (PitermanState Q) Symbol where
  tr T a := ⟨pStep B T.1 a, isValid_pStep B T.2 a⟩
  start := ⟨pInit B, isValid_pInit B⟩
  colors := 2 * Fintype.card Q + 2
  color T := T.1.color
  color_pos T := T.2.color_pos
  color_le T := T.2.color_le

/-- Number of colors of `nbaToDPA B` is `2 * |Q| + 2`. -/
theorem nbaToDPA_colors [Fintype Q] (B : NA.Buchi Q Symbol) :
    (nbaToDPA B).colors = 2 * Fintype.card Q + 2 := by rfl

/-- Helper: if `emittedColor B T a ≥ 2 * k + 3` and `k < T.size`, then every `i ≤ k` is alive,
`aliveRank B T a j = j` for all `j ≤ k`, `k < (pStep B T a).size`, and `(pStep B T a).label k =
label2 B T a k`. -/
theorem stable_of_color_ge [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (a : Symbol) {k : Fin (Fintype.card Q)}
    (hk : k.val < T.size) (hcol : 2 * k.val + 3 ≤ emittedColor B T a) :
    (∀ i ≤ k.val, alive1 B T a i) ∧
    (∀ j ≤ k.val, aliveRank B T a j = j) ∧
    k.val < (pStep B T a).size ∧
    (pStep B T a).label k = label2 B T a k.val := by
  classical
  have hsz_ne : T.size ≠ 0 := by omega
  have he_ge : k.val + 1 ≤ minDeleted B T a := by
    have hle : emittedColor B T a ≤ 2 * minDeleted B T a + 2 := min_le_left _ _
    omega
  have hall_alive : ∀ i ≤ k.val, alive1 B T a i := by
    intro i hi
    by_contra hdead
    have hex : ∃ j < T.size, ¬ alive1 B T a j := ⟨i, lt_of_le_of_lt hi hk, hdead⟩
    have hmin_le : minDeleted B T a ≤ i := by
      simp only [minDeleted, hex, ↓reduceDIte]
      exact Nat.find_min' hex ⟨lt_of_le_of_lt hi hk, hdead⟩
    omega
  have hrank : ∀ j ≤ k.val, aliveRank B T a j = j := fun j hj =>
    aliveRank_eq_self_iff.mpr fun i hi => hall_alive i (le_trans (le_of_lt hi) hj)
  have hk_lt_L : k.val < (aliveList B T a).length := by
    have := aliveRank_lt_len (hall_alive k.val le_rfl)
    rwa [hrank k.val le_rfl] at this
  have hget_k : (aliveList B T a)[k.val]'hk_lt_L = k.val := by
    have := aliveList_getElem_rank (hall_alive k.val le_rfl)
    simpa only [hrank k.val le_rfl] using this
  refine ⟨hall_alive, hrank, ?_, ?_⟩
  · simp [pStep, hsz_ne, hk_lt_L]
  · simp [pStep, hsz_ne, hk_lt_L, hget_k]

/-- Helper: when `emittedColor B T a = 2 * k + 3` (odd), `k < T.size`, `alive1 B T a k`,
`isGreen1 B T a k`, and `pStep B T a` has no children of `k`. -/
theorem green_of_odd_color [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (hT : IsValidPTree T) (a : Symbol) {k : ℕ}
    (hcol : emittedColor B T a = 2 * k + 3) :
    ∃ hkn : k < Fintype.card Q,
      k < T.size ∧ alive1 B T a k ∧ isGreen1 B T a k ∧
      ∀ c : Fin (Fintype.card Q), (pStep B T a).parent c ≠ some ⟨k, hkn⟩ := by
  classical
  dsimp only [emittedColor] at hcol
  split_ifs at hcol with hf
  · have hfk : minGreen B T a = k := by
      rcases min_cases (2 * minDeleted B T a + 2) (2 * minGreen B T a + 3) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        omega
    have hk_lt : k < T.size := hfk ▸ hf
    have hex : ∃ i < T.size, alive1 B T a i ∧ isGreen1 B T a i := by
      by_contra hno
      simp only [minGreen, hno, ↓reduceDIte] at hf
      have := hT.size_le; omega
    have hspec : minGreen B T a < T.size ∧ alive1 B T a (minGreen B T a) ∧
        isGreen1 B T a (minGreen B T a) := by
      simpa only [minGreen, hex, ↓reduceDIte] using Nat.find_spec hex
    rw [hfk] at hspec
    have hkn : k < Fintype.card Q := lt_of_lt_of_le hk_lt hT.size_le
    have hst := stable_of_color_ge (B := B) a (k := ⟨k, hkn⟩) hk_lt (by
      simp only [emittedColor, hf, ↓reduceIte]; omega)
    refine ⟨hkn, hk_lt, hspec.2.1, hspec.2.2, fun c hc => ?_⟩
    have hsz_ne : T.size ≠ 0 := by omega
    dsimp only [pStep] at hc
    simp only [hsz_ne, ↓reduceIte] at hc
    split_ifs at hc with hcl
    cases hpc : parent1Nat T ((aliveList B T a)[c.val]'hcl) with
    | none => simp [hpc] at hc
    | some p₀ =>
      simp only [hpc] at hc
      split_ifs at hc with hpr
      simp only [Option.some.injEq, Fin.mk.injEq] at hc
      have hp₀_alive := alive1_parent hT a (mem_aliveList.mp (List.getElem_mem hcl)) hpc
      have hreq : aliveRank B T a p₀ = aliveRank B T a k := by
        rw [hst.2.1 k le_rfl]; exact hc
      have hp₀k : p₀ = k := by
        rw [← aliveList_getElem_rank hp₀_alive, ← aliveList_getElem_rank hspec.2.1]
        simp [hreq]
      rw [hp₀k] at hpc
      exact (mem_aliveList.mp (List.getElem_mem hcl)).2.2
        ⟨k, ⟨k, hpc, IsAncNat.refl k⟩, hspec.2.2⟩
  · rcases min_cases (2 * minDeleted B T a + 2) (2 * Fintype.card Q + 2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      omega

/-! ### Semantic API for `nbaToDPA`, `pInit`, `pStep`, `label1`, `parent1Nat`, `emittedColor` -/

theorem nbaToDPA_run_zero_val [Fintype Q] (B : NA.Buchi Q Symbol) (w : ωSequence Symbol) :
    ((nbaToDPA B).run w 0).1 = pInit B := by rfl

theorem nbaToDPA_run_succ_val [Fintype Q] (B : NA.Buchi Q Symbol) (w : ωSequence Symbol) (t : ℕ) :
    ((nbaToDPA B).run w (t + 1)).1 = pStep B ((nbaToDPA B).run w t).1 (w t) := by rfl

theorem nbaToDPA_color_eq [Fintype Q] (B : NA.Buchi Q Symbol) (T : PitermanState Q) :
    (nbaToDPA B).color T = T.1.color := by rfl

theorem isGreen1_iff [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) (v : ℕ) :
    isGreen1 B T a v ↔
      v < 2 * T.size ∧
      (label2 B T a v).Nonempty ∧
      ∀ q ∈ label2 B T a v, ∃ c < 2 * T.size, parent1Nat T c = some v ∧ q ∈ label2 B T a c :=
  Iff.rfl

theorem alive1_iff [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) (v : ℕ) :
    alive1 B T a v ↔
      v < 2 * T.size ∧
      (label2 B T a v).Nonempty ∧
      ¬ ∃ g, IsProperAncNat (parent1Nat T) g v ∧ isGreen1 B T a g :=
  Iff.rfl

theorem pInit_of_nonempty [Fintype Q] (B : NA.Buchi Q Symbol) {q : Q} (hq : q ∈ B.start)
    (hn : 0 < Fintype.card Q) :
    0 < (pInit B).size ∧ q ∈ (pInit B).label ⟨0, hn⟩ := by
  classical
  have hne : (Finset.univ.filter (· ∈ B.start)).Nonempty :=
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  simp [pInit, hne, hq]

theorem mem_pInit_label [Fintype Q] {B : NA.Buchi Q Symbol} {v : Fin (Fintype.card Q)} {q : Q}
    (hq : q ∈ (pInit B).label v) : q ∈ B.start := by
  classical
  dsimp only [pInit] at hq
  split_ifs at hq with hne
  · dsimp only at hq
    split_ifs at hq with hv0
    · exact (Finset.mem_filter.mp hq).2
    · exact absurd hq (Finset.notMem_empty q)
  · exact absurd hq (Finset.notMem_empty q)

theorem pStep_color [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) :
    (pStep B T a).color =
      if T.size = 0 then 2 * Fintype.card Q + 2 else emittedColor B T a := by
  dsimp only [pStep]; split_ifs <;> rfl

theorem pStep_size_of_ne_zero [Fintype Q] (B : NA.Buchi Q Symbol)
    {T : PTree Q (Fintype.card Q)} (h0 : T.size ≠ 0) (a : Symbol) :
    (pStep B T a).size = (aliveList B T a).length := by
  simp [pStep, h0]

theorem pStep_label_of_lt [Fintype Q] (B : NA.Buchi Q Symbol)
    {T : PTree Q (Fintype.card Q)} (h0 : T.size ≠ 0) (a : Symbol)
    {j : Fin (Fintype.card Q)} (hj : j.val < (aliveList B T a).length) :
    (pStep B T a).label j = label2 B T a ((aliveList B T a)[j.val]'hj) := by
  simp [pStep, h0, hj]

theorem pStep_parent_of_lt [Fintype Q] (B : NA.Buchi Q Symbol)
    {T : PTree Q (Fintype.card Q)} (h0 : T.size ≠ 0) (a : Symbol)
    {j : Fin (Fintype.card Q)} (hj : j.val < (aliveList B T a).length) :
    (pStep B T a).parent j =
      match parent1Nat T ((aliveList B T a)[j.val]'hj) with
      | none => none
      | some p =>
        if hp : aliveRank B T a p < Fintype.card Q then some ⟨aliveRank B T a p, hp⟩ else none := by
  simp only [pStep, h0, ↓reduceIte, hj, ↓reduceDIte]
  rfl

theorem pStep_label_mem_exists [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} {a : Symbol} {v : Fin (Fintype.card Q)} {q : Q}
    (hq : q ∈ (pStep B T a).label v) :
    ∃ (hj : v.val < (aliveList B T a).length),
      q ∈ label2 B T a ((aliveList B T a)[v.val]'hj) := by
  dsimp only [pStep] at hq
  split_ifs at hq with h0
  · exact absurd hq (Finset.notMem_empty q)
  · dsimp only at hq
    split_ifs at hq with hv
    · exact ⟨hv, hq⟩
    · exact absurd hq (Finset.notMem_empty q)

theorem pStep_parent_eq_some [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (hT : IsValidPTree T) (h0 : T.size ≠ 0) {a : Symbol}
    {c p : Fin (Fintype.card Q)} (hc : (pStep B T a).parent c = some p) :
    ∃ (hcl : c.val < (aliveList B T a).length) (p₀ : ℕ),
      parent1Nat T ((aliveList B T a)[c.val]'hcl) = some p₀ ∧
      alive1 B T a p₀ ∧
      aliveRank B T a p₀ = p.val := by
  dsimp only [pStep] at hc
  simp only [h0, ↓reduceIte] at hc
  split_ifs at hc with hcl
  cases hpu : parent1Nat T ((aliveList B T a)[c.val]'hcl) with
  | none => simp [hpu] at hc
  | some p₀ =>
    simp only [hpu] at hc
    split_ifs at hc with hpr
    simp only [Option.some.injEq] at hc
    have hp₀_alive := alive1_parent hT a (mem_aliveList.mp (List.getElem_mem hcl)) hpu
    exact ⟨hcl, p₀, hpu, hp₀_alive, congrArg Fin.val hc⟩

theorem label1_lt_size [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) {u : ℕ}
    (hu : u < T.size) (hun : u < Fintype.card Q) :
    label1 B T a u = stepSet B (T.label ⟨u, hun⟩) a := by
  simp [label1, hu, hun]

theorem label1_spawn [Fintype Q] (B : NA.Buchi Q Symbol)
    (T : PTree Q (Fintype.card Q)) (a : Symbol) {u : ℕ}
    (hge : ¬ u < T.size) (hu2 : u < 2 * T.size) (hn : u - T.size < Fintype.card Q) :
    label1 B T a u = accSet B (stepSet B (T.label ⟨u - T.size, hn⟩) a) := by
  simp [label1, hge, hu2, hn]

theorem mem_label1_elim [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} {a : Symbol} {u : ℕ} {q : Q}
    (hq : q ∈ label1 B T a u) :
    ∃ (v : Fin (Fintype.card Q)) (qprev : Q), qprev ∈ T.label v ∧ B.Tr qprev a q := by
  dsimp only [label1] at hq
  split_ifs at hq with hus hun hu2 hu2n
  · obtain ⟨qprev, hqp, htr⟩ := mem_stepSet.mp hq
    exact ⟨⟨u, hun⟩, qprev, hqp, htr⟩
  · exact absurd hq (Finset.notMem_empty q)
  · obtain ⟨qprev, hqp, htr⟩ := mem_stepSet.mp (mem_accSet.mp hq).1
    exact ⟨⟨u - T.size, hu2n⟩, qprev, hqp, htr⟩
  · exact absurd hq (Finset.notMem_empty q)
  · exact absurd hq (Finset.notMem_empty q)

theorem parent1Nat_lt_size [Fintype Q] (T : PTree Q (Fintype.card Q)) {u : ℕ}
    (hu : u < T.size) (hun : u < Fintype.card Q) :
    parent1Nat T u = (T.parent ⟨u, hun⟩).map Fin.val := by
  simp [parent1Nat, hu, hun]

theorem parent1Nat_spawn [Fintype Q] (T : PTree Q (Fintype.card Q)) {u : ℕ}
    (hge : ¬ u < T.size) (hu2 : u < 2 * T.size) :
    parent1Nat T u = some (u - T.size) := by
  simp [parent1Nat, hge, hu2]

theorem parent1Nat_eq_some_cases [Fintype Q] {T : PTree Q (Fintype.card Q)} {u k : ℕ}
    (hkn : k < Fintype.card Q) (hpu : parent1Nat T u = some k) :
    (∃ (_ : u < T.size) (hun : u < Fintype.card Q), T.parent ⟨u, hun⟩ = some ⟨k, hkn⟩) ∨
    (¬ u < T.size ∧ u < 2 * T.size ∧ u - T.size = k) := by
  dsimp only [parent1Nat] at hpu
  split_ifs at hpu with hus hun hu2
  · cases hpar : T.parent ⟨u, hun⟩ with
    | none => simp [hpar] at hpu
    | some p' =>
      simp only [hpar, Option.map_some, Option.some.injEq] at hpu
      exact Or.inl ⟨hus, hun, by rw [hpar]; exact congrArg some (Fin.ext hpu)⟩
  · simp only [Option.some.injEq] at hpu
    exact Or.inr ⟨hus, hu2, hpu⟩

theorem emittedColor_ge_two [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} (a : Symbol) :
    2 ≤ emittedColor B T a := by
  dsimp only [emittedColor]; split_ifs <;> omega

theorem minDeleted_ge_of_alive [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} {a : Symbol} {v : Fin (Fintype.card Q)}
    (hall : ∀ i ≤ v.val, alive1 B T a i) :
    v.val + 1 ≤ minDeleted B T a := by
  classical
  dsimp only [minDeleted]
  split_ifs with h
  · by_contra hlt
    exact (Nat.find_spec h).2 (hall _ (by omega))
  · exact v.isLt

theorem emittedColor_le_of_green [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} {a : Symbol} {v : ℕ}
    (hv : v < T.size) (hal : alive1 B T a v) (hg : isGreen1 B T a v) :
    emittedColor B T a ≤ 2 * v + 3 := by
  classical
  have hex : ∃ i < T.size, alive1 B T a i ∧ isGreen1 B T a i := ⟨v, hv, hal, hg⟩
  have hf_le : minGreen B T a ≤ v := by
    simp only [minGreen, hex, ↓reduceDIte]
    exact Nat.find_min' hex ⟨hv, hal, hg⟩
  have hf_lt : minGreen B T a < T.size := lt_of_le_of_lt hf_le hv
  simp only [emittedColor, hf_lt, ↓reduceIte]
  exact le_trans (min_le_right _ _) (by omega)

theorem odd_emittedColor_of_le [Fintype Q] {B : NA.Buchi Q Symbol}
    {T : PTree Q (Fintype.card Q)} {a : Symbol} {v : Fin (Fintype.card Q)}
    (hall : ∀ i ≤ v.val, alive1 B T a i)
    (hle : emittedColor B T a ≤ 2 * v.val + 3) :
    Odd (emittedColor B T a) := by
  have he := minDeleted_ge_of_alive hall
  dsimp only [emittedColor] at hle ⊢
  split_ifs at hle ⊢ with hf
  · have hlt : 2 * minGreen B T a + 3 < 2 * minDeleted B T a + 2 := by omega
    rw [min_eq_right (le_of_lt hlt)]
    exact ⟨minGreen B T a + 1, by omega⟩
  · have hv_lt := v.isLt
    have : 2 * v.val + 4 ≤ min (2 * minDeleted B T a + 2) (2 * Fintype.card Q + 2) :=
      le_min (by omega) (by omega)
    omega

end PitermanTree

end Papers.arxiv_1612_08154
