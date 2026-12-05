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

public import Papers.arxiv_1612_08154.Defs
public import Mathlib.Data.Set.Card
import Papers.arxiv_1612_08154.Translations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# The Separating Language Family `L_n` and Lemma 3

This file defines the language family `{L_n}_{n ≥ 1}` (`main.tex:645-650`), proves **Lemma 3**
(`lem:FdfaForLn`, `main.tex:653-670`: a saturated FDFA of size `(n + 1, n ^ 2)` characterizing
`L_n`), and provides the residual-language and cycle-visitation infrastructure used by
`Papers.arxiv_1612_08154.LowerBounds` to prove Lemma 4, Theorem 10, and Remark 1.

## Main definitions

- `Papers.arxiv_1612_08154.IsSafeSeq`, `Papers.arxiv_1612_08154.langL`: the separating
  language family `{L_n}_{n ≥ 1}` over `Fin n`.
- `Papers.arxiv_1612_08154.fdfaForL`: the `(n + 1, n ^ 2)`-state saturated FDFA for `langL n`.

## Main results

- `Papers.arxiv_1612_08154.size_fdfaForL`: Lemma 3 (size `(n + 1, n ^ 2)`).
- `Papers.arxiv_1612_08154.characterizes_fdfaForL`: Lemma 3 (characterization of `langL n`).
- `Papers.arxiv_1612_08154.isSaturated_fdfaForL`: Lemma 3 (saturation).
-/

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata

public section

/-! ### The language family `L_n` (`main.tex:645-650`) -/

/-- Safety condition of `L_n`: every letter is at most `1` larger than the preceding letter. -/
@[expose] public def IsSafeSeq {n : ℕ} (w : ωSequence (Fin n)) : Prop :=
  ∀ t : ℕ, (w (t + 1)).val ≤ (w t).val + 1

/-- The language `L_n` over `Fin n` (0-indexed representation of `{1, ..., n}`, `main.tex:645-650`):
safe $\omega$-words whose set of letters occurring infinitely often has odd cardinality. -/
public def langL (n : ℕ) : ωLanguage (Fin n) :=
  ⟨{ w | IsSafeSeq w ∧ Odd w.infOcc.ncard }⟩

/-- Membership characterization of `langL n`. -/
public theorem mem_langL_iff {n : ℕ} (w : ωSequence (Fin n)) :
    w ∈ langL n ↔ IsSafeSeq w ∧ Odd w.infOcc.ncard :=
  Iff.rfl

/-! ### Lemma 3 (`lem:FdfaForLn`, `main.tex:653-670`): `(n + 1, n^2)` saturated FDFA for `L_n` -/

/-- Leading automaton for `fdfaForL n`: `none` is the sink `⊥`, `some i` records the last read
letter `i`, starting at `some (n - 1)` so any initial letter is allowed. -/
public def fdfaForLLead (n : ℕ) (hn : 0 < n) : DA (Option (Fin n)) (Fin n) where
  start := some ⟨n - 1, by omega⟩
  tr q j := match q with
    | none => none
    | some i => if j.val ≤ i.val + 1 then some j else none

/-- Progress state types for `fdfaForL n`: `Unit` at the sink `none`, and `Fin n × Fin n`
tracking `(min, max)` at every live state `some i`. -/
@[expose] public def fdfaForLProgType (n : ℕ) : Option (Fin n) → Type
  | none => Unit
  | some _ => Fin n × Fin n

/-- `Fintype` instance for the progress state types of `fdfaForL n`. -/
public instance instFintypeFdfaForLProgType (n : ℕ) (q : Option (Fin n)) :
    Fintype (fdfaForLProgType n q) := by
  cases q with
  | none => exact inferInstanceAs (Fintype Unit)
  | some _ => exact inferInstanceAs (Fintype (Fin n × Fin n))

/-- The `(n + 1, n ^ 2)`-state FDFA for `L_n` (`main.tex:657-670`). -/
public def fdfaForL (n : ℕ) (hn : 0 < n) :
    FDFA (Option (Fin n)) (fdfaForLProgType n) (Fin n) where
  leading := fdfaForLLead n hn
  progress q := match q with
    | none =>
      { start := ()
        tr := fun _ _ => ()
        accept := ∅ }
    | some _ =>
      { start := (⟨n - 1, by omega⟩, ⟨0, hn⟩)
        tr := fun sb a => (min sb.1 a, max sb.2 a)
        accept := { sb | Even (sb.2.val - sb.1.val) } }

/-- Lemma 3 (size): `fdfaForL n hn` has exact size `(n + 1, n ^ 2)`. -/
public theorem size_fdfaForL (n : ℕ) (hn : 0 < n) :
    (fdfaForL n hn).size = (n + 1, n ^ 2) := by
  rw [FDFA.size_eq]
  refine Prod.ext (by simp) ?_
  dsimp only
  apply le_antisymm
  · refine Finset.sup_le (f := fun q => Fintype.card (fdfaForLProgType n q)) fun q _ => ?_
    cases q with
    | none =>
      have : Fintype.card (fdfaForLProgType n none) = 1 := Fintype.card_unit
      rw [this]
      nlinarith
    | some i =>
      have : Fintype.card (fdfaForLProgType n (some i)) = n * n := by
        change Fintype.card (Fin n × Fin n) = n * n
        simp
      rw [this, sq]
  · have hmem : some ⟨0, hn⟩ ∈ (Finset.univ : Finset (Option (Fin n))) := Finset.mem_univ _
    have hle := Finset.le_sup (f := fun q => Fintype.card (fdfaForLProgType n q)) hmem
    have hcard : Fintype.card (fdfaForLProgType n (some ⟨0, hn⟩)) = n ^ 2 := by
      change Fintype.card (Fin n × Fin n) = n ^ 2
      simp [sq]
    rwa [hcard] at hle

/-- Cons unfolding lemma for `DA.mtr`. -/
public theorem da_mtr_cons {State Symbol : Type*} (D : DA State Symbol) (q : State)
    (a : Symbol) (u : List Symbol) : D.mtr q (a :: u) = D.mtr (D.tr q a) u := rfl

/-- Nil unfolding lemma for `DA.mtr`. -/
public theorem da_mtr_nil {State Symbol : Type*} (D : DA State Symbol) (q : State) :
    D.mtr q [] = q := rfl

/-- Discrete intermediate value theorem on a cyclically safe nonempty list over `Fin n`. -/
private theorem discrete_ivt {n : ℕ} {v : List (Fin n)} (hv : v ≠ [])
    (hcyc : ∀ k (hk : k < v.length),
      (v[(k + 1) % v.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hv))).val ≤
        (v[k]'hk).val + 1)
    {a b c : Fin n} (ha : a ∈ v) (hb : b ∈ v) (hac : a ≤ c) (hcb : c ≤ b) : c ∈ v := by
  have hlen : 0 < v.length := List.length_pos_iff.mpr hv
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  set D := (ib + v.length - ia) % v.length
  have hend : (ia + D) % v.length = ib := by
    have h1 : (ia + (ib + v.length - ia) % v.length) % v.length =
        (ia + (ib + v.length - ia)) % v.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show ia + (ib + v.length - ia) = ib + v.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hib]
  suffices ∀ d : ℕ, (v[ia]'hia).val ≤ c.val →
      c.val ≤ (v[(ia + d) % v.length]'(Nat.mod_lt _ hlen)).val → c ∈ v by
    apply this D hac
    have hget : v[(ia + D) % v.length]'(Nat.mod_lt _ hlen) = v[ib]'hib := by congr 1
    rw [hget]
    exact hcb
  intro d
  induction d with
  | zero =>
    intro hlo hhi
    have hmod : (ia + 0) % v.length = ia := by rw [Nat.add_zero, Nat.mod_eq_of_lt hia]
    have hget : v[(ia + 0) % v.length]'(Nat.mod_lt _ hlen) = v[ia]'hia := by congr 1
    rw [hget] at hhi
    have hceq : c = v[ia]'hia := Fin.ext (le_antisymm hhi hlo)
    rw [hceq]
    exact List.getElem_mem hia
  | succ d ih =>
    intro hlo hhi
    set p := (ia + d) % v.length
    have hp : p < v.length := Nat.mod_lt _ hlen
    have hp1 : (ia + (d + 1)) % v.length = (p + 1) % v.length := by
      rw [show ia + (d + 1) = (ia + d) + 1 by omega]
      dsimp only [p]
      rw [Nat.add_mod (ia + d) 1, Nat.add_mod ((ia + d) % v.length) 1, Nat.mod_mod]
    have hstep := hcyc p hp
    have hget : v[(ia + (d + 1)) % v.length]'(Nat.mod_lt _ hlen) =
        v[(p + 1) % v.length]'(Nat.mod_lt _ hlen) := by congr 1
    rw [hget] at hhi
    by_cases hle : c.val ≤ (v[p]'hp).val
    · exact ih hlo hle
    · have hceq : c = v[(p + 1) % v.length]'(Nat.mod_lt _ hlen) := Fin.ext (by omega)
      rw [hceq]
      exact List.getElem_mem _

private theorem fdfaForLLead_mtr_none (n : ℕ) (hn : 0 < n) (u : List (Fin n)) :
    (fdfaForLLead n hn).mtr none u = none := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [da_mtr_cons]
    exact ih

private theorem fdfaForLLead_run_safe {n : ℕ} (hn : 0 < n) (w : ωSequence (Fin n)) :
    (∀ t, (fdfaForLLead n hn).run w t ≠ none) ↔ IsSafeSeq w := by
  constructor
  · intro hne t
    have hval : ∀ k, (fdfaForLLead n hn).run w (k + 1) = some (w k) := by
      intro k
      have hk := hne (k + 1)
      have hstep : (fdfaForLLead n hn).run w (k + 1) =
          (fdfaForLLead n hn).tr ((fdfaForLLead n hn).run w k) (w k) := rfl
      rw [hstep] at hk ⊢
      cases hprev : (fdfaForLLead n hn).run w k with
      | none =>
        rw [hprev] at hk
        exact absurd rfl hk
      | some i =>
        rw [hprev] at hk
        change (if (w k).val ≤ i.val + 1 then some (w k) else none) ≠ none at hk
        change (if (w k).val ≤ i.val + 1 then some (w k) else none) = some (w k)
        split_ifs at hk ⊢ with hle
        · rfl
        · exact absurd rfl hk
    have h1 := hval t
    have h2 := hval (t + 1)
    have hstep : (fdfaForLLead n hn).run w (t + 2) =
        (fdfaForLLead n hn).tr ((fdfaForLLead n hn).run w (t + 1)) (w (t + 1)) := rfl
    rw [h1, h2] at hstep
    change some (w (t + 1)) =
      (if (w (t + 1)).val ≤ (w t).val + 1 then some (w (t + 1)) else none) at hstep
    split_ifs at hstep with hle
    exact hle
  · intro hsafe
    have hval : ∀ t, (fdfaForLLead n hn).run w (t + 1) = some (w t) := by
      intro t
      induction t with
      | zero =>
        change (if (w 0).val ≤ (n - 1) + 1 then some (w 0) else none) = some (w 0)
        have hle : (w 0).val ≤ (n - 1) + 1 := by have := (w 0).isLt; omega
        simp [hle]
      | succ t ih =>
        have hstep : (fdfaForLLead n hn).run w (t + 2) =
            (fdfaForLLead n hn).tr ((fdfaForLLead n hn).run w (t + 1)) (w (t + 1)) := rfl
        rw [hstep, ih]
        change (if (w (t + 1)).val ≤ (w t).val + 1 then some (w (t + 1)) else none) =
          some (w (t + 1))
        simp [hsafe t]
    intro t
    cases t with
    | zero =>
      change some (⟨n - 1, by omega⟩ : Fin n) ≠ none
      simp
    | succ t => rw [hval t]; simp

private theorem fdfaForL_prog_mtr {n : ℕ} (hn : 0 < n) (q : Fin n) (s b : Fin n)
    (v : List (Fin n)) :
    let res : Fin n × Fin n := ((fdfaForL n hn).progress (some q)).mtr (s, b) v
    (∀ a ∈ v, res.1 ≤ a ∧ a ≤ res.2) ∧
    (res.1 ≤ s ∧ b ≤ res.2) ∧
    (res.1 = s ∨ res.1 ∈ v) ∧
    (res.2 = b ∨ res.2 ∈ v) := by
  induction v generalizing s b with
  | nil =>
    change (∀ a ∈ ([] : List (Fin n)), s ≤ a ∧ a ≤ b) ∧
      (s ≤ s ∧ b ≤ b) ∧ (s = s ∨ s ∈ ([] : List (Fin n))) ∧ (b = b ∨ b ∈ ([] : List (Fin n)))
    simp
  | cons x v ih =>
    have hstep : ((fdfaForL n hn).progress (some q)).mtr (s, b) (x :: v) =
        ((fdfaForL n hn).progress (some q)).mtr (min s x, max b x) v := rfl
    dsimp only
    rw [hstep]
    obtain ⟨hmem, ⟨hmin_le, hmax_ge⟩, hmin_src, hmax_src⟩ := ih (min s x) (max b x)
    refine ⟨?_, ⟨le_trans hmin_le (min_le_left s x), le_trans (le_max_left b x) hmax_ge⟩, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hav
      · exact ⟨le_trans hmin_le (min_le_right s a), le_trans (le_max_right b a) hmax_ge⟩
      · exact hmem a hav
    · rcases hmin_src with heq | hmv
      · rcases le_total s x with hle | hle
        · left; rw [heq, min_eq_left hle]
        · right; rw [heq, min_eq_right hle]; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem x hmv
    · rcases hmax_src with heq | hmv
      · rcases le_total b x with hle | hle
        · right; rw [heq, max_eq_right hle]; exact List.mem_cons_self
        · left; rw [heq, max_eq_left hle]
      · right; exact List.mem_cons_of_mem x hmv

/-- Lemma 3 (characterization, `main.tex:653-670`): `fdfaForL n hn` characterizes `langL n`. -/
public theorem characterizes_fdfaForL (n : ℕ) (hn : 0 < n) :
    Characterizes (fdfaForL n hn).language (langL n) := by
  classical
  rw [characterizes_iff]
  intro p
  set F := fdfaForL n hn
  set xy := daNormalize F.leading p
  have hxy_eq : xy.toOmegaSequence = p.toOmegaSequence := daNormalize_toOmegaSequence F.leading p
  set q := F.leading.mtr F.leading.start xy.pre
  have hq_per : F.leading.mtr q xy.per = q := daNormalize_mtr_per F.leading p
  rw [FDFA.mem_language, FDFA.accepts_iff, mem_langL_iff, ← hxy_eq]
  change Acceptor.Accepts (F.progress q) xy.per ↔
    IsSafeSeq xy.toOmegaSequence ∧ Odd xy.toOmegaSequence.infOcc.ncard
  have hq_safe : q ≠ none ↔ IsSafeSeq xy.toOmegaSequence := by
    rw [← fdfaForLLead_run_safe hn xy.toOmegaSequence]
    constructor
    · intro hqne t
      have hpos := xy.per_length_pos
      have hrun_m : ∀ m,
          F.leading.run xy.toOmegaSequence (xy.pre.length + m * xy.per.length) = q := by
        intro m
        have hex := UpPair.extract_toOmegaSequence_prefix_repeat xy m
        rw [← DA.mtr_extract_eq_run, hex, FLTS.mtr_append_eq, mtr_repeatWord]
        have : ∀ k, (fun s => F.leading.mtr s xy.per)^[k] q = q := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih, hq_per]
        exact this m
      intro hnone
      have hnone' : F.leading.run xy.toOmegaSequence t = none := hnone
      have hle : t ≤ xy.pre.length + t * xy.per.length := by
        have : t ≤ t * xy.per.length := Nat.le_mul_of_pos_right t hpos
        omega
      have heq_end :
          F.leading.run xy.toOmegaSequence (xy.pre.length + t * xy.per.length) = none := by
        have hsplit : F.leading.run xy.toOmegaSequence (xy.pre.length + t * xy.per.length) =
            F.leading.mtr (F.leading.run xy.toOmegaSequence t)
              (xy.toOmegaSequence.extract t (xy.pre.length + t * xy.per.length)) := by
          rw [← DA.mtr_extract_eq_run, ← DA.mtr_extract_eq_run, ← FLTS.mtr_append_eq,
            ωSequence.append_extract_extract (Nat.zero_le t) hle]
        rw [hsplit, hnone']
        exact fdfaForLLead_mtr_none n hn _
      rw [hrun_m t] at heq_end
      exact hqne heq_end
    · intro hall
      have hq_run : F.leading.run xy.toOmegaSequence xy.pre.length = q := by
        rw [← DA.mtr_extract_eq_run, UpPair.extract_toOmegaSequence_prefix]
      rw [← hq_run]
      exact hall xy.pre.length
  cases hq : q with
  | none =>
    have hnsafe : ¬ IsSafeSeq xy.toOmegaSequence := fun h => (hq_safe.mpr h) hq
    simp [F, fdfaForL, Acceptor.Accepts, hnsafe]
  | some qi =>
    have hsafe : IsSafeSeq xy.toOmegaSequence := hq_safe.mp (by rw [hq]; simp)
    simp only [hsafe, true_and]
    set res : Fin n × Fin n := ((fdfaForL n hn).progress (some qi)).mtr
      (⟨n - 1, by omega⟩, ⟨0, hn⟩) xy.per
    obtain ⟨hmem_sb, _, hmin_src, hmax_src⟩ :=
      fdfaForL_prog_mtr hn qi ⟨n - 1, by omega⟩ ⟨0, hn⟩ xy.per
    have hs_mem : res.1 ∈ xy.per := by
      rcases hmin_src with heq | hmv
      · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil xy.per xy.per_ne_nil
        have hle := (hmem_sb a ha).1
        have hge : a.val ≤ n - 1 := by have := a.isLt; omega
        have haeq : res.1 = a := Fin.ext (le_antisymm hle (by rw [heq]; exact hge))
        rwa [haeq]
      · exact hmv
    have hb_mem : res.2 ∈ xy.per := by
      rcases hmax_src with heq | hmv
      · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil xy.per xy.per_ne_nil
        have hge := (hmem_sb a ha).2
        have hle : 0 ≤ a.val := Nat.zero_le _
        have haeq : res.2 = a := Fin.ext (le_antisymm (by rw [heq]; exact hle) hge)
        rwa [haeq]
      · exact hmv
    have hs_le_b : res.1 ≤ res.2 := (hmem_sb res.2 hb_mem).1
    have hcyc : ∀ k (hk : k < xy.per.length),
        (xy.per[(k + 1) % xy.per.length]'(Nat.mod_lt _ xy.per_length_pos)).val ≤
          (xy.per[k]'hk).val + 1 := by
      intro k hk
      have hst := hsafe (xy.pre.length + k)
      have h1 : xy.toOmegaSequence (xy.pre.length + k) = xy.per[k]'hk := by
        rw [UpPair.toOmegaSequence_add_pre]
        congr 1; exact Nat.mod_eq_of_lt hk
      have h2 : xy.toOmegaSequence (xy.pre.length + k + 1) =
          xy.per[(k + 1) % xy.per.length]'(Nat.mod_lt _ xy.per_length_pos) := by
        rw [show xy.pre.length + k + 1 = xy.pre.length + (k + 1) by omega,
          UpPair.toOmegaSequence_add_pre]
      rwa [h1, h2] at hst
    have hset : xy.toOmegaSequence.infOcc = ↑(Finset.Icc res.1 res.2) := by
      ext a
      rw [UpPair.infOcc_toOmegaSequence, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨fun ha => hmem_sb a ha, fun ⟨hlo, hhi⟩ =>
        discrete_ivt xy.per_ne_nil hcyc hs_mem hb_mem hlo hhi⟩
    rw [hset, Set.ncard_coe_finset, Fin.card_Icc]
    have hsub : res.2.val + 1 - res.1.val = res.2.val - res.1.val + 1 := by
      have : res.1.val ≤ res.2.val := hs_le_b; omega
    rw [hsub]
    change Even (res.2.val - res.1.val) ↔ Odd (res.2.val - res.1.val + 1)
    exact ⟨fun ⟨k, hk⟩ => ⟨k, by omega⟩, fun ⟨k, hk⟩ => ⟨k, by omega⟩⟩

/-- Lemma 3 (saturation, `main.tex:653-655`): `fdfaForL n hn` is saturated. -/
public theorem isSaturated_fdfaForL (n : ℕ) (hn : 0 < n) :
    (fdfaForL n hn).IsSaturated :=
  FDFA.isSaturated_of_characterizes (characterizes_fdfaForL n hn)

/-! ### Residual languages, finite prefixes, and cycle visitation helpers -/

/-- Constant $\omega$-sequence repeating `x`. -/
public def constSeq {α : Type*} (x : α) : ωSequence α := ⟨fun _ => x⟩

/-- Evaluation of `constSeq`. -/
public theorem constSeq_apply {α : Type*} (x : α) (k : ℕ) : constSeq x k = x := by
  unfold constSeq; rfl

/-- The `infOcc` set of `constSeq x` is `{x}`. -/
public theorem constSeq_infOcc {α : Type*} (x : α) : (constSeq x).infOcc = {x} := by
  ext y
  simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop, constSeq_apply,
    Set.mem_singleton_iff]
  exact ⟨fun h => by obtain ⟨_, _, hy⟩ := h 0; exact hy.symm, fun h N => ⟨N, le_rfl, h.symm⟩⟩

/-- Residual languages `L_{n, t} = { w ∈ L_n | (w 0).val ≤ t }` for `t < n`. -/
public def langLBound (n t : ℕ) : ωLanguage (Fin n) :=
  ⟨{ w | w ∈ langL n ∧ (w 0).val ≤ t }⟩

/-- Membership characterization of `langLBound n t`. -/
public theorem mem_langLBound_iff {n t : ℕ} (w : ωSequence (Fin n)) :
    w ∈ langLBound n t ↔ w ∈ langL n ∧ (w 0).val ≤ t := Iff.rfl

/-- At `t = n - 1`, `langLBound n (n - 1)` coincides with `langL n`. -/
public theorem langLBound_top {n : ℕ} (hn : 0 < n) : langLBound n (n - 1) = langL n := by
  apply ωLanguage.mem_ext
  intro w
  rw [mem_langLBound_iff]
  have hle : (w 0).val ≤ n - 1 := by have := (w 0).isLt; omega
  exact ⟨fun h => h.1, fun h => ⟨h, hle⟩⟩

/-- Good finite word from upper bound `t`: first letter `≤ t` and consecutive step `≤ +1`. -/
@[expose] public def GoodWord {n : ℕ} (t : ℕ) (w : List (Fin n)) : Prop :=
  (∀ h : 0 < w.length, (w[0]'h).val ≤ t) ∧
  (∀ i (hi : i + 1 < w.length), (w[i + 1]'hi).val ≤ (w[i]'(by omega)).val + 1)

/-- The empty word is good for every bound `t`. -/
public theorem goodWord_nil {n : ℕ} (t : ℕ) : GoodWord (n := n) t [] :=
  ⟨fun h => by simp at h, fun _ hi => by simp at hi⟩

/-- Last element of `u ++ v` when `v ≠ []`. -/
public theorem getLast_append_right_eq {α : Type*} (u v : List α) (hv : v ≠ [])
    (huv : u ++ v ≠ []) : (u ++ v).getLast huv = v.getLast hv := by
  rw [List.getLast_eq_getElem huv, List.getLast_eq_getElem hv]
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  rw [List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

/-- Concatenation characterization for `GoodWord`. -/
public theorem goodWord_append_iff {n : ℕ} {t : ℕ} {u v : List (Fin n)} (hu : u ≠ []) :
    GoodWord t (u ++ v) ↔
      GoodWord t u ∧ GoodWord ((u.getLast hu).val + 1) v := by
  have hulen : 0 < u.length := List.length_pos_iff.mpr hu
  constructor
  · rintro ⟨h0, hstep⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro _
      have := h0 (by simp; omega)
      rwa [List.getElem_append_left hulen] at this
    · intro i hi
      have := hstep i (by simp; omega)
      rwa [List.getElem_append_left hi, List.getElem_append_left (by omega)] at this
    · intro hv0
      have := hstep (u.length - 1) (by simp; omega)
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at this
      have hidx1 : u.length - 1 + 1 - u.length = 0 := by omega
      have hlast : u[u.length - 1]'(by omega) = u.getLast hu := (List.getLast_eq_getElem hu).symm
      simpa [hidx1, hlast] using this
    · intro i hi
      have := hstep (u.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at this
      have h1 : u.length + i + 1 - u.length = i + 1 := by omega
      have h2 : u.length + i - u.length = i := by omega
      simpa [h1, h2] using this
  · rintro ⟨⟨hu0, hustep⟩, ⟨hv0, hvstep⟩⟩
    refine ⟨?_, ?_⟩
    · intro _
      rw [List.getElem_append_left hulen]
      exact hu0 hulen
    · intro i hi
      by_cases hlt : i + 1 < u.length
      · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
        exact hustep i hlt
      · by_cases heq : i + 1 = u.length
        · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          have hidx1 : i + 1 - u.length = 0 := by omega
          have hlast : u[i]'(by omega) = u.getLast hu := by
            rw [List.getLast_eq_getElem hu]; congr 1; omega
          have hvpos : 0 < v.length := by simp at hi; omega
          simpa [hidx1, hlast] using hv0 hvpos
        · have hge : u.length ≤ i := by omega
          rw [List.getElem_append_right (by omega), List.getElem_append_right hge]
          have hi' : (i - u.length) + 1 < v.length := by simp at hi; omega
          have h1 : i + 1 - u.length = (i - u.length) + 1 := by omega
          simpa [h1] using hvstep (i - u.length) hi'

/-- Monotonicity of `GoodWord` in the initial bound `t`. -/
public theorem goodWord_mono {n : ℕ} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) {u : List (Fin n)}
    (hu : GoodWord t₁ u) : GoodWord t₂ u :=
  ⟨fun h0 => le_trans (hu.1 h0) h, hu.2⟩

/-- Any prefix of a good word is good. -/
public theorem goodWord_prefix {n : ℕ} {t : ℕ} {u v : List (Fin n)}
    (h : GoodWord t (u ++ v)) : GoodWord t u := by
  by_cases hu : u = []
  · subst hu; exact goodWord_nil t
  · exact ((goodWord_append_iff hu).mp h).1

/-- Prepending a finite list `u` to an $\omega$-word `w`. -/
public def consList {α : Type*} (u : List α) (w : ωSequence α) : ωSequence α :=
  ⟨fun k => if h : k < u.length then u[k]'h else w (k - u.length)⟩

/-- Indexing `consList` inside the finite prefix. -/
public theorem consList_lt {α : Type*} (u : List α) (w : ωSequence α) {k : ℕ}
    (hk : k < u.length) : consList u w k = u[k]'hk :=
  dite_eq_left hk

/-- Indexing `consList` after the finite prefix. -/
public theorem consList_ge {α : Type*} (u : List α) (w : ωSequence α) {k : ℕ}
    (hk : u.length ≤ k) : consList u w k = w (k - u.length) :=
  dite_eq_right (Nat.not_lt.mpr hk)

/-- Associativity of `consList` with list append. -/
public theorem consList_append {α : Type*} (u v : List α) (w : ωSequence α) :
    consList u (consList v w) = consList (u ++ v) w := by
  ext k
  by_cases h1 : k < u.length
  · rw [consList_lt u _ h1, consList_lt (u ++ v) w (by simp; omega), List.getElem_append_left h1]
  · have hge1 : u.length ≤ k := Nat.le_of_not_lt h1
    rw [consList_ge u _ hge1]
    by_cases h2 : k < u.length + v.length
    · rw [consList_lt v w (by omega), consList_lt (u ++ v) w (by simp; omega),
        List.getElem_append_right hge1]
    · rw [consList_ge v w (by omega), consList_ge (u ++ v) w (by simp; omega)]
      congr 1; simp; omega

/-- Prepending `[x]` to `constSeq x` yields `constSeq x`. -/
public theorem consList_constSeq {α : Type*} (x : α) : consList [x] (constSeq x) = constSeq x := by
  ext k
  cases k with
  | zero => rw [consList_lt [x] _ (by simp)]; rfl
  | succ k => rw [consList_ge [x] _ (by simp)]; rfl

/-- Prepending a finite list does not change `infOcc`. -/
public theorem consList_infOcc {α : Type*} (u : List α) (w : ωSequence α) :
    (consList u w).infOcc = w.infOcc := by
  ext a
  simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨k, hk, hka⟩ := h (u.length + N)
    refine ⟨k - u.length, by omega, ?_⟩
    rwa [consList_ge u w (by omega)] at hka
  · intro h N
    obtain ⟨k, hk, hka⟩ := h N
    refine ⟨u.length + k, by omega, ?_⟩
    rw [consList_ge u w (by omega)]
    simpa using hka

/-- Run of a DA on `consList u w` after `u.length` steps. -/
public theorem da_run_consList {State Symbol : Type*} (D : DA State Symbol)
    (u : List Symbol) (w : ωSequence Symbol) (k : ℕ) :
    D.run (consList u w) (u.length + k) = ({ D with start := D.mtr D.start u }).run w k := by
  induction k with
  | zero =>
    rw [Nat.add_zero, ← DA.mtr_extract_eq_run]
    have hex : (consList u w).extract 0 u.length = u := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [ωSequence.get_extract (by omega), Nat.zero_add, consList_lt u w hi2]
    rw [hex]; rfl
  | succ k ih =>
    have hstep1 : D.run (consList u w) (u.length + (k + 1)) =
        D.tr (D.run (consList u w) (u.length + k)) (consList u w (u.length + k)) := rfl
    have hstep2 : ({ D with start := D.mtr D.start u }).run w (k + 1) =
        D.tr (({ D with start := D.mtr D.start u }).run w k) (w k) := rfl
    have hw : consList u w (u.length + k) = w k := by
      rw [consList_ge u w (by omega), Nat.add_sub_cancel_left]
    rw [hstep1, hstep2, ih, hw]

/-- `infOcc` of a DA run on `consList u w` equals `infOcc` starting from `D.mtr D.start u`. -/
public theorem da_infOcc_consList {State Symbol : Type*} (D : DA State Symbol)
    (u : List Symbol) (w : ωSequence Symbol) :
    (D.run (consList u w)).infOcc = (({ D with start := D.mtr D.start u }).run w).infOcc := by
  ext s
  simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨k, hk, hks⟩ := h (u.length + N)
    refine ⟨k - u.length, by omega, ?_⟩
    rw [← da_run_consList D u w (k - u.length), show u.length + (k - u.length) = k by omega]
    exact hks
  · intro h N
    obtain ⟨k, hk, hks⟩ := h N
    refine ⟨u.length + k, by omega, ?_⟩
    rw [da_run_consList D u w k]
    exact hks

/-- Residual language of `langLBound n t` after a nonempty good prefix `u`. -/
public theorem consList_mem_langLBound_iff {n t : ℕ}
    {u : List (Fin n)} (hu : u ≠ []) (hgood : GoodWord t u) (w : ωSequence (Fin n)) :
    consList u w ∈ langLBound n t ↔
      w ∈ langLBound n (min (n - 1) ((u.getLast hu).val + 1)) := by
  have hulen : 0 < u.length := List.length_pos_iff.mpr hu
  have hw0_le : (w 0).val ≤ n - 1 := by have := (w 0).isLt; omega
  rw [mem_langLBound_iff, mem_langLBound_iff, mem_langL_iff, mem_langL_iff, consList_infOcc]
  have h0_eq : (consList u w 0).val = (u[0]'hulen).val := by rw [consList_lt u w hulen]
  have hsafe_iff : IsSafeSeq (consList u w) ↔
      IsSafeSeq w ∧ (w 0).val ≤ (u.getLast hu).val + 1 := by
    constructor
    · intro hs
      refine ⟨fun k => ?_, ?_⟩
      · have h := hs (u.length + k)
        have h1 : u.length ≤ u.length + k := Nat.le_add_right _ _
        have h2 : u.length ≤ u.length + k + 1 := by omega
        rw [consList_ge u w h1, consList_ge u w h2, Nat.add_sub_cancel_left,
          show u.length + k + 1 - u.length = k + 1 by omega] at h
        exact h
      · have h := hs (u.length - 1)
        have h1 : u.length - 1 < u.length := by omega
        have h2 : u.length ≤ u.length - 1 + 1 := by omega
        rw [consList_lt u w h1, consList_ge u w h2,
          show u.length - 1 + 1 - u.length = 0 by omega, ← List.getLast_eq_getElem hu] at h
        exact h
    · rintro ⟨hsw, hbd⟩ k
      by_cases hk1 : k + 1 < u.length
      · have hk0 : k < u.length := by omega
        rw [consList_lt u w hk0, consList_lt u w hk1]
        exact hgood.2 k hk1
      · by_cases hk0 : k < u.length
        · have hkeq : k + 1 = u.length := by omega
          rw [consList_lt u w hk0, consList_ge u w (by omega), hkeq, Nat.sub_self]
          have hlast : u[k]'hk0 = u.getLast hu := by
            rw [List.getLast_eq_getElem hu]; congr 1; omega
          rwa [hlast]
        · have hge0 : u.length ≤ k := Nat.le_of_not_lt hk0
          rw [consList_ge u w hge0, consList_ge u w (by omega),
            show k + 1 - u.length = (k - u.length) + 1 by omega]
          exact hsw (k - u.length)
  rw [hsafe_iff, h0_eq]
  have hfirst : (u[0]'hulen).val ≤ t := hgood.1 hulen
  constructor
  · rintro ⟨⟨⟨hsw, hbd⟩, hodd⟩, _⟩
    exact ⟨⟨hsw, hodd⟩, le_min hw0_le hbd⟩
  · rintro ⟨⟨hsw, hodd⟩, hmin⟩
    exact ⟨⟨⟨hsw, (le_min_iff.mp hmin).2⟩, hodd⟩, hfirst⟩

/-- The word `a :: 0^ω` belongs to `langLBound n t` iff `a.val ≤ t`. -/
public theorem single_zero_mem_langLBound_iff {n t : ℕ} (hn : 0 < n) (a : Fin n) :
    consList [a] (constSeq ⟨0, hn⟩) ∈ langLBound n t ↔ a.val ≤ t := by
  rw [mem_langLBound_iff, mem_langL_iff, consList_infOcc, constSeq_infOcc, Set.ncard_singleton]
  have hsafe : IsSafeSeq (consList [a] (constSeq ⟨0, hn⟩)) := by
    intro k
    rw [consList_ge [a] _ (by simp)]
    simp [constSeq_apply]
  have h0 : (consList [a] (constSeq ⟨0, hn⟩) 0).val = a.val := by
    rw [consList_lt [a] _ (by simp)]; rfl
  rw [h0]
  exact ⟨fun h => h.2, fun h => ⟨⟨hsafe, ⟨0, rfl⟩⟩, h⟩⟩

/-- `langLBound n t` uniquely determines `t < n`. -/
public theorem langLBound_inj {n t₁ t₂ : ℕ} (ht₁ : t₁ < n) (ht₂ : t₂ < n)
    (h : langLBound n t₁ = langLBound n t₂) : t₁ = t₂ := by
  have hn : 0 < n := by omega
  have h1 : t₁ ≤ t₂ := by
    have := (single_zero_mem_langLBound_iff hn ⟨t₁, ht₁⟩ (t := t₁)).mpr le_rfl
    rw [h] at this
    exact (single_zero_mem_langLBound_iff hn ⟨t₁, ht₁⟩ (t := t₂)).mp this
  have h2 : t₂ ≤ t₁ := by
    have := (single_zero_mem_langLBound_iff hn ⟨t₂, ht₂⟩ (t := t₂)).mpr le_rfl
    rw [← h] at this
    exact (single_zero_mem_langLBound_iff hn ⟨t₂, ht₂⟩ (t := t₁)).mp this
  exact le_antisymm h1 h2

/-- The finite set of states visited by `D` starting from `p` along a finite word `v`. -/
@[expose] public def visitedStates {State Symbol : Type*} [DecidableEq State]
    (D : DA State Symbol) (p : State) (v : List Symbol) : Finset State :=
  ((List.range v.length).map (fun i => D.mtr p (v.take i))).toFinset

/-- Membership characterization of `visitedStates`. -/
public theorem mem_visitedStates_iff {State Symbol : Type*} [DecidableEq State]
    (D : DA State Symbol) (p : State) (v : List Symbol) (s : State) :
    s ∈ visitedStates D p v ↔ ∃ i < v.length, D.mtr p (v.take i) = s := by
  simp [visitedStates]

/-- On `u v^ω` where `u` reaches `p` and `v` loops at `p`, `(D.run (u v^ω)).infOcc` equals
`↑(visitedStates D p v)`. -/
public theorem da_infOcc_eq_visitedStates {State Symbol : Type*} [DecidableEq State]
    (D : DA State Symbol) (u v : List Symbol) (hv : v ≠ [])
    (hloop : D.mtr (D.mtr D.start u) v = D.mtr D.start u) :
    (D.run (UpPair.mk u v hv).toOmegaSequence).infOcc =
      ↑(visitedStates D (D.mtr D.start u) v) := by
  set p := D.mtr D.start u
  set up := UpPair.mk u v hv
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  have hloop' : D.mtr D.start up.pre = D.mtr D.start (up.pre ++ up.per) := by
    rw [FLTS.mtr_append_eq]; exact hloop.symm
  have hrun_at : ∀ m i, i < v.length →
      D.run up.toOmegaSequence (u.length + m * v.length + i) = D.mtr p (v.take i) := fun m i hi =>
    da_run_toOmegaSequence_add D up hloop' m i (le_of_lt hi)
  ext s
  simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop, Finset.mem_coe,
    mem_visitedStates_iff]
  constructor
  · intro h
    obtain ⟨k, hk, hks⟩ := h u.length
    set d := k - u.length
    set m := d / v.length
    set i := d % v.length
    have hi : i < v.length := Nat.mod_lt d hvpos
    have hk_eq : k = u.length + m * v.length + i := by
      have hdiv := Nat.div_add_mod d v.length
      have hmul : v.length * m = m * v.length := Nat.mul_comm _ _
      dsimp only [d, m, i] at hdiv hmul ⊢
      omega
    refine ⟨i, hi, ?_⟩
    rw [← hrun_at m i hi, ← hk_eq]
    exact hks
  · rintro ⟨i, hi, rfl⟩ N
    refine ⟨u.length + N * v.length + i, ?_, hrun_at N i hi⟩
    have : N ≤ N * v.length := Nat.le_mul_of_pos_right N hvpos
    omega

/-- Decomposition of `visitedStates` along a concatenated word. -/
public theorem visitedStates_append {State Symbol : Type*} [DecidableEq State]
    (D : DA State Symbol) (p : State) (v₁ v₂ : List Symbol) :
    visitedStates D p (v₁ ++ v₂) =
      visitedStates D p v₁ ∪ visitedStates D (D.mtr p v₁) v₂ := by
  ext s
  simp only [Finset.mem_union, mem_visitedStates_iff, List.length_append]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h1 : i < v₁.length
    · left; refine ⟨i, h1, ?_⟩; rw [List.take_append_of_le_length (le_of_lt h1)]
    · right
      refine ⟨i - v₁.length, by omega, ?_⟩
      rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt h1), FLTS.mtr_append_eq]
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨i, by omega, ?_⟩
      rw [List.take_append_of_le_length (le_of_lt hi)]
    · refine ⟨v₁.length + j, by omega, ?_⟩
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right v₁.length j),
        Nat.add_sub_cancel_left, FLTS.mtr_append_eq]

/-- Rotation invariance of `visitedStates` on a cycle. -/
public theorem visitedStates_rotate {State Symbol : Type*} [DecidableEq State]
    (D : DA State Symbol) (p : State) (l r : List Symbol)
    (hloop : D.mtr p (l ++ r) = p) :
    visitedStates D (D.mtr p l) (r ++ l) = visitedStates D p (l ++ r) := by
  rw [visitedStates_append, visitedStates_append, Finset.union_comm, ← FLTS.mtr_append_eq, hloop]

/-- If `v` loops at `p = D.mtr D.start u` in an automaton recognizing `langLBound n t`, and
`GoodWord t (u ++ v)` holds, then `u v^ω` is safe and starts with a letter `≤ t`. -/
public theorem upPair_safe_of_loop {State : Type*} {n t : ℕ} (ht : t < n)
    (D : DA State (Fin n)) (Acc : Set State → Prop)
    (hrec : ∀ w, Acc (D.run w).infOcc ↔ w ∈ langLBound n t)
    (u v : List (Fin n)) (hv : v ≠ []) (hgood : GoodWord t (u ++ v))
    (hloop : D.mtr (D.mtr D.start u) v = D.mtr D.start u) :
    IsSafeSeq (UpPair.mk u v hv).toOmegaSequence ∧
      ((UpPair.mk u v hv).toOmegaSequence 0).val ≤ t := by
  have hn : 0 < n := by omega
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  have hwrap : (v[0]'hvpos).val ≤ (v.getLast hv).val + 1 := by
    set p := D.mtr D.start u
    have huv_ne : u ++ v ≠ [] := by intro h; exact hv (List.append_eq_nil_iff.mp h).2
    have hlast_eq : (u ++ v).getLast huv_ne = v.getLast hv :=
      getLast_append_right_eq u v hv huv_ne
    set tp := min (n - 1) ((v.getLast hv).val + 1)
    have hres_uv : ∀ w, Acc (({ D with start := p }).run w).infOcc ↔ w ∈ langLBound n tp := by
      intro w
      have h1 : p = D.mtr D.start (u ++ v) := by rw [FLTS.mtr_append_eq]; exact hloop.symm
      rw [h1, ← da_infOcc_consList, hrec, consList_mem_langLBound_iff huv_ne hgood, hlast_eq]
    set w0 := consList v (constSeq ⟨0, hn⟩)
    have huw0 : consList u w0 ∈ langLBound n t := by
      rw [show consList u w0 = consList (u ++ v) (constSeq ⟨0, hn⟩) from consList_append u v _,
        consList_mem_langLBound_iff huv_ne hgood, hlast_eq]
      have h0m := (single_zero_mem_langLBound_iff hn (⟨0, hn⟩ : Fin n) (t := tp)).mpr
        (Nat.zero_le tp)
      rwa [consList_constSeq] at h0m
    have hw0_mem : w0 ∈ langLBound n tp := (hres_uv w0).mp (by
      rw [← da_infOcc_consList, hrec]; exact huw0)
    have hw0_0 : (w0 0).val = (v[0]'hvpos).val := by rw [consList_lt v _ hvpos]
    exact le_trans (hw0_0 ▸ hw0_mem.2) (min_le_right _ _)
  set up := UpPair.mk u v hv
  have h0_bound : (up.toOmegaSequence 0).val ≤ t := by
    by_cases hu0 : 0 < u.length
    · rw [UpPair.toOmegaSequence_lt up hu0]
      have := hgood.1 (by simp only [List.length_append]; omega)
      rwa [List.getElem_append_left hu0] at this
    · have hunil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hle0 : up.pre.length ≤ 0 := by simp [up, hunil]
      rw [UpPair.toOmegaSequence_ge up hle0]
      simp only [up, hunil, List.length_nil, Nat.sub_zero, Nat.zero_mod]
      have := hgood.1 (by simp only [hunil, List.nil_append]; exact hvpos)
      simpa [hunil] using this
  refine ⟨fun k => ?_, h0_bound⟩
  by_cases hk1 : k + 1 < u.length + v.length
  · have hget_lt : ∀ j (hj : j < u.length + v.length),
        up.toOmegaSequence j = (u ++ v)[j]'(by simp only [List.length_append]; exact hj) := by
      intro j hj
      by_cases hj1 : j < u.length
      · rw [UpPair.toOmegaSequence_lt up hj1, List.getElem_append_left hj1]
      · have hge : up.pre.length ≤ j := Nat.le_of_not_lt hj1
        rw [UpPair.toOmegaSequence_ge up hge, List.getElem_append_right hge]
        congr 1
        have hlt_per : j - up.pre.length < up.per.length := by simp only [up]; omega
        exact Nat.mod_eq_of_lt hlt_per
    rw [hget_lt k (by omega), hget_lt (k + 1) hk1]
    exact hgood.2 k (by simp only [List.length_append]; exact hk1)
  · have hk_ge : up.pre.length ≤ k := by simp only [up]; omega
    rw [UpPair.toOmegaSequence_ge up hk_ge, UpPair.toOmegaSequence_ge up (by omega)]
    set r := (k - u.length) % v.length
    have hr : r < v.length := Nat.mod_lt _ hvpos
    have hr1 : (k + 1 - u.length) % v.length = (r + 1) % v.length := by
      rw [show k + 1 - u.length = (k - u.length) + 1 by simp only [up] at hk_ge; omega]
      dsimp only [r]
      rw [Nat.add_mod (k - u.length) 1, Nat.add_mod ((k - u.length) % v.length) 1, Nat.mod_mod]
    have hget1 : v[(k + 1 - u.length) % v.length]'(Nat.mod_lt _ hvpos) =
        v[(r + 1) % v.length]'(Nat.mod_lt _ hvpos) := by congr 1
    change (v[(k + 1 - u.length) % v.length]'(Nat.mod_lt _ hvpos)).val ≤ (v[r]'hr).val + 1
    rw [hget1]
    by_cases hr_last : r + 1 < v.length
    · have hmod : (r + 1) % v.length = r + 1 := Nat.mod_eq_of_lt hr_last
      have hget2 : v[(r + 1) % v.length]'(Nat.mod_lt _ hvpos) = v[r + 1]'hr_last := by congr 1
      rw [hget2]
      have hst := hgood.2 (u.length + r) (by simp; omega)
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hst
      have h1 : u.length + r + 1 - u.length = r + 1 := by omega
      have h2 : u.length + r - u.length = r := by omega
      simpa [h1, h2] using hst
    · have hreq : r + 1 = v.length := by omega
      have hmod : (r + 1) % v.length = 0 := by rw [hreq, Nat.mod_self]
      have hget2 : v[(r + 1) % v.length]'(Nat.mod_lt _ hvpos) = v[0]'hvpos := by congr 1
      have hlast : v[r]'hr = v.getLast hv := by
        rw [List.getLast_eq_getElem hv]; congr 1; omega
      rw [hget2, hlast]
      exact hwrap

/-- Unified cycle-induction invariant at alphabet size `n` and visited-state lower bound `K`. -/
@[expose] public def HasCycleBound {State : Type*} [DecidableEq State]
    (Acc : Set State → Prop) (n K : ℕ) : Prop :=
  ∀ (D : DA State (Fin n)) (t : ℕ), t < n →
    (∀ w, Acc (D.run w).infOcc ↔ w ∈ langLBound n t) →
    ∃ u v : List (Fin n), v ≠ [] ∧ GoodWord t (u ++ v) ∧
      (∀ a : Fin n, a ∈ v) ∧
      D.mtr (D.mtr D.start u) v = D.mtr D.start u ∧
      K ≤ (visitedStates D (D.mtr D.start u) v).card

end

end Papers.arxiv_1612_08154
