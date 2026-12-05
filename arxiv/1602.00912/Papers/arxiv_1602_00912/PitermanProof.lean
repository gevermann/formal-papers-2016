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

public import Papers.arxiv_1602_00912.PitermanDet

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Finset.Max

/-!
# Soundness and Completeness of Piterman (2006) Determinization

Proves two-way acceptance equivalence (`piterman_accepts_iff`) between an `m`-state
nondeterministic Büchi automaton `B` and its Piterman–Safra deterministic parity automaton
(`PitermanDet.lean`), together with the complemented max-parity form
`piterman_not_accepts_iff_maxParity` used in the finite ATA non-emptiness parity game.

## Main results

- `piterman_accepts_iff`: `B.Accepts w ↔ pitermanMinAccepts B w`.
- `piterman_not_accepts_iff_maxParity`: `¬ B.Accepts w ↔ seq ∈ MaxParityWin χ` for any infinite
  play whose priority stream matches `pitermanCompMaxPrio B w`.
-/

public section

namespace Papers.arxiv_1602_00912

open Cslib Filter

/-! ### Part 1: Priority & Compaction Specification Lemmas -/

private theorem exists_min_infOcc_of_le {M : ℕ} (p : ℕ → ℕ) (hp : ∀ t, p t ≤ M) :
    ∃ c, c ≤ M ∧ (∃ᶠ t in atTop, p t = c) ∧ (∀ᶠ t in atTop, c ≤ p t) := by
  have hex : ∃ c, ∃ᶠ t in atTop, p t = c := by
    by_contra hall
    push Not at hall
    have hfin : ∀ i ≤ M, ∃ N, ∀ t ≥ N, p t ≠ i := fun i _ =>
      Filter.eventually_atTop.mp (by simpa [Filter.not_frequently] using hall i)
    choose N hN using hfin
    let K := (List.range (M + 1)).foldl (fun acc i => max acc (if hi : i ≤ M then N i hi else 0)) 0
    have hK : ∀ i (hi : i ≤ M), N i hi ≤ K := by
      have hf : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl (fun acc i =>
          max acc (if hi : i ≤ M then N i hi else 0)) init ∧
          ∀ i ∈ l, ∀ (hi : i ≤ M), N i hi ≤ l.foldl (fun acc i =>
            max acc (if hi : i ≤ M then N i hi else 0)) init := by
        intro l
        induction l with
        | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
        | cons a tl ih =>
          intro init; simp only [List.foldl_cons]
          have hs := ih (max init (if ha : a ≤ M then N a ha else 0))
          refine ⟨(le_max_left _ _).trans hs.1, fun i hm hi => ?_⟩
          simp only [List.mem_cons] at hm
          rcases hm with rfl | htl
          · exact (by simp [hi] : N i hi ≤ max init (if hi : i ≤ M then N i hi else 0)).trans hs.1
          · exact hs.2 i htl hi
      intro i hi
      exact (hf (List.range (M + 1)) 0).2 i (List.mem_range.mpr (by omega)) hi
    exact hN (p K) (hp K) K (hK (p K) (hp K)) rfl
  classical
  let c := Nat.find hex
  have hc_freq : ∃ᶠ t in atTop, p t = c := Nat.find_spec hex
  have hc_le : c ≤ M := by obtain ⟨t, ht⟩ := hc_freq.exists; rw [← ht]; exact hp t
  have hc_ev : ∀ᶠ t in atTop, c ≤ p t := by
    have hlt : ∀ i < c, ∀ᶠ t in atTop, p t ≠ i := fun i hi => by
      simpa [Filter.not_frequently] using Nat.find_min hex hi
    have hbound : ∀ k ≤ c, ∀ᶠ t in atTop, k ≤ p t := by
      intro k hk
      induction k with
      | zero => exact Filter.Eventually.of_forall fun _ => Nat.zero_le _
      | succ k ih =>
        refine ((ih (by omega)).and (hlt k (by omega))).mono fun t ht => ?_
        omega
    exact hbound c le_rfl
  exact ⟨c, hc_le, hc_freq, hc_ev⟩

private theorem pitermanE_spec {m : ℕ} {α : Type*} (B : NBA m α) (T : PTree m) (a : α) :
    (pitermanE B T a < m →
      ∃ _ : pitermanE B T a < T.size, ∃ h2 : pitermanE B T a < 2 * m,
        isAlive B T a ⟨pitermanE B T a, h2⟩ = true ∧
        isGreen B T a ⟨pitermanE B T a, h2⟩ = true) ∧
    (∀ u < T.size, ∀ hu : u < 2 * m,
      isAlive B T a ⟨u, hu⟩ = true → isGreen B T a ⟨u, hu⟩ = true → pitermanE B T a ≤ u) := by
  rw [pitermanE_eq_find]
  have hsz := T.hsize
  cases hf : (List.range T.size).find? fun u =>
      if hu : u < 2 * m then isAlive B T a ⟨u, hu⟩ && isGreen B T a ⟨u, hu⟩ else false with
  | none =>
    simp only [Option.getD_none]
    refine ⟨fun h => by omega, fun u hu hu2 ha hg => ?_⟩
    have hnone := List.find?_eq_none.mp hf u (List.mem_range.mpr hu)
    simp [hu2, ha, hg] at hnone
  | some e =>
    simp only [Option.getD_some]
    have hmem : e < T.size := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hsat := List.find?_some hf
    have he2 : e < 2 * m := by omega
    simp only [he2, ↓reduceDIte, Bool.and_eq_true] at hsat
    refine ⟨fun _ => ⟨hmem, he2, hsat.1, hsat.2⟩, fun u hu hu2 ha hg => ?_⟩
    by_contra hgt
    obtain ⟨_, l₁, l₂, heq, hnone⟩ := List.find?_eq_some_iff_append.mp hf
    have hl1 : l₁.length = e := by
      have : (List.range T.size)[l₁.length]'(by rw [heq]; simp) = e := by simp [heq]
      simpa using this
    have humem : u ∈ l₁ := by
      have hlt : u < l₁.length := by omega
      have hget : (List.range T.size)[u]'(by simp; omega) = l₁[u]'hlt := by
        simp only [heq, List.getElem_append_left hlt]
      simp only [List.getElem_range] at hget
      rw [hget]; exact List.getElem_mem hlt
    have := hnone u humem
    simp [hu2, ha, hg] at this

private theorem pitermanF_spec {m : ℕ} {α : Type*} (B : NBA m α) (T : PTree m) (a : α) :
    (pitermanF B T a < m →
      ∃ _ : pitermanF B T a < T.size, ∃ h2 : pitermanF B T a < 2 * m,
        isAlive B T a ⟨pitermanF B T a, h2⟩ = false) ∧
    (∀ u < T.size, ∀ hu : u < 2 * m,
      isAlive B T a ⟨u, hu⟩ = false → pitermanF B T a ≤ u) := by
  rw [pitermanF_eq_find]
  have hsz := T.hsize
  cases hf : (List.range T.size).find? fun u =>
      if hu : u < 2 * m then !(isAlive B T a ⟨u, hu⟩) else false with
  | none =>
    simp only [Option.getD_none]
    refine ⟨fun h => by omega, fun u hu hu2 hna => ?_⟩
    have hnone := List.find?_eq_none.mp hf u (List.mem_range.mpr hu)
    simp [hu2, hna] at hnone
  | some f =>
    simp only [Option.getD_some]
    have hmem : f < T.size := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hsat := List.find?_some hf
    have hf2 : f < 2 * m := by omega
    simp only [hf2, ↓reduceDIte, Bool.not_eq_true'] at hsat
    refine ⟨fun _ => ⟨hmem, hf2, hsat⟩, fun u hu hu2 hna => ?_⟩
    by_contra hgt
    obtain ⟨_, l₁, l₂, heq, hnone⟩ := List.find?_eq_some_iff_append.mp hf
    have hl1 : l₁.length = f := by
      have : (List.range T.size)[l₁.length]'(by rw [heq]; simp) = f := by simp [heq]
      simpa using this
    have humem : u ∈ l₁ := by
      have hlt : u < l₁.length := by omega
      have hget : (List.range T.size)[u]'(by simp; omega) = l₁[u]'hlt := by
        simp only [heq, List.getElem_append_left hlt]
      simp only [List.getElem_range] at hget
      rw [hget]; exact List.getElem_mem hlt
    have := hnone u humem
    simp [hu2, hna] at this

private theorem survivingNodes_prefix_eq {m : ℕ} {α : Type*} (B : NBA m α) (T : PTree m) (a : α)
    {k : ℕ} (hk : k ≤ T.size)
    (halive : ∀ u < k, ∀ hu : u < 2 * m, isAlive B T a ⟨u, hu⟩ = true) :
    k ≤ (survivingNodes B T a).length ∧
    ∀ u (_hu : u < k) (hu' : u < (survivingNodes B T a).length),
      ((survivingNodes B T a)[u]'hu').1 = u := by
  have hlen := T.hsize
  have hsub : ∀ u (_hu : u ≤ k),
      ∃ l₂, survivingNodes B T a =
        ((List.range u).pmap (fun x hx => (⟨x, hx⟩ : Fin (2 * m))) (fun x hx => by
          have := List.mem_range.mp hx; omega)) ++ l₂ := by
    intro u
    induction u with
    | zero => intro _; exact ⟨survivingNodes B T a, by simp⟩
    | succ u ih =>
      intro huk
      obtain ⟨l₂, hl2⟩ := ih (by omega)
      have hu2 : u < 2 * m := by omega
      have hmem : (⟨u, hu2⟩ : Fin (2 * m)) ∈ survivingNodes B T a :=
        List.mem_filter.mpr ⟨List.mem_finRange _, halive u (by omega) hu2⟩
      rw [hl2, List.mem_append] at hmem
      rcases hmem with hleft | hright
      · simp only [List.mem_pmap, List.mem_range, Fin.ext_iff] at hleft
        obtain ⟨x, hx, hxu⟩ := hleft; omega
      · cases l₂ with
        | nil => simp at hright
        | cons x xs =>
          have hxu : x = ⟨u, hu2⟩ := by
            by_contra hne
            have hpw := survivingNodes_pairwise B T a
            rw [hl2, List.pairwise_append] at hpw
            have hx_ge : u ≤ x.1 := by
              by_contra hlt
              push Not at hlt
              have hx_mem : x ∈ (List.range u).pmap (fun y hy => (⟨y, hy⟩ : Fin (2 * m)))
                  (fun y hy => by have := List.mem_range.mp hy; omega) := by
                simp only [List.mem_pmap, List.mem_range]
                exact ⟨x.1, by omega, Fin.ext rfl⟩
              have := hpw.2.2 x hx_mem x (by simp)
              omega
            simp only [List.mem_cons] at hright
            rcases hright with rfl | hxs
            · exact hne rfl
            · have := (List.pairwise_cons.mp hpw.2.1).1 ⟨u, hu2⟩ hxs
              dsimp only at this; omega
          subst hxu
          refine ⟨xs, ?_⟩
          simp only [hl2, List.range_succ, List.pmap_append, List.pmap_cons, List.pmap_nil,
            List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨l₂, hl2⟩ := hsub k le_rfl
  refine ⟨by rw [hl2]; simp, fun u hu hu' => ?_⟩
  have hlt1 : u < ((List.range k).pmap (fun x hx => (⟨x, hx⟩ : Fin (2 * m))) (fun x hx => by
      have := List.mem_range.mp hx; omega)).length := by simp [hu]
  have hget : (survivingNodes B T a)[u]'hu' =
      ((List.range k).pmap (fun x hx => (⟨x, hx⟩ : Fin (2 * m))) (fun x hx => by
        have := List.mem_range.mp hx; omega))[u]'hlt1 := by
    simp only [hl2, List.getElem_append_left hlt1]
  rw [hget]; simp

private theorem survIdx_le_self {m : ℕ} {α : Type*} (B : NBA m α) (T : PTree m) (a : α)
    {w : Fin (2 * m)} {idx : Fin m} (h : survIdx B T a w = some idx) : idx.1 ≤ w.1 := by
  rw [survIdx_eq_idxOf] at h
  cases hf : (survivingNodes B T a).idxOf? w with
  | none => rw [hf] at h; cases h
  | some i =>
    rw [hf] at h; dsimp only at h
    split_ifs at h with him; simp only [Option.some.injEq] at h; subst h
    obtain ⟨hlt, hget, _⟩ := List.idxOf?_eq_some_iff.mp hf
    have hpw := survivingNodes_pairwise B T a
    have hmono : ∀ j (hj : j < (survivingNodes B T a).length),
        j ≤ ((survivingNodes B T a)[j]'hj).1 := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ihj =>
        intro hj
        have h1 := ihj (by omega)
        have h2 := List.pairwise_iff_getElem.mp hpw j (j + 1) (by omega) hj (by omega)
        omega
    simpa [hget] using hmono i hlt

private theorem survIdx_lt_self_of_dead {m : ℕ} {α : Type*} (B : NBA m α) (T : PTree m) (a : α)
    {f w : Fin (2 * m)} {idx : Fin m}
    (hf : isAlive B T a f = false) (hlt : f.1 < w.1) (h : survIdx B T a w = some idx) :
    idx.1 < w.1 := by
  rw [survIdx_eq_idxOf] at h
  cases hidx : (survivingNodes B T a).idxOf? w with
  | none => rw [hidx] at h; cases h
  | some i =>
    rw [hidx] at h; dsimp only at h
    split_ifs at h with him; simp only [Option.some.injEq] at h; subst h
    obtain ⟨hi_len, hi_get, _⟩ := List.idxOf?_eq_some_iff.mp hidx
    have hpw := survivingNodes_pairwise B T a
    have hstrict : ∀ j (hj : j ≤ i),
        ((survivingNodes B T a)[j]'(by omega)).1 < f.1 →
        j ≤ ((survivingNodes B T a)[j]'(by omega)).1 := by
      intro j
      induction j with
      | zero => intro _ _; exact Nat.zero_le _
      | succ j ihj =>
        intro hj _
        have h2 := List.pairwise_iff_getElem.mp hpw j (j + 1) (by omega) (by omega) (by omega)
        have h1 := ihj (by omega) (by omega)
        omega
    have hafter : ∀ j (hj : j ≤ i),
        f.1 < ((survivingNodes B T a)[j]'(by omega)).1 →
        j + 1 ≤ ((survivingNodes B T a)[j]'(by omega)).1 := by
      intro j
      induction j with
      | zero => intro _ hgt; omega
      | succ j ihj =>
        intro hj hgt
        have h2 := List.pairwise_iff_getElem.mp hpw j (j + 1) (by omega) (by omega) (by omega)
        have hne : ((survivingNodes B T a)[j]'(by omega)) ≠ f := fun heq => by
          have ha := (List.mem_filter.mp (List.getElem_mem
            (show j < (survivingNodes B T a).length by omega))).2
          rw [heq, hf] at ha; cases ha
        rcases lt_or_gt_of_ne (fun heq => hne (Fin.ext heq)) with hlt' | hgt'
        · have h1 := hstrict j (by omega) hlt'
          omega
        · have h1 := ihj (by omega) hgt'
          omega
    have := hafter i le_rfl (by simpa [hi_get] using hlt)
    rw [hi_get] at this; dsimp only; omega

/-! ### Part 2: Soundness (Piterman Accepts ⇒ `B` Accepts) -/

private theorem piterman_sound {m : ℕ} {α : Type*} (B : NBA m α) (w : ℕ → α)
    (hacc : pitermanMinAccepts B w) : B.Accepts w := by
  classical
  obtain ⟨c, ⟨v', hc_eq⟩, hfreq, hev⟩ := hacc
  have hc_pos : 1 ≤ c := by
    obtain ⟨t, ht⟩ := hfreq.exists; rw [← ht]; exact (pitermanMinPrio_bounds B _ _).1
  have hc_le : c ≤ 2 * m + 1 := by
    obtain ⟨t, ht⟩ := hfreq.exists; rw [← ht]; exact (pitermanMinPrio_bounds B _ _).2
  have hv'_pos : 1 ≤ v' := by omega
  let v := v' - 1
  have hc_v : c = 2 * v + 2 := by omega
  have hvm : v < m := by omega
  let vf : Fin m := ⟨v, hvm⟩
  let vf2 : Fin (2 * m) := ⟨v, by omega⟩
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨t₁, ht₁_ge, ht₁_eq⟩ := (Filter.frequently_atTop.mp hfreq) t₀
  have hgreen_at : ∀ t, pitermanPrio B w t = 2 * v + 2 →
      v < (pitermanRun B w t).size ∧
      (∀ u ≤ v, ∀ hu : u < 2 * m, isAlive B (pitermanRun B w t) (w t) ⟨u, hu⟩ = true) ∧
      isGreen B (pitermanRun B w t) (w t) vf2 = true := by
    intro t ht
    rw [pitermanPrio_eq, pitermanMinPrio_eq] at ht
    split_ifs at ht with hsz0
    · omega
    · have hf_gt : v < pitermanF B (pitermanRun B w t) (w t) := by omega
      have he_eq : pitermanE B (pitermanRun B w t) (w t) = v := by omega
      obtain ⟨hv_sz, _, _, hg⟩ := (pitermanE_spec B (pitermanRun B w t) (w t)).1 (by omega)
      simp only [he_eq] at hv_sz hg
      refine ⟨hv_sz, fun u hu hu2 => ?_, hg⟩
      by_contra hna
      have hna' : isAlive B (pitermanRun B w t) (w t) ⟨u, hu2⟩ = false := by
        cases h : isAlive B (pitermanRun B w t) (w t) ⟨u, hu2⟩ <;> simp_all
      have := (pitermanF_spec B (pitermanRun B w t) (w t)).2 u (by omega) hu2 hna'
      omega
  have hpersist : ∀ t ≥ t₁,
      v < (pitermanRun B w t).size ∧
      (∀ u ≤ v, ∀ hu : u < 2 * m, isAlive B (pitermanRun B w t) (w t) ⟨u, hu⟩ = true) ∧
      (pitermanRun B w (t + 1)).label vf = mergeLabel B (pitermanRun B w t) (w t) vf2 := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      obtain ⟨hv_sz, hal, _⟩ := hgreen_at t₁ (ht₁_eq.trans hc_v)
      have hpref := survivingNodes_prefix_eq B (pitermanRun B w t₁) (w t₁) (k := v + 1) (by omega)
        (fun u hu hu2 => hal u (by omega) hu2)
      refine ⟨hv_sz, hal, ?_⟩
      change (pitermanNext B (pitermanRun B w t₁) (w t₁)).label vf = _
      rw [pitermanNext_label]
      have hv_lt : vf.1 < (survivingNodes B (pitermanRun B w t₁) (w t₁)).length := by
        dsimp only [vf]; omega
      simp only [hv_lt, ↓reduceDIte]
      congr 1; apply Fin.ext; exact hpref.2 v (by omega) hv_lt
    | succ d ih =>
      obtain ⟨hv_prev, hal_prev, _⟩ := ih (by omega)
      have hpref_prev := survivingNodes_prefix_eq B (pitermanRun B w (t₁ + d)) (w (t₁ + d))
        (k := v + 1) (by omega) (fun u hu hu2 => hal_prev u (by omega) hu2)
      have hv_sz : v < (pitermanRun B w (t₁ + d + 1)).size := by
        change v < (survivingNodes B (pitermanRun B w (t₁ + d)) (w (t₁ + d))).length; omega
      have hge := ht₀ (t₁ + d + 1) (by omega)
      rw [hc_v] at hge
      have hal : ∀ u ≤ v, ∀ hu : u < 2 * m,
          isAlive B (pitermanRun B w (t₁ + d + 1)) (w (t₁ + d + 1)) ⟨u, hu⟩ = true := by
        intro u hu hu2
        by_contra hna
        have hna' : isAlive B (pitermanRun B w (t₁ + d + 1)) (w (t₁ + d + 1)) ⟨u, hu2⟩ = false := by
          cases h : isAlive B (pitermanRun B w (t₁ + d + 1)) (w (t₁ + d + 1)) ⟨u, hu2⟩ <;> simp_all
        have hf_le := (pitermanF_spec B (pitermanRun B w (t₁ + d + 1)) (w (t₁ + d + 1))).2 u
          (by omega) hu2 hna'
        rw [pitermanPrio_eq, pitermanMinPrio_eq] at hge
        split_ifs at hge <;> omega
      have hpref := survivingNodes_prefix_eq B (pitermanRun B w (t₁ + d + 1)) (w (t₁ + d + 1))
        (k := v + 1) (by omega) (fun u hu hu2 => hal u (by omega) hu2)
      refine ⟨hv_sz, hal, ?_⟩
      change (pitermanNext B (pitermanRun B w (t₁ + d + 1)) (w (t₁ + d + 1))).label vf = _
      rw [pitermanNext_label]
      have hv_lt : vf.1 < (survivingNodes B (pitermanRun B w (t₁ + d + 1)) (w (t₁ + d +
        1))).length := by dsimp only [vf]; omega
      simp only [hv_lt, ↓reduceDIte]
      congr 1; apply Fin.ext; exact hpref.2 v (by omega) hv_lt
  let HasSeg (a b : ℕ) (qa qb : Fin m) : Prop :=
    ∃ σ : ℕ → Fin m, σ a = qa ∧ σ b = qb ∧ ∀ t, a ≤ t → t < b → σ (t + 1) ∈ B.trans (σ t) (w t)
  let HasAccSeg (a b : ℕ) (qa qb : Fin m) : Prop :=
    ∃ σ : ℕ → Fin m, σ a = qa ∧ σ b = qb ∧
      (∀ t, a ≤ t → t < b → σ (t + 1) ∈ B.trans (σ t) (w t)) ∧
      (∃ t, a < t ∧ t ≤ b ∧ σ t ∈ B.acc)
  have hreach_init : ∀ t (u : Fin m) (q : Fin m),
      q ∈ (pitermanRun B w t).label u → ∃ q₀ ∈ B.init, HasSeg 0 t q₀ q := by
    intro t
    induction t with
    | zero =>
      intro u q hq
      change q ∈ (PTree.ofInit B.init).label u at hq
      rw [PTree.ofInit_label] at hq
      split_ifs at hq with hI
      · exact ⟨q, hq, fun _ => q, rfl, rfl, fun _ _ h => by omega⟩
      · simp at hq
    | succ t ih =>
      intro u q hq
      change q ∈ (pitermanNext B (pitermanRun B w t) (w t)).label u at hq
      rw [pitermanNext_label] at hq
      split_ifs at hq with hu
      · have hraw := mergeLabel_subset_raw B (pitermanRun B w t) (w t) _ hq
        rw [rawLabel_eq] at hraw
        split_ifs at hraw with h1 h2
        · obtain ⟨q', hq', htr⟩ := Finset.mem_biUnion.mp hraw
          obtain ⟨q₀, hq₀, σ, hσ0, hσt, hσstep⟩ := ih ⟨_, _⟩ q' hq'
          refine ⟨q₀, hq₀, fun k => if k ≤ t then σ k else q, by simp [hσ0], by simp,
            fun k _ hk => ?_⟩
          by_cases hkt : k = t
          · subst hkt; simp [hσt, htr]
          · simp only [show k ≤ t by omega, show k + 1 ≤ t by omega, ↓reduceIte]
            exact hσstep k (Nat.zero_le _) (by omega)
        · obtain ⟨q', hq', htr⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hraw).1
          obtain ⟨q₀, hq₀, σ, hσ0, hσt, hσstep⟩ := ih ⟨_, _⟩ q' hq'
          refine ⟨q₀, hq₀, fun k => if k ≤ t then σ k else q, by simp [hσ0], by simp,
            fun k _ hk => ?_⟩
          by_cases hkt : k = t
          · subst hkt; simp [hσt, htr]
          · simp only [show k ≤ t by omega, show k + 1 ≤ t by omega, ↓reduceIte]
            exact hσstep k (Nat.zero_le _) (by omega)
        · simp at hraw
      · simp at hq
  have hbridge : ∀ ta tb, t₁ ≤ ta → ta < tb →
      pitermanPrio B w ta = 2 * v + 2 → pitermanPrio B w tb = 2 * v + 2 →
      ∀ q' ∈ (pitermanRun B w (tb + 1)).label vf,
        ∃ q ∈ (pitermanRun B w (ta + 1)).label vf, HasAccSeg (ta + 1) (tb + 1) q q' := by
    intro ta tb hta htab hga hgb
    have hnochild : ∀ u : Fin m, (pitermanRun B w (ta + 1)).parent u ≠ some vf := by
      intro u hu
      change (pitermanNext B (pitermanRun B w ta) (w ta)).parent u = some vf at hu
      rw [pitermanNext_parent] at hu
      split_ifs at hu with hult
      · cases hp : rawParent (pitermanRun B w ta)
            ((survivingNodes B (pitermanRun B w ta) (w ta))[u.1]'hult) with
        | none => rw [hp] at hu; cases hu
        | some p =>
          rw [hp] at hu; dsimp only at hu
          have hau := (List.mem_filter.mp (List.getElem_mem hult)).2
          have ⟨hap, hngp⟩ := isAlive_parent B (pitermanRun B w ta) (w ta) hau hp
          obtain ⟨hv_a, hal_a, hga_v⟩ := hgreen_at ta hga
          have hpref := survivingNodes_prefix_eq B (pitermanRun B w ta) (w ta) (k := v + 1)
            (by omega) (fun x hx hx2 => hal_a x (by omega) hx2)
          obtain ⟨idx, hidx, hlt_idx, hget_idx⟩ := survIdx_spec B (pitermanRun B w ta) (w ta) hap
          rw [hidx, Option.some.injEq] at hu; subst hu
          have hp_eq : p = vf2 := by
            apply Fin.ext; rw [← hget_idx]; exact hpref.2 v (by omega) hlt_idx
          rw [hp_eq, hga_v] at hngp; cases hngp
    have hinv : ∀ d, ta + 1 + d ≤ tb →
        (∀ q ∈ (pitermanRun B w (ta + 1 + d)).label vf,
          ∃ q₀ ∈ (pitermanRun B w (ta + 1)).label vf, HasSeg (ta + 1) (ta + 1 + d) q₀ q) ∧
        (∀ c : Fin m, (pitermanRun B w (ta + 1 + d)).parent c = some vf →
          ∀ q ∈ (pitermanRun B w (ta + 1 + d)).label c,
            ∃ q₀ ∈ (pitermanRun B w (ta + 1)).label vf, HasAccSeg (ta + 1) (ta + 1 + d) q₀ q) := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨fun q hq => ⟨q, hq, fun _ => q, rfl, rfl, fun _ _ h => by omega⟩,
          fun c hc => absurd hc (hnochild c)⟩
      | succ d ih =>
        intro hdle
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        let t := ta + 1 + d
        obtain ⟨hv_sz, hal_t, hlab_t⟩ := hpersist t (by omega)
        have hpref := survivingNodes_prefix_eq B (pitermanRun B w t) (w t) (k := v + 1)
          (by omega) (fun u hu hu2 => hal_t u (by omega) hu2)
        constructor
        · intro q hq
          have hq' : q ∈ mergeLabel B (pitermanRun B w t) (w t) vf2 := by
            rw [show ta + 1 + (d + 1) = t + 1 by omega, hlab_t] at hq; exact hq
          have hraw := mergeLabel_subset_raw B (pitermanRun B w t) (w t) vf2 hq'
          rw [rawLabel_eq] at hraw
          simp only [vf2, hv_sz, ↓reduceDIte] at hraw
          obtain ⟨q', hq', htr⟩ := Finset.mem_biUnion.mp hraw
          obtain ⟨q₀, hq₀, σ, hσa, hσt, hσstep⟩ := ih1 q' hq'
          refine ⟨q₀, hq₀, fun k => if k ≤ t then σ k else q, by simp [t, hσa], by simp [t],
            fun k hka hkt => ?_⟩
          by_cases hke : k = t
          · rw [hke]; simp only [le_refl, ↓reduceIte, show ¬ (t + 1 ≤ t) by omega]
            change q ∈ B.trans (σ (ta + 1 + d)) (w t); rw [hσt]; exact htr
          · simp only [show k ≤ t by omega, show k + 1 ≤ t by omega, ↓reduceIte]
            exact hσstep k hka (by omega)
        · intro c hc q hq
          change (pitermanNext B (pitermanRun B w t) (w t)).parent c = some vf at hc
          change q ∈ (pitermanNext B (pitermanRun B w t) (w t)).label c at hq
          rw [pitermanNext_parent] at hc; rw [pitermanNext_label] at hq
          split_ifs at hc hq with hclt
          cases hp : rawParent (pitermanRun B w t)
                ((survivingNodes B (pitermanRun B w t) (w t))[c.1]'hclt) with
          | none => rw [hp] at hc; cases hc
          | some p =>
            rw [hp] at hc; dsimp only at hc
            have hac := (List.mem_filter.mp (List.getElem_mem hclt)).2
            have hap := (isAlive_parent B (pitermanRun B w t) (w t) hac hp).1
            obtain ⟨idx, hidx, hlt_idx, hget_idx⟩ := survIdx_spec B (pitermanRun B w t) (w t) hap
            rw [hidx, Option.some.injEq] at hc; subst hc
            have hp_eq : p = vf2 := by
              apply Fin.ext; rw [← hget_idx]; exact hpref.2 v (by omega) hlt_idx
            subst hp_eq
            let cw := (survivingNodes B (pitermanRun B w t) (w t))[c.1]'hclt
            have hpcw : rawParent (pitermanRun B w t) cw = some vf2 := hp
            have hraw := mergeLabel_subset_raw B (pitermanRun B w t) (w t) cw hq
            rw [rawLabel_eq] at hraw
            split_ifs at hraw with h1 h2
            · have hpar_old : (pitermanRun B w t).parent
                  ⟨cw.1, lt_of_lt_of_le h1 (pitermanRun B w t).hsize⟩ = some vf := by
                rw [rawParent_eq] at hpcw
                simp only [h1, ↓reduceDIte, Option.map_eq_some_iff] at hpcw
                obtain ⟨p₀, hp₀, hpeq⟩ := hpcw
                have : p₀ = vf := Fin.ext (by simpa [vf, vf2] using congrArg Fin.val hpeq)
                exact this ▸ hp₀
              obtain ⟨q', hq', htr⟩ := Finset.mem_biUnion.mp hraw
              obtain ⟨q₀, hq₀, σ, hσa, hσt, hσstep, tacc, htacc1, htacc2, hacc⟩ :=
                ih2 ⟨cw.1, _⟩ hpar_old q' hq'
              refine ⟨q₀, hq₀, fun k => if k ≤ t then σ k else q, by simp [t, hσa], by simp [t],
                fun k hka hkt => ?_, tacc, htacc1, by omega,
                by simp [show tacc ≤ t by omega, hacc]⟩
              by_cases hke : k = t
              · rw [hke]; simp only [le_refl, ↓reduceIte, show ¬ (t + 1 ≤ t) by omega]
                change q ∈ B.trans (σ (ta + 1 + d)) (w t); rw [hσt]; exact htr
              · simp only [show k ≤ t by omega, show k + 1 ≤ t by omega, ↓reduceIte]
                exact hσstep k hka (by omega)
            · have hcw_eq : cw.1 - (pitermanRun B w t).size = v := by
                rw [rawParent_eq] at hpcw
                simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hpcw
                exact congrArg Fin.val hpcw
              obtain ⟨hmem_bi, hqacc⟩ := Finset.mem_inter.mp hraw
              obtain ⟨q', hq', htr⟩ := Finset.mem_biUnion.mp hmem_bi
              have hq'_vf : q' ∈ (pitermanRun B w t).label vf := by
                simpa [vf, hcw_eq] using hq'
              obtain ⟨q₀, hq₀, σ, hσa, hσt, hσstep⟩ := ih1 q' hq'_vf
              refine ⟨q₀, hq₀, fun k => if k ≤ t then σ k else q, by simp [t, hσa], by simp [t],
                fun k hka hkt => ?_, t + 1, by omega, by omega, by simp [t, hqacc]⟩
              by_cases hke : k = t
              · rw [hke]; simp only [le_refl, ↓reduceIte, show ¬ (t + 1 ≤ t) by omega]
                change q ∈ B.trans (σ (ta + 1 + d)) (w t); rw [hσt]; exact htr
              · simp only [show k ≤ t by omega, show k + 1 ≤ t by omega, ↓reduceIte]
                exact hσstep k hka (by omega)
            · simp at hraw
    obtain ⟨ih1_b, ih2_b⟩ := hinv (tb - (ta + 1)) (by omega)
    have htb_eq : ta + 1 + (tb - (ta + 1)) = tb := by omega
    rw [htb_eq] at ih1_b ih2_b
    intro q' hq'
    obtain ⟨_, _, hgb_v⟩ := hgreen_at tb hgb
    have hlab_b := (hpersist tb (by omega)).2.2
    rw [hlab_b] at hq'
    rw [isGreen_eq_true_iff] at hgb_v
    obtain ⟨cw, hcw_par, hq'_cw⟩ := hgb_v.2 q' hq'
    have hraw := mergeLabel_subset_raw B (pitermanRun B w tb) (w tb) cw hq'_cw
    rw [rawLabel_eq] at hraw
    split_ifs at hraw with h1 h2
    · have hpar_old : (pitermanRun B w tb).parent
          ⟨cw.1, lt_of_lt_of_le h1 (pitermanRun B w tb).hsize⟩ = some vf := by
        rw [rawParent_eq] at hcw_par
        simp only [h1, ↓reduceDIte, Option.map_eq_some_iff] at hcw_par
        obtain ⟨p₀, hp₀, hpeq⟩ := hcw_par
        have : p₀ = vf := Fin.ext (by simpa [vf, vf2] using congrArg Fin.val hpeq)
        exact this ▸ hp₀
      obtain ⟨q₁, hq₁, htr⟩ := Finset.mem_biUnion.mp hraw
      obtain ⟨q₀, hq₀, σ, hσa, hσt, hσstep, tacc, htacc1, htacc2, hacc⟩ :=
        ih2_b ⟨cw.1, _⟩ hpar_old q₁ hq₁
      refine ⟨q₀, hq₀, fun k => if k ≤ tb then σ k else q',
        by simp [show ta + 1 ≤ tb by omega, hσa], by simp, fun k hka hkt => ?_,
        tacc, htacc1, by omega, by simp [htacc2, hacc]⟩
      by_cases hke : k = tb
      · subst hke; simp [hσt, htr]
      · simp only [show k ≤ tb by omega, show k + 1 ≤ tb by omega, ↓reduceIte]
        exact hσstep k hka (by omega)
    · have hcw_eq : cw.1 - (pitermanRun B w tb).size = v := by
        rw [rawParent_eq] at hcw_par
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hcw_par
        exact congrArg Fin.val hcw_par
      obtain ⟨hmem_bi, hq'acc⟩ := Finset.mem_inter.mp hraw
      obtain ⟨q₁, hq₁, htr⟩ := Finset.mem_biUnion.mp hmem_bi
      have hq₁_vf : q₁ ∈ (pitermanRun B w tb).label vf := by simpa [vf, hcw_eq] using hq₁
      obtain ⟨q₀, hq₀, σ, hσa, hσt, hσstep⟩ := ih1_b q₁ hq₁_vf
      refine ⟨q₀, hq₀, fun k => if k ≤ tb then σ k else q',
        by simp [show ta + 1 ≤ tb by omega, hσa], by simp, fun k hka hkt => ?_,
        tb + 1, by omega, le_rfl, by simp [hq'acc]⟩
      by_cases hke : k = tb
      · subst hke; simp [hσt, htr]
      · simp only [show k ≤ tb by omega, show k + 1 ≤ tb by omega, ↓reduceIte]
        exact hσstep k hka (by omega)
    · simp at hraw
  have hnext_green : ∀ t, ∃ t' > t, pitermanPrio B w t' = 2 * v + 2 := fun t => by
    obtain ⟨t', ht'ge, ht'eq⟩ := (Filter.frequently_atTop.mp hfreq) (t + 1)
    exact ⟨t', by omega, ht'eq.trans hc_v⟩
  let ts : ℕ → ℕ := Nat.rec t₁ fun _ prev => (hnext_green prev).choose
  have hts_mono : ∀ i, ts i < ts (i + 1) := fun i => (hnext_green (ts i)).choose_spec.1
  have hts_green : ∀ i, pitermanPrio B w (ts i) = 2 * v + 2 := fun i => by
    cases i with
    | zero => exact ht₁_eq.trans hc_v
    | succ i => exact (hnext_green (ts i)).choose_spec.2
  have hts_ge : ∀ i, t₁ ≤ ts i := fun i => by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (le_of_lt (hts_mono i))
  have hts_ge_idx : ∀ i, i ≤ ts i := fun i => by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := hts_mono i; omega
  -- Front-cons chain reachability across green checkpoints `ts i + 1`
  let ChainReach : ℕ → ℕ → Fin m → Fin m → Prop := fun i d =>
    Nat.rec (motive := fun _ => ℕ → Fin m → Fin m → Prop)
      (fun _ q₁ q₂ => q₁ = q₂)
      (fun _ ih j q₁ q₂ =>
        ∃ qm ∈ (pitermanRun B w (ts (j + 1) + 1)).label vf,
          HasAccSeg (ts j + 1) (ts (j + 1) + 1) q₁ qm ∧ ih (j + 1) qm q₂)
      d i
  have hback : ∀ d i (q' : Fin m), q' ∈ (pitermanRun B w (ts (i + d) + 1)).label vf →
      ∃ q ∈ (pitermanRun B w (ts i + 1)).label vf, ChainReach i d q q' := by
    intro d
    induction d with
    | zero => intro i q' hq'; exact ⟨q', hq', rfl⟩
    | succ d ih =>
      intro i q' hq'
      have hq'' : q' ∈ (pitermanRun B w (ts ((i + 1) + d) + 1)).label vf := by
        rwa [show (i + 1) + d = i + (d + 1) by omega]
      obtain ⟨qm, hqm, hch⟩ := ih (i + 1) q' hq''
      obtain ⟨q, hq, hseg⟩ := hbridge (ts i) (ts (i + 1)) (hts_ge i) (hts_mono i)
        (hts_green i) (hts_green (i + 1)) qm hqm
      exact ⟨q, hq, qm, hqm, hseg, hch⟩
  have htrunc : ∀ a i b (q₁ q₂ : Fin m), a ≤ b →
      q₁ ∈ (pitermanRun B w (ts i + 1)).label vf →
      ChainReach i b q₁ q₂ →
      ∃ qm ∈ (pitermanRun B w (ts (i + a) + 1)).label vf, ChainReach i a q₁ qm := by
    intro a
    induction a with
    | zero => intro i _ q₁ _ _ hq₁ _; exact ⟨q₁, hq₁, rfl⟩
    | succ a iha =>
      intro i b q₁ q₂ hab _ hch
      cases b with
      | zero => omega
      | succ b =>
        obtain ⟨q', hq', hseg, hch'⟩ := hch
        obtain ⟨qm, hqm, hch''⟩ := iha (i + 1) b q' q₂ (by omega) hq' hch'
        rw [show (i + 1) + a = i + (a + 1) by omega] at hqm
        exact ⟨qm, hqm, q', hq', hseg, hch''⟩
  let InfExt (i : ℕ) (q : Fin m) : Prop :=
    q ∈ (pitermanRun B w (ts i + 1)).label vf ∧
    ∀ d, ∃ q' ∈ (pitermanRun B w (ts (i + d) + 1)).label vf, ChainReach i d q q'
  have hInfExt_nonempty : ∀ i, ∃ q, InfExt i q := by
    intro i
    refine Classical.byContradiction fun hnone => ?_
    push Not at hnone
    have hfail : ∀ q ∈ (pitermanRun B w (ts i + 1)).label vf,
        ∃ d, ∀ q' ∈ (pitermanRun B w (ts (i + d) + 1)).label vf, ¬ ChainReach i d q q' := by
      intro q hq
      have := hnone q
      simp only [InfExt, hq, true_and, not_forall, not_exists, not_and] at this
      exact this
    choose D hD using hfail
    let M := ((pitermanRun B w (ts i + 1)).label vf).sup
      fun q => if hq : q ∈ (pitermanRun B w (ts i + 1)).label vf then D q hq else 0
    have hne_M : ((pitermanRun B w (ts (i + M) + 1)).label vf).Nonempty :=
      ((pitermanRun B w (ts (i + M) + 1)).hactive vf).mpr
        (hpersist _ (by have := hts_ge (i + M); omega)).1
    obtain ⟨qM, hqM⟩ := hne_M
    obtain ⟨q, hq, hch⟩ := hback M i qM hqM
    have hDle : D q hq ≤ M := by
      have := Finset.le_sup (f := fun q =>
        if hq : q ∈ (pitermanRun B w (ts i + 1)).label vf then D q hq else 0) hq
      simp only [hq, ↓reduceDIte] at this
      exact this
    obtain ⟨qm, hqm, hch'⟩ := htrunc (D q hq) i M q qM hDle hq hch
    exact hD q hq qm hqm hch'
  have hInfExt_step : ∀ i q, InfExt i q →
      ∃ q', InfExt (i + 1) q' ∧ HasAccSeg (ts i + 1) (ts (i + 1) + 1) q q' := by
    intro i q ⟨_, hqext⟩
    refine Classical.byContradiction fun hnone => ?_
    push Not at hnone
    have hfail : ∀ q' ∈ (pitermanRun B w (ts (i + 1) + 1)).label vf,
        HasAccSeg (ts i + 1) (ts (i + 1) + 1) q q' →
        ∃ d, ∀ q'' ∈ (pitermanRun B w (ts (i + 1 + d) + 1)).label vf,
          ¬ ChainReach (i + 1) d q' q'' := by
      intro q' hq' hseg
      have hnot : ¬ ∀ d, ∃ q'' ∈ (pitermanRun B w (ts (i + 1 + d) + 1)).label vf,
          ChainReach (i + 1) d q' q'' := fun h => hnone q' ⟨hq', h⟩ hseg
      push Not at hnot
      exact hnot
    let S' := ((pitermanRun B w (ts (i + 1) + 1)).label vf).filter
      fun q' => HasAccSeg (ts i + 1) (ts (i + 1) + 1) q q'
    have hD_ex : ∀ q' ∈ S', ∃ d, ∀ q'' ∈ (pitermanRun B w (ts (i + 1 + d) + 1)).label vf,
        ¬ ChainReach (i + 1) d q' q'' := fun q' hq' =>
      hfail q' (Finset.mem_filter.mp hq').1 (Finset.mem_filter.mp hq').2
    choose D hD using hD_ex
    let M := S'.sup fun q' => if hq' : q' ∈ S' then D q' hq' else 0
    obtain ⟨qM, _, q', hq', hseg, hch'⟩ := hqext (M + 1)
    have hq'S : q' ∈ S' := Finset.mem_filter.mpr ⟨hq', hseg⟩
    have hDle : D q' hq'S ≤ M := by
      have := Finset.le_sup (f := fun q' => if hq' : q' ∈ S' then D q' hq' else 0) hq'S
      simpa [hq'S] using this
    obtain ⟨qm, hqm, hch''⟩ := htrunc (D q' hq'S) (i + 1) M q' qM hDle hq' hch'
    exact hD q' hq'S qm hqm hch''
  -- Build the infinite checkpoint chain `qs : ℕ → Fin m` and stitch the segments into `ρ : ℕ → Fin
  -- m`
  let qstep : ∀ i, { q : Fin m // InfExt i q } → { q' : Fin m // InfExt (i + 1) q' } :=
    fun i x => ⟨(hInfExt_step i x.1 x.2).choose, (hInfExt_step i x.1 x.2).choose_spec.1⟩
  let qchain : ∀ i, { q : Fin m // InfExt i q } :=
    Nat.rec ⟨(hInfExt_nonempty 0).choose, (hInfExt_nonempty 0).choose_spec⟩ qstep
  have hseg_i : ∀ i, HasAccSeg (ts i + 1) (ts (i + 1) + 1) (qchain i).1 (qchain (i + 1)).1 :=
    fun i => (hInfExt_step i (qchain i).1 (qchain i).2).choose_spec.2
  have hpref_ex := hreach_init (ts 0 + 1) vf (qchain 0).1 (qchain 0).2.1
  let q₀ := hpref_ex.choose
  have hq₀_init : q₀ ∈ B.init := hpref_ex.choose_spec.1
  let σ₀ := hpref_ex.choose_spec.2.choose
  have hσ₀_0 : σ₀ 0 = q₀ := hpref_ex.choose_spec.2.choose_spec.1
  have hσ₀_end : σ₀ (ts 0 + 1) = (qchain 0).1 := hpref_ex.choose_spec.2.choose_spec.2.1
  have hσ₀_step : ∀ t, 0 ≤ t → t < ts 0 + 1 → σ₀ (t + 1) ∈ B.trans (σ₀ t) (w t) :=
    hpref_ex.choose_spec.2.choose_spec.2.2
  let σ : ℕ → ℕ → Fin m := fun i => (hseg_i i).choose
  have hσ_start : ∀ i, σ i (ts i + 1) = (qchain i).1 := fun i => (hseg_i i).choose_spec.1
  have hσ_end : ∀ i, σ i (ts (i + 1) + 1) = (qchain (i + 1)).1 :=
    fun i => (hseg_i i).choose_spec.2.1
  have hσ_step : ∀ i t, ts i + 1 ≤ t → t < ts (i + 1) + 1 →
      σ i (t + 1) ∈ B.trans (σ i t) (w t) := fun i => (hseg_i i).choose_spec.2.2.1
  have hσ_acc : ∀ i, ∃ t, ts i + 1 < t ∧ t ≤ ts (i + 1) + 1 ∧ σ i t ∈ B.acc :=
    fun i => (hseg_i i).choose_spec.2.2.2
  have hts_gt : ∀ t, ∃ i, t ≤ ts i + 1 := fun t => ⟨t, by have := hts_ge_idx t; omega⟩
  let segIdx (t : ℕ) : ℕ := Nat.find (hts_gt t)
  have hsegIdx_le : ∀ t, t ≤ ts (segIdx t) + 1 := fun t => Nat.find_spec (hts_gt t)
  have hsegIdx_min : ∀ t j, j < segIdx t → ts j + 1 < t := fun t j hj =>
    lt_of_not_ge (Nat.find_min (hts_gt t) hj)
  let ρ : ℕ → Fin m := fun t =>
    if h0 : segIdx t = 0 then σ₀ t else σ (segIdx t - 1) t
  have hρ_at_ts : ∀ i, ρ (ts i + 1) = (qchain i).1 := by
    intro i
    have hsi : segIdx (ts i + 1) = i := by
      apply le_antisymm
      · exact Nat.find_min' (hts_gt (ts i + 1)) le_rfl
      · by_contra hlt
        have h1 : ts (segIdx (ts i + 1)) < ts i := by
          have hmono : ∀ a b, a < b → ts a < ts b := by
            intro a b hab
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
            induction d with
            | zero => exact hts_mono a
            | succ d ih => exact (ih (by omega)).trans (hts_mono _)
          exact hmono _ _ (by omega)
        have h2 := hsegIdx_le (ts i + 1); omega
    dsimp only [ρ]
    cases i with
    | zero => simp [hsi, hσ₀_end]
    | succ i => simp [hsi, hσ_end]
  have hρ_in_seg : ∀ i t, ts i + 1 < t → t ≤ ts (i + 1) + 1 → ρ t = σ i t := by
    intro i t h1 h2
    have hsi : segIdx t = i + 1 := by
      apply le_antisymm
      · exact Nat.find_min' (hts_gt t) h2
      · by_contra hlt
        have hle_ts : ts (segIdx t) ≤ ts i := by
          have hmono : ∀ a b, a ≤ b → ts a ≤ ts b := by
            intro a b hab
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
            induction d with
            | zero => exact le_rfl
            | succ d ih => exact (ih (by omega)).trans (le_of_lt (hts_mono _))
          exact hmono _ _ (by omega)
        have := hsegIdx_le t; omega
    simp [ρ, hsi]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · have hsi0 : segIdx 0 = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hts_gt 0) (Nat.zero_le _))
    simp [ρ, hsi0, hσ₀_0, hq₀_init]
  · intro t
    by_cases ht0 : t < ts 0 + 1
    · have hs1 : segIdx t = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hts_gt t) (by omega))
      have hs2 : segIdx (t + 1) = 0 :=
        Nat.eq_zero_of_le_zero (Nat.find_min' (hts_gt (t + 1)) (by omega))
      simp only [ρ, hs1, hs2, ↓reduceDIte]
      exact hσ₀_step t (Nat.zero_le _) ht0
    · by_cases hte : t = ts 0 + 1
      · subst hte
        rw [hρ_at_ts 0, hρ_in_seg 0 (ts 0 + 2) (by omega) (by have := hts_mono 0; omega),
          ← hσ_start 0]
        exact hσ_step 0 (ts 0 + 1) le_rfl (by have := hts_mono 0; omega)
      · have hs_pos : 0 < segIdx t := by
          by_contra h0; have := hsegIdx_le t; simp only [show segIdx t = 0 by omega] at this; omega
        let i := segIdx t - 1
        have hlt1 : ts i + 1 < t := hsegIdx_min t i (by omega)
        have hle2 : t ≤ ts (i + 1) + 1 := by
          have := hsegIdx_le t; rwa [show i + 1 = segIdx t by omega]
        by_cases hte' : t = ts (i + 1) + 1
        · rw [hte', hρ_at_ts (i + 1),
            hρ_in_seg (i + 1) (ts (i + 1) + 2) (by omega) (by have := hts_mono (i + 1); omega),
            ← hσ_start (i + 1)]
          exact hσ_step (i + 1) (ts (i + 1) + 1) le_rfl (by have := hts_mono (i + 1); omega)
        · rw [hρ_in_seg i t hlt1 hle2, hρ_in_seg i (t + 1) (by omega) (by omega)]
          exact hσ_step i t (by omega) (by omega)
  · rw [Filter.frequently_atTop]
    intro N
    obtain ⟨tacc, h1, h2, hacc⟩ := hσ_acc N
    refine ⟨tacc, ?_, ?_⟩
    · have := hts_ge_idx N; omega
    · rw [hρ_in_seg N tacc h1 h2]; exact hacc

/-! ### Part 3: Completeness (`B` Accepts ⇒ Piterman Accepts) -/

private theorem piterman_complete {m : ℕ} {α : Type*} (B : NBA m α) (w : ℕ → α)
    (hacc : B.Accepts w) : pitermanMinAccepts B w := by
  classical
  obtain ⟨ρ, hρ0, hρstep, hρacc⟩ := hacc
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (ρ 0).2
  let zf : Fin m := ⟨0, hm⟩
  let zf2 : Fin (2 * m) := ⟨0, by omega⟩
  -- Root `0` is ALWAYS active and ALWAYS contains `ρ t`!
  have hroot_mem : ∀ t, 0 < (pitermanRun B w t).size ∧ ρ t ∈ (pitermanRun B w t).label zf := by
    intro t
    induction t with
    | zero =>
      have hne : B.init.Nonempty := ⟨ρ 0, hρ0⟩
      simp [PTree.ofInit_size, PTree.ofInit_label, hne, zf, hρ0]
    | succ t ih =>
      obtain ⟨hsz, hmem⟩ := ih
      have hraw0 : ρ (t + 1) ∈ rawLabel B (pitermanRun B w t) (w t) zf2 := by
        rw [rawLabel_eq]
        simp only [zf2, hsz, ↓reduceDIte, Finset.mem_biUnion]
        exact ⟨ρ t, hmem, hρstep t⟩
      have hpar0 : rawParent (pitermanRun B w t) zf2 = none := by
        rw [rawParent_eq]; simp [zf2, hsz, (pitermanRun B w t).hroot hm]
      have hmerge0 : ρ (t + 1) ∈ mergeLabel B (pitermanRun B w t) (w t) zf2 := by
        rw [mergeLabel_none B _ _ hpar0]
        simp only [zf2, hsz, ↓reduceIte]; exact hraw0
      have hal0 : isAlive B (pitermanRun B w t) (w t) zf2 = true := by
        rw [isAlive_none B _ _ hpar0]
        have hlt2 : zf2.1 < 2 * (pitermanRun B w t).size := by dsimp only [zf2]; omega
        simp only [hlt2, ↓reduceIte, decide_eq_true_eq]
        exact ⟨hsz, ρ (t + 1), hmerge0⟩
      have hpref := survivingNodes_prefix_eq B (pitermanRun B w t) (w t) (k := 1) (by omega)
        (fun u hu hu2 => by
          have heq : (⟨u, hu2⟩ : Fin (2 * m)) = zf2 := Fin.ext (by dsimp only [zf2]; omega)
          rw [heq]; exact hal0)
      refine ⟨by change 0 < (survivingNodes B (pitermanRun B w t) (w t)).length; omega, ?_⟩
      change ρ (t + 1) ∈ (pitermanNext B (pitermanRun B w t) (w t)).label zf
      rw [pitermanNext_label]
      have h0lt : zf.1 < (survivingNodes B (pitermanRun B w t) (w t)).length := by
        dsimp only [zf]; omega
      simp only [h0lt, ↓reduceDIte]
      have hget0 : (survivingNodes B (pitermanRun B w t) (w t))[0]'h0lt = zf2 :=
        Fin.ext (hpref.2 0 (by omega) h0lt)
      simpa [zf, hget0] using hmerge0
  -- Let `c` be the minimum infinitely-occurring priority of `pitermanPrio B w`
  obtain ⟨c, hc_le, hc_freq, hc_ev⟩ :=
    exists_min_infOcc_of_le (pitermanPrio B w) fun t => (pitermanMinPrio_bounds B _ _).2
  by_cases heven : Even c
  · exact ⟨c, heven, hc_freq, hc_ev⟩
  · -- Suppose for contradiction that `c = 2 * f + 1` is odd!
    exfalso
    have hodd : Odd c := Nat.not_even_iff_odd.mp heven
    obtain ⟨f, hc_eq⟩ := hodd
    have hf_le : f ≤ m := by omega
    obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp hc_ev
    -- `0` never dies, so `pitermanPrio B w t ≥ 2` for all `t`, hence `f ≥ 1`
    have hf_pos : 1 ≤ f := by
      obtain ⟨t, ht⟩ := hc_freq.exists
      have hsz := (hroot_mem t).1
      have hraw0 : ρ (t + 1) ∈ rawLabel B (pitermanRun B w t) (w t) zf2 := by
        rw [rawLabel_eq]; simp only [zf2, hsz, ↓reduceDIte, Finset.mem_biUnion]
        exact ⟨ρ t, (hroot_mem t).2, hρstep t⟩
      have hpar0 : rawParent (pitermanRun B w t) zf2 = none := by
        rw [rawParent_eq]; simp [zf2, hsz, (pitermanRun B w t).hroot hm]
      have hmerge0 : ρ (t + 1) ∈ mergeLabel B (pitermanRun B w t) (w t) zf2 := by
        rw [mergeLabel_none B _ _ hpar0]
        simp only [zf2, hsz, ↓reduceIte]; exact hraw0
      have hal0 : isAlive B (pitermanRun B w t) (w t) zf2 = true := by
        rw [isAlive_none B _ _ hpar0]
        have hlt2 : zf2.1 < 2 * (pitermanRun B w t).size := by dsimp only [zf2]; omega
        simp only [hlt2, ↓reduceIte, decide_eq_true_eq]
        exact ⟨hsz, ρ (t + 1), hmerge0⟩
      have hf_ne0 : pitermanF B (pitermanRun B w t) (w t) ≠ 0 := by
        intro h0
        obtain ⟨_, _, hna⟩ := (pitermanF_spec B (pitermanRun B w t) (w t)).1 (by omega)
        simp only [h0] at hna
        exact absurd hna (by simpa [zf2] using hal0)
      rw [pitermanPrio_eq, pitermanMinPrio_eq] at ht
      simp only [show (pitermanRun B w t).size ≠ 0 by omega, ↓reduceIte] at ht
      omega
    -- After `t₀`, no node `< f` ever dies or becomes green!
    have hfrozen : ∀ t ≥ t₀, ∀ u < f, u < (pitermanRun B w t).size →
        ∀ hu2 : u < 2 * m,
          isAlive B (pitermanRun B w t) (w t) ⟨u, hu2⟩ = true ∧
          isGreen B (pitermanRun B w t) (w t) ⟨u, hu2⟩ = false := by
      intro t ht u hu husz hu2
      have hge := ht₀ t ht
      rw [hc_eq] at hge
      have hsz0 : (pitermanRun B w t).size ≠ 0 := by omega
      rw [pitermanPrio_eq, pitermanMinPrio_eq] at hge
      simp only [hsz0, ↓reduceIte] at hge
      have hal : isAlive B (pitermanRun B w t) (w t) ⟨u, hu2⟩ = true := by
        by_contra hna
        have hna' : isAlive B (pitermanRun B w t) (w t) ⟨u, hu2⟩ = false := by
          cases h : isAlive B (pitermanRun B w t) (w t) ⟨u, hu2⟩ <;> simp_all
        have := (pitermanF_spec B (pitermanRun B w t) (w t)).2 u husz hu2 hna'
        omega
      refine ⟨hal, ?_⟩
      by_contra hg
      have hg' : isGreen B (pitermanRun B w t) (w t) ⟨u, hu2⟩ = true := by
        cases h : isGreen B (pitermanRun B w t) (w t) ⟨u, hu2⟩ <;> simp_all
      have := (pitermanE_spec B (pitermanRun B w t) (w t)).2 u husz hu2 hal hg'
      omega
    -- Take maximal `u < f` such that `ρ t ∈ (run t).label u` eventually!
    let Good := (Finset.range f).filter fun u =>
      ∃ t₁ ≥ t₀, ∀ t ≥ t₁, ∃ hu : u < m, u < (pitermanRun B w t).size ∧
        ρ t ∈ (pitermanRun B w t).label ⟨u, hu⟩
    have h0_good : 0 ∈ Good := by
      simp only [Good, Finset.mem_filter, Finset.mem_range]
      exact ⟨hf_pos, t₀, le_rfl, fun t _ => ⟨hm, (hroot_mem t).1, (hroot_mem t).2⟩⟩
    let u := Good.max' ⟨0, h0_good⟩
    have hu_mem : u ∈ Good := Finset.max'_mem Good ⟨0, h0_good⟩
    have hu_max : ∀ x ∈ Good, x ≤ u := fun x hx => Finset.le_max' Good x hx
    simp only [Good, Finset.mem_filter, Finset.mem_range] at hu_mem
    obtain ⟨huf, t₁, ht₁_ge, ht₁⟩ := hu_mem
    have hum : u < m := by omega
    let uf : Fin m := ⟨u, hum⟩
    let uf2 : Fin (2 * m) := ⟨u, by omega⟩
    -- Helper: at any `t ≥ t₁`, `u` stays at index `u` (survives in place) and is NOT green!
    have hu_stay : ∀ t ≥ t₁,
        u < (pitermanRun B w t).size ∧
        ρ t ∈ (pitermanRun B w t).label uf ∧
        isAlive B (pitermanRun B w t) (w t) uf2 = true ∧
        isGreen B (pitermanRun B w t) (w t) uf2 = false ∧
        survIdx B (pitermanRun B w t) (w t) uf2 = some uf ∧
        ρ (t + 1) ∈ mergeLabel B (pitermanRun B w t) (w t) uf2 := by
      intro t ht
      obtain ⟨_, husz, hmem⟩ := ht₁ t ht
      obtain ⟨_, husz1, hmem1⟩ := ht₁ (t + 1) (by omega)
      obtain ⟨hal, hng⟩ := hfrozen t (by omega) u huf husz (by omega)
      have hpref := survivingNodes_prefix_eq B (pitermanRun B w t) (w t) (k := u + 1) (by omega)
        (fun x hx hx2 => (hfrozen t (by omega) x (by omega) (by omega) hx2).1)
      have hsurv_u : survIdx B (pitermanRun B w t) (w t) uf2 = some uf := by
        obtain ⟨idx, hidx, hlt_idx, hget_idx⟩ := survIdx_spec B (pitermanRun B w t) (w t) hal
        have hget_u : ((survivingNodes B (pitermanRun B w t) (w t))[u]'(by omega)).1 = u :=
          hpref.2 u (by omega) (by omega)
        have hidx_eq : idx = uf := by
          apply Fin.ext
          by_contra hne
          have hpw := survivingNodes_pairwise B (pitermanRun B w t) (w t)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := List.pairwise_iff_getElem.mp hpw idx.1 u hlt_idx (by omega) hlt
            rw [hget_idx, hget_u] at this; dsimp only [uf2] at this; omega
          · have := List.pairwise_iff_getElem.mp hpw u idx.1 (by omega) hlt_idx hgt
            rw [hget_idx, hget_u] at this; dsimp only [uf2] at this; omega
        exact hidx_eq ▸ hidx
      have hmerge_u : ρ (t + 1) ∈ mergeLabel B (pitermanRun B w t) (w t) uf2 := by
        change ρ (t + 1) ∈ (pitermanNext B (pitermanRun B w t) (w t)).label uf at hmem1
        rw [pitermanNext_label] at hmem1
        have hult : uf.1 < (survivingNodes B (pitermanRun B w t) (w t)).length := by
          dsimp only [uf]; omega
        simp only [hult, ↓reduceDIte] at hmem1
        have hget : (survivingNodes B (pitermanRun B w t) (w t))[uf.1]'hult = uf2 :=
          Fin.ext (hpref.2 u (by omega) hult)
        rwa [hget] at hmem1
      exact ⟨husz, hmem, hal, hng, hsurv_u, hmerge_u⟩
    -- Pick `t₂ ≥ t₁` such that `ρ (t₂ + 1) ∈ B.acc`
    obtain ⟨t_acc, ht_acc_ge, ht_acc⟩ := (Filter.frequently_atTop.mp hρacc) (t₁ + 1)
    let t₂ := t_acc - 1
    have ht₂_ge : t₁ ≤ t₂ := by omega
    have hρ_acc2 : ρ (t₂ + 1) ∈ B.acc := by rwa [show t₂ + 1 = t_acc by omega]
    -- At `t₂ → t₂ + 1`, the spawned child `size + u` gets `ρ (t₂ + 1)`, so some surviving child
    -- `c₀`
    -- of `u` gets `ρ (t₂ + 1)` in `pitermanRun B w (t₂ + 1)`!
    have hchild_init : ∃ c₀ : Fin m, c₀.1 < (pitermanRun B w (t₂ + 1)).size ∧
        (pitermanRun B w (t₂ + 1)).parent c₀ = some uf ∧
        ρ (t₂ + 1) ∈ (pitermanRun B w (t₂ + 1)).label c₀ := by
      obtain ⟨husz, hmem, hal, hng, hsurv_u, hmerge_u⟩ := hu_stay t₂ ht₂_ge
      let k := (pitermanRun B w t₂).size
      have hk_le : k ≤ m := (pitermanRun B w t₂).hsize
      let nw : Fin (2 * m) := ⟨k + u, by omega⟩
      have hpar_nw : rawParent (pitermanRun B w t₂) nw = some uf2 := by
        rw [rawParent_eq]; dsimp only [nw]
        have h1 : ¬ (k + u < (pitermanRun B w t₂).size) := by omega
        have h2 : k + u < 2 * (pitermanRun B w t₂).size := by omega
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Option.some.injEq]
        apply Fin.ext; dsimp only [uf2]; omega
      have hraw_nw : ρ (t₂ + 1) ∈ rawLabel B (pitermanRun B w t₂) (w t₂) nw := by
        rw [rawLabel_eq]; dsimp only [nw]
        have h1 : ¬ (k + u < (pitermanRun B w t₂).size) := by omega
        have h2 : k + u < 2 * (pitermanRun B w t₂).size := by omega
        simp only [h1, h2, ↓reduceDIte, Finset.mem_inter, Finset.mem_biUnion]
        refine ⟨⟨ρ t₂, ?_, hρstep t₂⟩, hρ_acc2⟩
        have hsub_eq : (⟨k + u - (pitermanRun B w t₂).size, by omega⟩ : Fin m) = uf := by
          apply Fin.ext; dsimp only [uf]; omega
        rw [hsub_eq]; exact hmem
      obtain ⟨cw, hcw_le, hcw_par, hcw_mem⟩ :=
        mem_mergeLabel_exists_child B (pitermanRun B w t₂) (w t₂) hpar_nw hraw_nw hmerge_u
      have hcw_alive : isAlive B (pitermanRun B w t₂) (w t₂) cw = true := by
        rw [isAlive_some B _ _ hcw_par]
        have hlt2k : cw.1 < 2 * (pitermanRun B w t₂).size := by dsimp only [nw] at hcw_le; omega
        simp only [hlt2k, ↓reduceIte, hal, hng, Bool.not_false, Bool.and_self,
          Bool.true_and, decide_eq_true_eq]
        exact ⟨ρ (t₂ + 1), hcw_mem⟩
      obtain ⟨c₀, hc₀_idx, hc₀_lt, hc₀_get⟩ := survIdx_spec B (pitermanRun B w t₂) (w t₂) hcw_alive
      refine ⟨c₀, hc₀_lt, ?_, ?_⟩
      · change (pitermanNext B (pitermanRun B w t₂) (w t₂)).parent c₀ = some uf
        rw [pitermanNext_parent]; simp [hc₀_lt, hc₀_get, hcw_par, hsurv_u]
      · change ρ (t₂ + 1) ∈ (pitermanNext B (pitermanRun B w t₂) (w t₂)).label c₀
        rw [pitermanNext_label]; simp [hc₀_lt, hc₀_get, hcw_mem]
    -- Step preservation: from any child `c` of `uf` containing `ρ t`, we get a child `c'` of `uf`
    -- containing `ρ (t + 1)` with `c' ≤ c` (and STRICTLY `< c` if `f < c` and `f` dies at `t`)!
    have hchild_step : ∀ t ≥ t₁, ∀ c : Fin m,
        c.1 < (pitermanRun B w t).size →
        (pitermanRun B w t).parent c = some uf →
        ρ t ∈ (pitermanRun B w t).label c →
        ∃ c' : Fin m, c'.1 ≤ c.1 ∧
          c'.1 < (pitermanRun B w (t + 1)).size ∧
          (pitermanRun B w (t + 1)).parent c' = some uf ∧
          ρ (t + 1) ∈ (pitermanRun B w (t + 1)).label c' ∧
          (∀ hf2 : f < 2 * m, f ≤ c.1 →
            isAlive B (pitermanRun B w t) (w t) ⟨f, hf2⟩ = false → c'.1 < c.1) := by
      intro t ht c hcsz hcpar hcmem
      obtain ⟨_, _, hal, hng, hsurv_u, hmerge_u⟩ := hu_stay t ht
      let cf2 : Fin (2 * m) := ⟨c.1, by have := c.2; omega⟩
      have hpar_c : rawParent (pitermanRun B w t) cf2 = some uf2 := by
        rw [rawParent_eq]; dsimp only [cf2]
        simp only [hcsz, ↓reduceDIte, Fin.eta, hcpar, Option.map_some, Option.some.injEq]
        rfl
      have hraw_c : ρ (t + 1) ∈ rawLabel B (pitermanRun B w t) (w t) cf2 := by
        rw [rawLabel_eq]; simp only [cf2, hcsz, ↓reduceDIte, Finset.mem_biUnion]
        exact ⟨ρ t, hcmem, hρstep t⟩
      obtain ⟨cw, hcw_le, hcw_par, hcw_mem⟩ :=
        mem_mergeLabel_exists_child B (pitermanRun B w t) (w t) hpar_c hraw_c hmerge_u
      have hcw_alive : isAlive B (pitermanRun B w t) (w t) cw = true := by
        rw [isAlive_some B _ _ hcw_par]
        have hlt2k : cw.1 < 2 * (pitermanRun B w t).size := by
          dsimp only [cf2] at hcw_le; omega
        simp only [hlt2k, ↓reduceIte, hal, hng, Bool.not_false, Bool.and_self,
          Bool.true_and, decide_eq_true_eq]
        exact ⟨ρ (t + 1), hcw_mem⟩
      obtain ⟨c', hc'_idx, hc'_lt, hc'_get⟩ := survIdx_spec B (pitermanRun B w t) (w t) hcw_alive
      have hc'_le : c'.1 ≤ c.1 := (survIdx_le_self B _ _ hc'_idx).trans hcw_le
      refine ⟨c', hc'_le, hc'_lt, ?_, ?_, fun hf2 hfc hdead => ?_⟩
      · change (pitermanNext B (pitermanRun B w t) (w t)).parent c' = some uf
        rw [pitermanNext_parent]; simp [hc'_lt, hc'_get, hcw_par, hsurv_u]
      · change ρ (t + 1) ∈ (pitermanNext B (pitermanRun B w t) (w t)).label c'
        rw [pitermanNext_label]; simp [hc'_lt, hc'_get, hcw_mem]
      · dsimp only [cf2] at hcw_le
        by_cases hlt_cw : cw.1 < c.1
        · exact lt_of_le_of_lt (survIdx_le_self B _ _ hc'_idx) hlt_cw
        · have heq_cw : cw.1 = c.1 := by omega
          rcases eq_or_lt_of_le hfc with hfeq | hflt
          · have hcw_f : cw = ⟨f, hf2⟩ := Fin.ext (by dsimp only; omega)
            rw [hcw_f, hdead] at hcw_alive; cases hcw_alive
          · have := survIdx_lt_self_of_dead B (pitermanRun B w t) (w t) hdead
              (show (⟨f, hf2⟩ : Fin (2 * m)).1 < cw.1 by dsimp only; omega) hc'_idx
            omega
    -- Build the monotone non-increasing tracked child sequence `cs : ℕ → Fin m` for `t₂ + 1 + d`
    let CState (d : ℕ) := { c : Fin m //
      c.1 < (pitermanRun B w (t₂ + 1 + d)).size ∧
      (pitermanRun B w (t₂ + 1 + d)).parent c = some uf ∧
      ρ (t₂ + 1 + d) ∈ (pitermanRun B w (t₂ + 1 + d)).label c }
    let cnext : ∀ d, CState d → CState (d + 1) := fun d x =>
      let ex := hchild_step (t₂ + 1 + d) (by omega) x.1 x.2.1 x.2.2.1 x.2.2.2
      ⟨ex.choose, ex.choose_spec.2.1, ex.choose_spec.2.2.1, ex.choose_spec.2.2.2.1⟩
    let cs : ∀ d, CState d :=
      Nat.rec ⟨hchild_init.choose, hchild_init.choose_spec⟩ cnext
    have hcs_anti : ∀ d, (cs (d + 1)).1.1 ≤ (cs d).1.1 := fun d =>
      (hchild_step (t₂ + 1 + d) (by omega) (cs d).1 (cs d).2.1 (cs d).2.2.1
        (cs d).2.2.2).choose_spec.1
    have hcs_drop : ∀ d (hf2 : f < 2 * m), f ≤ (cs d).1.1 →
        isAlive B (pitermanRun B w (t₂ + 1 + d)) (w (t₂ + 1 + d)) ⟨f, hf2⟩ = false →
        (cs (d + 1)).1.1 < (cs d).1.1 := fun d hf2 hle hdead =>
      (hchild_step (t₂ + 1 + d) (by omega) (cs d).1 (cs d).2.1 (cs d).2.2.1
        (cs d).2.2.2).choose_spec.2.2.2.2 hf2 hle hdead
    -- `cs` achieves its minimum `c*` at some `d₃`, and stays constant `= c*` for all `d ≥ d₃`!
    have hex_min : ∃ v : ℕ, ∃ d, (cs d).1.1 = v := ⟨(cs 0).1.1, 0, rfl⟩
    let cstar := Nat.find hex_min
    obtain ⟨d₃, hd₃⟩ := Nat.find_spec hex_min
    have hcs_eq : ∀ d ≥ d₃, (cs d).1.1 = cstar := by
      intro d hd
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
      induction k with
      | zero => simpa using hd₃
      | succ k ih =>
        have hstep_eq : (cs (d₃ + (k + 1))).1.1 = (cs (d₃ + k + 1)).1.1 :=
          congrArg (fun d => (cs d).1.1) (Nat.add_assoc d₃ k 1).symm
        rw [hstep_eq]
        have hle := (hcs_anti (d₃ + k)).trans (le_of_eq (ih (by omega)))
        have hge : cstar ≤ (cs (d₃ + k + 1)).1.1 := Nat.find_min' hex_min ⟨d₃ + k + 1, rfl⟩
        omega
    -- Check the 2 cases for `cstar` vs `f`!
    have hcstar_lt_m : cstar < m := by
      have h := (cs d₃).1.2; rw [hd₃] at h; exact h
    rcases lt_or_ge cstar f with hlt | hge
    · -- Case 1: `cstar < f`: then `cstar ∈ Good` and `u < cstar`, contradicting `u = max Good`!
      have hcstar_good : cstar ∈ Good := by
        simp only [Good, Finset.mem_filter, Finset.mem_range]
        refine ⟨hlt, t₂ + 1 + d₃, by omega, fun t ht => ?_⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
        have heq_cs : (cs (d₃ + k)).1 = ⟨cstar, hcstar_lt_m⟩ := Fin.ext (hcs_eq (d₃ + k) (by omega))
        have hsz := (cs (d₃ + k)).2.1
        have hmem := (cs (d₃ + k)).2.2.2
        have hteq : t₂ + 1 + (d₃ + k) = t₂ + 1 + d₃ + k := by omega
        rw [heq_cs, hteq] at hsz hmem
        exact ⟨hcstar_lt_m, hsz, hmem⟩
      have hle_u := hu_max cstar hcstar_good
      have hu_lt_cstar : u < cstar := by
        have hpar := (cs d₃).2.2.1
        have hsz := (cs d₃).2.1
        by_cases hc0 : (cs d₃).1.1 = 0
        · have h0 : (cs d₃).1 = zf := Fin.ext hc0
          rw [h0, (pitermanRun B w (t₂ + 1 + d₃)).hroot hm] at hpar; cases hpar
        · obtain ⟨p', hp', hlt'⟩ := (pitermanRun B w (t₂ + 1 + d₃)).hparent_active (cs d₃).1
            (by omega) hsz
          rw [hpar, Option.some.injEq] at hp'; subst hp'
          rw [hd₃] at hlt'; exact hlt'
      omega
    · -- Case 2: `f ≤ cstar`: since `cstar < m`, `f < m`, so at the next `t₄ ≥ t₂ + 1 + d₃` with
      -- `pitermanPrio = 2 * f + 1`, `f` dies and `cs` strictly drops below `cstar`!
      obtain ⟨t₄, ht₄_ge, ht₄_eq⟩ := (Filter.frequently_atTop.mp hc_freq) (t₂ + 1 + d₃)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht₄_ge
      have hteq : t₂ + 1 + d₃ + k = t₂ + 1 + (d₃ + k) := by omega
      rw [hteq] at ht₄_eq
      rw [hc_eq] at ht₄_eq
      have hsz4 := (cs (d₃ + k)).2.1
      rw [pitermanPrio_eq, pitermanMinPrio_eq] at ht₄_eq
      simp only [show (pitermanRun B w (t₂ + 1 + (d₃ + k))).size ≠ 0 by omega, ↓reduceIte] at ht₄_eq
      have hf_eq_f : pitermanF B (pitermanRun B w (t₂ + 1 + (d₃ + k))) (w (t₂ + 1 + (d₃ + k))) =
          f := by omega
      obtain ⟨_, hf2, hdead⟩ :=
        (pitermanF_spec B (pitermanRun B w (t₂ + 1 + (d₃ + k))) (w (t₂ + 1 + (d₃ + k)))).1
          (by omega)
      simp only [hf_eq_f] at hdead
      have hdrop := hcs_drop (d₃ + k) (by omega)
        (by rw [hcs_eq (d₃ + k) (by omega)]; exact hge) hdead
      rw [hcs_eq (d₃ + k + 1) (by omega), hcs_eq (d₃ + k) (by omega)] at hdrop
      omega

/-! ### Part 4: Two-Way Equivalence and Complemented Max-Parity Form -/

/-- **Piterman (2006) Determinization Theorem**: An `m`-state nondeterministic Büchi automaton `B`
accepts an infinite word `w` iff its Piterman–Safra deterministic parity automaton accepts `w`. -/
theorem piterman_accepts_iff {m : ℕ} {α : Type*} (B : NBA m α) (w : ℕ → α) :
    B.Accepts w ↔ pitermanMinAccepts B w :=
  ⟨piterman_complete B w, piterman_sound B w⟩

/-- Complemented max-parity characterization: `B` rejects `w` iff the complemented Piterman
max-parity priority stream `2 * m + 3 - pitermanPrio B w t` satisfies `MaxParityWin`. -/
theorem piterman_not_accepts_iff_maxParity {m : ℕ} {α : Type*} {V : Type*}
    (B : NBA m α) (w : ℕ → α) (χ : V → ℕ) (seq : ωSequence V)
    (hχ : ∀ t, χ (seq t) = pitermanCompMaxPrio B w t) :
    ¬ B.Accepts w ↔ seq ∈ MaxParityWin χ := by
  rw [piterman_accepts_iff]
  obtain ⟨c, hc_le, hc_freq, hc_ev⟩ :=
    exists_min_infOcc_of_le (pitermanPrio B w) fun t => (pitermanMinPrio_bounds B _ _).2
  have hc_pos : 1 ≤ c := by
    obtain ⟨t, ht⟩ := hc_freq.exists; rw [← ht]; exact (pitermanMinPrio_bounds B _ _).1
  have hmin_iff : pitermanMinAccepts B w ↔ Even c := by
    constructor
    · rintro ⟨c', hc'_ev, hc'_freq, hc'_lb⟩
      have h1 : c ≤ c' := by
        obtain ⟨t, ht1, ht2⟩ := (hc'_freq.and_eventually hc_ev).exists; omega
      have h2 : c' ≤ c := by
        obtain ⟨t, ht1, ht2⟩ := (hc_freq.and_eventually hc'_lb).exists; omega
      have : c = c' := by omega
      rwa [this]
    · intro hev; exact ⟨c, hev, hc_freq, hc_ev⟩
  rw [hmin_iff]
  let d := 2 * m + 3 - c
  have hd_freq : ∃ᶠ t in atTop, χ (seq t) = d :=
    hc_freq.mono fun t ht => by rw [hχ t, pitermanCompMaxPrio_eq, ht]
  have hd_ub : ∀ᶠ t in atTop, χ (seq t) ≤ d :=
    hc_ev.mono fun t ht => by
      rw [hχ t, pitermanCompMaxPrio_eq]
      have := (pitermanMinPrio_bounds B (pitermanRun B w t) (w t)).2
      omega
  have hmem : d ∈ ωSequence.infOcc (seq.map χ) := by
    simpa [mem_infOcc_iff, Filter.Frequently] using hd_freq
  have hub : ∀ x ∈ ωSequence.infOcc (seq.map χ), x ≤ d := by
    intro x hx
    have hx' : ∃ᶠ t in atTop, χ (seq t) = x := by
      simpa [mem_infOcc_iff, Filter.Frequently] using hx
    obtain ⟨t, h1, h2⟩ := (hx'.and_eventually hd_ub).exists; omega
  have hsup : sSup (ωSequence.infOcc (seq.map χ)) = d :=
    le_antisymm (csSup_le ⟨d, hmem⟩ hub) (le_csSup ⟨d, hub⟩ hmem)
  simp only [mem_maxParityWin_iff, hsup]
  constructor
  · intro hnot
    have hodd : Odd c := Nat.not_even_iff_odd.mp hnot
    obtain ⟨k, rfl⟩ := hodd
    exact ⟨⟨d, hmem⟩, ⟨d, hub⟩, ⟨m + 1 - k, by dsimp [d]; omega⟩⟩
  · rintro ⟨_, _, ⟨k, hk⟩⟩ ⟨j, rfl⟩
    dsimp [d] at hk; omega

end Papers.arxiv_1602_00912
