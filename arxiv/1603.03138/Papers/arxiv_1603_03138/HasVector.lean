module

public import Papers.arxiv_1603_03138.Defs
import Papers.arxiv_1603_03138.Inversions
import Papers.arxiv_1603_03138.DihedralLemmas

/-!
# Braid-Move Transformation of the Subword Vector

This module formalizes Theorem 4.2 (Equation (10), Section 4) of Alexander Postnikov and Darij
Grinberg, *Proof of a conjecture of Bergeron, Ceballos and Labbé* (`arXiv:1603.03138v6`, `bcl.tex`,
dated October 25, 2017 with corrections June 13, 2026; published in *New York Journal of
Mathematics*, Vol. 23 (2017), pp. 1581–1610), for an arbitrary Coxeter system
`cs : CoxeterSystem M W` without finiteness assumptions on `B` or `W`.

When a reduced word `b` is obtained from a reduced word `a` by an `(s, t)`-braid move and `q : W`
witnesses the reversal of the contiguous factor `conjWord q (rhoWord s t)` in `cs.leftInvSeq a` to
obtain `cs.leftInvSeq b`, setting `s' = q * s * q⁻¹` and `t' = q * t * q⁻¹` yields
`(s', t'), (t', s') ∈ conjBraidPairs cs` and
`hasVec cs b = hasVec cs a - Finsupp.single (s', t') 1 + Finsupp.single (t', s') 1`.

## Main results

* `Papers.arxiv_1603_03138.hasSubword_eq_one_and_zero_of_factor_reverse`:
  `hasSubword cs (s', t') a = 1` and `hasSubword cs (s', t') b = 0`.
* `Papers.arxiv_1603_03138.hasSubword_eq_of_factor_reverse`:
  every `r : conjBraidPairs cs` distinct from `(s', t')` and `(t', s')` satisfies
  `hasSubword cs r b = hasSubword cs r a`.
* `Papers.arxiv_1603_03138.hasVec_eq_sub_add_of_factor_reverse`:
  Equation (10) for any reduced words `a, b` whose left inversion sequences differ by reversing a
  contiguous factor `conjWord q (rhoWord s t)`.
* `Papers.arxiv_1603_03138.hasVec_of_isSimpleBraidMove`:
  the `q`-parameterized form of Theorem 4.2 for `IsSimpleBraidMove cs s t a.1 b.1`.
* `Papers.arxiv_1603_03138.exists_hasVec_eq_sub_add`:
  existential form of Theorem 4.2 eliminating `q` via Proposition 3.6(b).
* `Papers.arxiv_1603_03138.exists_hasVec_eq_sub_add_of_reducedWordArc`:
  arc-colored form of Theorem 4.2 for `ReducedWordArc cs a b c`.
-/

public section

namespace Papers.arxiv_1603_03138

open CoxeterSystem
open scoped List

section SublistHelpers

private lemma sublist_append_split {α : Type*} {l l₁ l₂ : List α} (h : l <+ l₁ ++ l₂) :
    ∃ u v : List α, l = u ++ v ∧ u <+ l₁ ∧ v <+ l₂ := by
  induction l₁ generalizing l with
  | nil =>
    exact ⟨[], l, by simp, List.Sublist.slnil, by simpa using h⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | cons _ h' =>
      obtain ⟨u, v, rfl, hu, hv⟩ := ih h'
      exact ⟨u, v, rfl, List.Sublist.cons x hu, hv⟩
    | cons_cons _ h' =>
      obtain ⟨u, v, rfl, hu, hv⟩ := ih h'
      exact ⟨x :: u, v, rfl, List.Sublist.cons_cons x hu, hv⟩

private lemma sublist_append_three {α : Type*} {l pre mid suf : List α}
    (h : l <+ pre ++ mid ++ suf) :
    ∃ l₁ l₂ l₃ : List α, l = l₁ ++ l₂ ++ l₃ ∧ l₁ <+ pre ∧ l₂ <+ mid ∧ l₃ <+ suf := by
  obtain ⟨l₁₂, l₃, rfl, h₁₂, h₃⟩ := sublist_append_split h
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := sublist_append_split h₁₂
  exact ⟨l₁, l₂, l₃, rfl, h₁, h₂, h₃⟩

private lemma sublist_reverse_of_length_le_one {α : Type*} {l mid : List α}
    (h : l <+ mid) (hlen : l.length ≤ 1) : l <+ mid.reverse := by
  have hrev : l.reverse = l := by
    match l with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => simp at hlen
  rw [← hrev]
  exact h.reverse

end SublistHelpers

section HasVectorBraidMove

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma factor_reverse_symm {a b : List B} {s t : W} (hp : (s, t) ∈ braidPairs cs) {q : W}
    (hq : ∃ pre₁ suf₁ : List W,
      cs.leftInvSeq a = pre₁ ++ conjWord q (rhoWord s t) ++ suf₁ ∧
      cs.leftInvSeq b = pre₁ ++ (conjWord q (rhoWord s t)).reverse ++ suf₁) :
    ∃ pre₁ suf₁ : List W,
      cs.leftInvSeq b = pre₁ ++ conjWord q (rhoWord t s) ++ suf₁ ∧
      cs.leftInvSeq a = pre₁ ++ (conjWord q (rhoWord t s)).reverse ++ suf₁ := by
  obtain ⟨pre₁, suf₁, ha, hb⟩ := hq
  have hs : s * s = 1 := (braidPairs_isReflection_left cs hp).mul_self
  have ht : t * t = 1 := (braidPairs_isReflection_right cs hp).mul_self
  have hrev : conjWord q (rhoWord t s) = (conjWord q (rhoWord s t)).reverse :=
    conjWord_rhoWord_swap_eq_reverse q hs ht
  refine ⟨pre₁, suf₁, ?_, ?_⟩
  · rwa [hrev]
  · rwa [hrev, List.reverse_reverse]

private lemma eq_conj_of_sublist_left_not_right {a b : List B} {s t : W}
    (ha : cs.IsReduced a) (hp : (s, t) ∈ braidPairs cs) {q : W}
    (hq : ∃ pre₁ suf₁ : List W,
      cs.leftInvSeq a = pre₁ ++ conjWord q (rhoWord s t) ++ suf₁ ∧
      cs.leftInvSeq b = pre₁ ++ (conjWord q (rhoWord s t)).reverse ++ suf₁)
    {r : conjBraidPairs cs}
    (hr_a : rhoWord r.1.1 r.1.2 <+ cs.leftInvSeq a)
    (hr_b : ¬ (rhoWord r.1.1 r.1.2 <+ cs.leftInvSeq b)) :
    r.1.1 = q * s * q⁻¹ ∧ r.1.2 = q * t * q⁻¹ := by
  set s' : W := q * s * q⁻¹
  set t' : W := q * t * q⁻¹
  set u : W := r.1.1
  set v : W := r.1.2
  have hp' : (s', t') ∈ conjBraidPairs cs :=
    conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs hp)
  have hs' : cs.IsReflection s' := conjBraidPairs_isReflection_left cs hp'
  have ht' : cs.IsReflection t' := conjBraidPairs_isReflection_right cs hp'
  have hord' : orderOf (s' * t') ≠ 0 := conjBraidPairs_orderOf_ne_zero cs hp'
  have hu_ref : cs.IsReflection u := conjBraidPairs_isReflection_left cs r.2
  have hv_ref : cs.IsReflection v := conjBraidPairs_isReflection_right cs r.2
  have hord_uv : orderOf (u * v) ≠ 0 := conjBraidPairs_orderOf_ne_zero cs r.2
  obtain ⟨pre₁, suf₁, ha_eq, hb_eq⟩ := hq
  rw [conjWord_rhoWord] at ha_eq hb_eq
  have hsub_a : rhoWord u v <+ pre₁ ++ rhoWord s' t' ++ suf₁ := ha_eq ▸ hr_a
  have hnot_b : ¬ (rhoWord u v <+ pre₁ ++ (rhoWord s' t').reverse ++ suf₁) := hb_eq ▸ hr_b
  obtain ⟨l₁, l₂, l₃, hl_eq, h₁, h₂, h₃⟩ := sublist_append_three hsub_a
  have hl₂_ge : 2 ≤ l₂.length := by
    by_contra hlt
    have hle : l₂.length ≤ 1 := by omega
    have h₂_rev : l₂ <+ (rhoWord s' t').reverse := sublist_reverse_of_length_le_one h₂ hle
    exact hnot_b (hl_eq ▸ (h₁.append h₂_rev).append h₃)
  set g : ℕ := l₁.length
  have hlen_l : (rhoWord u v).length = l₁.length + l₂.length + l₃.length := by
    rw [hl_eq, List.length_append, List.length_append]
  have hg_lt : g < orderOf (u * v) := by
    rw [← length_rhoWord u v, hlen_l]
    omega
  have hg1_lt : g + 1 < orderOf (u * v) := by
    rw [← length_rhoWord u v, hlen_l]
    omega
  have hl_get_g : (rhoWord u v)[g]'(by simpa using hg_lt) = l₂[0]'(by omega) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, hl_eq, List.append_assoc,
      List.getElem?_append_right (le_refl l₁.length), Nat.sub_self,
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem]
  have hl_get_g1 : (rhoWord u v)[g + 1]'(by simpa using hg1_lt) = l₂[1]'(by omega) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, hl_eq, List.append_assoc,
      List.getElem?_append_right (by omega : l₁.length ≤ g + 1)]
    have hsub : g + 1 - l₁.length = 1 := by omega
    rw [hsub, List.getElem?_append_left (by omega), List.getElem?_eq_getElem]
  have hpow_g_mid : (u * v) ^ g * u ∈ rhoWord s' t' := by
    rw [← getElem_rhoWord u v g hg_lt, hl_get_g]
    exact h₂.subset (List.getElem_mem _)
  have hpow_g1_mid : (u * v) ^ (g + 1) * u ∈ rhoWord s' t' := by
    rw [← getElem_rhoWord u v (g + 1) hg1_lt, hl_get_g1]
    exact h₂.subset (List.getElem_mem _)
  have huv_dih : u ∈ dihedralSubgroup s' t' ∧ v ∈ dihedralSubgroup s' t' :=
    mem_of_pow_mul_mem (dihedralSubgroup s' t')
      (rhoWord_mem_dihedralSubgroup_of_mem hpow_g_mid)
      (rhoWord_mem_dihedralSubgroup_of_mem hpow_g1_mid)
  have hu_mid : u ∈ rhoWord s' t' :=
    mem_rhoWord_of_isReflection_of_mem_dihedralSubgroup cs hs' ht' hord' hu_ref huv_dih.1
  have hv_mid : v ∈ rhoWord s' t' :=
    mem_rhoWord_of_isReflection_of_mem_dihedralSubgroup cs hs' ht' hord' hv_ref huv_dih.2
  have hnodup : (pre₁ ++ rhoWord s' t' ++ suf₁).Nodup := ha_eq ▸ prop_Invsles_a cs ha
  have hnodup_outer := List.nodup_append.mp hnodup
  have hnodup_inner := List.nodup_append.mp hnodup_outer.1
  have hdisj_pre_mid : ∀ x ∈ pre₁, x ∉ rhoWord s' t' :=
    fun x hx hx' ↦ hnodup_inner.2.2 x hx x hx' rfl
  have hdisj_mid_suf : ∀ x ∈ rhoWord s' t', x ∉ suf₁ :=
    fun x hx hx' ↦ hnodup_outer.2.2 x (List.mem_append_right pre₁ hx) x hx' rfl
  have hl₁ : l₁ = [] := by
    cases l₁ with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hx_pre : x ∈ pre₁ := h₁.subset (by simp)
      have hl_head : (rhoWord u v).head? = some x := by
        rw [hl_eq]
        simp
      have hxu : x = u := Option.some.inj (hl_head.symm.trans (rhoWord_head?_eq hord_uv))
      exact hdisj_pre_mid x hx_pre (hxu ▸ hu_mid)
  have hl₃ : l₃ = [] := by
    by_contra hne
    have hx_suf : l₃.getLast hne ∈ suf₁ := h₃.subset (List.getLast_mem hne)
    have hl_last : (rhoWord u v).getLast? = some (l₃.getLast hne) := by
      rw [hl_eq, List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne]
    have hxv : l₃.getLast hne = v :=
      Option.some.inj (hl_last.symm.trans (rhoWord_getLast?_eq hv_ref.mul_self hord_uv))
    exact hdisj_mid_suf v hv_mid (hxv ▸ hx_suf)
  have hsub_mid : rhoWord u v <+ rhoWord s' t' := by
    rw [hl_eq, hl₁, hl₃]
    simpa using h₂
  have hord_eq : orderOf (s' * t') = orderOf (u * v) := by
    rw [orderOf_conj_mul_conj]
    exact orderOf_mul_eq_of_mem_dihedralSubgroup_conj' cs hp r.2 huv_dih.1 huv_dih.2
  have hrho_eq : rhoWord u v = rhoWord s' t' :=
    hsub_mid.eq_of_length (by rw [length_rhoWord, length_rhoWord, hord_eq])
  have hu_eq : u = s' := by
    have hhead : (rhoWord u v).head? = (rhoWord s' t').head? := congrArg List.head? hrho_eq
    rw [rhoWord_head?_eq hord_uv, rhoWord_head?_eq hord'] at hhead
    exact Option.some.inj hhead
  have hv_eq : v = t' := by
    have hlast : (rhoWord u v).getLast? = (rhoWord s' t').getLast? :=
      congrArg List.getLast? hrho_eq
    rw [rhoWord_getLast?_eq hv_ref.mul_self hord_uv,
      rhoWord_getLast?_eq ht'.mul_self hord'] at hlast
    exact Option.some.inj hlast
  exact ⟨hu_eq, hv_eq⟩

/-- If `cs.leftInvSeq b` is obtained from `cs.leftInvSeq a` by reversing a contiguous factor
`conjWord q (rhoWord s t)` with `(s, t) ∈ braidPairs cs` and `b` reduced, then the conjugated pair
`(q * s * q⁻¹, q * t * q⁻¹)` has subword indicator `1` in `a` and `0` in `b`. -/
theorem hasSubword_eq_one_and_zero_of_factor_reverse
    {a b : List B} {s t : W} (hb : cs.IsReduced b) (hp : (s, t) ∈ braidPairs cs) (q : W)
    (hq : ∃ pre₁ suf₁ : List W,
      cs.leftInvSeq a = pre₁ ++ conjWord q (rhoWord s t) ++ suf₁ ∧
      cs.leftInvSeq b = pre₁ ++ (conjWord q (rhoWord s t)).reverse ++ suf₁) :
    hasSubword cs
        ⟨(q * s * q⁻¹, q * t * q⁻¹),
          conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs hp)⟩ a = 1 ∧
      hasSubword cs
        ⟨(q * s * q⁻¹, q * t * q⁻¹),
          conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs hp)⟩ b = 0 := by
  set s' : W := q * s * q⁻¹
  set t' : W := q * t * q⁻¹
  have hp' : (s', t') ∈ conjBraidPairs cs :=
    conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs hp)
  have hs' : cs.IsReflection s' := conjBraidPairs_isReflection_left cs hp'
  have ht' : cs.IsReflection t' := conjBraidPairs_isReflection_right cs hp'
  have hne' : s' ≠ t' := conjBraidPairs_ne cs hp'
  have hord' : orderOf (s' * t') ≠ 0 := conjBraidPairs_orderOf_ne_zero cs hp'
  obtain ⟨pre₁, suf₁, ha_eq, hb_eq⟩ := hq
  rw [conjWord_rhoWord] at ha_eq hb_eq
  have hsub_a : rhoWord s' t' <+ cs.leftInvSeq a := by
    rw [ha_eq]
    exact (List.sublist_append_right pre₁ (rhoWord s' t')).trans
      (List.sublist_append_left (pre₁ ++ rhoWord s' t') suf₁)
  have hsub_b_swap : rhoWord t' s' <+ cs.leftInvSeq b := by
    rw [hb_eq, ← rhoWord_swap_eq_reverse hs'.mul_self ht'.mul_self]
    exact (List.sublist_append_right pre₁ (rhoWord t' s')).trans
      (List.sublist_append_left (pre₁ ++ rhoWord t' s') suf₁)
  have hnot_b : ¬ (rhoWord s' t' <+ cs.leftInvSeq b) := fun hsub_b ↦
    not_both_sublist_rhoWord_of_isReduced cs hb hs' ht' hne' hord' ⟨hsub_b, hsub_b_swap⟩
  exact ⟨(hasSubword_eq_one_iff cs ⟨(s', t'), hp'⟩ a).mpr hsub_a,
    (hasSubword_eq_zero_iff cs ⟨(s', t'), hp'⟩ b).mpr hnot_b⟩

/-- If `a` and `b` are reduced words whose left inversion sequences differ by reversing a contiguous
factor `conjWord q (rhoWord s t)` with `(s, t) ∈ braidPairs cs`, then every conjugate braid pair
`r : conjBraidPairs cs` other than `(q * s * q⁻¹, q * t * q⁻¹)` and `(q * t * q⁻¹, q * s * q⁻¹)`
has the same subword indicator in `a` and `b`. -/
theorem hasSubword_eq_of_factor_reverse
    {a b : List B} {s t : W} (ha : cs.IsReduced a) (hb : cs.IsReduced b)
    (hp : (s, t) ∈ braidPairs cs) (q : W)
    (hq : ∃ pre₁ suf₁ : List W,
      cs.leftInvSeq a = pre₁ ++ conjWord q (rhoWord s t) ++ suf₁ ∧
      cs.leftInvSeq b = pre₁ ++ (conjWord q (rhoWord s t)).reverse ++ suf₁)
    {r : conjBraidPairs cs}
    (hr₁ : r ≠ ⟨(q * s * q⁻¹, q * t * q⁻¹),
      conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs hp)⟩)
    (hr₂ : r ≠ ⟨(q * t * q⁻¹, q * s * q⁻¹),
      conjBraidPairs_conj_mem cs q
        (braidPairs_subset_conjBraidPairs cs ((braidPairs_swap_iff cs).mpr hp))⟩) :
    hasSubword cs r b = hasSubword cs r a := by
  rcases hasSubword_mem_zero_one cs r a with ha0 | ha1 <;>
    rcases hasSubword_mem_zero_one cs r b with hb0 | hb1
  · rw [ha0, hb0]
  · exfalso
    have hq_symm := factor_reverse_symm cs hp hq
    have hp_swap : (t, s) ∈ braidPairs cs := (braidPairs_swap_iff cs).mpr hp
    have ⟨h1, h2⟩ := eq_conj_of_sublist_left_not_right cs hb hp_swap hq_symm
      ((hasSubword_eq_one_iff cs r b).mp hb1) ((hasSubword_eq_zero_iff cs r a).mp ha0)
    exact hr₂ (Subtype.ext (Prod.ext h1 h2))
  · exfalso
    have ⟨h1, h2⟩ := eq_conj_of_sublist_left_not_right cs ha hp hq
      ((hasSubword_eq_one_iff cs r a).mp ha1) ((hasSubword_eq_zero_iff cs r b).mp hb0)
    exact hr₁ (Subtype.ext (Prod.ext h1 h2))
  · rw [ha1, hb1]

/-- Theorem 4.2 (Equation (10)) for any reduced words `a` and `b` whose left inversion sequences
differ by reversing a contiguous factor `conjWord q (rhoWord s t)` with `(s, t) ∈ braidPairs cs`:
`hasVec cs b = hasVec cs a - Finsupp.single (s', t') 1 + Finsupp.single (t', s') 1`
where `s' = q * s * q⁻¹` and `t' = q * t * q⁻¹`. -/
theorem hasVec_eq_sub_add_of_factor_reverse
    {a b : List B} {s t : W} (ha : cs.IsReduced a) (hb : cs.IsReduced b)
    (hp : (s, t) ∈ braidPairs cs) (q : W)
    (hq : ∃ pre₁ suf₁ : List W,
      cs.leftInvSeq a = pre₁ ++ conjWord q (rhoWord s t) ++ suf₁ ∧
      cs.leftInvSeq b = pre₁ ++ (conjWord q (rhoWord s t)).reverse ++ suf₁) :
    hasVec cs b =
      hasVec cs a -
        Finsupp.single
          ⟨(q * s * q⁻¹, q * t * q⁻¹),
            conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs hp)⟩ 1 +
        Finsupp.single
          ⟨(q * t * q⁻¹, q * s * q⁻¹),
            conjBraidPairs_conj_mem cs q
              (braidPairs_subset_conjBraidPairs cs ((braidPairs_swap_iff cs).mpr hp))⟩ 1 := by
  set p' : conjBraidPairs cs :=
    ⟨(q * s * q⁻¹, q * t * q⁻¹),
      conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs hp)⟩
  set p'_swap : conjBraidPairs cs :=
    ⟨(q * t * q⁻¹, q * s * q⁻¹),
      conjBraidPairs_conj_mem cs q
        (braidPairs_subset_conjBraidPairs cs ((braidPairs_swap_iff cs).mpr hp))⟩
  have hne : p' ≠ p'_swap := by
    intro h
    have h1 : q * s * q⁻¹ = q * t * q⁻¹ := congrArg (fun x : conjBraidPairs cs ↦ x.1.1) h
    exact conjBraidPairs_ne cs p'.2 h1
  have hclaim2 : hasSubword cs p' a = 1 ∧ hasSubword cs p' b = 0 :=
    hasSubword_eq_one_and_zero_of_factor_reverse cs hb hp q hq
  have hclaim3 : hasSubword cs p'_swap b = 1 ∧ hasSubword cs p'_swap a = 0 :=
    hasSubword_eq_one_and_zero_of_factor_reverse cs ha ((braidPairs_swap_iff cs).mpr hp) q
      (factor_reverse_symm cs hp hq)
  ext r
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, hasVec_apply]
  by_cases hr₁ : r = p'
  · subst hr₁
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, hclaim2.1, hclaim2.2]
    omega
  · by_cases hr₂ : r = p'_swap
    · subst hr₂
      rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same, hclaim3.1, hclaim3.2]
      omega
    · rw [Finsupp.single_eq_of_ne hr₁, Finsupp.single_eq_of_ne hr₂,
        hasSubword_eq_of_factor_reverse cs ha hb hp q hq hr₁ hr₂]
      omega

/-- Theorem 4.2 (Equation (10)) for an `(s, t)`-braid move between reduced expressions `a` and `b`
for `w`, parameterized by any `q : W` witnessing the reversal of `conjWord q (rhoWord s t)` in
`cs.leftInvSeq a` to obtain `cs.leftInvSeq b`. -/
theorem hasVec_of_isSimpleBraidMove {w s t : W} (a b : ReducedWord cs w)
    (hmove : IsSimpleBraidMove cs s t a.1 b.1) (q : W)
    (hq : ∃ pre₁ suf₁ : List W,
      cs.leftInvSeq a.1 = pre₁ ++ conjWord q (rhoWord s t) ++ suf₁ ∧
      cs.leftInvSeq b.1 = pre₁ ++ (conjWord q (rhoWord s t)).reverse ++ suf₁) :
    hasVec cs b.1 =
      hasVec cs a.1 -
        Finsupp.single
          ⟨(q * s * q⁻¹, q * t * q⁻¹),
            conjBraidPairs_conj_mem cs q
              (braidPairs_subset_conjBraidPairs cs hmove.mem_braidPairs)⟩ 1 +
        Finsupp.single
          ⟨(q * t * q⁻¹, q * s * q⁻¹),
            conjBraidPairs_conj_mem cs q
              (braidPairs_subset_conjBraidPairs cs
                ((braidPairs_swap_iff cs).mpr hmove.mem_braidPairs))⟩ 1 :=
  hasVec_eq_sub_add_of_factor_reverse cs a.2.1 b.2.1 hmove.mem_braidPairs q hq

/-- Existential form of Theorem 4.2 (Equation (10)): if reduced expressions `a` and `b` for `w`
are related by a simple braid move for `p : braidPairs cs`, then there exists `q : W` such that
`hasVec cs b.1 = hasVec cs a.1 - Finsupp.single p' 1 + Finsupp.single p'_swap 1` where
`p' = (q * p.1.1 * q⁻¹, q * p.1.2 * q⁻¹)`. -/
theorem exists_hasVec_eq_sub_add {w : W} (a b : ReducedWord cs w) (p : braidPairs cs)
    (hmove : IsSimpleBraidMove cs p.1.1 p.1.2 a.1 b.1) :
    ∃ q : W,
      hasVec cs b.1 =
        hasVec cs a.1 -
          Finsupp.single
            ⟨(q * p.1.1 * q⁻¹, q * p.1.2 * q⁻¹),
              conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs p.2)⟩ 1 +
          Finsupp.single
            ⟨(q * p.1.2 * q⁻¹, q * p.1.1 * q⁻¹),
              conjBraidPairs_conj_mem cs q
                (braidPairs_subset_conjBraidPairs cs ((braidPairs_swap_iff cs).mpr p.2))⟩ 1 := by
  obtain ⟨_, q, hq⟩ := prop_Invsles_b cs a b hmove
  exact ⟨q, hasVec_of_isSimpleBraidMove cs a b hmove q hq⟩

/-- Arc-colored form of Theorem 4.2 (Equation (10)): along any color-`c` arc from `a` to `b` in
the reduced-expression graph, there exists `p' ∈ colorToConjClass cs c` such that
`hasVec cs b.1 = hasVec cs a.1 - Finsupp.single p' 1 + Finsupp.single p'.swap 1`. -/
theorem exists_hasVec_eq_sub_add_of_reducedWordArc {w : W} {a b : ReducedWord cs w}
    {c : BraidColor cs} (harc : ReducedWordArc cs a b c) :
    ∃ p' : conjBraidPairs cs,
      p' ∈ colorToConjClass cs c ∧
      hasVec cs b.1 =
        hasVec cs a.1 - Finsupp.single p' 1 +
          Finsupp.single ⟨p'.1.swap, (conjBraidPairs_swap_iff cs).mpr p'.2⟩ 1 := by
  obtain ⟨p, rfl, hmove⟩ := (reducedWordArc_iff cs a b c).mp harc
  obtain ⟨q, hvec⟩ := exists_hasVec_eq_sub_add cs a b p hmove
  refine ⟨⟨(q * p.1.1 * q⁻¹, q * p.1.2 * q⁻¹),
    conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs p.2)⟩, ?_, hvec⟩
  exact (mem_colorToConjClass_iff_eq_braidColorMk cs p q (braidColorMk cs p)).mpr rfl

end HasVectorBraidMove

end Papers.arxiv_1603_03138
