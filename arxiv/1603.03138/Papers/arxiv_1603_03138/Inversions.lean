module

public import Papers.arxiv_1603_03138.Defs
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.ZMod.Defs

/-!
# Dihedral Subgroups, Reflection Words, and Inversion Sequences

This module formalizes Section 3 (Propositions 3.3, 3.6, and 3.7, together with Definition 3.4)
of Alexander Postnikov and Darij Grinberg, *Proof of a conjecture of Bergeron, Ceballos and Labbé*
(`arXiv:1603.03138v6`, `bcl.tex`, dated October 25, 2017 with corrections June 13, 2026; published
in *New York Journal of Mathematics*, Vol. 23 (2017), pp. 1581–1610), for an arbitrary Coxeter
system `cs : CoxeterSystem M W` without finiteness assumptions on `B` or `W`.

## Main results

* **Proposition 3.3**: `Papers.arxiv_1603_03138.rhoWord_isReflection_of_mem`,
  `Papers.arxiv_1603_03138.rhoWord_mem_dihedralSubgroup_of_mem`,
  `Papers.arxiv_1603_03138.rhoWord_nodup`,
  `Papers.arxiv_1603_03138.mem_rhoWord_of_isReflection_of_mem_dihedralSubgroup`,
  `Papers.arxiv_1603_03138.mem_rhoWord_iff_isReflection_mem_dihedralSubgroup`,
  `Papers.arxiv_1603_03138.rhoWord_swap_eq_reverse`,
  `Papers.arxiv_1603_03138.conjWord_rhoWord_swap_eq_reverse`.
* **Definition 3.4 & Proposition 3.6**: `Papers.arxiv_1603_03138.leftInvSeq_eq_paper_formula`,
  `Papers.arxiv_1603_03138.prop_Invsles_a`, `Papers.arxiv_1603_03138.leftInvSeq_append`,
  `Papers.arxiv_1603_03138.leftInvSeq_leftAlternatingWord`,
  `Papers.arxiv_1603_03138.leftInvSeq_leftBraidWord`,
  `Papers.arxiv_1603_03138.leftInvSeq_of_isBraidMoveAt`,
  `Papers.arxiv_1603_03138.leftInvSeq_of_isSimpleBraidMove`,
  `Papers.arxiv_1603_03138.prop_Invsles_b`.
* **Proposition 3.7**: `Papers.arxiv_1603_03138.subword_rhoWord_unique_indices`,
  `Papers.arxiv_1603_03138.subword_rhoWord_unique_embedding`,
  `Papers.arxiv_1603_03138.prop_has_a`,
  `Papers.arxiv_1603_03138.not_both_sublist_rhoWord_of_isReduced`,
  `Papers.arxiv_1603_03138.prop_has_b`.
-/

public section

namespace Papers.arxiv_1603_03138

open CoxeterSystem
open scoped List

section RhoWordProperties

/-! ### Reflection words in dihedral subgroups -/

section Involutions

variable {W : Type*} [Group W]

private lemma inv_eq_of_mul_self_eq_one {s : W} (hs : s * s = 1) : s⁻¹ = s :=
  inv_eq_of_mul_eq_one_right hs

private lemma mul_pow_inv_of_involutions {s t : W} (hs : s * s = 1) (ht : t * t = 1) (k : ℕ) :
    s * (s * t) ^ k * s = (s * t)⁻¹ ^ k := by
  have hsinv : s⁻¹ = s := inv_eq_of_mul_self_eq_one hs
  have htinv : t⁻¹ = t := inv_eq_of_mul_self_eq_one ht
  have hbase : s * (s * t) * s = (s * t)⁻¹ := by
    calc
      s * (s * t) * s = (s * s) * (t * s) := by simp [mul_assoc]
      _ = t * s := by rw [hs, one_mul]
      _ = (s * t)⁻¹ := by rw [mul_inv_rev, hsinv, htinv]
  rw [← hbase]
  clear hbase hsinv htinv
  induction k with
  | zero => simp [hs]
  | succ n ih =>
    calc
      s * (s * t) ^ (n + 1) * s
        = (s * (s * t) ^ n * s) * (s * (s * t) * s) := by
            rw [pow_succ]
            calc
              s * ((s * t) ^ n * (s * t)) * s
                = s * (s * t) ^ n * (s * s) * (s * t) * s := by rw [hs]; simp [mul_assoc]
              _ = (s * (s * t) ^ n * s) * (s * (s * t) * s) := by simp [mul_assoc]
      _ = (s * (s * t) * s) ^ n * (s * (s * t) * s) := by rw [ih]
      _ = (s * (s * t) * s) ^ (n + 1) := by rw [← pow_succ]

private lemma pow_mul_left_mul_self_of_involutions {s t : W} (hs : s * s = 1) (ht : t * t = 1)
    (k : ℕ) :
    ((s * t) ^ k * s) * ((s * t) ^ k * s) = 1 := by
  calc
    ((s * t) ^ k * s) * ((s * t) ^ k * s)
      = (s * t) ^ k * (s * (s * t) ^ k * s) := by simp [mul_assoc]
    _ = (s * t) ^ k * (s * t)⁻¹ ^ k := by rw [mul_pow_inv_of_involutions hs ht k]
    _ = (s * t) ^ k * ((s * t) ^ k)⁻¹ := by rw [inv_pow]
    _ = 1 := mul_inv_cancel ((s * t) ^ k)

/-- For distinct elements `s, t : W` where `s` is an involution (`s * s = 1`) and `s * t` has
finite order, the order of `s * t` is at least `2`. -/
theorem two_le_orderOf_mul_of_involutions {s t : W} (hs : s * s = 1) (hne : s ≠ t)
    (hord : orderOf (s * t) ≠ 0) :
    2 ≤ orderOf (s * t) := by
  have hne1 : orderOf (s * t) ≠ 1 := by
    rw [ne_eq, orderOf_eq_one_iff]
    intro h1
    have hst : s = t := by
      calc
        s = s * 1 := (mul_one s).symm
        _ = s * (s * t) := by rw [h1]
        _ = (s * s) * t := (mul_assoc s s t).symm
        _ = t := by rw [hs, one_mul]
    exact hne hst
  omega

/-- For involutions `s, t : W`, the products `s * t` and `t * s` have equal order. -/
theorem orderOf_mul_comm_of_involutions {s t : W} (hs : s * s = 1) (ht : t * t = 1) :
    orderOf (t * s) = orderOf (s * t) := by
  have hsinv : s⁻¹ = s := inv_eq_of_mul_self_eq_one hs
  have htinv : t⁻¹ = t := inv_eq_of_mul_self_eq_one ht
  have hts : t * s = (s * t)⁻¹ := by
    rw [mul_inv_rev, hsinv, htinv]
  rw [hts, orderOf_inv]

/-- All entries of `rhoWord s t` are pairwise distinct (Proposition 3.3(a)). -/
theorem rhoWord_nodup (s t : W) : (rhoWord s t).Nodup := by
  rw [rhoWord_def, List.nodup_map_iff_inj_on List.nodup_range]
  intro k₁ hk₁ k₂ hk₂ heq
  rw [List.mem_range] at hk₁ hk₂
  have hpow : (s * t) ^ k₁ = (s * t) ^ k₂ := mul_right_cancel heq
  exact pow_injOn_Iio_orderOf hk₁ hk₂ hpow

/-- Every entry of `rhoWord s t` belongs to `dihedralSubgroup s t`. -/
theorem rhoWord_mem_dihedralSubgroup_of_mem {s t r : W} (hr : r ∈ rhoWord s t) :
    r ∈ dihedralSubgroup s t := by
  obtain ⟨k, _, rfl⟩ := mem_rhoWord_iff.mp hr
  have hs_mem : s ∈ dihedralSubgroup s t := left_mem_dihedralSubgroup s t
  have ht_mem : t ∈ dihedralSubgroup s t := right_mem_dihedralSubgroup s t
  exact mul_mem (pow_mem (mul_mem hs_mem ht_mem) k) hs_mem

/-- Proposition 3.3(b): for involutions `s, t : W`, `rhoWord t s` is the reversal of `rhoWord s t`
(for both finite and infinite order of `s * t`, since `orderOf (s * t) = 0` makes both words
empty). -/
theorem rhoWord_swap_eq_reverse {s t : W} (hs : s * s = 1) (ht : t * t = 1) :
    rhoWord t s = (rhoWord s t).reverse := by
  have hsinv : s⁻¹ = s := inv_eq_of_mul_self_eq_one hs
  have htinv : t⁻¹ = t := inv_eq_of_mul_self_eq_one ht
  have hm : orderOf (t * s) = orderOf (s * t) := orderOf_mul_comm_of_involutions hs ht
  apply List.ext_getElem
  · simp [hm]
  · intro k hk₁ _
    rw [List.getElem_reverse]
    have hk_lt : k < orderOf (s * t) := by simpa [hm] using hk₁
    have hk_ts : k < orderOf (t * s) := by simpa using hk₁
    have hrev_lt : orderOf (s * t) - 1 - k < orderOf (s * t) := by omega
    rw [getElem_rhoWord t s k hk_ts]
    simp only [length_rhoWord]
    rw [getElem_rhoWord s t (orderOf (s * t) - 1 - k) hrev_lt]
    have hmul : ((s * t) ^ (orderOf (s * t) - 1 - k) * s) * ((t * s) ^ k * t)⁻¹ = 1 := by
      have h1 : ((t * s) ^ k * t)⁻¹ = t * (s * t) ^ k := by
        rw [mul_inv_rev, htinv, ← inv_pow, mul_inv_rev, hsinv, htinv]
      rw [h1]
      calc
        ((s * t) ^ (orderOf (s * t) - 1 - k) * s) * (t * (s * t) ^ k)
          = ((s * t) ^ (orderOf (s * t) - 1 - k) * (s * t)) * (s * t) ^ k := by
              simp [mul_assoc]
        _ = (s * t) ^ (orderOf (s * t) - 1 - k + 1) * (s * t) ^ k := by rw [← pow_succ]
        _ = (s * t) ^ (orderOf (s * t) - 1 - k + 1 + k) := by rw [← pow_add]
        _ = (s * t) ^ orderOf (s * t) := by
              congr 1
              omega
        _ = 1 := pow_orderOf_eq_one (s * t)
    exact (eq_of_mul_inv_eq_one hmul).symm

/-- Proposition 3.3(c): for involutions `s, t : W` and any `q : W`, `conjWord q (rhoWord t s)` is
the reversal of `conjWord q (rhoWord s t)`. -/
theorem conjWord_rhoWord_swap_eq_reverse {s t : W} (q : W) (hs : s * s = 1) (ht : t * t = 1) :
    conjWord q (rhoWord t s) = (conjWord q (rhoWord s t)).reverse := by
  rw [rhoWord_swap_eq_reverse hs ht, conjWord_reverse]

private lemma dihedralSubgroup_mem_decomp {s t : W} (hs : s * s = 1) (ht : t * t = 1)
    (hord : orderOf (s * t) ≠ 0) {x : W} (hx : x ∈ dihedralSubgroup s t) :
    (∃ k < orderOf (s * t), x = (s * t) ^ k) ∨
      (∃ k < orderOf (s * t), x = (s * t) ^ k * s) := by
  have hm_pos : 0 < orderOf (s * t) := Nat.pos_of_ne_zero hord
  have hpow_mod : ∀ n : ℕ, ∃ k < orderOf (s * t), (s * t) ^ n = (s * t) ^ k := by
    intro n
    exact ⟨n % orderOf (s * t), Nat.mod_lt n hm_pos, (pow_mod_orderOf (s * t) n).symm⟩
  have hinv_st : (s * t)⁻¹ = (s * t) ^ (orderOf (s * t) - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hm_pos, pow_orderOf_eq_one]
  have hs_conj : ∀ k : ℕ, ∃ l < orderOf (s * t), s * (s * t) ^ k = (s * t) ^ l * s := by
    intro k
    obtain ⟨l, hl_lt, hl_eq⟩ := hpow_mod ((orderOf (s * t) - 1) * k)
    refine ⟨l, hl_lt, ?_⟩
    calc
      s * (s * t) ^ k = (s * (s * t) ^ k * s) * s := by simp [mul_assoc, hs]
      _ = (s * t)⁻¹ ^ k * s := by rw [mul_pow_inv_of_involutions hs ht k]
      _ = (s * t) ^ ((orderOf (s * t) - 1) * k) * s := by rw [hinv_st, ← pow_mul]
      _ = (s * t) ^ l * s := by rw [hl_eq]
  rw [dihedralSubgroup_def] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact Or.inr ⟨0, hm_pos, by simp⟩
    · rw [Set.mem_singleton_iff.mp hy']
      refine Or.inr ⟨orderOf (s * t) - 1, Nat.sub_lt hm_pos Nat.zero_lt_one, ?_⟩
      have hpow : (s * t) ^ (orderOf (s * t) - 1) * s * t = 1 := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm_pos, pow_orderOf_eq_one]
      calc
        t = ((s * t) ^ (orderOf (s * t) - 1) * s * t) * t := by rw [hpow, one_mul]
        _ = (s * t) ^ (orderOf (s * t) - 1) * s * (t * t) := by simp [mul_assoc]
        _ = (s * t) ^ (orderOf (s * t) - 1) * s := by rw [ht, mul_one]
  | one =>
    exact Or.inl ⟨0, hm_pos, by simp⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨k₁, _, rfl⟩ | ⟨k₁, _, rfl⟩ <;>
      rcases ihy with ⟨k₂, _, rfl⟩ | ⟨k₂, _, rfl⟩
    · obtain ⟨l, hl, heq⟩ := hpow_mod (k₁ + k₂)
      exact Or.inl ⟨l, hl, by rw [← pow_add, heq]⟩
    · obtain ⟨l, hl, heq⟩ := hpow_mod (k₁ + k₂)
      exact Or.inr ⟨l, hl, by rw [← mul_assoc, ← pow_add, heq]⟩
    · obtain ⟨l₂, _, heq₂⟩ := hs_conj k₂
      obtain ⟨l, hl, heq⟩ := hpow_mod (k₁ + l₂)
      refine Or.inr ⟨l, hl, ?_⟩
      calc
        ((s * t) ^ k₁ * s) * (s * t) ^ k₂
          = (s * t) ^ k₁ * (s * (s * t) ^ k₂) := by rw [mul_assoc]
        _ = (s * t) ^ k₁ * ((s * t) ^ l₂ * s) := by rw [heq₂]
        _ = (s * t) ^ (k₁ + l₂) * s := by rw [← mul_assoc, ← pow_add]
        _ = (s * t) ^ l * s := by rw [heq]
    · obtain ⟨l₂, _, heq₂⟩ := hs_conj k₂
      obtain ⟨l, hl, heq⟩ := hpow_mod (k₁ + l₂)
      refine Or.inl ⟨l, hl, ?_⟩
      calc
        ((s * t) ^ k₁ * s) * ((s * t) ^ k₂ * s)
          = (s * t) ^ k₁ * (s * (s * t) ^ k₂) * s := by simp [mul_assoc]
        _ = (s * t) ^ k₁ * ((s * t) ^ l₂ * s) * s := by rw [heq₂]
        _ = (s * t) ^ (k₁ + l₂) * (s * s) := by simp [mul_assoc, pow_add]
        _ = (s * t) ^ l := by rw [hs, mul_one, heq]
  | inv x _ ihx =>
    rcases ihx with ⟨k, _, rfl⟩ | ⟨k, hk, rfl⟩
    · obtain ⟨l, hl, heq⟩ := hpow_mod ((orderOf (s * t) - 1) * k)
      exact Or.inl ⟨l, hl, by rw [← inv_pow, hinv_st, ← pow_mul, heq]⟩
    · refine Or.inr ⟨k, hk, ?_⟩
      exact inv_eq_of_mul_eq_one_right (pow_mul_left_mul_self_of_involutions hs ht k)

end Involutions

section Reflections

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma isReflection_pow_mul_left {s t : W} (hs : cs.IsReflection s)
    (ht : cs.IsReflection t) (k : ℕ) :
    cs.IsReflection ((s * t) ^ k * s) := by
  induction k generalizing s t with
  | zero => simpa using hs
  | succ n ih =>
    have hconj : (s * t) ^ (n + 1) * s = s * ((t * s) ^ n * t) * s⁻¹ := by
      have hcomm : t * (s * t) ^ n = (t * s) ^ n * t := by
        clear ih
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, ← mul_assoc, ihm, pow_succ]
          simp [mul_assoc]
      calc
        (s * t) ^ (n + 1) * s
          = s * (t * (s * t) ^ n) * s := by
              rw [pow_succ']
              simp [mul_assoc]
        _ = s * ((t * s) ^ n * t) * s⁻¹ := by rw [hcomm, hs.inv]
    rw [hconj]
    exact (ih ht hs).conj s

/-- Every entry of `rhoWord s t` is a reflection in `cs` and belongs to `dihedralSubgroup s t`. -/
theorem rhoWord_isReflection_of_mem {s t r : W} (hs : cs.IsReflection s)
    (ht : cs.IsReflection t) (hr : r ∈ rhoWord s t) :
    cs.IsReflection r ∧ r ∈ dihedralSubgroup s t := by
  refine ⟨?_, rhoWord_mem_dihedralSubgroup_of_mem hr⟩
  obtain ⟨k, _, rfl⟩ := mem_rhoWord_iff.mp hr
  exact isReflection_pow_mul_left cs hs ht k

private lemma lengthParity_isReflection {r : W} (hr : cs.IsReflection r) :
    cs.lengthParity r = Multiplicative.ofAdd 1 := by
  obtain ⟨w, i, rfl⟩ := hr
  simp [cs.lengthParity_simple]

/-- Every reflection `r : W` belonging to `dihedralSubgroup s t` (for reflections `s, t` whose
product `s * t` has finite order) appears as an entry of `rhoWord s t`. -/
theorem mem_rhoWord_of_isReflection_of_mem_dihedralSubgroup {s t r : W} (hs : cs.IsReflection s)
    (ht : cs.IsReflection t) (hord : orderOf (s * t) ≠ 0) (hr : cs.IsReflection r)
    (hmem : r ∈ dihedralSubgroup s t) :
    r ∈ rhoWord s t := by
  rcases dihedralSubgroup_mem_decomp hs.mul_self ht.mul_self hord hmem with
    ⟨k, _, rfl⟩ | ⟨k, hk, rfl⟩
  · exfalso
    have hpar_st : cs.lengthParity (s * t) = 1 := by
      rw [map_mul, lengthParity_isReflection cs hs, lengthParity_isReflection cs ht,
        ← ofAdd_add]
      have htwo : (1 + 1 : ZMod 2) = 0 := by decide
      rw [htwo, ofAdd_zero]
    have hpar_pow : cs.lengthParity ((s * t) ^ k) = 1 := by
      rw [map_pow, hpar_st, one_pow]
    have hpar_ref : cs.lengthParity ((s * t) ^ k) = Multiplicative.ofAdd 1 :=
      lengthParity_isReflection cs hr
    have h01 : (0 : ZMod 2) = 1 :=
      Multiplicative.ofAdd.injective (by simpa using hpar_pow.symm.trans hpar_ref)
    exact zero_ne_one h01
  · exact mem_rhoWord_iff.mpr ⟨k, hk, rfl⟩

/-- Proposition 3.3(a): when `s` and `t` are reflections whose product `s * t` has finite order,
an element `r : W` appears in `rhoWord s t` if and only if `r` is a reflection in
`dihedralSubgroup s t`. -/
theorem mem_rhoWord_iff_isReflection_mem_dihedralSubgroup {s t r : W} (hs : cs.IsReflection s)
    (ht : cs.IsReflection t) (hord : orderOf (s * t) ≠ 0) :
    r ∈ rhoWord s t ↔ cs.IsReflection r ∧ r ∈ dihedralSubgroup s t :=
  ⟨rhoWord_isReflection_of_mem cs hs ht,
   fun ⟨hr, hmem⟩ ↦ mem_rhoWord_of_isReflection_of_mem_dihedralSubgroup cs hs ht hord hr hmem⟩

end Reflections

end RhoWordProperties

section LeftInversionSequences

/-! ### Left inversion sequences and simple braid moves -/

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Prefix-conjugation formula for the `i`-th entry of `cs.leftInvSeq a` (Definition 3.4):
`(cs.leftInvSeq a)[i] = cs.wordProd (a.take i) * cs.simple a[i] * (cs.wordProd (a.take i))⁻¹`. -/
theorem leftInvSeq_eq_paper_formula (a : List B) (i : ℕ) (hi : i < a.length) :
    (cs.leftInvSeq a)[i]'(by simpa using hi) =
      cs.wordProd (a.take i) * cs.simple a[i] * (cs.wordProd (a.take i))⁻¹ :=
  cs.getElem_leftInvSeq a i hi

/-- Proposition 3.6(a): if `a` is a reduced word in `cs`, then all entries of `cs.leftInvSeq a`
are pairwise distinct. -/
theorem prop_Invsles_a {a : List B} (ha : cs.IsReduced a) : (cs.leftInvSeq a).Nodup :=
  ha.nodup_leftInvSeq

@[simp]
theorem leftInvSeq_cons_eq_conjWord (i : B) (u : List B) :
    cs.leftInvSeq (i :: u) = cs.simple i :: conjWord (cs.simple i) (cs.leftInvSeq u) := by
  rw [CoxeterSystem.leftInvSeq, conjWord_eq_map_conj]

/-- Left inversion sequence of a concatenated word `u ++ v`: the suffix's left inversion sequence
is conjugated letterwise by `cs.wordProd u`. -/
theorem leftInvSeq_append (u v : List B) :
    cs.leftInvSeq (u ++ v) = cs.leftInvSeq u ++ conjWord (cs.wordProd u) (cs.leftInvSeq v) := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.cons_append, leftInvSeq_cons_eq_conjWord, ih, conjWord_append, cs.wordProd_cons,
      conjWord_mul, leftInvSeq_cons_eq_conjWord, List.cons_append]

/-- Left inversion sequence of the alternating word `leftAlternatingWord i j m` of length `m`:
its `k`-th entry (`k < m`) is `(cs.simple i * cs.simple j) ^ k * cs.simple i`. -/
theorem leftInvSeq_leftAlternatingWord (i j : B) (m : ℕ) :
    cs.leftInvSeq (leftAlternatingWord i j m) =
      (List.range m).map (fun k ↦ (cs.simple i * cs.simple j) ^ k * cs.simple i) := by
  induction m generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [leftAlternatingWord_succ, leftInvSeq_cons_eq_conjWord, ih j i, conjWord_def,
      List.map_map, List.range_succ_eq_map]
    simp only [List.map_cons, pow_zero, one_mul, List.map_map, List.cons.injEq, true_and]
    refine List.map_congr_left fun k hk ↦ ?_
    clear hk ih
    simp only [Function.comp_apply]
    have hcomm : (cs.simple j * cs.simple i) ^ k * cs.simple j * (cs.simple i)⁻¹ =
        cs.simple j * (cs.simple i * cs.simple j) ^ k * cs.simple i := by
      rw [cs.inv_simple]
      congr 1
      induction k with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ, ← mul_assoc, ihr, pow_succ]
        simp [mul_assoc]
    calc
      cs.simple i * ((cs.simple j * cs.simple i) ^ k * cs.simple j) * (cs.simple i)⁻¹
        = cs.simple i * ((cs.simple j * cs.simple i) ^ k * cs.simple j * (cs.simple i)⁻¹) := by
            simp [mul_assoc]
      _ = cs.simple i * (cs.simple j * (cs.simple i * cs.simple j) ^ k * cs.simple i) := by
            rw [hcomm]
      _ = (cs.simple i * cs.simple j) * (cs.simple i * cs.simple j) ^ k * cs.simple i := by
            simp [mul_assoc]
      _ = (cs.simple i * cs.simple j) ^ (k + 1) * cs.simple i := by
            rw [← pow_succ']

/-- The left inversion sequence of `leftBraidWord M i j` equals the reflection word
`rhoWord (cs.simple i) (cs.simple j)`. -/
@[simp]
theorem leftInvSeq_leftBraidWord (i j : B) :
    cs.leftInvSeq (leftBraidWord M i j) = rhoWord (cs.simple i) (cs.simple j) := by
  rw [leftBraidWord_def, leftInvSeq_leftAlternatingWord, rhoWord_def,
    cs.orderOf_simple_mul_simple]

/-- Structural decomposition of `cs.leftInvSeq` across a braid move `IsBraidMoveAt M i j a b`
(holding for arbitrary words `a, b`, with no reducedness assumption). -/
theorem leftInvSeq_of_isBraidMoveAt {i j : B} {a b : List B} (h : IsBraidMoveAt M i j a b) :
    ∃ pre suf : List B,
      a = pre ++ leftBraidWord M i j ++ suf ∧
      b = pre ++ leftBraidWord M j i ++ suf ∧
      cs.leftInvSeq a =
        cs.leftInvSeq pre ++
          conjWord (cs.wordProd pre) (rhoWord (cs.simple i) (cs.simple j)) ++
          conjWord (cs.wordProd pre * cs.wordProd (leftBraidWord M i j)) (cs.leftInvSeq suf) ∧
      cs.leftInvSeq b =
        cs.leftInvSeq pre ++
          (conjWord (cs.wordProd pre) (rhoWord (cs.simple i) (cs.simple j))).reverse ++
          conjWord (cs.wordProd pre * cs.wordProd (leftBraidWord M i j)) (cs.leftInvSeq suf) := by
  obtain ⟨pre, suf, _, _, rfl, rfl⟩ := (isBraidMoveAt_iff M i j a b).mp h
  refine ⟨pre, suf, rfl, rfl, ?_, ?_⟩
  · rw [leftInvSeq_append, leftInvSeq_append, leftInvSeq_leftBraidWord,
      cs.wordProd_append]
  · rw [leftInvSeq_append, leftInvSeq_append, leftInvSeq_leftBraidWord,
      cs.wordProd_append, wordProd_leftBraidWord_eq cs j i,
      conjWord_rhoWord_swap_eq_reverse (cs.wordProd pre) (cs.isReflection_simple i).mul_self
        (cs.isReflection_simple j).mul_self]

/-- Structural decomposition of `cs.leftInvSeq` across an `(s, t)`-braid move
`IsSimpleBraidMove cs s t a b` (holding for arbitrary words `a, b`, without reducedness). -/
theorem leftInvSeq_of_isSimpleBraidMove {s t : W} {a b : List B}
    (h : IsSimpleBraidMove cs s t a b) :
    ∃ q : W, ∃ pre₁ suf₁ : List W,
      cs.leftInvSeq a = pre₁ ++ conjWord q (rhoWord s t) ++ suf₁ ∧
      cs.leftInvSeq b = pre₁ ++ (conjWord q (rhoWord s t)).reverse ++ suf₁ := by
  obtain ⟨i, j, rfl, rfl, hij⟩ := (isSimpleBraidMove_iff cs s t a b).mp h
  obtain ⟨pre, suf, _, _, ha, hb⟩ := leftInvSeq_of_isBraidMoveAt cs hij
  exact ⟨cs.wordProd pre, cs.leftInvSeq pre,
    conjWord (cs.wordProd pre * cs.wordProd (leftBraidWord M i j)) (cs.leftInvSeq suf), ha, hb⟩

/-- Proposition 3.6(b): if `a` and `b` are reduced expressions for `w` and `b` is obtained from
`a` by an `(s, t)`-braid move, then `(s, t) ∈ braidPairs cs` and there exists `q : W` such that
`cs.leftInvSeq b` is obtained from `cs.leftInvSeq a` by replacing a contiguous factor of the form
`conjWord q (rhoWord s t)` by its reversal. -/
theorem prop_Invsles_b {w s t : W} (a b : ReducedWord cs w)
    (hmove : IsSimpleBraidMove cs s t a.1 b.1) :
    (s, t) ∈ braidPairs cs ∧
      ∃ q : W, ∃ pre₁ suf₁ : List W,
        cs.leftInvSeq a.1 = pre₁ ++ conjWord q (rhoWord s t) ++ suf₁ ∧
        cs.leftInvSeq b.1 = pre₁ ++ (conjWord q (rhoWord s t)).reverse ++ suf₁ :=
  ⟨hmove.mem_braidPairs, leftInvSeq_of_isSimpleBraidMove cs hmove⟩

end LeftInversionSequences

section SubwordsOfInversionSeq

/-! ### Uniqueness and mutual exclusion of reflection subwords -/

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Any index assignment mapping `rhoWord s t` into the left inversion sequence `cs.leftInvSeq a`
of a reduced word `a` has uniquely determined positions, because `cs.leftInvSeq a` has pairwise
distinct entries. -/
theorem subword_rhoWord_unique_indices {a : List B} (ha : cs.IsReduced a) (s t : W)
    {idx₁ idx₂ : Fin (rhoWord s t).length → Fin (cs.leftInvSeq a).length}
    (h₁ : ∀ r : Fin (rhoWord s t).length, (cs.leftInvSeq a)[(idx₁ r).1] = (rhoWord s t)[r.1])
    (h₂ : ∀ r : Fin (rhoWord s t).length, (cs.leftInvSeq a)[(idx₂ r).1] = (rhoWord s t)[r.1]) :
    idx₁ = idx₂ := by
  funext r
  have hnodup : (cs.leftInvSeq a).Nodup := prop_Invsles_a cs ha
  have heq : (cs.leftInvSeq a)[(idx₁ r).1] = (cs.leftInvSeq a)[(idx₂ r).1] :=
    (h₁ r).trans (h₂ r).symm
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)

/-- Any order-preserving index embedding witnessing `rhoWord s t <+ cs.leftInvSeq a` for a reduced
word `a` is unique. -/
theorem subword_rhoWord_unique_embedding {a : List B} (ha : cs.IsReduced a) (s t : W)
    {f₁ f₂ : Fin (rhoWord s t).length ↪o Fin (cs.leftInvSeq a).length}
    (hf₁ : ∀ r : Fin (rhoWord s t).length,
      (rhoWord s t).get r = (cs.leftInvSeq a).get (f₁ r))
    (hf₂ : ∀ r : Fin (rhoWord s t).length,
      (rhoWord s t).get r = (cs.leftInvSeq a).get (f₂ r)) :
    f₁ = f₂ := by
  have hfun := subword_rhoWord_unique_indices cs ha s t
    (idx₁ := f₁) (idx₂ := f₂)
    (fun i ↦ (hf₁ i).symm) (fun i ↦ (hf₂ i).symm)
  exact DFunLike.ext' hfun

/-- Proposition 3.7(a): for any reduced expression `a : ReducedWord cs w` and distinct reflections
`s, t` with `orderOf (s * t) ≠ 0`, both `rhoWord s t` and `rhoWord t s` have length at least `2`
and `rhoWord s t` appears as a subword of `cs.leftInvSeq a.1` at most once. -/
theorem prop_has_a {w s t : W} (hs : cs.IsReflection s) (ht : cs.IsReflection t)
    (hne : s ≠ t) (hord : orderOf (s * t) ≠ 0) (a : ReducedWord cs w) :
    2 ≤ (rhoWord s t).length ∧
      2 ≤ (rhoWord t s).length ∧
      ∀ (f₁ f₂ : Fin (rhoWord s t).length ↪o Fin (cs.leftInvSeq a.1).length),
        (∀ r, (rhoWord s t).get r = (cs.leftInvSeq a.1).get (f₁ r)) →
        (∀ r, (rhoWord s t).get r = (cs.leftInvSeq a.1).get (f₂ r)) →
        f₁ = f₂ := by
  have hlen : 2 ≤ orderOf (s * t) := two_le_orderOf_mul_of_involutions hs.mul_self hne hord
  refine ⟨?_, ?_, fun f₁ f₂ hf₁ hf₂ ↦ subword_rhoWord_unique_embedding cs a.2.1 s t hf₁ hf₂⟩
  · rwa [length_rhoWord]
  · rwa [length_rhoWord, orderOf_mul_comm_of_involutions hs.mul_self ht.mul_self]

private lemma not_sublist_and_reverse_sublist_of_nodup {α : Type*} {u l : List α}
    (hl : l.Nodup) (hu : 2 ≤ u.length) (h₁ : u <+ l) (h₂ : u.reverse <+ l) :
    False := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq] at h₁ h₂
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  have h0 : 0 < u.length := by omega
  have hlast : u.length - 1 < u.length := by omega
  have hlt_idx : (⟨0, h0⟩ : Fin u.length) < ⟨u.length - 1, hlast⟩ := by
    simp only [Fin.mk_lt_mk]
    omega
  have hf_lt : f ⟨0, h0⟩ < f ⟨u.length - 1, hlast⟩ := f.lt_iff_lt.mpr hlt_idx
  have hg_lt : g ⟨0, by simpa using h0⟩ < g ⟨u.length - 1, by simpa using hlast⟩ :=
    g.lt_iff_lt.mpr (by simp only [Fin.mk_lt_mk]; omega)
  have heq_first : l.get (f ⟨0, h0⟩) = l.get (g ⟨u.length - 1, by simpa using hlast⟩) := by
    rw [← hf ⟨0, h0⟩, ← hg ⟨u.length - 1, by simpa using hlast⟩]
    simp only [List.get_eq_getElem, List.getElem_reverse, Nat.sub_self]
  have heq_last : l.get (f ⟨u.length - 1, hlast⟩) = l.get (g ⟨0, by simpa using h0⟩) := by
    rw [← hf ⟨u.length - 1, hlast⟩, ← hg ⟨0, by simpa using h0⟩]
    simp only [List.get_eq_getElem, List.getElem_reverse, Nat.sub_zero]
  have hinj : Function.Injective l.get := List.nodup_iff_injective_get.mp hl
  have hidx1 : f ⟨0, h0⟩ = g ⟨u.length - 1, by simpa using hlast⟩ := hinj heq_first
  have hidx2 : f ⟨u.length - 1, hlast⟩ = g ⟨0, by simpa using h0⟩ := hinj heq_last
  exact lt_asymm hf_lt (by rwa [hidx1, hidx2])

/-- For any reduced word `a` and distinct reflections `s, t` whose product `s * t` has finite
order, `rhoWord s t` and `rhoWord t s` cannot both appear as subwords of `cs.leftInvSeq a`. -/
theorem not_both_sublist_rhoWord_of_isReduced {a : List B} {s t : W}
    (ha : cs.IsReduced a) (hs : cs.IsReflection s) (ht : cs.IsReflection t)
    (hne : s ≠ t) (hord : orderOf (s * t) ≠ 0) :
    ¬ (rhoWord s t <+ cs.leftInvSeq a ∧ rhoWord t s <+ cs.leftInvSeq a) := by
  rintro ⟨h₁, h₂⟩
  rw [rhoWord_swap_eq_reverse hs.mul_self ht.mul_self] at h₂
  have hlen : 2 ≤ (rhoWord s t).length := by
    rw [length_rhoWord]
    exact two_le_orderOf_mul_of_involutions hs.mul_self hne hord
  exact not_sublist_and_reverse_sublist_of_nodup (prop_Invsles_a cs ha) hlen h₁ h₂

/-- Proposition 3.7(b): for any reduced expression `a : ReducedWord cs w` and distinct reflections
`s, t` whose product `s * t` has finite order, `rhoWord s t` and `rhoWord t s` cannot both appear
as subwords of `cs.leftInvSeq a.1`. -/
theorem prop_has_b {w s t : W} (hs : cs.IsReflection s) (ht : cs.IsReflection t)
    (hne : s ≠ t) (hord : orderOf (s * t) ≠ 0) (a : ReducedWord cs w) :
    ¬ (rhoWord s t <+ cs.leftInvSeq a.1 ∧ rhoWord t s <+ cs.leftInvSeq a.1) :=
  not_both_sublist_rhoWord_of_isReduced cs a.2.1 hs ht hne hord

end SubwordsOfInversionSeq

end Papers.arxiv_1603_03138
