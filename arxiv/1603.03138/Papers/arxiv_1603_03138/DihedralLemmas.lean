module

public import Papers.arxiv_1603_03138.Defs

/-!
# Dihedral Subgroup Lemmas for Braid-Move Subword Invariants

This module proves Lemma 4.3 and Lemma 4.4 of Alexander Postnikov and Darij Grinberg,
*Proof of a conjecture of Bergeron, Ceballos and Labbé* (`arXiv:1603.03138v6`, `bcl.tex`, dated
October 25, 2017 with corrections June 13, 2026; published in *New York Journal of Mathematics*,
Vol. 23 (2017), pp. 1581–1610), used in the proof of Theorem 4.2:

1. **Lemma 4.4**: If `H` is a subgroup of a group `G`, `u, v : G`, and `g : ℤ` satisfy
   `(u * v) ^ (g - 1) * u ∈ H` and `(u * v) ^ g * u ∈ H` (or `(u * v) ^ g * u ∈ H` and
   `(u * v) ^ (g + 1) * u ∈ H` for `g : ℕ`), then `u ∈ H` and `v ∈ H`.
2. **Lemma 4.3**: For an arbitrary Coxeter system `cs : CoxeterSystem M W` (with no finiteness
   assumptions on `B` or `W`), if `(s, t) ∈ braidPairs cs`, `(u, v) ∈ conjBraidPairs cs`, `q : W`,
   and both `u` and `v` belong to the conjugate dihedral subgroup `q D_{s,t} q⁻¹`, then
   `orderOf (s * t) = orderOf (u * v)`.

## Main results

* `Papers.arxiv_1603_03138.mem_of_zpow_mul_mem`, `Papers.arxiv_1603_03138.mem_of_pow_mul_mem`:
  Lemma 4.4 in integer-exponent and natural-exponent forms.
* `Papers.arxiv_1603_03138.orderOf_conj_mul_conj`:
  simultaneous conjugation preserves the order of a product.
* `Papers.arxiv_1603_03138.orderOf_mul_eq_of_mem_conj_dihedralSubgroup`,
  `Papers.arxiv_1603_03138.orderOf_mul_eq_of_mem_dihedralSubgroup_conj`,
  `Papers.arxiv_1603_03138.orderOf_mul_eq_of_mem_conj_dihedralSubgroup'`,
  `Papers.arxiv_1603_03138.orderOf_mul_eq_of_mem_dihedralSubgroup_conj'`:
  Lemma 4.3 in bundled and unbundled forms.
-/

public section

namespace Papers.arxiv_1603_03138

open CoxeterSystem

section SubgroupZpow

/-! ### Consecutive alternating products in a subgroup -/

/-- Lemma 4.4: if `H` is a subgroup of `G` and both `(u * v) ^ (g - 1) * u ∈ H` and
`(u * v) ^ g * u ∈ H` for some `g : ℤ`, then `u ∈ H` and `v ∈ H`. -/
theorem mem_of_zpow_mul_mem {G : Type*} [Group G] (H : Subgroup G) {u v : G} {g : ℤ}
    (h1 : (u * v) ^ (g - 1) * u ∈ H) (h2 : (u * v) ^ g * u ∈ H) :
    u ∈ H ∧ v ∈ H := by
  have huv_eq : ((u * v) ^ g * u) * ((u * v) ^ (g - 1) * u)⁻¹ = u * v := by
    calc
      ((u * v) ^ g * u) * ((u * v) ^ (g - 1) * u)⁻¹
        = (u * v) ^ g * (u * u⁻¹) * ((u * v) ^ (g - 1))⁻¹ := by
            simp only [mul_inv_rev, mul_assoc]
      _ = (u * v) ^ g * (u * v) ^ (-(g - 1)) := by
            rw [mul_inv_cancel, mul_one, zpow_neg]
      _ = (u * v) ^ (g + -(g - 1)) := (zpow_add (u * v) g (-(g - 1))).symm
      _ = u * v := by
            have hexp : g + -(g - 1) = 1 := by omega
            rw [hexp, zpow_one]
  have huv : u * v ∈ H := huv_eq ▸ H.mul_mem h2 (H.inv_mem h1)
  have hu_eq : (u * v) ^ (-g) * ((u * v) ^ g * u) = u := by
    rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have hu : u ∈ H := hu_eq ▸ H.mul_mem (H.zpow_mem huv (-g)) h2
  have hv_eq : u⁻¹ * (u * v) = v := inv_mul_cancel_left u v
  have hv : v ∈ H := hv_eq ▸ H.mul_mem (H.inv_mem hu) huv
  exact ⟨hu, hv⟩

/-- Natural-exponent specialization of `mem_of_zpow_mul_mem`: if `(u * v) ^ g * u ∈ H`
and `(u * v) ^ (g + 1) * u ∈ H` for `g : ℕ`, then `u ∈ H` and `v ∈ H`. -/
theorem mem_of_pow_mul_mem {G : Type*} [Group G] (H : Subgroup G) {u v : G} {g : ℕ}
    (h1 : (u * v) ^ g * u ∈ H) (h2 : (u * v) ^ (g + 1) * u ∈ H) :
    u ∈ H ∧ v ∈ H := by
  refine mem_of_zpow_mul_mem H (g := (g : ℤ) + 1) ?_ ?_
  · simpa [add_sub_cancel_right] using h1
  · norm_cast

end SubgroupZpow

section ConjugateDihedralOrder

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-! ### Order equality for conjugate braid pairs inside a conjugate dihedral subgroup -/

/-- Simultaneous conjugation preserves the order of the product of two group elements. -/
theorem orderOf_conj_mul_conj (q s t : W) :
    orderOf ((q * s * q⁻¹) * (q * t * q⁻¹)) = orderOf (s * t) := by
  have hconj : (q * s * q⁻¹) * (q * t * q⁻¹) = MulAut.conj q (s * t) := by
    simp [MulAut.conj_apply, mul_assoc]
  rw [hconj, MulEquiv.orderOf_eq]

/-- If `w` has no left descent in `J` and `w * cs.simple a * w⁻¹ ∈ cs.parabolic J`, then
`w * cs.simple a * w⁻¹` is itself a simple reflection indexed by an element of `J`. -/
private lemma exists_mem_eq_simple_of_conj_mem_parabolic (cs : CoxeterSystem M W) {J : Set B}
    {w : W} (hw : ∀ k ∈ J, ¬ cs.IsLeftDescent w k) {a : B}
    (hu' : w * cs.simple a * w⁻¹ ∈ cs.parabolic J) :
    ∃ k ∈ J, w * cs.simple a * w⁻¹ = cs.simple k := by
  set u' : W := w * cs.simple a * w⁻¹
  have hu'w : u' * w = w * cs.simple a := by
    simp [u', mul_assoc]
  have hlen_add : cs.length (u' * w) = cs.length u' + cs.length w :=
    cs.length_mul_of_forall_not_isLeftDescent hu' hw
  have hu'_len_ne_zero : cs.length u' ≠ 0 := by
    intro h0
    have hwa : cs.length (w * cs.simple a) = cs.length w := by
      rw [← hu'w, hlen_add, h0, zero_add]
    exact cs.length_mul_simple_ne w a hwa
  have hu'_len : cs.length u' = 1 := by
    rcases cs.length_mul_simple w a with h | h <;> rw [← hu'w, hlen_add] at h <;> omega
  obtain ⟨ω, hred, hωJ, hprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hu'
  have hω_len : ω.length = 1 := by
    rw [← hred.eq, hprod, hu'_len]
  obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp hω_len
  refine ⟨k, hωJ k (by simp), ?_⟩
  rw [← hprod, cs.wordProd_singleton]

/-- Base case of `orderOf_mul_eq_of_mem_conj_dihedralSubgroup` when both pairs belong to
`braidPairs cs`. -/
private lemma orderOf_mul_eq_of_mem_conj_dihedralSubgroup_braidPairs (cs : CoxeterSystem M W)
    {s t u v : W} (hp : (s, t) ∈ braidPairs cs) (hr : (u, v) ∈ braidPairs cs) {q : W}
    (hu : u ∈ (dihedralSubgroup s t).map (MulAut.conj q).toMonoidHom)
    (hv : v ∈ (dihedralSubgroup s t).map (MulAut.conj q).toMonoidHom) :
    orderOf (s * t) = orderOf (u * v) := by
  obtain ⟨i, j, hij, -, hp_eq⟩ := (mem_braidPairs_iff cs).mp hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
  obtain ⟨a, b, hab, -, hr_eq⟩ := (mem_braidPairs_iff cs).mp hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr_eq
  set J : Set B := {i, j}
  have hd : dihedralSubgroup (cs.simple i) (cs.simple j) = cs.parabolic J :=
    dihedralSubgroup_eq_parabolic cs i j
  rw [hd] at hu hv
  obtain ⟨x, hxJ, hx_eq⟩ := Subgroup.mem_map.mp hu
  obtain ⟨y, hyJ, hy_eq⟩ := Subgroup.mem_map.mp hv
  obtain ⟨v₀, hv₀, hmin⟩ := cs.exists_isMinimalCosetRep J q
  set m : W := q * v₀
  set w : W := m⁻¹
  have hw_no_desc : ∀ k ∈ J, ¬ cs.IsLeftDescent w k := by
    intro k hk hdesc
    exact cs.isMinimalCosetRep_iff.mp hmin k hk (cs.isLeftDescent_inv_iff.mp hdesc)
  have hconj_mem : ∀ z ∈ cs.parabolic J, w * (MulAut.conj q z) * w⁻¹ ∈ cs.parabolic J := by
    intro z hz
    have hcalc : w * (MulAut.conj q z) * w⁻¹ = v₀⁻¹ * z * v₀ := by
      simp [w, m, MulAut.conj_apply, mul_assoc]
    rw [hcalc]
    exact mul_mem (mul_mem (inv_mem hv₀) hz) hv₀
  have hu'_mem : w * cs.simple a * w⁻¹ ∈ cs.parabolic J := by
    rw [← hx_eq]
    exact hconj_mem x hxJ
  have hv'_mem : w * cs.simple b * w⁻¹ ∈ cs.parabolic J := by
    rw [← hy_eq]
    exact hconj_mem y hyJ
  obtain ⟨k, hkJ, hk_eq⟩ := exists_mem_eq_simple_of_conj_mem_parabolic cs hw_no_desc hu'_mem
  obtain ⟨k', hk'J, hk'_eq⟩ := exists_mem_eq_simple_of_conj_mem_parabolic cs hw_no_desc hv'_mem
  have hkk'_ne : cs.simple k ≠ cs.simple k' := by
    rw [← hk_eq, ← hk'_eq]
    intro heq
    have hab_eq : cs.simple a = cs.simple b := mul_left_cancel (mul_right_cancel heq)
    exact hab (cs.simple_injective hab_eq)
  have hord_uv : orderOf (cs.simple k * cs.simple k') = orderOf (cs.simple a * cs.simple b) := by
    rw [← hk_eq, ← hk'_eq, orderOf_conj_mul_conj]
  have hk_or : k = i ∨ k = j := by simpa [J] using hkJ
  have hk'_or : k' = i ∨ k' = j := by simpa [J] using hk'J
  rcases hk_or with rfl | rfl <;> rcases hk'_or with rfl | rfl
  · exact absurd rfl hkk'_ne
  · exact hord_uv
  · rw [← hord_uv, cs.orderOf_simple_mul_simple, cs.orderOf_simple_mul_simple, M.symmetric]
  · exact absurd rfl hkk'_ne

/-- Lemma 4.3 (unbundled): if `(s, t) ∈ braidPairs cs`, `(u, v) ∈ conjBraidPairs cs`, `q : W`,
and both `u` and `v` belong to `(dihedralSubgroup s t).map (MulAut.conj q).toMonoidHom`, then
`orderOf (s * t) = orderOf (u * v)`. -/
theorem orderOf_mul_eq_of_mem_conj_dihedralSubgroup' (cs : CoxeterSystem M W)
    {s t u v : W} (hp : (s, t) ∈ braidPairs cs) (hr : (u, v) ∈ conjBraidPairs cs) {q : W}
    (hu : u ∈ (dihedralSubgroup s t).map (MulAut.conj q).toMonoidHom)
    (hv : v ∈ (dihedralSubgroup s t).map (MulAut.conj q).toMonoidHom) :
    orderOf (s * t) = orderOf (u * v) := by
  obtain ⟨x, m, hm, hr_eq⟩ := (mem_conjBraidPairs_iff cs).mp hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr_eq
  obtain ⟨a, ha, ha_eq⟩ := Subgroup.mem_map.mp hu
  obtain ⟨b, hb, hb_eq⟩ := Subgroup.mem_map.mp hv
  have hm1 : m.1 ∈ (dihedralSubgroup s t).map (MulAut.conj (x⁻¹ * q)).toMonoidHom := by
    refine Subgroup.mem_map.mpr ⟨a, ha, ?_⟩
    have h := congrArg (fun z ↦ x⁻¹ * z * x) ha_eq
    simpa [MulAut.conj_apply, mul_assoc] using h
  have hm2 : m.2 ∈ (dihedralSubgroup s t).map (MulAut.conj (x⁻¹ * q)).toMonoidHom := by
    refine Subgroup.mem_map.mpr ⟨b, hb, ?_⟩
    have h := congrArg (fun z ↦ x⁻¹ * z * x) hb_eq
    simpa [MulAut.conj_apply, mul_assoc] using h
  rw [orderOf_conj_mul_conj]
  exact orderOf_mul_eq_of_mem_conj_dihedralSubgroup_braidPairs cs hp hm hm1 hm2

/-- Lemma 4.3 (unbundled, explicit conjugate generators): if `(s, t) ∈ braidPairs cs`,
`(u, v) ∈ conjBraidPairs cs`, `q : W`, and both `u` and `v` belong to
`dihedralSubgroup (q * s * q⁻¹) (q * t * q⁻¹)`, then `orderOf (s * t) = orderOf (u * v)`. -/
theorem orderOf_mul_eq_of_mem_dihedralSubgroup_conj' (cs : CoxeterSystem M W)
    {s t u v : W} (hp : (s, t) ∈ braidPairs cs) (hr : (u, v) ∈ conjBraidPairs cs) {q : W}
    (hu : u ∈ dihedralSubgroup (q * s * q⁻¹) (q * t * q⁻¹))
    (hv : v ∈ dihedralSubgroup (q * s * q⁻¹) (q * t * q⁻¹)) :
    orderOf (s * t) = orderOf (u * v) := by
  rw [dihedralSubgroup_conj] at hu hv
  exact orderOf_mul_eq_of_mem_conj_dihedralSubgroup' cs hp hr hu hv

/-- Lemma 4.3 (bundled): if `p : braidPairs cs`, `r : conjBraidPairs cs`, `q : W`, and both
coordinates of `r` lie in `(dihedralSubgroup p.1.1 p.1.2).map (MulAut.conj q).toMonoidHom`,
then `orderOf (p.1.1 * p.1.2) = orderOf (r.1.1 * r.1.2)`. -/
theorem orderOf_mul_eq_of_mem_conj_dihedralSubgroup (cs : CoxeterSystem M W)
    {p : braidPairs cs} {r : conjBraidPairs cs} {q : W}
    (hu : r.1.1 ∈ (dihedralSubgroup p.1.1 p.1.2).map (MulAut.conj q).toMonoidHom)
    (hv : r.1.2 ∈ (dihedralSubgroup p.1.1 p.1.2).map (MulAut.conj q).toMonoidHom) :
    orderOf (p.1.1 * p.1.2) = orderOf (r.1.1 * r.1.2) :=
  orderOf_mul_eq_of_mem_conj_dihedralSubgroup' cs p.2 r.2 hu hv

/-- Equivalent formulation of `orderOf_mul_eq_of_mem_conj_dihedralSubgroup` with
membership in `dihedralSubgroup (q * p.1.1 * q⁻¹) (q * p.1.2 * q⁻¹)`. -/
theorem orderOf_mul_eq_of_mem_dihedralSubgroup_conj (cs : CoxeterSystem M W)
    {p : braidPairs cs} {r : conjBraidPairs cs} {q : W}
    (hu : r.1.1 ∈ dihedralSubgroup (q * p.1.1 * q⁻¹) (q * p.1.2 * q⁻¹))
    (hv : r.1.2 ∈ dihedralSubgroup (q * p.1.1 * q⁻¹) (q * p.1.2 * q⁻¹)) :
    orderOf (p.1.1 * p.1.2) = orderOf (r.1.1 * r.1.2) :=
  orderOf_mul_eq_of_mem_dihedralSubgroup_conj' cs p.2 r.2 hu hv

end ConjugateDihedralOrder

end Papers.arxiv_1603_03138
