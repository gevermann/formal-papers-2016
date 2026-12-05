module

public import Papers.arxiv_1607_02247.Preliminaries

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.SpecialNonCapable
import TauCeti.GroupTheory.PGroup

/-!
# Structural Theorems for Caranti's Method 1 and Method 2

Formalization of the structural decompositions for Caranti's Method 1 ($G_1 = H \times_M K$) and
Method 2 ($G_2 = H \rtimes_M \langle w \rangle$) in R. D. Kitture and M. K. Yadav,
*Note on Caranti's Method of Construction of Miller groups* (`arXiv:1607.02247v1`, released under
CC0 1.0 public-domain dedication, `main.tex`).

All declarations live in `namespace Papers.arxiv_1607_02247`.

## Main declarations

* `methodOneQuotientMulEquiv`, `methodOneQuotientMulEquiv_symm_apply`,
  `methodOneQuotientMulEquiv_mk_left`, `methodOneQuotientMulEquiv_mk_right`
* `methodOne_structure`: commutator, center, Frattini subgroup, non-specialness,
  `agemo p 1 (center G₁) = M`, characteristicity of `M`, and `|K / M| = p` for Method 1.
* `center_quotient_methodOne_eq_map`: identification of `center (G₁ / M)` with the image of
  `center G₁` when `H / M` is a non-abelian special $p$-group.
* `methodTwo_structure`: commutator, center, Frattini subgroup, non-specialness, `m ≥ 2` cyclic
  order formula, and `ohm p 2 G₂` characterization for Method 2.

## Source correspondence

* `main.tex` (`arXiv:1607.02247v1`, CC0 1.0):
  * Section 3 (`lines 334–408`) & Section 4 (`lines 426, 454–458, 487–495`):
    `methodOneQuotientMulEquiv`, `methodOne_structure`, `center_quotient_methodOne_eq_map`,
    `methodTwo_structure`.
-/

public section

namespace Papers.arxiv_1607_02247

open scoped commutatorElement IsMulCommutative

/-! ### Structural Theorems for Method 1 and Method 2 -/

section MethodOneAndTwo

private lemma exists_mul_eq_of_mem_sup_commute {G : Type*} [Group G] {A B : Subgroup G}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) {x : G} (hx : x ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  rw [Subgroup.sup_eq_closure] at hx
  refine Subgroup.closure_induction ?_ ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩ ?_ ?_ hx
  · rintro y (hyA | hyB)
    · exact ⟨y, hyA, 1, B.one_mem, mul_one y⟩
    · exact ⟨1, A.one_mem, y, hyB, one_mul y⟩
  · rintro _ _ _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    exact ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, b₁ * b₂, B.mul_mem hb₁ hb₂, by
      simp only [mul_assoc]
      rw [← mul_assoc a₂, (hcomm a₂ ha₂ b₁ hb₁).eq, mul_assoc]⟩
  · rintro _ _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, by
      rw [mul_inv_rev, (hcomm a ha b hb).inv_inv.eq]⟩

private lemma map_commutator_subtype_le {G : Type*} [Group G] (H : Subgroup G) :
    (commutator H).map H.subtype ≤ commutator G := by
  rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
  exact Subgroup.commutator_mono le_top le_top

private lemma center_inf_le_map_center {G : Type*} [Group G] (H : Subgroup G) :
    Subgroup.center G ⊓ H ≤ (Subgroup.center H).map H.subtype := by
  rintro x ⟨hxZ, hxH⟩
  refine ⟨⟨x, hxH⟩, Subgroup.mem_center_iff.mpr fun ⟨y, _⟩ ↦ ?_, rfl⟩
  exact Subtype.ext (Subgroup.mem_center_iff.mp hxZ y)

private lemma mem_center_of_sup_eq_top {G : Type*} [Group G] {H K : Subgroup G}
    (hsup : H ⊔ K = ⊤) {a : G} (haH : ∀ x ∈ H, Commute x a) (haK : ∀ y ∈ K, Commute y a) :
    a ∈ Subgroup.center G :=
  Subgroup.mem_center_iff.mpr fun g ↦ Subgroup.mem_centralizer_singleton_iff.mp <|
    (sup_le (fun x hx ↦ Subgroup.mem_centralizer_singleton_iff.mpr (haH x hx).eq)
      (fun y hy ↦ Subgroup.mem_centralizer_singleton_iff.mpr (haK y hy).eq) :
        H ⊔ K ≤ Subgroup.centralizer {a}) (hsup ▸ Subgroup.mem_top g)

private lemma map_center_le_center_of_commute {G : Type*} [Group G] {H K : Subgroup G}
    (hsup : H ⊔ K = ⊤) (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) :
    (Subgroup.center H).map H.subtype ≤ Subgroup.center G := by
  rintro _ ⟨⟨z, hzH⟩, hzZ, rfl⟩
  exact mem_center_of_sup_eq_top hsup
    (fun h hh ↦ congrArg Subtype.val (Subgroup.mem_center_iff.mp hzZ ⟨h, hh⟩))
    (fun k hk ↦ (hcomm z hzH k hk).symm)

private lemma prime_dvd_prime_sq_choose_two {p : ℕ} (hp : p.Prime) :
    p ∣ (p ^ 2).choose 2 := by
  by_cases hp2 : p = 2
  · subst hp2; decide
  · rw [Nat.choose_two_right]
    have heven : 2 ∣ p ^ 2 - 1 :=
      (Nat.Odd.sub_odd (hp.odd_of_ne_two hp2).pow odd_one).two_dvd
    rw [Nat.mul_div_assoc _ heven]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _

private lemma subtype_pow_prime_mem_commutator {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {H : Subgroup G} (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H) {x : G}
    (hx : x ∈ H) : x ^ p ∈ (commutator H).map H.subtype := by
  have hx_ag : (⟨x, hx⟩ : H) ^ p ∈ (⊤ : Subgroup H).agemo p 1 := by
    simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top (⟨x, hx⟩ : H))
  exact ⟨⟨x, hx⟩ ^ p, hH.top_agemo_one_le_commutator hnc hx_ag, by simp⟩

private lemma commutatorElement_mem_center_of_le {G : Type*} [Group G]
    (hc : commutator G ≤ Subgroup.center G) (a b : G) : ⁅a, b⁆ ∈ Subgroup.center G :=
  hc (_root_.commutator_def G ▸
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

private lemma cyclic_pGroup_subgroup_eq_of_card {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {K M₁ M₂ : Subgroup G} (hKp : IsPGroup p K) [IsCyclic K] (hM₁K : M₁ ≤ K) (hM₂K : M₂ ≤ K)
    (h₁ : Nat.card M₁ = p) (h₂ : Nat.card M₂ = p) : M₁ = M₂ := by
  have hp : p.Prime := Fact.out
  have hM₁_fin : Finite M₁ := Nat.finite_of_card_ne_zero (h₁.trans_ne hp.ne_zero)
  have hM₂_fin : Finite M₂ := Nat.finite_of_card_ne_zero (h₂.trans_ne hp.ne_zero)
  have hM₁_sub_fin : Finite ↥(M₁.subgroupOf K) :=
    Finite.of_equiv _ (Subgroup.subgroupOfEquivOfLe hM₁K).symm.toEquiv
  have hM₂_sub_fin : Finite ↥(M₂.subgroupOf K) :=
    Finite.of_equiv _ (Subgroup.subgroupOfEquivOfLe hM₂K).symm.toEquiv
  have htot := IsPGroup.le_total_of_isCyclic hKp (M₁.subgroupOf K) (M₂.subgroupOf K)
  have hc₁ : Nat.card ↥(M₁.subgroupOf K) = p :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hM₁K).toEquiv).trans h₁
  have hc₂ : Nat.card ↥(M₂.subgroupOf K) = p :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hM₂K).toEquiv).trans h₂
  have hsub_eq : M₁.subgroupOf K = M₂.subgroupOf K := by
    rcases htot with hle | hle
    · exact Subgroup.eq_of_le_of_card_ge hle (by rw [hc₂, hc₁])
    · exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hc₁, hc₂])).symm
  rw [← Subgroup.map_subgroupOf_eq_of_le hM₁K, ← Subgroup.map_subgroupOf_eq_of_le hM₂K, hsub_eq]

private lemma internalAmalgamated_commutator_eq {G : Type*} [Group G] {H K M : Subgroup G}
    (h : Subgroup.IsInternalAmalgamatedSemidirect H K M) [IsCyclic K]
    (hnorm : ((commutator H).map H.subtype).Normal)
    (hHK : ∀ x ∈ H, ∀ y ∈ K, ⁅x, y⁆ ∈ (commutator H).map H.subtype) :
    commutator G = (commutator H).map H.subtype := by
  refine le_antisymm ?_ (map_commutator_subtype_le H)
  rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
  refine ⟨⟨fun q₁ q₂ ↦ ?_⟩⟩
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := h.exists_mul_eq g₁
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := h.exists_mul_eq g₂
  have hcx : Commute (x₁ : G ⧸ (commutator H).map H.subtype)
      (x₂ : G ⧸ (commutator H).map H.subtype) :=
    QuotientGroup.commute_mk_iff.mpr ⟨⁅⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
  have hcy : Commute (y₁ : G ⧸ (commutator H).map H.subtype)
      (y₂ : G ⧸ (commutator H).map H.subtype) := by
    rw [QuotientGroup.commute_mk_iff, commutatorElement_eq_one_iff_mul_comm.mpr
      (congrArg Subtype.val (mul_comm' (⟨y₁, hy₁⟩ : K) ⟨y₂, hy₂⟩))]
    exact one_mem _
  have hxy12 : Commute (x₁ : G ⧸ (commutator H).map H.subtype)
      (y₂ : G ⧸ (commutator H).map H.subtype) :=
    QuotientGroup.commute_mk_iff.mpr (hHK x₁ hx₁ y₂ hy₂)
  have hxy21 : Commute (y₁ : G ⧸ (commutator H).map H.subtype)
      (x₂ : G ⧸ (commutator H).map H.subtype) :=
    (QuotientGroup.commute_mk_iff.mpr (hHK x₂ hx₂ y₁ hy₁)).symm
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
  exact (hcx.mul_right hxy12).mul_left (hxy21.mul_right hcy)

section MethodOneQuotient

variable {G₁ : Type*} [Group G₁] {H K M : Subgroup G₁}

/-- Explicit quotient decomposition `G₁ ⧸ M ≃* (H ⧸ M.subgroupOf H) × (K ⧸ M.subgroupOf K)`
for an internal central product `G₁ = H ×_M K`. -/
@[expose] noncomputable def methodOneQuotientMulEquiv
    (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) [M.Normal] :
    G₁ ⧸ M ≃* (H ⧸ M.subgroupOf H) × (K ⧸ M.subgroupOf K) := by
  let φH : H ⧸ M.subgroupOf H →* G₁ ⧸ M :=
    QuotientGroup.lift (M.subgroupOf H) ((QuotientGroup.mk' M).comp H.subtype) fun _ hx ↦
      (QuotientGroup.eq_one_iff _).mpr hx
  let φK : K ⧸ M.subgroupOf K →* G₁ ⧸ M :=
    QuotientGroup.lift (M.subgroupOf K) ((QuotientGroup.mk' M).comp K.subtype) fun _ hy ↦
      (QuotientGroup.eq_one_iff _).mpr hy
  let back : (H ⧸ M.subgroupOf H) × (K ⧸ M.subgroupOf K) →* G₁ ⧸ M :=
    { toFun := fun p ↦ φH p.1 * φK p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        have hc : Commute (φK p.2) (φH q.1) := by
          obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective p.2
          obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective q.1
          rw [← hy, ← hx]
          exact (hcomm x.1 x.2 y.1 y.2).symm.map (QuotientGroup.mk' M)
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]
        congr 1; rw [← mul_assoc (φK p.2), hc.eq, mul_assoc] }
  exact (MulEquiv.ofBijective back ⟨by
    rw [injective_iff_map_eq_one]; rintro ⟨qH, qK⟩ hq
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective qH
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective qK
    have hxy : x * y ∈ M := by
      change ((x : G₁) : G₁ ⧸ M) * ((y : G₁) : G₁ ⧸ M) = 1 at hq
      rwa [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff] at hq
    have hxM : x ∈ M := h_int.inf_eq ▸ ⟨hx, by
      rw [show x = (x * y) * y⁻¹ by group]; exact K.mul_mem (h_int.le_right hxy) (K.inv_mem hy)⟩
    have hyM : y ∈ M := by
      rw [show y = x⁻¹ * (x * y) by group]; exact M.mul_mem (M.inv_mem hxM) hxy
    exact Prod.ext ((QuotientGroup.eq_one_iff (⟨x, hx⟩ : H)).mpr hxM)
      ((QuotientGroup.eq_one_iff (⟨y, hy⟩ : K)).mpr hyM),
  fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx, y, hy, rfl⟩ := h_int.exists_mul_eq g
    exact ⟨(((⟨x, hx⟩ : H) : H ⧸ M.subgroupOf H),
      ((⟨y, hy⟩ : K) : K ⧸ M.subgroupOf K)), rfl⟩⟩).symm

/-- Definitional unfolding of `methodOneQuotientMulEquiv` on its inverse. -/
theorem methodOneQuotientMulEquiv_symm_apply
    (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) [M.Normal] (x : H) (y : K) :
    (methodOneQuotientMulEquiv h_int hcomm).symm
        ((x : H ⧸ M.subgroupOf H), (y : K ⧸ M.subgroupOf K)) =
      (((x : G₁) * (y : G₁)) : G₁ ⧸ M) := rfl

/-- Evaluation of `methodOneQuotientMulEquiv` on elements of `H`. -/
@[simp, grind =] theorem methodOneQuotientMulEquiv_mk_left
    (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) [M.Normal] (x : H) :
    methodOneQuotientMulEquiv h_int hcomm ((x : G₁) : G₁ ⧸ M) =
      ((x : H ⧸ M.subgroupOf H), 1) := by
  apply (methodOneQuotientMulEquiv h_int hcomm).symm.injective
  rw [MulEquiv.symm_apply_apply]
  change ((x : G₁) : G₁ ⧸ M) = (methodOneQuotientMulEquiv h_int hcomm).symm
    ((x : H ⧸ M.subgroupOf H), ((1 : K) : K ⧸ M.subgroupOf K))
  rw [methodOneQuotientMulEquiv_symm_apply]; simp

/-- Evaluation of `methodOneQuotientMulEquiv` on elements of `K`. -/
@[simp, grind =] theorem methodOneQuotientMulEquiv_mk_right
    (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) [M.Normal] (y : K) :
    methodOneQuotientMulEquiv h_int hcomm ((y : G₁) : G₁ ⧸ M) =
      (1, (y : K ⧸ M.subgroupOf K)) := by
  apply (methodOneQuotientMulEquiv h_int hcomm).symm.injective
  rw [MulEquiv.symm_apply_apply]
  change ((y : G₁) : G₁ ⧸ M) = (methodOneQuotientMulEquiv h_int hcomm).symm
    (((1 : H) : H ⧸ M.subgroupOf H), (y : K ⧸ M.subgroupOf K))
  rw [methodOneQuotientMulEquiv_symm_apply]; simp

end MethodOneQuotient

/-- Structural theorem for Caranti's Method 1 construction `G₁ = H ×_M K`. -/
theorem methodOne_structure {p : ℕ} [Fact p.Prime] {G₁ : Type*} [Group G₁]
    {H K M : Subgroup G₁} (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hH : IsSpecialPGroup p H) [Finite H] (hnc : ¬ IsMulCommutative H)
    [IsCyclic K] (hKcard : Nat.card K = p ^ 2)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k)
    (hMcard : Nat.card M = p) (hMle : M ≤ (commutator H).map H.subtype) :
    let _ := h_int.normal_subgroupOf_right
    IsPGroup p G₁ ∧ Finite G₁ ∧ ¬ IsMulCommutative G₁ ∧
      commutator G₁ = (commutator H).map H.subtype ∧
      Subgroup.center G₁ = (Subgroup.center H).map H.subtype ⊔ K ∧
      frattini G₁ = commutator G₁ ∧ commutator G₁ < Subgroup.center G₁ ∧
      ¬ IsSpecialPGroup p G₁ ∧ (Subgroup.center G₁).agemo p 1 = M ∧
      M.Characteristic ∧ Nat.card (K ⧸ M.subgroupOf K) = p := by
  have hp : p.Prime := Fact.out
  have hKp : IsPGroup p K := IsPGroup.of_card hKcard
  have hP : IsPGroup p G₁ := h_int.isPGroup (isSpecialPGroup_iff.mp hH).1 hKp
  have hKfin : Finite K := Nat.finite_of_card_ne_zero (hKcard ▸ pow_ne_zero 2 hp.ne_zero)
  have hMfin : Finite M := Nat.finite_of_card_ne_zero (hMcard ▸ hp.ne_zero)
  have hmul_card := h_int.natCard_mul_natCard
  have hfin : Finite G₁ := Nat.finite_of_card_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hmul_card
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne' hmul_card.symm
  have hnc₁ : ¬ IsMulCommutative G₁ := fun _ ↦ hnc inferInstance
  have hcomm_H_Z : commutator H = Subgroup.center H :=
    hH.commutator_eq_center_of_not_isMulCommutative hnc
  have hcomm_le_Z : (commutator H).map H.subtype ≤ Subgroup.center G₁ :=
    (Subgroup.map_mono hcomm_H_Z.le).trans (map_center_le_center_of_commute h_int.sup_eq_top hcomm)
  have hcomm_norm : ((commutator H).map H.subtype).Normal :=
    Subgroup.normal_of_le_center hcomm_le_Z
  have hcomm_eq : commutator G₁ = (commutator H).map H.subtype :=
    internalAmalgamated_commutator_eq h_int hcomm_norm fun x hx y hy ↦ by
      rw [commutatorElement_eq_one_iff_mul_comm.mpr (hcomm x hx y hy).eq]; exact one_mem _
  have hK_le_Z : K ≤ Subgroup.center G₁ := fun k hk ↦
    mem_center_of_sup_eq_top h_int.sup_eq_top (fun x hx ↦ hcomm x hx k hk)
      (fun y hy ↦ congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : K) ⟨k, hk⟩))
  have hZ_eq : Subgroup.center G₁ = (Subgroup.center H).map H.subtype ⊔ K := by
    refine le_antisymm ?_ (sup_le (map_center_le_center_of_commute h_int.sup_eq_top hcomm) hK_le_Z)
    intro g hg
    obtain ⟨x, hx, y, hy, rfl⟩ := h_int.exists_mul_eq g
    have hxZ : x ∈ Subgroup.center G₁ := by
      have hyinv := (Subgroup.center G₁).inv_mem (hK_le_Z hy)
      simpa [mul_assoc] using (Subgroup.center G₁).mul_mem hg hyinv
    exact Subgroup.mul_mem_sup (center_inf_le_map_center H ⟨hxZ, hx⟩) hy
  have hMKN := h_int.normal_subgroupOf_right
  have hcard_KM : Nat.card (K ⧸ M.subgroupOf K) = p := by
    have hmul := (M.subgroupOf K).card_eq_card_quotient_mul_card_subgroup
    have hMK_card : Nat.card ↥(M.subgroupOf K) = p :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe h_int.le_right).toEquiv).trans hMcard
    rw [hKcard, hMK_card, sq] at hmul
    exact mul_right_cancel₀ hp.ne_zero hmul.symm
  have hk_pow_M : ∀ k ∈ K, k ^ p ∈ M := fun k hk ↦ by
    have h1 : ((⟨k, hk⟩ : K) : K ⧸ M.subgroupOf K) ^ p = 1 := by
      rw [← hcard_KM]; exact pow_card_eq_one'
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
    simpa [Subgroup.mem_subgroupOf] using h1
  have hfrat_eq : frattini G₁ = commutator G₁ := by
    rw [hP.frattini_eq_top_agemo_sup_commutator]
    refine sup_eq_right.mpr (Subgroup.agemo_le_iff.mpr fun g _ ↦ ?_)
    obtain ⟨x, hx, y, hy, rfl⟩ := h_int.exists_mul_eq g
    rw [pow_one, (hcomm x hx y hy).mul_pow, hcomm_eq]
    exact mul_mem (subtype_pow_prime_mem_commutator hH hnc hx) (hMle (hk_pow_M y hy))
  have hcomm_lt_Z : commutator G₁ < Subgroup.center G₁ := by
    refine lt_of_le_of_ne (hcomm_eq.symm ▸ hcomm_le_Z) fun heq ↦ ?_
    have hKH : K ≤ H := (heq ▸ hZ_eq.symm ▸ le_sup_right).trans
      (hcomm_eq ▸ Subgroup.map_subtype_le _)
    have hp_sq : p = p ^ 2 := hMcard.symm.trans ((h_int.inf_eq.symm.trans
      (inf_of_le_right hKH)) ▸ hKcard)
    have hlt : p < p ^ 2 := (pow_one p).symm.trans_lt (Nat.pow_lt_pow_right hp.one_lt (by decide))
    omega
  have hnot_sp : ¬ IsSpecialPGroup p G₁ := fun hsp ↦
    hcomm_lt_Z.ne (hsp.commutator_eq_center_of_not_isMulCommutative hnc₁)
  have hagemo_Z : (Subgroup.center G₁).agemo p 1 = M := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.agemo_le_iff]; intro g hg
      rw [hZ_eq] at hg
      obtain ⟨z, hz, k, hk, rfl⟩ := exists_mul_eq_of_mem_sup_commute
        (fun _ hz _ hk ↦ hcomm _ (Subgroup.map_subtype_le _ hz) _ hk) hg
      obtain ⟨⟨z₀, hz₀H⟩, hz₀Z, rfl⟩ := hz
      have hzp : (z₀ : G₁) ^ p = 1 := by
        simpa [Subgroup.coe_pow] using congrArg Subtype.val (hH.center_pow_prime_eq_one hz₀Z)
      simp only [Subgroup.coe_subtype]
      rw [pow_one, (hcomm z₀ hz₀H k hk).mul_pow, hzp, one_mul]
      exact hk_pow_M k hk
    · obtain ⟨k₀, hk₀⟩ := IsCyclic.exists_generator (α := K)
      have hord_k₀ : orderOf (k₀ : G₁) = p ^ 2 := by
        rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hk₀, hKcard]
      have hord_m₀ : orderOf ((k₀ : G₁) ^ p) = p := by
        rw [orderOf_pow, hord_k₀, sq, Nat.gcd_eq_right (dvd_mul_left p p),
          Nat.mul_div_cancel_left _ hp.pos]
      have hzp_le : Subgroup.zpowers ((k₀ : G₁) ^ p) ≤ K :=
        Subgroup.zpowers_le.mpr (K.pow_mem k₀.2 p)
      have hM_eq := cyclic_pGroup_subgroup_eq_of_card hKp h_int.le_right hzp_le hMcard
        (by rw [Nat.card_zpowers, hord_m₀])
      rw [hM_eq, Subgroup.zpowers_le]
      simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) (hK_le_Z k₀.2)
  have hMchar : M.Characteristic := by rw [← hagemo_Z]; infer_instance
  exact ⟨hP, hfin, hnc₁, hcomm_eq, hZ_eq, hfrat_eq, hcomm_lt_Z, hnot_sp, hagemo_Z, hMchar,
    hcard_KM⟩

/-- In Method 1 (`G₁ = H ×_M K`), if `H ⧸ M.subgroupOf H` is a non-abelian special $p$-group,
then `Subgroup.center (G₁ ⧸ M) = (Subgroup.center G₁).map (QuotientGroup.mk' M)`. -/
theorem center_quotient_methodOne_eq_map {p : ℕ} [Fact p.Prime] {G₁ : Type*} [Group G₁]
    {H K M : Subgroup G₁} [M.Normal] (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hH : IsSpecialPGroup p H) [Finite H] (hnc : ¬ IsMulCommutative H)
    [IsCyclic K] (hKcard : Nat.card K = p ^ 2)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k)
    (hMcard : Nat.card M = p) (hMle : M ≤ (commutator H).map H.subtype)
    (hQ : IsSpecialPGroup p (H ⧸ M.subgroupOf H))
    (hQnc : ¬ IsMulCommutative (H ⧸ M.subgroupOf H)) :
    Subgroup.center (G₁ ⧸ M) = (Subgroup.center G₁).map (QuotientGroup.mk' M) := by
  have hstr := methodOne_structure h_int hH hnc hKcard hcomm hMcard hMle
  have hZ_eq : Subgroup.center G₁ = (Subgroup.center H).map H.subtype ⊔ K := hstr.2.2.2.2.1
  let e := methodOneQuotientMulEquiv h_int hcomm
  have hZ_HQ : Subgroup.center (H ⧸ M.subgroupOf H) =
      (Subgroup.center H).map (QuotientGroup.mk' (M.subgroupOf H)) :=
    center_quotient_eq_map_center hH hnc hQ hQnc
  have hZ_KQ : Subgroup.center (K ⧸ M.subgroupOf K) = ⊤ := Subgroup.center_eq_top
  refine le_antisymm ?_ ?_
  · intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx, y, hy, rfl⟩ := h_int.exists_mul_eq g
    have heq : e ((x * y : G₁) : G₁ ⧸ M) = (((⟨x, hx⟩ : H) : H ⧸ M.subgroupOf H),
        ((⟨y, hy⟩ : K) : K ⧸ M.subgroupOf K)) := by
      rw [QuotientGroup.mk_mul, map_mul]
      change e ((⟨x, hx⟩ : H) : G₁ ⧸ M) * e ((⟨y, hy⟩ : K) : G₁ ⧸ M) = _
      rw [methodOneQuotientMulEquiv_mk_left, methodOneQuotientMulEquiv_mk_right]
      ext <;> simp
    have heqZ : e ((x * y : G₁) : G₁ ⧸ M) ∈ Subgroup.center _ := by
      rw [Subgroup.mem_center_iff]; intro p'
      obtain ⟨q', rfl⟩ := e.surjective p'
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hq q']
    rw [heq, Subgroup.center_prod, Subgroup.mem_prod, hZ_HQ, Subgroup.mem_map] at heqZ
    obtain ⟨z, hzZ, hzx⟩ := heqZ.1
    have hxm : z⁻¹ * ⟨x, hx⟩ ∈ M.subgroupOf H :=
      QuotientGroup.eq.mp (by simpa using hzx)
    have hz_mem : (z : G₁) * y ∈ Subgroup.center G₁ :=
      hZ_eq ▸ Subgroup.mul_mem_sup ⟨z, hzZ, rfl⟩ hy
    refine ⟨(z : G₁) * y, hz_mem, ?_⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq, mul_inv_rev]
    have hinv : y⁻¹ * (z : G₁)⁻¹ * (x * y) = (z : G₁)⁻¹ * x := by
      calc y⁻¹ * (z : G₁)⁻¹ * (x * y) = y⁻¹ * (((z : G₁)⁻¹ * x) * y) := by group
        _ = y⁻¹ * (y * ((z : G₁)⁻¹ * x)) := by
            rw [(hcomm ((z : G₁)⁻¹ * x) (H.mul_mem (H.inv_mem z.2) hx) y hy).eq]
        _ = (z : G₁)⁻¹ * x := by group
    rw [hinv]
    simpa [Subgroup.mem_subgroupOf] using hxm
  · rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.mem_center_iff]; intro q'
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q'
    rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      Subgroup.mem_center_iff.mp hz g]

private lemma conjAutHom_zpow_apply {G₂ : Type*} [Group G₂] {H K M : Subgroup G₂}
    (h : Subgroup.IsInternalAmalgamatedSemidirect H K M) (w : K) (n : ℤ) (a : H) :
    (((h.conjAutHom w) ^ n) a : G₂) = (w : G₂) ^ n * (a : G₂) * ((w : G₂) ^ n)⁻¹ := by
  have hnat : ∀ (m : ℕ) (b : H), (((h.conjAutHom w) ^ m) b : G₂) =
      (w : G₂) ^ m * (b : G₂) * ((w : G₂) ^ m)⁻¹ := fun m b ↦ by
    induction m with
    | zero => simp
    | succ m ihm => rw [pow_succ', MulAut.mul_apply, h.coe_conjAutHom_apply, ihm, pow_succ']; group
  cases n with
  | ofNat m => simpa using hnat m a
  | negSucc m =>
    have h1 := hnat (m + 1) (((h.conjAutHom w) ^ (m + 1))⁻¹ a)
    have hcancel : (((h.conjAutHom w) ^ (m + 1)) (((h.conjAutHom w) ^ (m + 1))⁻¹ a) : G₂) =
        (a : G₂) := by simp
    rw [hcancel] at h1
    rw [zpow_negSucc, zpow_negSucc, inv_inv]
    calc ((((h.conjAutHom w) ^ (m + 1))⁻¹ a : H) : G₂)
        = ((w : G₂) ^ (m + 1))⁻¹ * (a : G₂) * (w : G₂) ^ (m + 1) := by rw [h1]; group

private lemma methodTwo_commutator_and_center_aux {p : ℕ} [Fact p.Prime] {G₂ : Type*} [Group G₂]
    {H K M : Subgroup G₂} (h : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H) [IsCyclic K]
    (w : K) (hwgen : Subgroup.zpowers (w : G₂) = K)
    (hwcent : h.conjAutHom w ∈ MulAut.centralAutSubgroup H) :
    (w : G₂) ^ p ∈ Subgroup.center G₂ ∧
      (commutator H).map H.subtype ≤ Subgroup.center G₂ ∧
      commutator G₂ = (commutator H).map H.subtype := by
  have hw_comm_K : ∀ y ∈ K, Commute (w : G₂) y := fun y hy ↦
    congrArg Subtype.val (mul_comm' w ⟨y, hy⟩)
  have hpow_w_comm_H : ∀ x ∈ H, Commute ((w : G₂) ^ p) x := fun x hx ↦ by
    have hpow1 : (h.conjAutHom w) ^ p = 1 :=
      pow_prime_eq_one_of_mem_centralAutSubgroup hH hnc hwcent
    have hact := congrArg (fun φ : MulAut H ↦ (φ ⟨x, hx⟩ : G₂)) hpow1
    rw [← map_pow, h.coe_conjAutHom_apply, Subgroup.coe_pow, MulAut.one_apply] at hact
    exact eq_mul_of_mul_inv_eq hact
  have hwp_Z : (w : G₂) ^ p ∈ Subgroup.center G₂ :=
    mem_center_of_sup_eq_top h.sup_eq_top (fun x hx ↦ (hpow_w_comm_H x hx).symm)
      (fun y hy ↦ (hw_comm_K y hy).pow_left p |>.symm)
  have hcomm_H_le_Z : (commutator H).map H.subtype ≤ Subgroup.center G₂ := by
    rintro _ ⟨z, hz, rfl⟩
    have hfix := congrArg (Subtype.val : H → G₂)
      (MulAut.centralAutSubgroup_eqOn_commutator hwcent hz)
    rw [h.coe_conjAutHom_apply] at hfix
    have hwz : Commute (w : G₂) (z : G₂) := eq_mul_of_mul_inv_eq hfix
    exact mem_center_of_sup_eq_top h.sup_eq_top
      (fun x hx ↦ congrArg Subtype.val
        (Subgroup.mem_center_iff.mp (hH.commutator_le_center hz) ⟨x, hx⟩))
      (fun y hy ↦ by
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hwgen.symm ▸ hy)
        exact hwz.zpow_left j)
  have hcomm_H_norm : ((commutator H).map H.subtype).Normal :=
    Subgroup.normal_of_le_center hcomm_H_le_Z
  refine ⟨hwp_Z, hcomm_H_le_Z, internalAmalgamated_commutator_eq h hcomm_H_norm fun x hx y hy ↦ ?_⟩
  have hwx : ⁅(w : G₂), x⁆ ∈ (commutator H).map H.subtype := by
    have hmem : (⟨x, hx⟩ : H)⁻¹ * h.conjAutHom w ⟨x, hx⟩ ∈ Subgroup.center H :=
      MulAut.mem_centralAutSubgroup_iff.mp hwcent ⟨x, hx⟩
    rw [← hH.commutator_eq_center_of_not_isMulCommutative hnc] at hmem
    have hmem' : x⁻¹ * ((w : G₂) * x * (w : G₂)⁻¹) ∈ (commutator H).map H.subtype :=
      ⟨_, hmem, by simp [h.coe_conjAutHom_apply]⟩
    have hcomm_conj := Subgroup.mem_center_iff.mp (hcomm_H_le_Z hmem') x
    rw [mul_inv_cancel_left] at hcomm_conj
    rw [commutatorElement_def, hcomm_conj, mul_assoc, mul_inv_cancel, mul_one]
    exact hmem'
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hwgen.symm ▸ hy)
  exact QuotientGroup.commute_mk_iff.mp
    ((QuotientGroup.commute_mk_iff.mpr hwx).symm.zpow_right j)

private lemma methodTwo_center_eq {p : ℕ} [Fact p.Prime] {G₂ : Type*} [Group G₂]
    {H K M : Subgroup G₂} (h : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H)
    (w : K) (hwgen : Subgroup.zpowers (w : G₂) = K)
    (hwcent : h.conjAutHom w ∈ MulAut.centralAutSubgroup H)
    (hwninn : h.conjAutHom w ∉ MulAut.innerAut H)
    (hwp_Z : (w : G₂) ^ p ∈ Subgroup.center G₂)
    (hcomm_H_le_Z : (commutator H).map H.subtype ≤ Subgroup.center G₂) :
    Subgroup.center G₂ = (Subgroup.center H).map H.subtype ⊔ Subgroup.zpowers ((w : G₂) ^ p) := by
  have hp : p.Prime := Fact.out
  refine le_antisymm ?_ (sup_le
    (hH.commutator_eq_center_of_not_isMulCommutative hnc ▸ hcomm_H_le_Z)
    (Subgroup.zpowers_le.mpr hwp_Z))
  intro g hg
  obtain ⟨x, hx, y, hy, rfl⟩ := h.exists_mul_eq g
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hwgen.symm ▸ hy)
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  have hr_lt : j % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos j hp_pos
  have hr_nn : 0 ≤ j % (p : ℤ) := Int.emod_nonneg j hp_pos.ne'
  have hpow1_z : (h.conjAutHom w) ^ (p : ℤ) = 1 := by
    simpa using pow_prime_eq_one_of_mem_centralAutSubgroup hH hnc hwcent
  have hconj_j : (h.conjAutHom w) ^ j ∈ MulAut.innerAut H := by
    refine ⟨⟨x⁻¹, H.inv_mem hx⟩, MulEquiv.ext fun ⟨a, ha⟩ ↦ Subtype.ext ?_⟩
    change (x⁻¹ * a * (x⁻¹)⁻¹ : G₂) = (((h.conjAutHom w) ^ j) ⟨a, ha⟩ : G₂)
    rw [conjAutHom_zpow_apply h w j ⟨a, ha⟩, hj]
    have hga := (Subgroup.mem_center_iff.mp hg a).symm
    calc x⁻¹ * a * (x⁻¹)⁻¹ = x⁻¹ * (a * (x * y)) * y⁻¹ := by group
      _ = x⁻¹ * (x * y * a) * y⁻¹ := by rw [hga]
      _ = y * a * y⁻¹ := by group
  have hr0 : j % (p : ℤ) = 0 := by
    by_contra hne
    let r : ℕ := (j % (p : ℤ)).toNat
    have hr_eq : (r : ℤ) = j % (p : ℤ) := Int.toNat_of_nonneg hr_nn
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hr_pow : (h.conjAutHom w) ^ r ∈ MulAut.innerAut H := by
      have hdiv := Int.mul_ediv_add_emod j (p : ℤ)
      have hdecomp : j = (p : ℤ) * (j / (p : ℤ)) + (r : ℤ) := by omega
      rw [hdecomp, zpow_add, zpow_mul, hpow1_z, one_zpow, one_mul, zpow_natCast] at hconj_j
      exact hconj_j
    have hp_pow : (h.conjAutHom w) ^ (p : ℤ) ∈ MulAut.innerAut H := by
      rw [hpow1_z]; exact one_mem _
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, (r : ℤ) * a + (p : ℤ) * b = 1 :=
      ⟨Int.gcdA r p, Int.gcdB r p, by
        have := Int.gcd_eq_gcd_ab r p
        rw [Int.gcd_natCast_natCast, hcop] at this
        simpa using this.symm⟩
    have hgam : h.conjAutHom w ∈ MulAut.innerAut H := by
      have h1 : h.conjAutHom w =
          ((h.conjAutHom w) ^ r) ^ a * ((h.conjAutHom w) ^ (p : ℤ)) ^ b := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, hab, zpow_one]
      rw [h1]
      exact mul_mem (zpow_mem hr_pow a) (zpow_mem hp_pow b)
    exact hwninn hgam
  obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero hr0
  have hy_mem : y ∈ Subgroup.zpowers ((w : G₂) ^ p) := by
    rw [← hj, zpow_mul, zpow_natCast]
    exact Subgroup.mem_zpowers_iff.mpr ⟨q, rfl⟩
  have hx_Z : x ∈ Subgroup.center G₂ := by
    have hyinv := (Subgroup.center G₂).inv_mem (Subgroup.zpowers_le.mpr hwp_Z hy_mem)
    simpa [mul_assoc] using (Subgroup.center G₂).mul_mem hg hyinv
  exact Subgroup.mul_mem_sup (center_inf_le_map_center H ⟨hx_Z, hx⟩) hy_mem

private lemma methodTwo_ohm_two_aux {p : ℕ} [Fact p.Prime] {G₂ : Type*} [Group G₂] [Finite G₂]
    {H K M : Subgroup G₂} (h : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H)
    (hMle : M ≤ (commutator H).map H.subtype)
    (w : K) (hwgen : Subgroup.zpowers (w : G₂) = K)
    (hcomm_eq : commutator G₂ = (commutator H).map H.subtype)
    (hcomm_H_le_Z : (commutator H).map H.subtype ≤ Subgroup.center G₂)
    {m : ℕ} (hm2 : 2 ≤ m) (hord_w : orderOf (w : G₂) = p ^ (m + 1))
    (hM_eq : M = Subgroup.zpowers ((w : G₂) ^ (p ^ m))) :
    let z := (w : G₂) ^ (p ^ (m - 1))
    orderOf z = p ^ 2 ∧ z ∈ Subgroup.zpowers ((w : G₂) ^ p) ∧
      H ⊓ Subgroup.zpowers z = M ∧ (⊤ : Subgroup G₂).ohm p 2 = H ⊔ Subgroup.zpowers z ∧
      (H ⊔ Subgroup.zpowers z).Characteristic := by
  have hp : p.Prime := Fact.out
  dsimp only
  set z := (w : G₂) ^ (p ^ (m - 1))
  have hord_z : orderOf z = p ^ 2 := by
    dsimp only [z]
    rw [orderOf_pow, hord_w, Nat.gcd_eq_right (pow_dvd_pow p (by omega : m - 1 ≤ m + 1)),
      Nat.pow_div (by omega : m - 1 ≤ m + 1) hp.pos, show m + 1 - (m - 1) = 2 by omega]
  have hz_mem : z ∈ Subgroup.zpowers ((w : G₂) ^ p) := by
    dsimp only [z]
    have hexp_m : (m - 2) + 1 = m - 1 := by omega
    rw [← hexp_m, pow_succ', pow_mul]
    exact Subgroup.mem_zpowers_iff.mpr ⟨(p ^ (m - 2) : ℕ), by rw [zpow_natCast]⟩
  have hinf_M : H ⊓ Subgroup.zpowers z = M := by
    refine le_antisymm (inf_le_inf_left H (Subgroup.zpowers_le.mpr (K.pow_mem w.2 _)) |>.trans
      h.inf_eq.le) (le_inf (hMle.trans (Subgroup.map_subtype_le _)) ?_)
    rw [hM_eq, Subgroup.zpowers_le]
    have hzp_eq : z ^ p = (w : G₂) ^ (p ^ m) := by
      dsimp only [z]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [← hzp_eq]; exact pow_mem (Subgroup.mem_zpowers z) p
  have hH_pow_p2 : ∀ x ∈ H, x ^ (p ^ 2) = 1 := fun x hx ↦ by
    obtain ⟨c, hc, hceq⟩ := subtype_pow_prime_mem_commutator hH hnc hx
    rw [sq, pow_mul, ← hceq]
    simpa [Subgroup.coe_pow] using
      congrArg Subtype.val (hH.center_pow_prime_eq_one (hH.commutator_le_center hc))
  have hohm_eq : (⊤ : Subgroup G₂).ohm p 2 = H ⊔ Subgroup.zpowers z := by
    refine le_antisymm ?_ (sup_le (fun x hx ↦ Subgroup.mem_ohm_of_pow_eq_one
        (Subgroup.mem_top x) (hH_pow_p2 x hx)) (Subgroup.zpowers_le.mpr ?_))
    · rw [Subgroup.ohm_le_iff]; intro g _ hg
      obtain ⟨x, hx, y, hy, rfl⟩ := h.exists_mul_eq g
      have hcomm_le_Z : commutator G₂ ≤ Subgroup.center G₂ := hcomm_eq ▸ hcomm_H_le_Z
      have hcx : Commute x ⁅y, x⁆ := Subgroup.mem_center_iff.mp
        (commutatorElement_mem_center_of_le hcomm_le_Z y x) x
      have hcy : Commute y ⁅y, x⁆ := Subgroup.mem_center_iff.mp
        (commutatorElement_mem_center_of_le hcomm_le_Z y x) y
      rw [hcx.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hcy,
        hH_pow_p2 x hx, one_mul] at hg
      have hcomm_p : ⁅y, x⁆ ^ p = 1 := by
        have hmem : ⁅y, x⁆ ∈ (commutator H).map H.subtype :=
          hcomm_eq ▸ (_root_.commutator_def G₂ ▸
            Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
        obtain ⟨⟨c, hcH⟩, hc, hceq⟩ := hmem
        simpa [← hceq, Subgroup.coe_pow] using
          congrArg Subtype.val (hH.center_pow_prime_eq_one (hH.commutator_le_center hc))
      obtain ⟨t, ht⟩ := prime_dvd_prime_sq_choose_two hp
      rw [ht, pow_mul, hcomm_p, one_pow, mul_one] at hg
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hwgen.symm ▸ hy)
      rw [← zpow_natCast, ← zpow_mul] at hg
      have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hg
      rw [hord_w, show m + 1 = (m - 1) + 2 by omega, pow_add, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_pow] at hdvd
      have hp2_ne : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.ne_zero)
      obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_right hp2_ne).mp hdvd
      have hy_z : (w : G₂) ^ j ∈ Subgroup.zpowers z := by
        rw [hq, zpow_mul, ← Int.natCast_pow, zpow_natCast]
        exact Subgroup.mem_zpowers_iff.mpr ⟨q, rfl⟩
      exact Subgroup.mul_mem_sup hx hy_z
    · exact Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top z)
        (hord_z ▸ pow_orderOf_eq_one z)
  have hchar : (H ⊔ Subgroup.zpowers z).Characteristic := by rw [← hohm_eq]; infer_instance
  exact ⟨hord_z, hz_mem, hinf_M, hohm_eq, hchar⟩

/-- Structural theorem for Caranti's Method 2 construction `G₂ = H ⋊_M ⟨w⟩`. -/
theorem methodTwo_structure {p : ℕ} [Fact p.Prime] {G₂ : Type*} [Group G₂]
    {H K M : Subgroup G₂} (h : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hH : IsSpecialPGroup p H) [Finite H] (hnc : ¬ IsMulCommutative H)
    [IsCyclic K] (hKp : IsPGroup p K) (hKcard : p ^ 2 < Nat.card K)
    (hMcard : Nat.card M = p) (hMle : M ≤ (commutator H).map H.subtype)
    (w : K) (hwgen : Subgroup.zpowers (w : G₂) = K)
    (hwcent : h.conjAutHom w ∈ MulAut.centralAutSubgroup H)
    (hwninn : h.conjAutHom w ∉ MulAut.innerAut H) :
    IsPGroup p G₂ ∧ Finite G₂ ∧ ¬ IsMulCommutative G₂ ∧
      (∃ m ≥ 2, Nat.card K = p ^ (m + 1) ∧ orderOf (w : G₂) = p ^ (m + 1) ∧
        M = Subgroup.zpowers ((w : G₂) ^ (p ^ m))) ∧
      (w : G₂) ^ p ∈ Subgroup.center G₂ ∧ (w : G₂) ^ p ∉ commutator G₂ ∧
      commutator G₂ = (commutator H).map H.subtype ∧
      Subgroup.center G₂ = (Subgroup.center H).map H.subtype ⊔ Subgroup.zpowers ((w : G₂) ^ p) ∧
      frattini G₂ = Subgroup.center G₂ ∧ commutator G₂ < frattini G₂ ∧
      ¬ IsSpecialPGroup p G₂ ∧
      ∀ m : ℕ, 2 ≤ m → Nat.card K = p ^ (m + 1) →
        let z := (w : G₂) ^ (p ^ (m - 1))
        orderOf z = p ^ 2 ∧ z ∈ Subgroup.zpowers ((w : G₂) ^ p) ∧
          H ⊓ Subgroup.zpowers z = M ∧
          (⊤ : Subgroup G₂).ohm p 2 = H ⊔ Subgroup.zpowers z ∧
          (H ⊔ Subgroup.zpowers z).Characteristic := by
  have hp : p.Prime := Fact.out
  have hP : IsPGroup p G₂ := h.isPGroup (isSpecialPGroup_iff.mp hH).1 hKp
  have hK_fin_zp : Finite ↥(Subgroup.zpowers (w : G₂)) :=
    (show IsOfFinOrder (w : G₂) from
      let ⟨n, hn⟩ := hKp w
      isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ n, pow_pos hp.pos n, by
        simpa [Subgroup.coe_pow] using congrArg Subtype.val hn⟩).finite_zpowers
  have hKfin : Finite K := Finite.of_equiv _ (MulEquiv.subgroupCongr hwgen).toEquiv
  have hMfin : Finite M := Nat.finite_of_card_ne_zero (hMcard.trans_ne hp.ne_zero)
  have hmul_card := h.natCard_mul_natCard
  have hfin : Finite G₂ := Nat.finite_of_card_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hmul_card
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne' hmul_card.symm
  have hnc₂ : ¬ IsMulCommutative G₂ := fun _ ↦ hnc inferInstance
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hKp
  have hk3 : 3 ≤ k := by
    have hlt := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hk ▸ hKcard)
    omega
  have hord_w_eq : orderOf (w : G₂) = Nat.card K := by rw [← Nat.card_zpowers, hwgen]
  obtain ⟨hwp_Z, hcomm_H_le_Z, hcomm_eq⟩ :=
    methodTwo_commutator_and_center_aux h hH hnc w hwgen hwcent
  have hwp_not_comm : (w : G₂) ^ p ∉ commutator G₂ := by
    intro hmem
    rw [hcomm_eq] at hmem
    have hwp_M : (w : G₂) ^ p ∈ M := h.inf_eq ▸ ⟨Subgroup.map_subtype_le _ hmem, K.pow_mem w.2 p⟩
    have hpow_p : ((w : G₂) ^ p) ^ p = 1 := by
      have hord_dvd : orderOf (⟨(w : G₂) ^ p, hwp_M⟩ : M) ∣ p := by
        have hcd := orderOf_dvd_natCard (⟨(w : G₂) ^ p, hwp_M⟩ : M)
        rwa [hMcard] at hcd
      exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp hord_dvd)
    rw [← pow_mul, ← sq] at hpow_p
    have hdvd := orderOf_dvd_of_pow_eq_one hpow_p
    rw [hord_w_eq, hk] at hdvd
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  have hZ_eq := methodTwo_center_eq h hH hnc w hwgen hwcent hwninn hwp_Z hcomm_H_le_Z
  have hfrat_eq : frattini G₂ = Subgroup.center G₂ := by
    rw [hP.frattini_eq_top_agemo_sup_commutator]
    refine le_antisymm ?_ ?_
    · refine sup_le (Subgroup.agemo_le_iff.mpr fun g _ ↦ ?_) (hcomm_eq ▸
        (hH.commutator_eq_center_of_not_isMulCommutative hnc ▸ hZ_eq ▸ le_sup_left))
      obtain ⟨x, hx, y, hy, rfl⟩ := h.exists_mul_eq g
      have hcomm_le_Z : commutator G₂ ≤ Subgroup.center G₂ := hcomm_eq ▸ hcomm_H_le_Z
      have hcx : Commute x ⁅y, x⁆ := Subgroup.mem_center_iff.mp
        (commutatorElement_mem_center_of_le hcomm_le_Z y x) x
      have hcy : Commute y ⁅y, x⁆ := Subgroup.mem_center_iff.mp
        (commutatorElement_mem_center_of_le hcomm_le_Z y x) y
      rw [pow_one, hcx.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hcy]
      refine mul_mem (mul_mem (hcomm_H_le_Z (subtype_pow_prime_mem_commutator hH hnc hx)) ?_) ?_
      · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hwgen.symm ▸ hy)
        rw [← zpow_natCast, ← zpow_mul, mul_comm j p, zpow_mul, zpow_natCast]
        exact (Subgroup.center G₂).zpow_mem hwp_Z j
      · exact (Subgroup.center G₂).pow_mem (commutatorElement_mem_center_of_le hcomm_le_Z y x) _
    · rw [hZ_eq]
      refine sup_le ?_ (Subgroup.zpowers_le.mpr ?_)
      · rw [← hH.commutator_eq_center_of_not_isMulCommutative hnc, ← hcomm_eq]
        exact le_sup_right
      · have hw_ag : (w : G₂) ^ p ∈ (⊤ : Subgroup G₂).agemo p 1 := by
          simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top (w : G₂))
        exact Subgroup.mem_sup_left hw_ag
  have hcomm_lt_frat : commutator G₂ < frattini G₂ := by
    rw [hfrat_eq]
    refine lt_of_le_of_ne (hcomm_eq ▸ hcomm_H_le_Z) fun heq ↦ hwp_not_comm (heq ▸ hwp_Z)
  have hnot_sp : ¬ IsSpecialPGroup p G₂ := fun hsp ↦
    hcomm_lt_frat.ne (hsp.frattini_eq_commutator_of_not_isMulCommutative hnc₂).symm
  have hM_eq_k : M = Subgroup.zpowers ((w : G₂) ^ (p ^ (k - 1))) := by
    have hpow_m : orderOf ((w : G₂) ^ (p ^ (k - 1))) = p := by
      rw [orderOf_pow, hord_w_eq, hk,
        Nat.gcd_eq_right (pow_dvd_pow p (by omega : k - 1 ≤ k)),
        Nat.pow_div (by omega : k - 1 ≤ k) hp.pos,
        show k - (k - 1) = 1 by omega, pow_one]
    have hzp_le : Subgroup.zpowers ((w : G₂) ^ (p ^ (k - 1))) ≤ K :=
      Subgroup.zpowers_le.mpr (K.pow_mem w.2 _)
    exact cyclic_pGroup_subgroup_eq_of_card hKp h.le_right hzp_le hMcard
      (by rw [Nat.card_zpowers, hpow_m])
  have hm_ex : ∃ m ≥ 2, Nat.card K = p ^ (m + 1) ∧ orderOf (w : G₂) = p ^ (m + 1) ∧
      M = Subgroup.zpowers ((w : G₂) ^ (p ^ m)) :=
    ⟨k - 1, by omega, by rw [hk, Nat.sub_add_cancel (by omega)],
      by rw [hord_w_eq, hk, Nat.sub_add_cancel (by omega)], hM_eq_k⟩
  have hohm_all : ∀ m : ℕ, 2 ≤ m → Nat.card K = p ^ (m + 1) →
      let z := (w : G₂) ^ (p ^ (m - 1))
      orderOf z = p ^ 2 ∧ z ∈ Subgroup.zpowers ((w : G₂) ^ p) ∧
        H ⊓ Subgroup.zpowers z = M ∧
        (⊤ : Subgroup G₂).ohm p 2 = H ⊔ Subgroup.zpowers z ∧
        (H ⊔ Subgroup.zpowers z).Characteristic := by
    intro m hm2 hmcard
    have hm_eq : m = k - 1 := by
      have hinj := Nat.pow_right_injective hp.two_le (hmcard.symm.trans hk)
      omega
    subst hm_eq
    exact methodTwo_ohm_two_aux h hH hnc hMle w hwgen hcomm_eq hcomm_H_le_Z hm2
      (hord_w_eq.trans hmcard) hM_eq_k
  exact ⟨hP, hfin, hnc₂, hm_ex, hwp_Z, hwp_not_comm, hcomm_eq, hZ_eq, hfrat_eq,
    hcomm_lt_frat, hnot_sp, hohm_all⟩

end MethodOneAndTwo

end Papers.arxiv_1607_02247
end
