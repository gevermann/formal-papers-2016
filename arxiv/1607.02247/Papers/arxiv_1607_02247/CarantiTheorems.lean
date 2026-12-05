module

public import Papers.arxiv_1607_02247.MethodStructure

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.SpecialNonCapable
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.PGroup

/-!
# Caranti's Automorphism Lifting, Theorem C, and Theorem D

Formalization of Sections 2–4 (Lemma 2.1, Lemma 3.1, Theorem C, and Theorem D) of
R. D. Kitture and M. K. Yadav, *Note on Caranti's Method of Construction of Miller groups*
(`arXiv:1607.02247v1`, CC0 1.0 public-domain dedication, `main.tex`).

All declarations live in `namespace Papers.arxiv_1607_02247`.

## Main declarations

* `commutatorElement_mul_left_right_of_classTwo`: bilinearity of commutators in finite
  $p$-groups of nilpotency class at most $2$ (Section 2, Lemma 2.1).
* `existsUnique_commutatorAut_of_hasFreeCommutatorBasis`, `lemma3_1_exists_lifting`,
  `lemma3_1_centralAutSubgroup_eq_top_iff`, `lemma3_1_of_hasFreeCommutatorBasis`,
  `lemma3_1_counterexample_without_freeCommutatorBasis`: Caranti's automorphism lifting criterion
  (Section 3, Lemma 3.1), its unique $\hat{\alpha}$ realization under condition `(III)`, and the
  sharpness counterexample when condition `(III)` fails.
* `isAdmissibleAmalgamSubgroup_subgroupOf_iff`, `methodOne_quotient_centralAutSubgroup_eq_top`,
  `methodOne_centralAutSubgroup_eq_top`, `methodOne_mulAut_le_stabilitySubgroup_commutator`,
  `theoremC`, `theoremC_external`: Claims 1–3 and Theorem C for Method 1.
* `theoremD`, `theoremD_external`: Theorem D for Method 2 (internal and external amalgamated
  semidirect products).

## Source correspondence

* `main.tex` (`arXiv:1607.02247v1`, CC0 1.0):
  * Section 2, Lemma 2.1 (`lines 158–161`): `commutatorElement_mul_left_right_of_classTwo`.
  * Section 3, Lemma 3.1 (`lines 311–320`): `lemma3_1_exists_lifting`,
    `lemma3_1_centralAutSubgroup_eq_top_iff`,
    `existsUnique_commutatorAut_of_hasFreeCommutatorBasis`,
    `lemma3_1_of_hasFreeCommutatorBasis`, `lemma3_1_counterexample_without_freeCommutatorBasis`.
  * Section 1 & Section 4, Theorem C (`lines 121–124, 420–481`):
    `isAdmissibleAmalgamSubgroup_subgroupOf_iff`,
    `methodOne_quotient_centralAutSubgroup_eq_top`, `methodOne_centralAutSubgroup_eq_top`,
    `methodOne_mulAut_le_stabilitySubgroup_commutator`, `theoremC`, `theoremC_external`.
  * Section 1 & Section 4, Theorem D (`lines 128–131, 485–528`):
    `theoremD`, `theoremD_external`.

## Formalization notes

* Section 3, Lemma 3.1 (`lines 303–320`): the map $\hat{\alpha}([x, y]) =
  [\alpha(xH'), \alpha(yH')]$ on $H'$ induced by $\alpha \in \mathrm{Aut}(H / H')$ is treated
  as well-defined for any presentation of a special $p$-group $H$; without condition `(III)`
  (`IsSpecialPGroup.HasFreeCommutatorBasis p H`), $\hat{\alpha}$ need not define a homomorphism
  $H' \to H'$ (see `lemma3_1_counterexample_without_freeCommutatorBasis`). Adding
  `HasFreeCommutatorBasis p H` makes $\hat{\alpha} \in \mathrm{Aut}(H')$ uniquely well-defined
  (`lemma3_1_of_hasFreeCommutatorBasis`).
-/

public section

namespace Papers.arxiv_1607_02247

open scoped commutatorElement IsMulCommutative

/-! ### 1. Section 2 Lemma 2.1: Class-2 Commutator Bilinearity -/

/-- In a finite $p$-group `G` ($p$ prime) of nilpotency class at most `2`, commutators distribute
over multiplication in both arguments: `[a * b, c] = [a, c] * [b, c]` and
`[a, b * c] = [a, b] * [a, c]`. -/
theorem commutatorElement_mul_left_right_of_classTwo {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hP : IsPGroup p G)
    (hclass : let _ := hP.isNilpotent; Group.nilpotencyClass G ≤ 2) (a b c : G) :
    ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ ∧ ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  let _ := hP.isNilpotent
  have hc : commutator G ≤ Subgroup.center G :=
    (nilpotencyClass_le_two_iff_commutator_le_center G).mp hclass
  exact ⟨commutatorElement_mul_left_of_commutator_le_center hc a b c,
    commutatorElement_mul_right_of_commutator_le_center hc a b c⟩

/-! ### 2. Section 3 Lemma 3.1: Automorphism Lifting and Condition (III) -/

private lemma commutator_eq_closure_pair_lt_of_closure_eq_top {p : ℕ} {H : Type*} [Group H]
    (hH : IsSpecialPGroup p H) {d : ℕ} (x : Fin d → H) (hx : Subgroup.closure (Set.range x) = ⊤) :
    commutator H = Subgroup.closure {c : H | ∃ i j : Fin d, i < j ∧ c = ⁅x i, x j⁆} := by
  let K : Subgroup H := Subgroup.closure {c : H | ∃ i j : Fin d, i < j ∧ c = ⁅x i, x j⁆}
  have hK_le : K ≤ commutator H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨_, _, _, rfl⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hK_norm : K.Normal := Subgroup.normal_of_le_center (hK_le.trans hH.commutator_le_center)
  refine le_antisymm ?_ hK_le
  rw [_root_.commutator_def, ← hx]
  refine TauCeti.commutator_closure_closure_le Subgroup.le_normalizer_of_normal
    Subgroup.le_normalizer_of_normal fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦ ?_
  subst hi hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Subgroup.subset_closure ⟨i, j, hij, rfl⟩
  · rw [commutatorElement_self]; exact K.one_mem
  · rw [← commutatorElement_inv]; exact K.inv_mem (Subgroup.subset_closure ⟨j, i, hji, rfl⟩)

/-- Under condition `(III)` (`IsSpecialPGroup.HasFreeCommutatorBasis p H`), every automorphism
`α : MulAut (H ⧸ commutator H)` induces a unique automorphism `αHat : MulAut ↥(commutator H)`
satisfying `(αHat ⟨⁅x, y⁆, _⟩ : H) = ⁅x', y'⁆` whenever `x'`, `y'` lift `α x̄`, `α ȳ`. -/
theorem existsUnique_commutatorAut_of_hasFreeCommutatorBasis {p : ℕ} [Fact p.Prime] {H : Type*}
    [Group H] [Finite H] (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H)
    (hfree : IsSpecialPGroup.HasFreeCommutatorBasis p H) (α : MulAut (H ⧸ commutator H)) :
    ∃! αHat : MulAut ↥(commutator H),
      ∀ x y x' y' : H,
        (x' : H ⧸ commutator H) = α (x : H ⧸ commutator H) →
        (y' : H ⧸ commutator H) = α (y : H ⧸ commutator H) →
        (αHat ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator
          (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ : H) = ⁅x', y'⁆ := by
  classical
  obtain ⟨_, hc, hp, x, hx, hbij⟩ := (IsSpecialPGroup.hasFreeCommutatorBasis_def p H).mp hfree
  let _ : CommGroup ↥(commutator H) := { toGroup := inferInstance, mul_comm := hc.1.1 }
  let _ : Module (ZMod p) (Additive ↥(commutator H)) := AddCommGroup.zmodModule fun v ↦
    Additive.toMul.injective (by rw [toMul_nsmul, hp v.toMul, toMul_zero])
  let I := {ij : Fin (Group.rank H) × Fin (Group.rank H) // ij.1 < ij.2}
  let L₁ : (I → ZMod p) →+ Additive ↥(commutator H) :=
    { toFun := fun c ↦ ∑ ij : I, c ij • Additive.ofMul
        (⟨⁅x ij.1.1, x ij.1.2⁆, Subgroup.commutator_mem_commutator
          (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : ↥(commutator H))
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib] }
  let e₁ : (I → ZMod p) ≃+ Additive ↥(commutator H) := AddEquiv.ofBijective L₁ hbij
  let x' : Fin (Group.rank H) → H :=
    fun i ↦ Classical.choose (QuotientGroup.mk_surjective (α (x i : H ⧸ commutator H)))
  have hx' : ∀ i, (x' i : H ⧸ commutator H) = α (x i : H ⧸ commutator H) :=
    fun i ↦ Classical.choose_spec (QuotientGroup.mk_surjective (α (x i : H ⧸ commutator H)))
  let L₂ : (I → ZMod p) →+ Additive ↥(commutator H) :=
    { toFun := fun c ↦ ∑ ij : I, c ij • Additive.ofMul
        (⟨⁅x' ij.1.1, x' ij.1.2⁆, Subgroup.commutator_mem_commutator
          (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : ↥(commutator H))
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib] }
  let f : ↥(commutator H) →* ↥(commutator H) := (L₂.comp e₁.symm.toAddMonoidHom).toMultiplicative
  have hf_gen : ∀ i j : Fin (Group.rank H), i < j →
      f ⟨⁅x i, x j⁆, Subgroup.commutator_mem_commutator
        (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ =
        ⟨⁅x' i, x' j⁆, Subgroup.commutator_mem_commutator
          (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ := fun i j hij ↦ by
    have he1 : e₁ (Pi.single ⟨(i, j), hij⟩ 1) = Additive.ofMul
        (⟨⁅x i, x j⁆, Subgroup.commutator_mem_commutator
          (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : ↥(commutator H)) := by
      change L₁ (Pi.single ⟨(i, j), hij⟩ 1) = _
      simp only [L₁, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finset.sum_eq_single ⟨(i, j), hij⟩ (fun k _ hkne ↦ by simp [Pi.single_eq_of_ne hkne])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      simp
    have he2 : L₂ (Pi.single ⟨(i, j), hij⟩ 1) = Additive.ofMul
        (⟨⁅x' i, x' j⁆, Subgroup.commutator_mem_commutator
          (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : ↥(commutator H)) := by
      simp only [L₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finset.sum_eq_single ⟨(i, j), hij⟩ (fun k _ hkne ↦ by simp [Pi.single_eq_of_ne hkne])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      simp
    apply Additive.ofMul.injective
    change L₂ (e₁.symm (Additive.ofMul ⟨⁅x i, x j⁆, _⟩)) = _
    rw [← he1, e₁.symm_apply_apply, he2]
  have hx'_cl : Subgroup.closure (Set.range x') = ⊤ := by
    have hfrat := hH.frattini_eq_commutator_of_not_isMulCommutative hnc
    rw [Subgroup.closure_eq_top_iff_quotient_frattini]
    have hgen_q : Subgroup.closure (Set.range fun i ↦ (x i : H ⧸ commutator H)) = ⊤ := by
      rw [show (Set.range fun i ↦ (x i : H ⧸ commutator H)) =
          (QuotientGroup.mk' (commutator H)) '' Set.range x by ext; simp,
        ← MonoidHom.map_closure, hx,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
    have himg : (Set.range fun i ↦ (x' i : H ⧸ commutator H)) =
        α.toMonoidHom '' (Set.range fun i ↦ (x i : H ⧸ commutator H)) := by
      ext q
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
        MulEquiv.coe_toMonoidHom, hx']
    have hcl_comm : Subgroup.closure (Set.range fun i ↦ (x' i : H ⧸ commutator H)) = ⊤ := by
      rw [himg, ← MonoidHom.map_closure, hgen_q, Subgroup.map_top_of_surjective _ α.surjective]
    let eQ : (H ⧸ frattini H) ≃* (H ⧸ commutator H) := QuotientGroup.quotientMulEquivOfEq hfrat
    have heQ_img : (QuotientGroup.mk' (frattini H) '' Set.range x').image eQ =
        Set.range fun i ↦ (x' i : H ⧸ commutator H) := by
      ext q
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, QuotientGroup.mk'_apply]
      rfl
    have hmap_eq : (Subgroup.closure (QuotientGroup.mk' (frattini H) '' Set.range x')).map
        eQ.toMonoidHom = ⊤ := by
      rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom, heQ_img, hcl_comm]
    have hcomap := congrArg (Subgroup.comap eQ.toMonoidHom) hmap_eq
    rwa [Subgroup.comap_map_eq_self_of_injective eQ.injective, Subgroup.comap_top] at hcomap
  have hf_surj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, Subgroup.eq_top_iff']
    intro z
    have hmem : (z : H) ∈ (f.range.map (commutator H).subtype) := by
      have hcomm_x' := commutator_eq_closure_pair_lt_of_closure_eq_top hH x' hx'_cl
      have hz' : (z : H) ∈ Subgroup.closure
          {c : H | ∃ i j : Fin (Group.rank H), i < j ∧ c = ⁅x' i, x' j⁆} := hcomm_x' ▸ z.2
      refine Subgroup.closure_induction ?_ (one_mem _) (fun _ _ _ _ ha hb ↦ mul_mem ha hb)
        (fun _ _ ha ↦ inv_mem ha) hz'
      rintro _ ⟨i, j, hij, rfl⟩
      exact ⟨_, ⟨_, hf_gen i j hij⟩, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hmem
    exact (Subtype.ext hwz : w = z) ▸ hw
  let αHat : MulAut ↥(commutator H) :=
    MulEquiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
  have hf_all : ∀ i j : Fin (Group.rank H),
      (αHat ⟨⁅x i, x j⁆, Subgroup.commutator_mem_commutator
        (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : H) = ⁅x' i, x' j⁆ := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact congrArg Subtype.val (hf_gen i j hij)
    · simp [commutatorElement_self]
    · have hinv : (⟨⁅x i, x j⁆, Subgroup.commutator_mem_commutator
          (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : ↥(commutator H)) =
          (⟨⁅x j, x i⁆, Subgroup.commutator_mem_commutator
            (Subgroup.mem_top _) (Subgroup.mem_top _)⟩)⁻¹ :=
        Subtype.ext (commutatorElement_inv (x j) (x i)).symm
      rw [hinv, map_inv, Subgroup.coe_inv]
      have hji' : (αHat ⟨⁅x j, x i⁆, Subgroup.commutator_mem_commutator
          (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : H) = ⁅x' j, x' i⁆ :=
        congrArg Subtype.val (hf_gen j i hji)
      rw [hji', commutatorElement_inv]
  have hZ := hH.commutator_eq_center_of_not_isMulCommutative hnc
  have hrep_spec : ∀ q : H ⧸ commutator H,
      ((Classical.choose (@QuotientGroup.mk_surjective H _ (commutator H) q) : H) :
        H ⧸ commutator H) = q :=
    fun q ↦ Classical.choose_spec (@QuotientGroup.mk_surjective H _ (commutator H) q)
  have hcompat : ∀ u v u' v' : H,
      (u' : H ⧸ commutator H) = α (u : H ⧸ commutator H) →
      (v' : H ⧸ commutator H) = α (v : H ⧸ commutator H) →
      (αHat ⟨⁅u, v⁆, Subgroup.commutator_mem_commutator
        (Subgroup.mem_top u) (Subgroup.mem_top v)⟩ : H) = ⁅u', v'⁆ := by
    let rep (g : H) : H :=
      Classical.choose (@QuotientGroup.mk_surjective H _ (commutator H)
        (α (g : H ⧸ commutator H)))
    have hrep_eq (g g' : H) (hg' : (g' : H ⧸ commutator H) = α (g : H ⧸ commutator H)) :
        g'⁻¹ * rep g ∈ Subgroup.center H := by
      rw [← hZ, ← QuotientGroup.eq]
      exact hg'.trans (hrep_spec (α (g : H ⧸ commutator H))).symm
    have hcomm_rep (a b c d : H) (hac : a⁻¹ * c ∈ Subgroup.center H)
        (hbd : b⁻¹ * d ∈ Subgroup.center H) : ⁅a, b⁆ = ⁅c, d⁆ := by
      rw [← mul_inv_cancel_left a c, ← mul_inv_cancel_left b d]
      exact (TauCeti.commutatorElement_mul_mul_of_mem_center hac hbd).symm
    have hrep_step : ∀ (i : Fin (Group.rank H)) (v : H),
        (αHat ⟨⁅x i, v⁆, Subgroup.commutator_mem_commutator
          (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : H) = ⁅x' i, rep v⁆ := fun i ↦ by
      let g₁ : H →* ↥(commutator H) :=
        { toFun := fun v ↦ αHat ⟨⁅x i, v⁆, Subgroup.commutator_mem_commutator
            (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
          map_one' := by simp
          map_mul' := fun a b ↦ by
            have heq : (⟨⁅x i, a * b⁆, Subgroup.commutator_mem_commutator
                (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : ↥(commutator H)) =
                ⟨⁅x i, a⁆, Subgroup.commutator_mem_commutator
                  (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ *
                ⟨⁅x i, b⁆, Subgroup.commutator_mem_commutator
                  (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ :=
              Subtype.ext (commutatorElement_mul_right_of_commutator_le_center
                hH.commutator_le_center (x i) a b)
            rw [heq, map_mul] }
      let g₂ : H →* ↥(commutator H) :=
        { toFun := fun v ↦ ⟨⁅x' i, rep v⁆, Subgroup.commutator_mem_commutator
            (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
          map_one' := Subtype.ext <| by
            refine (hcomm_rep _ _ _ _ ?_ ?_).symm.trans (commutatorElement_one_right (x' i))
            · simp
            · rw [inv_one, one_mul, ← hZ, ← QuotientGroup.eq_one_iff, hrep_spec,
                QuotientGroup.mk_one, map_one]
          map_mul' := fun a b ↦ Subtype.ext <| by
            have hmul : (rep a * rep b)⁻¹ * rep (a * b) ∈ Subgroup.center H := by
              rw [← hZ, ← QuotientGroup.eq, QuotientGroup.mk_mul, hrep_spec, hrep_spec, hrep_spec,
                QuotientGroup.mk_mul, map_mul]
            change ⁅x' i, rep (a * b)⁆ = ⁅x' i, rep a⁆ * ⁅x' i, rep b⁆
            rw [← hcomm_rep (x' i) (rep a * rep b) (x' i) (rep (a * b)) (by simp) hmul]
            exact commutatorElement_mul_right_of_commutator_le_center
              hH.commutator_le_center (x' i) (rep a) (rep b) }
      have heq_hom : g₁ = g₂ := MonoidHom.eq_of_eqOn_dense hx fun _ ⟨j, hj⟩ ↦ by
        subst hj
        apply Subtype.ext
        change (αHat ⟨⁅x i, x j⁆, _⟩ : H) = ⁅x' i, rep (x j)⁆
        rw [hf_all i j]
      exact fun v ↦ congrArg Subtype.val (DFunLike.congr_fun heq_hom v)
    intro u v u' v' hu' hv'
    have hrep_left : (αHat ⟨⁅u, v⁆, Subgroup.commutator_mem_commutator
        (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : H) = ⁅rep u, rep v⁆ := by
      let k₁ : H →* ↥(commutator H) :=
        { toFun := fun a ↦ αHat ⟨⁅a, v⁆, Subgroup.commutator_mem_commutator
            (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
          map_one' := by simp
          map_mul' := fun a b ↦ by
            have heq : (⟨⁅a * b, v⁆, Subgroup.commutator_mem_commutator
                (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : ↥(commutator H)) =
                ⟨⁅a, v⁆, Subgroup.commutator_mem_commutator
                  (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ *
                ⟨⁅b, v⁆, Subgroup.commutator_mem_commutator
                  (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ :=
              Subtype.ext (commutatorElement_mul_left_of_commutator_le_center
                hH.commutator_le_center a b v)
            rw [heq, map_mul] }
      let k₂ : H →* ↥(commutator H) :=
        { toFun := fun a ↦ ⟨⁅rep a, rep v⁆, Subgroup.commutator_mem_commutator
            (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
          map_one' := Subtype.ext <| by
            refine (hcomm_rep _ _ _ _ ?_ (by simp)).symm.trans
              (commutatorElement_one_left (rep v))
            rw [inv_one, one_mul, ← hZ, ← QuotientGroup.eq_one_iff, hrep_spec,
              QuotientGroup.mk_one, map_one]
          map_mul' := fun a b ↦ Subtype.ext <| by
            have hmul : (rep a * rep b)⁻¹ * rep (a * b) ∈ Subgroup.center H := by
              rw [← hZ, ← QuotientGroup.eq, QuotientGroup.mk_mul, hrep_spec, hrep_spec, hrep_spec,
                QuotientGroup.mk_mul, map_mul]
            change ⁅rep (a * b), rep v⁆ = ⁅rep a, rep v⁆ * ⁅rep b, rep v⁆
            rw [← hcomm_rep (rep a * rep b) (rep v) (rep (a * b)) (rep v) hmul (by simp)]
            exact commutatorElement_mul_left_of_commutator_le_center
              hH.commutator_le_center (rep a) (rep b) (rep v) }
      have heq_hom : k₁ = k₂ := MonoidHom.eq_of_eqOn_dense hx fun _ ⟨i, hi⟩ ↦ by
        subst hi
        apply Subtype.ext
        change (αHat ⟨⁅x i, v⁆, _⟩ : H) = ⁅rep (x i), rep v⁆
        rw [hrep_step i v]
      exact congrArg Subtype.val (DFunLike.congr_fun heq_hom u)
    rw [hrep_left]
    exact (hcomm_rep u' v' (rep u) (rep v) (hrep_eq u u' hu') (hrep_eq v v' hv')).symm
  refine ⟨αHat, hcompat, fun α' hα' ↦ ?_⟩
  have hle' : ⁅(⊤ : Subgroup H), ⊤⁆ ≤
      ((MonoidHom.eqLocus α'.toMonoidHom αHat.toMonoidHom).map (commutator H).subtype) := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨a', ha'⟩ := QuotientGroup.mk_surjective (α (a : H ⧸ commutator H))
    obtain ⟨b', hb'⟩ := QuotientGroup.mk_surjective (α (b : H ⧸ commutator H))
    refine ⟨⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)⟩,
      ?_, rfl⟩
    change α' ⟨⁅a, b⁆, _⟩ = αHat ⟨⁅a, b⁆, _⟩
    apply Subtype.ext
    rw [hα' a b a' b' ha' hb', hcompat a b a' b' ha' hb']
  have hle : commutator H ≤
      ((MonoidHom.eqLocus α'.toMonoidHom αHat.toMonoidHom).map (commutator H).subtype) :=
    le_of_eq_of_le (_root_.commutator_def H) hle'
  apply MulEquiv.ext
  intro z
  obtain ⟨w, hw, hwz⟩ := hle z.2
  have hw_eq : w = z := Subtype.ext hwz
  rw [← hw_eq]
  exact hw

/-- Caranti's automorphism lifting criterion for a finite non-abelian special $p$-group `H`
(`p` an odd prime): an automorphism `α` of `H ⧸ commutator H` lifts to `MulAut H` if and only if
there exists `αHat : MulAut ↥(commutator H)` compatible with both commutators and the $p$-th power
map `powPrimeQuotientHom`. -/
theorem lemma3_1_exists_lifting {p : ℕ} [Fact p.Prime] {H : Type*} [Group H] [Finite H]
    (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2) (hnc : ¬ IsMulCommutative H)
    (α : MulAut (H ⧸ commutator H)) :
    (∃ φ : MulAut H, MulAut.mapQuotient (commutator H) φ = α) ↔
      ∃ αHat : MulAut ↥(commutator H),
        (∀ x y x' y' : H,
          (x' : H ⧸ commutator H) = α (x : H ⧸ commutator H) →
          (y' : H ⧸ commutator H) = α (y : H ⧸ commutator H) →
          (αHat ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator
            (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ : H) = ⁅x', y'⁆) ∧
        ∀ q : H ⧸ commutator H,
          (αHat ⟨(hH.powPrimeQuotientHom hp2 q : H),
            hH.top_agemo_one_le_commutator hnc (hH.powPrimeQuotientHom hp2 q).2⟩ : H) =
            (hH.powPrimeQuotientHom hp2 (α q) : H) :=
  hH.exists_mulAut_mapQuotient_eq_iff hp2 hnc α

/-- For a finite non-abelian special $p$-group `H` (`p` an odd prime), every automorphism of `H`
is central (`MulAut.centralAutSubgroup H = ⊤`) if and only if only the identity of
`H ⧸ commutator H` admits a compatible `αHat : MulAut ↥(commutator H)`. -/
theorem lemma3_1_centralAutSubgroup_eq_top_iff {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    [Finite H] (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2) (hnc : ¬ IsMulCommutative H) :
    MulAut.centralAutSubgroup H = ⊤ ↔
      ∀ α : MulAut (H ⧸ commutator H),
        (∃ αHat : MulAut ↥(commutator H),
          (∀ x y x' y' : H,
            (x' : H ⧸ commutator H) = α (x : H ⧸ commutator H) →
            (y' : H ⧸ commutator H) = α (y : H ⧸ commutator H) →
            (αHat ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator
              (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ : H) = ⁅x', y'⁆) ∧
          ∀ q : H ⧸ commutator H,
            (αHat ⟨(hH.powPrimeQuotientHom hp2 q : H),
              hH.top_agemo_one_le_commutator hnc (hH.powPrimeQuotientHom hp2 q).2⟩ : H) =
              (hH.powPrimeQuotientHom hp2 (α q) : H)) →
        α = 1 :=
  hH.centralAutSubgroup_eq_top_iff hp2 hnc

/-- Under condition `(III)` (`IsSpecialPGroup.HasFreeCommutatorBasis p H`), every automorphism
`α : MulAut (H ⧸ commutator H)` uniquely induces `αHat : MulAut ↥(commutator H)` satisfying
`(αHat ⟨⁅x, y⁆, _⟩ : H) = ⁅x', y'⁆`, and `α` lifts to `MulAut H` if and only if `αHat`
intertwines `powPrimeQuotientHom`. -/
theorem lemma3_1_of_hasFreeCommutatorBasis {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    [Finite H] (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2) (hnc : ¬ IsMulCommutative H)
    (hfree : IsSpecialPGroup.HasFreeCommutatorBasis p H) (α : MulAut (H ⧸ commutator H)) :
    ∃! αHat : MulAut ↥(commutator H),
      (∀ x y x' y' : H,
        (x' : H ⧸ commutator H) = α (x : H ⧸ commutator H) →
        (y' : H ⧸ commutator H) = α (y : H ⧸ commutator H) →
        (αHat ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator
          (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ : H) = ⁅x', y'⁆) ∧
      ((∃ φ : MulAut H, MulAut.mapQuotient (commutator H) φ = α) ↔
        ∀ q : H ⧸ commutator H,
          (αHat ⟨(hH.powPrimeQuotientHom hp2 q : H),
            hH.top_agemo_one_le_commutator hnc (hH.powPrimeQuotientHom hp2 q).2⟩ : H) =
            (hH.powPrimeQuotientHom hp2 (α q) : H)) := by
  obtain ⟨αHat, hcomm, huniq⟩ :=
    existsUnique_commutatorAut_of_hasFreeCommutatorBasis hH hnc hfree α
  refine ⟨αHat, ⟨hcomm, ?_⟩, fun α' ⟨hcomm', _⟩ ↦ huniq α' hcomm'⟩
  rw [hH.exists_mulAut_mapQuotient_eq_iff hp2 hnc α]
  constructor
  · rintro ⟨α', hcomm', hpow'⟩
    have heq : α' = αHat := huniq α' hcomm'
    exact heq ▸ hpow'
  · intro hpow
    exact ⟨αHat, hcomm, hpow⟩

/-- Sharpness counterexample without condition `(III)`: on the order-$p^5$ central product `E` of
two copies of `TauCeti.HeisenbergGroup (ZMod p)`, `E` is a non-abelian special $p$-group failing
`HasFreeCommutatorBasis`, and there exists `α : MulAut (E ⧸ commutator E)` admitting neither a
commutator-preserving endomorphism `αHat` nor a lift to `MulAut E`. -/
theorem lemma3_1_counterexample_without_freeCommutatorBasis (p : ℕ) [Fact p.Prime] :
    let H := TauCeti.HeisenbergGroup (ZMod p)
    let E := Group.CentralProduct (le_refl (Subgroup.center H)) (le_refl (Subgroup.center H))
      (MulEquiv.refl _)
    IsSpecialPGroup p E ∧ ¬ IsMulCommutative E ∧ ¬ IsSpecialPGroup.HasFreeCommutatorBasis p E ∧
      ∃ α : MulAut (E ⧸ commutator E),
        (¬ ∃ αHat : ↥(commutator E) →* ↥(commutator E),
          ∀ x y x' y' : E,
            (x' : E ⧸ commutator E) = α (x : E ⧸ commutator E) →
            (y' : E ⧸ commutator E) = α (y : E ⧸ commutator E) →
            (αHat ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator
              (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ : E) = ⁅x', y'⁆) ∧
        ¬ ∃ φ : MulAut E, MulAut.mapQuotient (commutator E) φ = α := by
  let H := TauCeti.HeisenbergGroup (ZMod p)
  let E := Group.CentralProduct (le_refl (Subgroup.center H)) (le_refl (Subgroup.center H))
    (MulEquiv.refl _)
  have hH := isExtraspecialPGroup_heisenbergGroup_zmod (p := p)
  have hE := Group.CentralProduct.isExtraspecialPGroup hH hH (MulEquiv.refl _)
  exact ⟨hE.isSpecialPGroup, hE.not_isMulCommutative,
    Group.CentralProduct.not_hasFreeCommutatorBasis_centralProduct_heisenberg p,
    Group.CentralProduct.exists_nonlifting_centralProduct_heisenberg p⟩

/-! ### 3. Transfer Helpers, Method 1 Claims, and Theorem C -/

section TransferHelpers

/-- Transport `HasInjectivePowerMap` along a group isomorphism `e : H ≃* H'`. -/
theorem hasInjectivePowerMap_of_mulEquiv {p : ℕ} {H H' : Type*} [Group H] [Group H']
    (h : HasInjectivePowerMap p H) (e : H ≃* H') : HasInjectivePowerMap p H' := by
  rw [hasInjectivePowerMap_iff] at h ⊢
  intro x' y' hxy
  obtain ⟨x, rfl⟩ := e.surjective x'
  obtain ⟨y, rfl⟩ := e.surjective y'
  have hpow : x ^ p = y ^ p := e.injective (by simpa [map_pow] using hxy)
  have hmem := h x y hpow
  rw [← map_inv, ← map_mul,
    show commutator H' = (commutator H).map e.toMonoidHom by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ e.surjective]]
  exact ⟨x⁻¹ * y, hmem, rfl⟩

/-- Transport `IsMethodOneBase` along a group isomorphism `e : H ≃* H'`. -/
theorem isMethodOneBase_of_mulEquiv {p : ℕ} {H H' : Type*} [Group H] [Group H']
    (h : IsMethodOneBase p H) (e : H ≃* H') : IsMethodOneBase p H' := by
  have hsp : IsSpecialPGroup p H' := h.isSpecialPGroup.of_mulEquiv e
  have hmiller : Group.IsMillerGroup H' := h.isMillerGroup.of_mulEquiv e
  have hinj : HasInjectivePowerMap p H' :=
    hasInjectivePowerMap_of_mulEquiv h.hasInjectivePowerMap e
  have hag : (⊤ : Subgroup H).agemo p 1 < commutator H := h.agemo_lt_commutator
  have hag' : (⊤ : Subgroup H').agemo p 1 < commutator H' := by
    have heq_ag :
        ((⊤ : Subgroup H).agemo p 1).map e.toMonoidHom = (⊤ : Subgroup H').agemo p 1 := by
      rw [Subgroup.map_agemo, Subgroup.map_top_of_surjective _ e.surjective]
    have heq_c : (commutator H).map e.toMonoidHom = commutator H' := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ e.surjective]
    rw [← heq_ag, ← heq_c]
    refine lt_of_le_of_ne (Subgroup.map_mono hag.le) fun heq ↦ hag.ne ?_
    have hcomap := congrArg (Subgroup.comap e.toMonoidHom) heq
    rwa [Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective,
      Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective] at hcomap
  exact (isMethodOneBase_iff.mpr ⟨hsp, hmiller, hinj, hag'⟩)

/-- Transport `IsSpecialPGroup.HasFreeCommutatorBasis` along a group isomorphism `e : H ≃* H'`. -/
theorem hasFreeCommutatorBasis_of_mulEquiv {p : ℕ} [Fact p.Prime] {H H' : Type*}
    [Group H] [Group H'] [Finite H] (hH : IsSpecialPGroup p H)
    (h : IsSpecialPGroup.HasFreeCommutatorBasis p H) (e : H ≃* H') :
    IsSpecialPGroup.HasFreeCommutatorBasis p H' := by
  have : Finite H' := Finite.of_equiv H e.toEquiv
  have hH' : IsSpecialPGroup p H' := hH.of_mulEquiv e
  rw [hH'.hasFreeCommutatorBasis_iff_natCard_commutator_eq]
  have hrank : Group.rank H' = Group.rank H := by
    have hp : p.Prime := Fact.out
    have hfrat : (frattini H).map e.toMonoidHom = frattini H' :=
      (Subgroup.map_equiv_eq_comap_symm e _).trans e.symm.comapSubgroup.map_radical
    let eQ : (H ⧸ frattini H) ≃* (H' ⧸ frattini H') :=
      QuotientGroup.congr (frattini H) (frattini H') e hfrat
    have hcard : p ^ Group.rank H' = p ^ Group.rank H := by
      rw [← (isSpecialPGroup_iff.mp hH').1.natCard_quotient_frattini_eq_pow_rank,
        ← (isSpecialPGroup_iff.mp hH).1.natCard_quotient_frattini_eq_pow_rank]
      exact (Nat.card_congr eQ.toEquiv).symm
    exact Nat.pow_right_injective hp.two_le hcard
  have hcomm_eq : (commutator H).map e.toMonoidHom = commutator H' := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective]
  rw [hrank, ← hcomm_eq,
    Nat.card_congr (Subgroup.equivMapOfInjective (commutator H) e.toMonoidHom
      e.injective).symm.toEquiv]
  exact (hH.hasFreeCommutatorBasis_iff_natCard_commutator_eq).mp h

/-- Transport `IsMethodTwoBase` along a group isomorphism `e : H ≃* H'`. -/
theorem isMethodTwoBase_of_mulEquiv {p : ℕ} [Fact p.Prime] {H H' : Type*}
    [Group H] [Group H'] [Finite H] (h : IsMethodTwoBase p H) (e : H ≃* H') :
    IsMethodTwoBase p H' :=
  isMethodTwoBase_iff.mpr ⟨isMethodOneBase_of_mulEquiv h.toMethodOneBase e,
    hasFreeCommutatorBasis_of_mulEquiv h.toMethodOneBase.isSpecialPGroup h.hasFreeCommutatorBasis e⟩

/-- Transport `IsAdmissibleAmalgamSubgroup` along a group isomorphism `e : H ≃* H'`. -/
theorem isAdmissibleAmalgamSubgroup_map_mulEquiv {p : ℕ} {H H' : Type*} [Group H] [Group H']
    {M : Subgroup H} (hM : IsAdmissibleAmalgamSubgroup p M) (e : H ≃* H') :
    IsAdmissibleAmalgamSubgroup p (M.map e.toMonoidHom) := by
  rw [isAdmissibleAmalgamSubgroup_iff] at hM ⊢
  have hcard : Nat.card ↥(M.map e.toMonoidHom) = p := by
    rw [← Nat.card_congr (Subgroup.equivMapOfInjective M e.toMonoidHom e.injective).toEquiv]
    exact hM.1
  have hcomm : M.map e.toMonoidHom ≤ commutator H' := by
    have hMle : M ≤ ⁅(⊤ : Subgroup H), ⊤⁆ := (_root_.commutator_def H).symm ▸ hM.2.1
    rw [_root_.commutator_def H', ← Subgroup.map_top_of_surjective e.toMonoidHom e.surjective,
      ← Subgroup.map_commutator]
    exact Subgroup.map_mono hMle
  have hnot : ¬ M.map e.toMonoidHom ≤ (⊤ : Subgroup H').agemo p 1 := by
    intro hle
    have heq_ag :
        ((⊤ : Subgroup H).agemo p 1).map e.toMonoidHom = (⊤ : Subgroup H').agemo p 1 := by
      rw [Subgroup.map_agemo, Subgroup.map_top_of_surjective _ e.surjective]
    rw [← heq_ag] at hle
    have hcomap := Subgroup.comap_mono (f := e.toMonoidHom) hle
    rw [Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective,
      Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective] at hcomap
    exact hM.2.2 hcomap
  exact ⟨hcard, hcomm, hnot⟩

end TransferHelpers

/-- Transfer helper for an admissible amalgam subgroup `M ≤ H ≤ G₁`:
`IsAdmissibleAmalgamSubgroup p (M.subgroupOf H)` holds iff `|M| = p`, `M ≤ [H, H]` in `G₁`, and
`M ≰ ℧₁(p, H)` in `G₁`. -/
theorem isAdmissibleAmalgamSubgroup_subgroupOf_iff {p : ℕ} {G₁ : Type*} [Group G₁]
    {H M : Subgroup G₁} (hMH : M ≤ H) :
    IsAdmissibleAmalgamSubgroup p (M.subgroupOf H) ↔
      Nat.card M = p ∧ M ≤ (commutator H).map H.subtype ∧
        ¬ M ≤ ((⊤ : Subgroup H).agemo p 1).map H.subtype := by
  rw [isAdmissibleAmalgamSubgroup_iff,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMH).toEquiv]
  have hle_map (K : Subgroup H) : M.subgroupOf H ≤ K ↔ M ≤ K.map H.subtype := by
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · exact Subgroup.map_mono h ⟨⟨x, hMH hx⟩, hx, rfl⟩
    · obtain ⟨y, hyK, hyx⟩ := h (show (x : G₁) ∈ M from hx)
      exact (H.subtype_injective hyx) ▸ hyK
  rw [hle_map (commutator H), hle_map ((⊤ : Subgroup H).agemo p 1)]

/-- In Method 1 (`G₁ = H ×_M K`), every automorphism of `G₁ ⧸ M` is central
(`MulAut.centralAutSubgroup (G₁ ⧸ M) = ⊤`) when `H ⧸ M.subgroupOf H` is a special Miller
$p$-group. -/
theorem methodOne_quotient_centralAutSubgroup_eq_top {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G₁ : Type*} [Group G₁] {H K M : Subgroup G₁}
    (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k)
    [Finite H] [IsCyclic K] (hKcard : Nat.card K = p ^ 2)
    (hQ : let _ := normal_of_isInternalAmalgamatedSemidirect_of_commute h_int hcomm
      IsSpecialPGroup p (H ⧸ M.subgroupOf H))
    (hQmiller : let _ := normal_of_isInternalAmalgamatedSemidirect_of_commute h_int hcomm
      Group.IsMillerGroup (H ⧸ M.subgroupOf H)) :
    let _ := normal_of_isInternalAmalgamatedSemidirect_of_commute h_int hcomm
    MulAut.centralAutSubgroup (G₁ ⧸ M) = ⊤ := by
  let _ := normal_of_isInternalAmalgamatedSemidirect_of_commute h_int hcomm
  let _ := h_int.normal_subgroupOf_right
  have hp : p.Prime := Fact.out
  have hKfin : Finite K := Nat.finite_of_card_ne_zero (hKcard ▸ pow_ne_zero 2 hp.ne_zero)
  let A := H ⧸ M.subgroupOf H
  let B := K ⧸ M.subgroupOf K
  have hPA : IsPGroup p A := (isSpecialPGroup_iff.mp hQ).1
  have hBcomm : IsMulCommutative B :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := M.subgroupOf K)).mpr
      (Group.Abelianization.commutator_le_ker (MonoidHom.id K) |>.trans (by simp))
  have hNC : Group.HasNoCommonDirectFactor A B := hQmiller.hasNoCommonDirectFactor hp2 hPA
  let e := methodOneQuotientMulEquiv h_int hcomm
  rw [Subgroup.eq_top_iff']
  intro ψ
  rw [← mulAut_congr_mem_centralAutSubgroup_iff e ψ]
  let Φ : MulAut (A × B) := MulAut.congr e ψ
  rw [MulAut.mem_centralAutSubgroup_iff]
  rintro ⟨a, b⟩
  rw [Subgroup.center_prod, Subgroup.mem_prod]
  have hsplit : (a, b) = (a, (1 : B)) * ((1 : A), b) := by simp
  have hΦmul : Φ (a, b) = Φ (a, (1 : B)) * Φ ((1 : A), b) := by rw [← map_mul, ← hsplit]
  have hα_cent : MulAut.prodFstAut hNC Φ ∈ MulAut.centralAutSubgroup A :=
    hQmiller.centralAutSubgroup_eq_top ▸ Subgroup.mem_top _
  have hfst1 : a⁻¹ * (MulAut.prodFstAut hNC Φ) a ∈ Subgroup.center A :=
    MulAut.mem_centralAutSubgroup_iff.mp hα_cent a
  have hfst2 : (Φ ((1 : A), b)).1 ∈ Subgroup.center A :=
    MulAut.fst_inr_mem_center_of_hasNoCommonDirectFactor hNC Φ b
  refine ⟨?_, Subgroup.center_eq_top (G := B) ▸ Subgroup.mem_top _⟩
  change a⁻¹ * (Φ (a, b)).1 ∈ Subgroup.center A
  rw [hΦmul, Prod.fst_mul, ← mul_assoc]
  exact (Subgroup.center A).mul_mem hfst1 hfst2

/-- In Method 1 (`G₁ = H ×_M K`), every automorphism of `G₁` is central
(`MulAut.centralAutSubgroup G₁ = ⊤`) when `H ⧸ M.subgroupOf H` is a special Miller $p$-group. -/
theorem methodOne_centralAutSubgroup_eq_top {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G₁ : Type*} [Group G₁] {H K M : Subgroup G₁}
    (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hH : IsSpecialPGroup p H) [Finite H] [IsCyclic K] (hKcard : Nat.card K = p ^ 2)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k)
    (hMcard : Nat.card M = p) (hMle : M ≤ (commutator H).map H.subtype)
    (hQ : let _ := normal_of_isInternalAmalgamatedSemidirect_of_commute h_int hcomm
      IsSpecialPGroup p (H ⧸ M.subgroupOf H))
    (hQmiller : let _ := normal_of_isInternalAmalgamatedSemidirect_of_commute h_int hcomm
      Group.IsMillerGroup (H ⧸ M.subgroupOf H)) :
    MulAut.centralAutSubgroup G₁ = ⊤ := by
  let _ := normal_of_isInternalAmalgamatedSemidirect_of_commute h_int hcomm
  have hnc : ¬ IsMulCommutative H :=
    not_isMulCommutative_of_quotient_isMillerGroup hQmiller
  have hQnc : ¬ IsMulCommutative (H ⧸ M.subgroupOf H) := hQmiller.not_isMulCommutative
  have hstr := methodOne_structure h_int hH hnc hKcard hcomm hMcard hMle
  have hagemo_Z : (Subgroup.center G₁).agemo p 1 = M := hstr.2.2.2.2.2.2.2.2.1
  have hMchar : M.Characteristic := hstr.2.2.2.2.2.2.2.2.2.1
  have hZ_quot : Subgroup.center (G₁ ⧸ M) = (Subgroup.center G₁).map (QuotientGroup.mk' M) :=
    center_quotient_methodOne_eq_map h_int hH hnc hKcard hcomm hMcard hMle hQ hQnc
  have hquot_cent :=
    methodOne_quotient_centralAutSubgroup_eq_top hp2 h_int hcomm hKcard hQ hQmiller
  rw [Subgroup.eq_top_iff']
  intro φ
  rw [MulAut.mem_centralAutSubgroup_iff]
  intro g
  have hbar := MulAut.mem_centralAutSubgroup_iff.mp
    (hquot_cent ▸ Subgroup.mem_top (MulAut.mapQuotient M φ)) (g : G₁ ⧸ M)
  rw [MulAut.mapQuotient_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, hZ_quot,
    Subgroup.mem_map] at hbar
  obtain ⟨z, hz, hzg⟩ := hbar
  have hdiff : z⁻¹ * (g⁻¹ * φ g) ∈ M := QuotientGroup.eq.mp (by simpa using hzg)
  have hM_le_Z : M ≤ Subgroup.center G₁ := hagemo_Z ▸ Subgroup.agemo_le_self
  simpa using (Subgroup.center G₁).mul_mem hz (hM_le_Z hdiff)

private lemma cyclic_pGroup_subgroup_eq_of_card' {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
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

/-- In Method 1 (`G₁ = H ×_M K`), every automorphism of `G₁` belongs to the stability subgroup
`MulAut.stabilitySubgroup (commutator G₁)` when `H ⧸ M.subgroupOf H` is a special Miller
$p$-group. -/
theorem methodOne_mulAut_le_stabilitySubgroup_commutator {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G₁ : Type*} [Group G₁] {H K M : Subgroup G₁}
    (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hH : IsSpecialPGroup p H) [Finite H] [IsCyclic K] (hKcard : Nat.card K = p ^ 2)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k)
    (hMcard : Nat.card M = p) (hMle : M ≤ (commutator H).map H.subtype)
    (hQ : let _ := normal_of_isInternalAmalgamatedSemidirect_of_commute h_int hcomm
      IsSpecialPGroup p (H ⧸ M.subgroupOf H))
    (hQmiller : let _ := normal_of_isInternalAmalgamatedSemidirect_of_commute h_int hcomm
      Group.IsMillerGroup (H ⧸ M.subgroupOf H)) :
    MulAut.stabilitySubgroup (commutator G₁) = ⊤ := by
  let _ := normal_of_isInternalAmalgamatedSemidirect_of_commute h_int hcomm
  have hnc : ¬ IsMulCommutative H :=
    not_isMulCommutative_of_quotient_isMillerGroup hQmiller
  have hstr := methodOne_structure h_int hH hnc hKcard hcomm hMcard hMle
  obtain ⟨hP, hfin, _, hcomm_eq, hZ_eq, hfrat_eq, _, _, _, _, _⟩ := hstr
  have hcent :=
    methodOne_centralAutSubgroup_eq_top hp2 h_int hH hKcard hcomm hMcard hMle hQ hQmiller
  have hKp : IsPGroup p K := IsPGroup.of_card hKcard
  rw [Subgroup.eq_top_iff']
  intro φ
  rw [MulAut.mem_stabilitySubgroup_iff]
  have hφ_cent : φ ∈ MulAut.centralAutSubgroup G₁ := hcent ▸ Subgroup.mem_top φ
  refine ⟨fun n hn ↦ MulAut.centralAutSubgroup_eqOn_commutator hφ_cent hn, fun g ↦ ?_⟩
  let z : G₁ := g⁻¹ * φ g
  have hz : z ∈ Subgroup.center G₁ := MulAut.mem_centralAutSubgroup_iff.mp hφ_cent g
  have hgp_mem : g ^ p ∈ commutator G₁ :=
    hfrat_eq ▸ hP.top_agemo_one_le_frattini
      (by simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top g))
  have hgp_fix : φ (g ^ p) = g ^ p := MulAut.centralAutSubgroup_eqOn_commutator hφ_cent hgp_mem
  have hφg : φ g = g * z := by simp [z]
  have hcz : Commute g z := Subgroup.mem_center_iff.mp hz g
  have hzp : z ^ p = 1 := by
    apply mul_left_cancel (a := g ^ p)
    rw [← hcz.mul_pow, ← hφg, ← map_pow, hgp_fix, mul_one]
  have hZH_norm : ((Subgroup.center H).map H.subtype).Normal :=
    Subgroup.normal_of_le_center (hZ_eq ▸ le_sup_left)
  have hz_sup : z ∈ (↑((Subgroup.center H).map H.subtype ⊔ K) : Set G₁) := hZ_eq ▸ hz
  rw [Subgroup.normal_mul] at hz_sup
  obtain ⟨c, hc, k, hk, hck⟩ := hz_sup
  obtain ⟨⟨c₀, hc₀H⟩, hc₀Z, rfl⟩ := hc
  dsimp only at hck
  simp only [Subgroup.coe_subtype] at hck
  have hcp : (c₀ : G₁) ^ p = 1 := by
    simpa [Subgroup.coe_pow] using congrArg Subtype.val (hH.center_pow_prime_eq_one hc₀Z)
  have hck_comm : Commute c₀ k := hcomm c₀ hc₀H k hk
  have hkp : k ^ p = 1 := by
    rw [← hck, hck_comm.mul_pow, hcp, one_mul] at hzp
    exact hzp
  have hkM : k ∈ M := by
    by_cases hk1 : k = 1
    · exact hk1 ▸ M.one_mem
    · have hord_k : orderOf k = p := orderOf_eq_prime hkp hk1
      have hzp_le : Subgroup.zpowers k ≤ K := Subgroup.zpowers_le.mpr hk
      have hzk_eq := cyclic_pGroup_subgroup_eq_of_card' hKp hzp_le h_int.le_right
        (by rw [Nat.card_zpowers, hord_k]) hMcard
      exact hzk_eq ▸ Subgroup.mem_zpowers k
  have hc_mem : c₀ ∈ commutator G₁ := by
    rw [hcomm_eq, hH.commutator_eq_center_of_not_isMulCommutative hnc]
    exact ⟨⟨c₀, hc₀H⟩, hc₀Z, rfl⟩
  have hk_mem : k ∈ commutator G₁ := hcomm_eq ▸ hMle hkM
  change z ∈ commutator G₁
  rw [← hck]
  exact (commutator G₁).mul_mem hc_mem hk_mem

/-- Sufficient condition for Caranti's Method 1 (internal central product form): let
`G₁ = H ×_M K` be an internal central product where `H` is a finite Method 1 base group for odd
prime `p`, `K` is cyclic of order `p ^ 2`, `M` is an admissible amalgam subgroup of `H`, and
`H ⧸ M.subgroupOf H` is a special Miller $p$-group. Then `G₁` is a non-special Miller $p$-group. -/
theorem theoremC {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G₁ : Type*} [Group G₁]
    {H K M : Subgroup G₁} (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hH : IsMethodOneBase p H) [Finite H] [IsCyclic K] (hKcard : Nat.card K = p ^ 2)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k)
    (hM : IsAdmissibleAmalgamSubgroup p (M.subgroupOf H))
    (hQ : let _ := hM.normal_of_isSpecialPGroup hH.isSpecialPGroup
      IsSpecialPGroup p (H ⧸ M.subgroupOf H))
    (hQmiller : let _ := hM.normal_of_isSpecialPGroup hH.isSpecialPGroup
      Group.IsMillerGroup (H ⧸ M.subgroupOf H)) :
    ¬ IsSpecialPGroup p G₁ ∧ Group.IsMillerGroup G₁ := by
  let _ := normal_of_isInternalAmalgamatedSemidirect_of_commute h_int hcomm
  obtain ⟨hMcard, hMle, _⟩ := (isAdmissibleAmalgamSubgroup_subgroupOf_iff h_int.le_left).mp hM
  have hstr := methodOne_structure h_int hH.isSpecialPGroup hH.not_isMulCommutative
    hKcard hcomm hMcard hMle
  have hnc₁ : ¬ IsMulCommutative G₁ := hstr.2.2.1
  have hnot_sp : ¬ IsSpecialPGroup p G₁ := hstr.2.2.2.2.2.2.2.1
  have hstab_top := methodOne_mulAut_le_stabilitySubgroup_commutator hp2 h_int hH.isSpecialPGroup
    hKcard hcomm hMcard hMle hQ hQmiller
  have hstab_comm := MulAut.isMulCommutative_stabilitySubgroup (commutator G₁)
  refine ⟨hnot_sp, hnc₁, ⟨⟨fun φ ψ ↦ ?_⟩⟩⟩
  have hφ : φ ∈ MulAut.stabilitySubgroup (commutator G₁) := hstab_top ▸ Subgroup.mem_top φ
  have hψ : ψ ∈ MulAut.stabilitySubgroup (commutator G₁) := hstab_top ▸ Subgroup.mem_top ψ
  exact congrArg Subtype.val (@mul_comm' _ _ hstab_comm ⟨φ, hφ⟩ ⟨ψ, hψ⟩)

/-- Sufficient condition for Caranti's Method 1 (external form) for
`Group.AmalgamatedSemidirect (1 : K →* MulAut H) θ` with trivial action of `K` on `H` and
injective `θ : M →* K`. -/
theorem theoremC_external {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {H K : Type*} [Group H] [Group K]
    {M : Subgroup H} (hH : IsMethodOneBase p H) [Finite H] [IsCyclic K]
    (hKcard : Nat.card K = p ^ 2) (hM : IsAdmissibleAmalgamSubgroup p M) (θ : M →* K)
    (hθ : Function.Injective θ)
    (hQ : let _ := hM.normal_of_isSpecialPGroup hH.isSpecialPGroup
      IsSpecialPGroup p (H ⧸ M))
    (hQmiller : let _ := hM.normal_of_isSpecialPGroup hH.isSpecialPGroup
      Group.IsMillerGroup (H ⧸ M)) :
    let G₁ := Group.AmalgamatedSemidirect (1 : K →* MulAut H) θ
    ¬ IsSpecialPGroup p G₁ ∧ Group.IsMillerGroup G₁ := by
  let ψ : K →* MulAut H := 1
  let G₁ := Group.AmalgamatedSemidirect ψ θ
  have hfix : ∀ (k : K) (m : M), ψ k (m : H) = m := fun _ _ ↦ rfl
  have hM_inv : ∀ k : K, M.map (ψ k).toMonoidHom ≤ M := amalgamated_hM_inv_of_fix ψ hfix
  have h_compat₁ : ∀ (m : M) (h : H), ψ (θ m) h = (m : H) * h * (m : H)⁻¹ :=
    amalgamated_compat₁_of_central (hM.le_center_of_isSpecialPGroup hH.isSpecialPGroup) ψ θ
      fun _ ↦ rfl
  have h_compat₂ : ∀ (k : K) (m : M),
      θ ⟨ψ k (m : H), hM_inv k ⟨m, m.2, rfl⟩⟩ = k * θ m * k⁻¹ :=
    amalgamated_compat₂_of_comm ψ θ hfix hM_inv
  have h_int := Group.AmalgamatedSemidirect.isInternalAmalgamatedSemidirect ψ θ
    hM_inv h_compat₁ h_compat₂
  let H₁ := (Group.AmalgamatedSemidirect.inl ψ θ).range
  let K₁ := (Group.AmalgamatedSemidirect.inr ψ θ).range
  let M₁ := M.map (Group.AmalgamatedSemidirect.inl ψ θ)
  have hinl_inj := Group.AmalgamatedSemidirect.inl_injective ψ θ hM_inv h_compat₁ h_compat₂ hθ
  have hinr_inj := Group.AmalgamatedSemidirect.inr_injective ψ θ hM_inv h_compat₁ h_compat₂
  let eL : H ≃* H₁ := MulEquiv.ofBijective (Group.AmalgamatedSemidirect.inl ψ θ).rangeRestrict
    ⟨fun _ _ hab ↦ hinl_inj (congrArg Subtype.val hab),
      fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  let eR : K ≃* K₁ := MulEquiv.ofBijective (Group.AmalgamatedSemidirect.inr ψ θ).rangeRestrict
    ⟨fun _ _ hab ↦ hinr_inj (congrArg Subtype.val hab),
      fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩
  have hH₁ : IsMethodOneBase p H₁ := isMethodOneBase_of_mulEquiv hH eL
  have : Finite H₁ := Finite.of_equiv H eL.toEquiv
  have : IsCyclic K₁ := eR.isCyclic.mp inferInstance
  have hK₁card : Nat.card K₁ = p ^ 2 := (Nat.card_congr eR.toEquiv).symm.trans hKcard
  have hcomm₁ : ∀ h ∈ H₁, ∀ k ∈ K₁, Commute h k := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have hconj := Group.AmalgamatedSemidirect.conj_inr_inl ψ θ y x
    simp only [ψ, MonoidHom.one_apply, MulAut.one_apply] at hconj
    exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
  have hM_map_eq : M.map eL.toMonoidHom = M₁.subgroupOf H₁ := by
    ext ⟨z, hz⟩
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf, M₁, eL]
    constructor
    · rintro ⟨m, hm, hm_eq⟩
      have hval : Group.AmalgamatedSemidirect.inl ψ θ m = z := congrArg Subtype.val hm_eq
      exact ⟨m, hm, hval⟩
    · rintro ⟨m, hm, hmz⟩
      exact ⟨m, hm, Subtype.ext hmz⟩
  have hM₁ : IsAdmissibleAmalgamSubgroup p (M₁.subgroupOf H₁) := by
    rw [← hM_map_eq]
    exact isAdmissibleAmalgamSubgroup_map_mulEquiv hM eL
  let _ := hM.normal_of_isSpecialPGroup hH.isSpecialPGroup
  let _ := hM₁.normal_of_isSpecialPGroup hH₁.isSpecialPGroup
  let eQ : (H ⧸ M) ≃* (H₁ ⧸ M₁.subgroupOf H₁) :=
    QuotientGroup.congr M (M₁.subgroupOf H₁) eL hM_map_eq
  have hQ₁ : IsSpecialPGroup p (H₁ ⧸ M₁.subgroupOf H₁) := hQ.of_mulEquiv eQ
  have hQmiller₁ : Group.IsMillerGroup (H₁ ⧸ M₁.subgroupOf H₁) := hQmiller.of_mulEquiv eQ
  exact theoremC hp2 h_int hH₁ hK₁card hcomm₁ hM₁ hQ₁ hQmiller₁

/-! ### 4. Theorem D (Internal and External Forms) -/

section TheoremDHelpers

private lemma methodTwo_varphi_data {p : ℕ} [Fact p.Prime] {G₂ : Type*} [Group G₂]
    {H K M : Subgroup G₂} (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hHsp : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H) (w : K)
    (hZ_eq₂ : Subgroup.center G₂ =
      (Subgroup.center H).map H.subtype ⊔ Subgroup.zpowers ((w : G₂) ^ p))
    (hcomm_eq₂ : commutator G₂ = (commutator H).map H.subtype)
    (hwp_Z : (w : G₂) ^ p ∈ Subgroup.center G₂)
    (hord_w : 0 < orderOf (w : G₂)) (hwgen : Subgroup.zpowers (w : G₂) = K)
    (hwninn : h_int.conjAutHom w ∉ MulAut.innerAut H)
    {G₁ : Subgroup G₂} (hH_le : H ≤ G₁) [G₁.Characteristic]
    (hG₁_comm : (commutator G₁).map G₁.subtype = (commutator H).map H.subtype)
    (hstab₁ : MulAut.stabilitySubgroup (commutator G₁) = ⊤)
    (φ : MulAut G₂) :
    (∀ c ∈ (Subgroup.center H).map H.subtype, φ c = c) ∧
      (∀ x ∈ H, ∃ c ∈ (Subgroup.center H).map H.subtype, φ x = x * c) ∧
      (∃ u ∈ (Subgroup.center H).map H.subtype, ∃ r : ℕ,
        φ (w : G₂) = (w : G₂) * u * ((w : G₂) ^ p) ^ r ∧
          φ ((w : G₂) ^ p) = ((w : G₂) ^ p) ^ (1 + p * r)) := by
  have hp : p.Prime := Fact.out
  have hφ₁ : MulAut.characteristic G₁ φ ∈ MulAut.stabilitySubgroup (commutator G₁) :=
    hstab₁ ▸ Subgroup.mem_top _
  rw [MulAut.mem_stabilitySubgroup_iff] at hφ₁
  have hZH_eq_comm : (Subgroup.center H).map H.subtype = (commutator H).map H.subtype := by
    rw [hHsp.commutator_eq_center_of_not_isMulCommutative hnc]
  have hfix_centerH : ∀ c ∈ (Subgroup.center H).map H.subtype, φ c = c := by
    intro c hc
    rw [hZH_eq_comm, ← hG₁_comm, Subgroup.mem_map] at hc
    obtain ⟨c₁, hc₁, rfl⟩ := hc
    have hfix := congrArg (G₁.subtype : G₁ → G₂) (hφ₁.1 c₁ hc₁)
    simpa using hfix
  have hdiff_H : ∀ x ∈ H, ∃ c ∈ (Subgroup.center H).map H.subtype, φ x = x * c := by
    intro x hx
    have hmem : (⟨x, hH_le hx⟩ : G₁)⁻¹ * (MulAut.characteristic G₁ φ) ⟨x, hH_le hx⟩ ∈
        commutator G₁ := hφ₁.2 ⟨x, hH_le hx⟩
    have hmem₂ : x⁻¹ * φ x ∈ (Subgroup.center H).map H.subtype := by
      rw [hZH_eq_comm, ← hG₁_comm, Subgroup.mem_map]
      refine ⟨_, hmem, ?_⟩
      simp
    exact ⟨x⁻¹ * φ x, hmem₂, (mul_inv_cancel_left x (φ x)).symm⟩
  have hc₂_Z : commutator G₂ ≤ Subgroup.center G₂ := by
    rw [hcomm_eq₂, ← hZH_eq_comm]
    exact hZ_eq₂ ▸ le_sup_left
  have hfix_comm₂ : ∀ z ∈ commutator G₂, φ z = z := fun z hz ↦ by
    rw [hcomm_eq₂, ← hZH_eq_comm] at hz
    exact hfix_centerH z hz
  obtain ⟨u, hu, y, hy, hφw⟩ := h_int.exists_mul_eq (φ (w : G₂))
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hwgen.symm ▸ hy)
  let t : ℕ := (j % (orderOf (w : G₂) : ℤ)).toNat
  have ht_eq : (w : G₂) ^ j = (w : G₂) ^ t := by
    rw [← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg j (Int.natCast_ne_zero.mpr hord_w.ne')),
      zpow_eq_zpow_iff_modEq]
    exact (Int.mod_modEq j (orderOf (w : G₂))).symm
  rw [ht_eq] at hφw
  have hcomm_pow_p : ∀ x : G₂, ⁅(w : G₂), x⁆ ^ p = 1 := fun x ↦ by
    have hmem : ⁅(w : G₂), x⁆ ∈ (Subgroup.center H).map H.subtype := by
      rw [hZH_eq_comm, ← hcomm_eq₂, _root_.commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    obtain ⟨⟨c₀, hc₀H⟩, hc₀Z, hceq⟩ := hmem
    simpa [← hceq, Subgroup.coe_pow] using congrArg Subtype.val (hHsp.center_pow_prime_eq_one hc₀Z)
  have hrel : ∀ x ∈ H, ⁅(w : G₂), x⁆ = ⁅u, x⁆ * ⁅(w : G₂), x⁆ ^ t := fun x hx ↦ by
    obtain ⟨c_x, hc_x, hφx⟩ := hdiff_H x hx
    have hc_Z : c_x ∈ Subgroup.center G₂ := hZ_eq₂ ▸ Subgroup.mem_sup_left hc_x
    have hcomm_mem : ⁅(w : G₂), x⁆ ∈ commutator G₂ :=
      _root_.commutator_def G₂ ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
        (Subgroup.mem_top _)
    calc ⁅(w : G₂), x⁆ = φ ⁅(w : G₂), x⁆ := (hfix_comm₂ _ hcomm_mem).symm
      _ = ⁅φ (w : G₂), φ x⁆ := map_commutatorElement φ (w : G₂) x
      _ = ⁅u * (w : G₂) ^ t, x * c_x⁆ := by rw [hφw, hφx]
      _ = ⁅u * (w : G₂) ^ t, x⁆ := by
          simpa using TauCeti.commutatorElement_mul_mul_of_mem_center
            (Subgroup.center G₂).one_mem hc_Z
      _ = ⁅u, x⁆ * ⁅(w : G₂), x⁆ ^ t := by
          rw [commutatorElement_mul_left_of_commutator_le_center hc₂_Z,
            commutatorElement_pow_left_of_commutator_le_center hc₂_Z]
  have ht_mod : t % p = 1 := by
    by_contra hne
    have hnot_dvd : ¬ ((p : ℤ) ∣ (1 - (t : ℤ))) := fun hd ↦ by
      have hmod_eq : (1 : ℤ) % (p : ℤ) = (t : ℤ) % (p : ℤ) :=
        Int.modEq_iff_dvd.mpr ((neg_sub (1 : ℤ) (t : ℤ)) ▸ dvd_neg.mpr hd)
      have h1mod : (1 : ℤ) % (p : ℤ) = 1 :=
        Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp.one_lt)
      have ht_mod1 : t % p = 1 := by
        have h := hmod_eq.symm.trans h1mod
        rw [← Int.natCast_emod] at h
        exact_mod_cast h
      exact hne ht_mod1
    have hzmod_ne : ((1 - (t : ℤ) : ℤ) : ZMod p) ≠ 0 := fun h0 ↦
      hnot_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (1 - (t : ℤ)) p).mp h0)
    let k : ℕ := (((1 - (t : ℤ) : ℤ) : ZMod p)⁻¹).val
    have hk_mod : ((1 - (t : ℤ) : ℤ) : ZMod p) * ((k : ℤ) : ZMod p) = 1 := by
      have hk_cast : ((k : ℤ) : ZMod p) = ((1 - (t : ℤ) : ℤ) : ZMod p)⁻¹ := by
        simp [k]
      rw [hk_cast, mul_inv_cancel₀ hzmod_ne]
    have hdvd_1 : (p : ℤ) ∣ (1 - (t : ℤ)) * (k : ℤ) - 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
        rw [Int.cast_sub, Int.cast_mul, Int.cast_one, hk_mod, sub_self])
    obtain ⟨q, hq⟩ := hdvd_1
    have hq' : (1 - (t : ℤ)) * (k : ℤ) = 1 + (p : ℤ) * q := by omega
    have hconj_eq : ∀ x ∈ H, ⁅(w : G₂), x⁆ = ⁅u ^ k, x⁆ := fun x hx ↦ by
      have hr := hrel x hx
      have hdiff_zpow : ⁅(w : G₂), x⁆ ^ (1 - (t : ℤ)) = ⁅u, x⁆ := by
        calc ⁅(w : G₂), x⁆ ^ (1 - (t : ℤ))
            = ⁅(w : G₂), x⁆ * (⁅(w : G₂), x⁆ ^ (t : ℕ))⁻¹ := by
              rw [sub_eq_add_neg, zpow_add, zpow_one, zpow_neg, zpow_natCast]
          _ = (⁅u, x⁆ * ⁅(w : G₂), x⁆ ^ t) * (⁅(w : G₂), x⁆ ^ t)⁻¹ := by nth_rw 1 [hr]
          _ = ⁅u, x⁆ := by rw [mul_assoc, mul_inv_cancel, mul_one]
      have hpow_k : (⁅(w : G₂), x⁆ ^ (1 - (t : ℤ))) ^ (k : ℤ) = ⁅u, x⁆ ^ (k : ℤ) :=
        congrArg (· ^ (k : ℤ)) hdiff_zpow
      rw [← zpow_mul, hq', zpow_add, zpow_one, zpow_mul, show ⁅(w : G₂), x⁆ ^ (p : ℤ) = 1 from by
        rw [zpow_natCast, hcomm_pow_p x], one_zpow, mul_one, zpow_natCast,
        ← commutatorElement_pow_left_of_commutator_le_center hc₂_Z] at hpow_k
      exact hpow_k
    have hw_inn : h_int.conjAutHom w ∈ MulAut.innerAut H := by
      refine ⟨⟨u ^ k, H.pow_mem hu k⟩, MulEquiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
      rw [MulAut.conj_apply, h_int.coe_conjAutHom_apply]
      change (u ^ k) * x * (u ^ k)⁻¹ = (w : G₂) * x * (w : G₂)⁻¹
      have hc := (hconj_eq x hx).symm
      simp only [commutatorElement_def] at hc
      exact mul_right_cancel hc
    exact hwninn hw_inn
  let r : ℕ := t / p
  have ht_decomp : t = 1 + p * r := by
    have hdm := Nat.div_add_mod t p
    rw [ht_mod] at hdm
    exact hdm.symm.trans (add_comm (p * r) 1)
  have hu_Z : u ∈ (Subgroup.center H).map H.subtype := by
    refine ⟨⟨u, hu⟩, Subgroup.mem_center_iff.mpr fun ⟨x, hx⟩ ↦ Subtype.ext ?_, rfl⟩
    have hr := hrel x hx
    rw [ht_decomp, pow_add, pow_one, pow_mul, hcomm_pow_p x, one_pow, mul_one] at hr
    have hux : ⁅u, x⁆ = 1 := mul_right_cancel (b := ⁅(w : G₂), x⁆) (hr.symm.trans (one_mul _).symm)
    exact (commutatorElement_eq_one_iff_mul_comm.mp hux).symm
  have hu_Z₂ : u ∈ Subgroup.center G₂ := hZ_eq₂ ▸ Subgroup.mem_sup_left hu_Z
  have hφw_nf : φ (w : G₂) = (w : G₂) * u * ((w : G₂) ^ p) ^ r := by
    rw [hφw, ht_decomp, pow_add, pow_one, pow_mul, ← mul_assoc,
      (Subgroup.mem_center_iff.mp hu_Z₂ (w : G₂)).symm]
  have hup : u ^ p = 1 := by
    obtain ⟨⟨u₀, hu₀H⟩, hu₀Z, rfl⟩ := hu_Z
    simpa [Subgroup.coe_pow] using congrArg Subtype.val (hHsp.center_pow_prime_eq_one hu₀Z)
  have hφwp : φ ((w : G₂) ^ p) = ((w : G₂) ^ p) ^ (1 + p * r) := by
    have hc_prod : Commute (w : G₂) (u * ((w : G₂) ^ p) ^ r) :=
      (Subgroup.center G₂).mul_mem hu_Z₂ ((Subgroup.center G₂).pow_mem hwp_Z r)
        |> fun hz ↦ Subgroup.mem_center_iff.mp hz (w : G₂)
    have hc_u_wp : Commute u (((w : G₂) ^ p) ^ r) :=
      (Subgroup.mem_center_iff.mp hu_Z₂ _).symm
    rw [map_pow, hφw_nf, mul_assoc (w : G₂) u _, hc_prod.mul_pow, hc_u_wp.mul_pow, hup, one_mul,
      ← pow_mul, mul_comm r p]
    nth_rw 1 [← pow_one ((w : G₂) ^ p)]
    rw [← pow_add]
  exact ⟨hfix_centerH, hdiff_H, ⟨u, hu_Z, r, hφw_nf, hφwp⟩⟩

end TheoremDHelpers

/-- Sufficient condition for Caranti's Method 2 (internal amalgamated semidirect product form): let
`G₂ = H ⋊_M K` be an internal amalgamated semidirect product where `H` is a finite Method 2 base
group for odd prime `p`, `K` is a cyclic $p$-group of order `> p ^ 2` generated by `w`, `w` acts
on `H` by a non-inner central automorphism, `M` is an admissible amalgam subgroup of `H`, and
`H ⧸ M.subgroupOf H` is a special Miller $p$-group. Then `G₂` is a non-special Miller $p$-group. -/
theorem theoremD {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G₂ : Type*} [Group G₂]
    {H K M : Subgroup G₂} (h_int : Subgroup.IsInternalAmalgamatedSemidirect H K M)
    (hH : IsMethodTwoBase p H) [Finite H] [IsCyclic K] (hKp : IsPGroup p K)
    (hKcard : p ^ 2 < Nat.card K)
    (hM : IsAdmissibleAmalgamSubgroup p (M.subgroupOf H))
    (w : K) (hwgen : Subgroup.zpowers (w : G₂) = K)
    (hwcent : h_int.conjAutHom w ∈ MulAut.centralAutSubgroup H)
    (hwninn : h_int.conjAutHom w ∉ MulAut.innerAut H)
    (hQ : let _ := hM.normal_of_isSpecialPGroup hH.toMethodOneBase.isSpecialPGroup
      IsSpecialPGroup p (H ⧸ M.subgroupOf H))
    (hQmiller : let _ := hM.normal_of_isSpecialPGroup hH.toMethodOneBase.isSpecialPGroup
      Group.IsMillerGroup (H ⧸ M.subgroupOf H)) :
    ¬ IsSpecialPGroup p G₂ ∧ Group.IsMillerGroup G₂ := by
  have hp : p.Prime := Fact.out
  have hHsp : IsSpecialPGroup p H := hH.toMethodOneBase.isSpecialPGroup
  have hnc : ¬ IsMulCommutative H := hH.toMethodOneBase.not_isMulCommutative
  obtain ⟨hMcard, hMle, _⟩ := (isAdmissibleAmalgamSubgroup_subgroupOf_iff h_int.le_left).mp hM
  obtain ⟨hP₂, hfin₂, hnc₂, ⟨m, hm2, hmKcard, hord_w, _⟩, hwp_Z, _, hcomm_eq₂, hZ_eq₂, _, _,
      hnot_sp₂, hohm_all⟩ :=
    methodTwo_structure h_int hHsp hnc hKp hKcard hMcard hMle w hwgen hwcent hwninn
  obtain ⟨hord_z, hz_mem, hinf_M, _, hG₁_char⟩ := hohm_all m hm2 hmKcard
  let z : G₂ := (w : G₂) ^ (p ^ (m - 1))
  let G₁ : Subgroup G₂ := H ⊔ Subgroup.zpowers z
  have hz_Z : z ∈ Subgroup.center G₂ := Subgroup.zpowers_le.mpr hwp_Z hz_mem
  have h_int₁ : Subgroup.IsInternalAmalgamatedSemidirect
      (H.subgroupOf G₁) ((Subgroup.zpowers z).subgroupOf G₁) (M.subgroupOf G₁) := by
    have _ : H.Normal := h_int.normal_left
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [Subgroup.eq_top_iff']
      rintro ⟨g, hg⟩
      have hg_mul : g ∈ (↑(H ⊔ Subgroup.zpowers z) : Set G₂) := hg
      rw [Subgroup.normal_mul] at hg_mul
      obtain ⟨x, hx, y, hy, hxy⟩ := hg_mul
      have hprod : (⟨g, hg⟩ : G₁) =
          ⟨x, (le_sup_left : H ≤ G₁) hx⟩ * ⟨y, (le_sup_right : Subgroup.zpowers z ≤ G₁) hy⟩ :=
        Subtype.ext hxy.symm
      rw [hprod]
      exact Subgroup.mul_mem_sup hx hy
    · ext ⟨g, hg⟩
      dsimp only [z]
      simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf, ← hinf_M]
  let H₁ := H.subgroupOf G₁
  let K₁ := (Subgroup.zpowers z).subgroupOf G₁
  let M₁ := M.subgroupOf G₁
  let eH : H₁ ≃* H := Subgroup.subgroupOfEquivOfLe (le_sup_left : H ≤ G₁)
  let eK : K₁ ≃* Subgroup.zpowers z :=
    Subgroup.subgroupOfEquivOfLe (le_sup_right : Subgroup.zpowers z ≤ G₁)
  have hH₁_sp : IsSpecialPGroup p H₁ := hHsp.of_mulEquiv eH.symm
  have : Finite H₁ := Finite.of_equiv H eH.symm.toEquiv
  have : IsCyclic K₁ := eK.symm.isCyclic.mp inferInstance
  have hK₁card : Nat.card K₁ = p ^ 2 := by
    rw [Nat.card_congr eK.toEquiv, Nat.card_zpowers, hord_z]
  have hcomm₁ : ∀ h ∈ H₁, ∀ k ∈ K₁, Commute h k := fun h _ k hk ↦ by
    have hkZ : (k : G₂) ∈ Subgroup.center G₂ := Subgroup.zpowers_le.mpr hz_Z hk
    exact Subtype.ext (Subgroup.mem_center_iff.mp hkZ (h : G₂))
  have hM₁card : Nat.card M₁ = p :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (h_int.le_left.trans le_sup_left)).toEquiv).trans
      hMcard
  have hcomm_sub :
      ((commutator H₁).map H₁.subtype).map G₁.subtype = (commutator H).map H.subtype := by
    have heH_sub : H.subtype.comp eH.toMonoidHom = G₁.subtype.comp H₁.subtype := by
      ext ⟨x, hx⟩; rfl
    rw [Subgroup.map_map, ← heH_sub, ← Subgroup.map_map, _root_.commutator_def H₁,
      _root_.commutator_def H, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ eH.surjective]
  have hM₁le : M₁ ≤ (commutator H₁).map H₁.subtype := fun ⟨g, hgG₁⟩ hgM ↦ by
    obtain ⟨c, hc, hcg⟩ := hMle hgM
    refine ⟨eH.symm c, ?_, Subtype.ext ?_⟩
    · rw [_root_.commutator_def H₁, ← Subgroup.map_top_of_surjective eH.symm.toMonoidHom
        eH.symm.surjective, ← Subgroup.map_commutator]
      exact ⟨c, hc, rfl⟩
    · exact hcg
  have hM₁_map_eq : (M₁.subgroupOf H₁).map eH.toMonoidHom = M.subgroupOf H := by
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf, eH]
    constructor
    · rintro ⟨⟨⟨y, hyG₁⟩, hyH⟩, hyM, hyx⟩
      have heq : y = x := congrArg Subtype.val hyx
      exact heq ▸ hyM
    · intro hxM
      exact ⟨⟨⟨x, (le_sup_left : H ≤ G₁) hx⟩, hx⟩, hxM, rfl⟩
  let _ := normal_of_isInternalAmalgamatedSemidirect_of_commute h_int₁ hcomm₁
  let _ := hM.normal_of_isSpecialPGroup hHsp
  let eQ : (H₁ ⧸ M₁.subgroupOf H₁) ≃* (H ⧸ M.subgroupOf H) :=
    QuotientGroup.congr (M₁.subgroupOf H₁) (M.subgroupOf H) eH hM₁_map_eq
  have hQ₁ : IsSpecialPGroup p (H₁ ⧸ M₁.subgroupOf H₁) := hQ.of_mulEquiv eQ.symm
  have hQmiller₁ : Group.IsMillerGroup (H₁ ⧸ M₁.subgroupOf H₁) := hQmiller.of_mulEquiv eQ.symm
  have hstab₁ : MulAut.stabilitySubgroup (commutator G₁) = ⊤ :=
    methodOne_mulAut_le_stabilitySubgroup_commutator hp2 h_int₁ hH₁_sp hK₁card hcomm₁ hM₁card
      hM₁le hQ₁ hQmiller₁
  have hG₁_str := methodOne_structure h_int₁ hH₁_sp
    (not_isMulCommutative_of_quotient_isMillerGroup hQmiller₁)
    hK₁card hcomm₁ hM₁card hM₁le
  have hG₁_comm : (commutator G₁).map G₁.subtype = (commutator H).map H.subtype := by
    rw [hG₁_str.2.2.2.1, hcomm_sub]
  have hord_w_pos : 0 < orderOf (w : G₂) := by
    rw [hord_w]; exact pow_pos hp.pos (m + 1)
  have hdata := fun (φ : MulAut G₂) ↦ methodTwo_varphi_data h_int hHsp hnc w hZ_eq₂ hcomm_eq₂
    hwp_Z hord_w_pos hwgen hwninn (le_sup_left : H ≤ G₁) hG₁_comm hstab₁ φ
  refine ⟨hnot_sp₂, hnc₂, ⟨⟨fun φ ψ ↦ ?_⟩⟩⟩
  obtain ⟨hfix_φ, hdiff_φ, u₁, hu₁, r₁, hφw, hφwp⟩ := hdata φ
  obtain ⟨hfix_ψ, hdiff_ψ, u₂, hu₂, r₂, hψw, hψwp⟩ := hdata ψ
  have hgen_top : Subgroup.closure ((H : Set G₂) ∪ {(w : G₂)}) = ⊤ := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure,
      hwgen, h_int.sup_eq_top]
  apply MulEquiv.ext
  intro g
  change (φ.toMonoidHom.comp ψ.toMonoidHom) g = (ψ.toMonoidHom.comp φ.toMonoidHom) g
  refine DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense hgen_top ?_) g
  rintro x (hxH | rfl)
  · obtain ⟨c₁, hc₁, hφx⟩ := hdiff_φ x hxH
    obtain ⟨c₂, hc₂, hψx⟩ := hdiff_ψ x hxH
    have hc₁Z : c₁ ∈ Subgroup.center G₂ := hZ_eq₂ ▸ Subgroup.mem_sup_left hc₁
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
    rw [hψx, map_mul, hφx, hfix_φ c₂ hc₂]
    symm
    rw [map_mul, hψx, hfix_ψ c₁ hc₁, mul_assoc, mul_assoc,
      Subgroup.mem_center_iff.mp hc₁Z c₂]
  · have hu₁Z : u₁ ∈ Subgroup.center G₂ := hZ_eq₂ ▸ Subgroup.mem_sup_left hu₁
    have hu₂Z : u₂ ∈ Subgroup.center G₂ := hZ_eq₂ ▸ Subgroup.mem_sup_left hu₂
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
    have hL : φ (ψ (w : G₂)) =
        (w : G₂) * (u₁ * u₂) * ((w : G₂) ^ p) ^ (r₁ + r₂ + p * r₁ * r₂) := by
      rw [hψw, map_mul, map_mul, map_pow, hφw, hfix_φ u₂ hu₂, hφwp]
      nth_rw 2 [← pow_mul]
      calc (w : G₂) * u₁ * ((w : G₂) ^ p) ^ r₁ * u₂ * ((w : G₂) ^ p) ^ ((1 + p * r₁) * r₂)
          = (w : G₂) * u₁ * (u₂ * ((w : G₂) ^ p) ^ r₁) *
              ((w : G₂) ^ p) ^ ((1 + p * r₁) * r₂) := by
            rw [mul_assoc ((w : G₂) * u₁), (Subgroup.mem_center_iff.mp hu₂Z _)]
        _ = (w : G₂) * (u₁ * u₂) *
              (((w : G₂) ^ p) ^ r₁ * ((w : G₂) ^ p) ^ ((1 + p * r₁) * r₂)) := by
            simp only [mul_assoc]
        _ = (w : G₂) * (u₁ * u₂) * ((w : G₂) ^ p) ^ (r₁ + r₂ + p * r₁ * r₂) := by
            rw [← pow_add]; congr 2; ring
    have hR : ψ (φ (w : G₂)) =
        (w : G₂) * (u₂ * u₁) * ((w : G₂) ^ p) ^ (r₂ + r₁ + p * r₂ * r₁) := by
      rw [hφw, map_mul, map_mul, map_pow, hψw, hfix_ψ u₁ hu₁, hψwp]
      nth_rw 2 [← pow_mul]
      calc (w : G₂) * u₂ * ((w : G₂) ^ p) ^ r₂ * u₁ * ((w : G₂) ^ p) ^ ((1 + p * r₂) * r₁)
          = (w : G₂) * u₂ * (u₁ * ((w : G₂) ^ p) ^ r₂) *
              ((w : G₂) ^ p) ^ ((1 + p * r₂) * r₁) := by
            rw [mul_assoc ((w : G₂) * u₂), (Subgroup.mem_center_iff.mp hu₁Z _)]
        _ = (w : G₂) * (u₂ * u₁) *
              (((w : G₂) ^ p) ^ r₂ * ((w : G₂) ^ p) ^ ((1 + p * r₂) * r₁)) := by
            simp only [mul_assoc]
        _ = (w : G₂) * (u₂ * u₁) * ((w : G₂) ^ p) ^ (r₂ + r₁ + p * r₂ * r₁) := by
            rw [← pow_add]; congr 2; ring
    rw [hL, hR, Subgroup.mem_center_iff.mp hu₁Z u₂,
      show r₁ + r₂ + p * r₁ * r₂ = r₂ + r₁ + p * r₂ * r₁ by ring]

/-- Sufficient condition for Caranti's Method 2 (external form) for
`Group.AmalgamatedSemidirect ψ θ` where `H` is a finite Method 2 base group for odd prime `p`,
`K = ⟨w⟩` is a cyclic $p$-group of order `> p ^ 2`,
`ψ w ∈ MulAut.centralAutSubgroup H \ MulAut.innerAut H`, `θ : M →* K` is injective, and `H ⧸ M` is
a special Miller $p$-group. -/
theorem theoremD_external {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {H K : Type*} [Group H] [Group K]
    {M : Subgroup H} (hH : IsMethodTwoBase p H) [Finite H] [IsCyclic K] (hKp : IsPGroup p K)
    (hKcard : p ^ 2 < Nat.card K) (hM : IsAdmissibleAmalgamSubgroup p M)
    (ψ : K →* MulAut H) (θ : M →* K) (hθ : Function.Injective θ)
    (w : K) (hwgen : Subgroup.zpowers w = ⊤)
    (hψw_cent : ψ w ∈ MulAut.centralAutSubgroup H) (hψw_ninn : ψ w ∉ MulAut.innerAut H)
    (hQ : let _ := hM.normal_of_isSpecialPGroup hH.toMethodOneBase.isSpecialPGroup
      IsSpecialPGroup p (H ⧸ M))
    (hQmiller : let _ := hM.normal_of_isSpecialPGroup hH.toMethodOneBase.isSpecialPGroup
      Group.IsMillerGroup (H ⧸ M)) :
    let G₂ := Group.AmalgamatedSemidirect ψ θ
    ¬ IsSpecialPGroup p G₂ ∧ Group.IsMillerGroup G₂ := by
  have hp : p.Prime := Fact.out
  have hHsp : IsSpecialPGroup p H := hH.toMethodOneBase.isSpecialPGroup
  have hnc : ¬ IsMulCommutative H := hH.toMethodOneBase.not_isMulCommutative
  have hKfin_zp : Finite ↥(Subgroup.zpowers w) :=
    (show IsOfFinOrder w from
      let ⟨n, hn⟩ := hKp w
      isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ n, pow_pos hp.pos n, hn⟩).finite_zpowers
  have hKfin : Finite K :=
    Finite.of_equiv _
      (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hwgen.symm)).symm.toEquiv
  obtain ⟨k, hk_card⟩ := IsPGroup.iff_card.mp hKp
  have hk3 : 3 ≤ k := by
    have hlt := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hk_card ▸ hKcard)
    omega
  have hord_w : orderOf w = p ^ k := by
    rw [← Nat.card_zpowers, hwgen, Subgroup.card_top, hk_card]
  have hfix : ∀ (x : K) (m : M), ψ x (m : H) = m := fun x m ↦ by
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hwgen.symm ▸ Subgroup.mem_top x)
    rw [map_zpow]
    have hw_fix : ψ w (m : H) = m :=
      MulAut.centralAutSubgroup_eqOn_commutator hψw_cent (hM.le_commutator m.2)
    have hnat : ∀ (n : ℕ), ((ψ w) ^ n) (m : H) = m := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, hw_fix]
    cases j with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      have h1 := hnat (n + 1)
      have hinv := congrArg (⇑((ψ w) ^ (n + 1))⁻¹) h1
      simpa using hinv.symm
  have hψθ : ∀ m : M, ψ (θ m) = 1 := fun m ↦ by
    have hm_pow : (m : H) ^ p = 1 :=
      hHsp.center_pow_prime_eq_one (hM.le_center_of_isSpecialPGroup hHsp m.2)
    have hθm_pow : (θ m) ^ p = 1 := by
      rw [← map_pow, show m ^ p = 1 from Subtype.ext hm_pow, map_one]
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hwgen.symm ▸ Subgroup.mem_top (θ m))
    have hjp : w ^ (j * (p : ℤ)) = 1 := by
      rw [zpow_mul, hj, zpow_natCast, hθm_pow]
    have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hjp
    rw [hord_w, show k = (k - 1) + 1 by omega, pow_add, pow_one, Nat.cast_mul,
      Nat.cast_pow] at hdvd
    have hdvd' : ((p : ℤ) ^ (k - 1)) ∣ j :=
      (mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hdvd
    have hp_dvd : (p : ℤ) ∣ j :=
      dvd_trans (by
        rw [show k - 1 = (k - 2) + 1 by omega, pow_add, pow_one]
        exact dvd_mul_left _ _) hdvd'
    obtain ⟨q, rfl⟩ := hp_dvd
    have hwp_aut : (ψ w) ^ p = 1 := pow_prime_eq_one_of_mem_centralAutSubgroup hHsp hnc hψw_cent
    rw [← hj, map_zpow, zpow_mul, zpow_natCast, hwp_aut, one_zpow]
  have hM_inv : ∀ k : K, M.map (ψ k).toMonoidHom ≤ M := amalgamated_hM_inv_of_fix ψ hfix
  have h_compat₁ : ∀ (m : M) (h : H), ψ (θ m) h = (m : H) * h * (m : H)⁻¹ :=
    amalgamated_compat₁_of_central (hM.le_center_of_isSpecialPGroup hHsp) ψ θ hψθ
  have h_compat₂ : ∀ (k : K) (m : M),
      θ ⟨ψ k (m : H), hM_inv k ⟨m, m.2, rfl⟩⟩ = k * θ m * k⁻¹ :=
    amalgamated_compat₂_of_comm ψ θ hfix hM_inv
  have h_int := Group.AmalgamatedSemidirect.isInternalAmalgamatedSemidirect ψ θ
    hM_inv h_compat₁ h_compat₂
  let H₂ := (Group.AmalgamatedSemidirect.inl ψ θ).range
  let K₂ := (Group.AmalgamatedSemidirect.inr ψ θ).range
  let M₂ := M.map (Group.AmalgamatedSemidirect.inl ψ θ)
  have hinl_inj := Group.AmalgamatedSemidirect.inl_injective ψ θ hM_inv h_compat₁ h_compat₂ hθ
  have hinr_inj := Group.AmalgamatedSemidirect.inr_injective ψ θ hM_inv h_compat₁ h_compat₂
  let eL : H ≃* H₂ := MulEquiv.ofBijective (Group.AmalgamatedSemidirect.inl ψ θ).rangeRestrict
    ⟨fun _ _ hab ↦ hinl_inj (congrArg Subtype.val hab),
      fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  let eR : K ≃* K₂ := MulEquiv.ofBijective (Group.AmalgamatedSemidirect.inr ψ θ).rangeRestrict
    ⟨fun _ _ hab ↦ hinr_inj (congrArg Subtype.val hab),
      fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩
  have hH₂ : IsMethodTwoBase p H₂ := isMethodTwoBase_of_mulEquiv hH eL
  have : Finite H₂ := Finite.of_equiv H eL.toEquiv
  have : IsCyclic K₂ := eR.isCyclic.mp inferInstance
  have hK₂p : IsPGroup p K₂ := hKp.of_equiv eR
  have hK₂card : p ^ 2 < Nat.card K₂ := by
    rw [← Nat.card_congr eR.toEquiv]; exact hKcard
  have hM_map_eq : M.map eL.toMonoidHom = M₂.subgroupOf H₂ := by
    ext ⟨z, hz⟩
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf, M₂, eL]
    constructor
    · rintro ⟨m, hm, hm_eq⟩
      exact ⟨m, hm, congrArg Subtype.val hm_eq⟩
    · rintro ⟨m, hm, hmz⟩
      exact ⟨m, hm, Subtype.ext hmz⟩
  have hM₂ : IsAdmissibleAmalgamSubgroup p (M₂.subgroupOf H₂) := by
    rw [← hM_map_eq]
    exact isAdmissibleAmalgamSubgroup_map_mulEquiv hM eL
  let w₂ : K₂ := ⟨Group.AmalgamatedSemidirect.inr ψ θ w, w, rfl⟩
  have hw₂gen : Subgroup.zpowers (w₂ : Group.AmalgamatedSemidirect ψ θ) = K₂ := by
    ext g
    simp only [Subgroup.mem_zpowers_iff, K₂, MonoidHom.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨w ^ j, by simp [w₂]⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hwgen.symm ▸ Subgroup.mem_top y)
      exact ⟨j, by simp [w₂]⟩
  have hconj_eq : h_int.conjAutHom w₂ = MulAut.congr eL (ψ w) := by
    ext ⟨_, x, rfl⟩
    have hc := Group.AmalgamatedSemidirect.conj_inr_inl ψ θ w x
    have he : eL.symm ⟨Group.AmalgamatedSemidirect.inl ψ θ x, x, rfl⟩ = x :=
      eL.symm_apply_eq.mpr rfl
    rw [Subgroup.IsInternalAmalgamatedSemidirect.coe_conjAutHom_apply]
    change Group.AmalgamatedSemidirect.inr ψ θ w * Group.AmalgamatedSemidirect.inl ψ θ x *
      (Group.AmalgamatedSemidirect.inr ψ θ w)⁻¹ = _
    rw [hc, MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.trans_apply, he]
    rfl
  have hw₂cent : h_int.conjAutHom w₂ ∈ MulAut.centralAutSubgroup H₂ := by
    rw [hconj_eq, mulAut_congr_mem_centralAutSubgroup_iff]
    exact hψw_cent
  have hw₂ninn : h_int.conjAutHom w₂ ∉ MulAut.innerAut H₂ := by
    rw [hconj_eq, mulAut_congr_mem_innerAut_iff]
    exact hψw_ninn
  let _ := hM.normal_of_isSpecialPGroup hHsp
  let _ := hM₂.normal_of_isSpecialPGroup hH₂.toMethodOneBase.isSpecialPGroup
  let eQ : (H ⧸ M) ≃* (H₂ ⧸ M₂.subgroupOf H₂) :=
    QuotientGroup.congr M (M₂.subgroupOf H₂) eL hM_map_eq
  have hQ₂ : IsSpecialPGroup p (H₂ ⧸ M₂.subgroupOf H₂) := hQ.of_mulEquiv eQ
  have hQmiller₂ : Group.IsMillerGroup (H₂ ⧸ M₂.subgroupOf H₂) := hQmiller.of_mulEquiv eQ
  exact theoremD hp2 h_int hH₂ hK₂p hK₂card hM₂ w₂ hw₂gen hw₂cent hw₂ninn hQ₂ hQmiller₂

end Papers.arxiv_1607_02247
end
