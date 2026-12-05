module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr topology and
   difference sets for some abelian groups", arXiv:1608.01014v5
   (Bohr_and_recurrence_revision2_Nov17.tex), https://arxiv.org/abs/1608.01014. Original paper
   copyright (c) 2016–2017 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original author is implied. See README.md.
-/

public import PaperLib.Dynamics.Amenable.FolnerDensity
public import Mathlib.Algebra.Module.ZMod
public import Papers.arxiv_1608_01014.GroupModel

/-!
# Bohr Density Criteria, Hamming-Ball Density, Følner Exhaustion, and Piecewise Bohr Obstructions

Formalization of Observation 3.1, Lemma 5.2, Observation 5.3, Observation 5.4, Lemma 5.5, and
Lemma 5.6 of `Bohr_and_recurrence_revision2_Nov17.tex`: finite-index subgroup neighborhoods in
`Bohr (Gp p)`, Bohr-density criteria via finite-group and finite-abelian-group homomorphisms,
finite-dimensional Hamming balls $H_{n, k}$ and $k$-Bohr density, Bohr-density of unions of
shifted Hamming balls $U(n_i, k_i) + g_i$ and $V(n_i, k_i)$, the Følner sequence $G_p^{(n)}$ with
the density lower bound for `folnerUpperBanachDensity`, and disjointness obstructions to being a
Bohr neighborhood or piecewise Bohr set.

## Main declarations

- **Finite-index subgroup basis of `Bohr (Gp p)` (Section 5.2)**:
  `Papers.arxiv_1608_01014.isOpen_bohr_addSubgroup_of_finite_quotient`,
  `Papers.arxiv_1608_01014.isBohrNbhdAt_gp_iff_exists_finiteIndex`,
  `Papers.arxiv_1608_01014.isBohrNbhd_gp_iff_exists_finiteIndex`.
- **Bohr-density criteria (Observation 5.3)**:
  `Papers.arxiv_1608_01014.dense_toBohr_iff_forall_finite_group_hom`,
  `Papers.arxiv_1608_01014.dense_toBohr_iff_forall_finite_addCommGroup_hom`.
- **Generating length, finite Hamming balls, $k$-Bohr density, and Hamming-ball Bohr density
  (Observation 5.4, Lemma 5.5, Lemma 5.6)**:
  `Papers.arxiv_1608_01014.finSupport`, `Papers.arxiv_1608_01014.finWeight`,
  `Papers.arxiv_1608_01014.finHammingBall`, `Papers.arxiv_1608_01014.IsKBohrDense`,
  `Papers.arxiv_1608_01014.exists_list_sum_le_prime_mul_dim_of_closure_eq_top`,
  `Papers.arxiv_1608_01014.isKBohrDense_finHammingBall`,
  `Papers.arxiv_1608_01014.addSubgroupToSubmodule`,
  `Papers.arxiv_1608_01014.instModuleZModQuotientGp`,
  `Papers.arxiv_1608_01014.quotientMkLinearMap`,
  `Papers.arxiv_1608_01014.exists_linearEquiv_fin_of_finite_quotient`,
  `Papers.arxiv_1608_01014.exists_list_sum_le_dim_of_smul_mem_of_closure_eq_top`,
  `Papers.arxiv_1608_01014.dense_toBohr_iUnion_hammingBall_add`,
  `Papers.arxiv_1608_01014.dense_toBohr_iUnion_shiftedHammingBall`.
- **Følner sequence $G_p^{(n)}$ and density bound (Observation 3.1)**:
  `Papers.arxiv_1608_01014.finite_gpLevel`, `Papers.arxiv_1608_01014.gpLevelFolnerSeq`,
  `Papers.arxiv_1608_01014.coe_gpLevelFolnerSeq`,
  `Papers.arxiv_1608_01014.card_gpLevelFolnerSeq`,
  `Papers.arxiv_1608_01014.isFolnerSeq_gpLevel`,
  `Papers.arxiv_1608_01014.limsup_inter_gpLevel_le_folnerUpperBanachDensity`.
- **Piecewise Bohr intersectivity and obstructions (Lemma 5.2)**:
  `Papers.arxiv_1608_01014.bohrIntersective_vadd_sub_self`,
  `Papers.arxiv_1608_01014.not_isPiecewiseBohr_of_disjoint_bohrDense`,
  `Papers.arxiv_1608_01014.not_isBohrNbhd_of_disjoint_bohrDense`.

## Source correspondence

- Observation 3.1: `gpLevelFolnerSeq`, `card_gpLevelFolnerSeq`, `isFolnerSeq_gpLevel`,
  `limsup_inter_gpLevel_le_folnerUpperBanachDensity`.
- Lemma 5.2: `bohrIntersective_vadd_sub_self`, `not_isPiecewiseBohr_of_disjoint_bohrDense`,
  `not_isBohrNbhd_of_disjoint_bohrDense`.
- Section 5.2 and Observation 5.3: `isOpen_bohr_addSubgroup_of_finite_quotient`,
  `isBohrNbhdAt_gp_iff_exists_finiteIndex`, `isBohrNbhd_gp_iff_exists_finiteIndex`,
  `dense_toBohr_iff_forall_finite_group_hom`, `dense_toBohr_iff_forall_finite_addCommGroup_hom`.
- Observation 5.4: `exists_list_sum_le_prime_mul_dim_of_closure_eq_top`.
- Lemma 5.5: `finSupport`, `finWeight`, `finHammingBall`, `IsKBohrDense`,
  `isKBohrDense_finHammingBall`.
- Lemma 5.6: `dense_toBohr_iUnion_hammingBall_add`, `dense_toBohr_iUnion_shiftedHammingBall`.
-/

@[expose] public section

namespace Papers.arxiv_1608_01014

open Filter Set TopologicalSpace
open scoped Pointwise Topology

/-! ### Finite-index subgroup basis of `Bohr (Gp p)` -/

private lemma finite_nsmul_eq_zero_unitAddCircle {n : ℕ} (hn : 0 < n) :
    ({u : UnitAddCircle | n • u = 0}).Finite := by
  let f : Fin n → UnitAddCircle := fun k ↦ (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)
  refine (Set.finite_range f).subset fun u hu ↦ ?_
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
  change n • (r : UnitAddCircle) = 0 at hu
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hu
  rcases hu with ⟨m, hm⟩
  simp only [zsmul_eq_mul, mul_one] at hm
  have hnz : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hrem_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hnz.ne'
  have hrem_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m hnz
  let rem : ℕ := (m % (n : ℤ)).toNat
  have hrem_cast : (rem : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hrem_nonneg
  have hrem_lt_n : rem < n := by omega
  refine ⟨⟨rem, hrem_lt_n⟩, ?_⟩
  have hdiv : (m : ℝ) = (n : ℝ) * ((m / (n : ℤ) : ℤ) : ℝ) + (rem : ℝ) := by
    have hInt : m = (n : ℤ) * (m / (n : ℤ)) + (rem : ℤ) := by
      rw [hrem_cast, Int.mul_ediv_add_emod]
    exact_mod_cast hInt
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr : r = (rem : ℝ) / (n : ℝ) + (m / (n : ℤ)) • (1 : ℝ) := by
    have hmul : (n : ℝ) * r = (n : ℝ) * ((rem : ℝ) / (n : ℝ) + (m / (n : ℤ)) • (1 : ℝ)) := by
      rw [← hm, hdiv, zsmul_eq_mul, mul_one, mul_add, mul_div_cancel₀ _ hnr, add_comm]
    exact mul_left_cancel₀ hnr hmul
  change (((rem : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) = (r : UnitAddCircle)
  rw [hr, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- In any abelian group `G`, the image under `Bohr.toBohr` of a finite-index subgroup `H ≤ G` is
open in `Bohr G`. -/
theorem isOpen_bohr_addSubgroup_of_finite_quotient {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) [Finite (G ⧸ H)] :
    IsOpen (Bohr.toBohr '' (H : Set G)) := by
  let K' : AddSubgroup (Bohr G) := H.map (Bohr.toBohr (G := G) : G →+ Bohr G)
  have hDisc : DiscreteTopology (Bohr (G ⧸ H)) :=
    (Bohr.discreteTopology_iff_finite (G ⧸ H)).mpr inferInstance
  have h0_open : IsOpen ({0} : Set (Bohr (G ⧸ H))) := isOpen_discrete _
  have himg_open : IsOpen ((Bohr.quotientContinuousAddEquiv H) '' ({0} : Set (Bohr (G ⧸ H)))) :=
    (Bohr.quotientContinuousAddEquiv H).toHomeomorph.isOpenMap _ h0_open
  have h0_q_open : IsOpen ({0} : Set (Bohr G ⧸ K')) := by
    simpa [Set.image_singleton, map_zero] using himg_open
  have hpre_open : IsOpen ((QuotientAddGroup.mk : Bohr G → Bohr G ⧸ K') ⁻¹' {0}) :=
    h0_q_open.preimage QuotientAddGroup.continuous_mk
  have hEq : (QuotientAddGroup.mk : Bohr G → Bohr G ⧸ K') ⁻¹' {0} =
      Bohr.toBohr '' (H : Set G) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientAddGroup.eq_zero_iff,
      SetLike.mem_coe, K', AddSubgroup.mem_map, Set.mem_image]
    rfl
  rwa [← hEq]

/-- A subset `B ⊆ Gp p` is a Bohr neighborhood at `g` if and only if it contains a coset
`g +ᵥ H` of a finite-index subgroup `H ≤ Gp p`. -/
theorem isBohrNbhdAt_gp_iff_exists_finiteIndex {p : ℕ} [Fact p.Prime] {g : Gp p} {B : Set (Gp p)} :
    AddCommGroup.IsBohrNbhdAt g B ↔
      ∃ H : AddSubgroup (Gp p), Finite (Gp p ⧸ H) ∧ g +ᵥ (H : Set (Gp p)) ⊆ B := by
  constructor
  · intro hB
    rw [AddCommGroup.isBohrNbhdAt_iff, Bohr.isInducing_evalChar.nhds_eq_comap, nhds_pi] at hB
    rcases mem_comap.mp hB with ⟨W, hW_nhds, hW_sub⟩
    rcases Filter.mem_pi.mp hW_nhds with ⟨I, hI_fin, t, ht_nhds, ht_sub⟩
    let F : Finset (Gp p →+ UnitAddCircle) := hI_fin.toFinset
    let φ : Gp p →+ (F → UnitAddCircle) :=
      { toFun := fun x χ ↦ χ.1 x
        map_zero' := funext fun χ ↦ map_zero χ.1
        map_add' := fun x y ↦ funext fun χ ↦ map_add χ.1 x y }
    let H : AddSubgroup (Gp p) := φ.ker
    refine ⟨H, ?_, ?_⟩
    · have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      have hT_fin : Finite {u : UnitAddCircle // p • u = 0} :=
        (finite_nsmul_eq_zero_unitAddCircle hp_pos).to_subtype
      let _ : Finite F := Finset.finite_toSet F
      have htor_range : ∀ y : φ.range, ∀ χ : F, p • y.1 χ = 0 := by
        rintro ⟨y, x, rfl⟩ χ
        change p • χ.1 x = 0
        rw [← map_nsmul, ZModModule.char_nsmul_eq_zero p x, map_zero]
      let toTor : φ.range → (F → {u : UnitAddCircle // p • u = 0}) :=
        fun y χ ↦ ⟨y.1 χ, htor_range y χ⟩
      have htoTor_inj : Function.Injective toTor := by
        intro y₁ y₂ h12
        ext χ
        exact congrArg Subtype.val (congrFun h12 χ)
      have hRange_fin : Finite φ.range := Finite.of_injective toTor htoTor_inj
      exact Finite.of_equiv φ.range (QuotientAddGroup.quotientKerEquivRange φ).symm.toEquiv
    · intro z hz
      rcases Set.mem_vadd_set.mp hz with ⟨h, hh, hzh⟩
      have hh_ker : φ h = 0 := hh
      have h_mem_pi : Bohr.evalChar (Bohr.toBohr z) ∈ I.pi t := by
        intro χ hχI
        have hχF : χ ∈ F := hI_fin.mem_toFinset.mpr hχI
        have hχh : χ h = 0 := congrFun hh_ker ⟨χ, hχF⟩
        have heq : Bohr.evalChar (Bohr.toBohr z) χ =
            Bohr.evalChar (Bohr.toBohr g) χ := by
          rw [← hzh, vadd_eq_add]
          simp [Bohr.evalChar_apply, Bohr.ofBohr_toBohr, map_add, hχh]
        rw [heq]
        exact mem_of_mem_nhds (ht_nhds χ)
      have h_mem_img : Bohr.toBohr z ∈ Bohr.toBohr '' B := hW_sub (ht_sub h_mem_pi)
      rcases h_mem_img with ⟨b, hb, hbz⟩
      exact Bohr.toBohr.injective hbz ▸ hb
  · rintro ⟨H, _, hsub⟩
    have h0_nhds : Bohr.toBohr '' (H : Set (Gp p)) ∈ 𝓝 (Bohr.toBohr (0 : Gp p)) := by
      rw [map_zero]
      exact (isOpen_bohr_addSubgroup_of_finite_quotient H).mem_nhds
        ⟨0, H.zero_mem, map_zero _⟩
    have h0_at : AddCommGroup.IsBohrNbhdAt (0 : Gp p) (H : Set (Gp p)) :=
      AddCommGroup.isBohrNbhdAt_iff.mpr h0_nhds
    have hg_at : AddCommGroup.IsBohrNbhdAt (g + 0) (g +ᵥ (H : Set (Gp p))) := h0_at.vadd_set g
    rw [add_zero] at hg_at
    exact hg_at.mono hsub

/-- A subset `B ⊆ Gp p` is a Bohr neighborhood if and only if it contains a coset `g +ᵥ H` of a
finite-index subgroup `H ≤ Gp p`. -/
theorem isBohrNbhd_gp_iff_exists_finiteIndex {p : ℕ} [Fact p.Prime] {B : Set (Gp p)} :
    AddCommGroup.IsBohrNbhd B ↔
      ∃ (g : Gp p) (H : AddSubgroup (Gp p)), Finite (Gp p ⧸ H) ∧ g +ᵥ (H : Set (Gp p)) ⊆ B := by
  simp only [AddCommGroup.isBohrNbhd_iff, isBohrNbhdAt_gp_iff_exists_finiteIndex]

/-! ### Observation 5.3: Bohr-density criteria -/

/-- **Bohr-density criterion (arbitrary finite target group `K`)**: a subset `S ⊆ Gp p` is dense in
`Bohr (Gp p)` if and only if every homomorphism `ρ : Multiplicative (Gp p) →* K` into a finite
group `K` satisfies `ρ '' (Multiplicative.ofAdd '' S) = Set.range ρ`. -/
theorem dense_toBohr_iff_forall_finite_group_hom (p : ℕ) [Fact p.Prime] (S : Set (Gp p)) :
    Dense (Bohr.toBohr '' S) ↔
      ∀ (K : Type) [Group K] [Finite K] (ρ : Multiplicative (Gp p) →* K),
        ρ '' (Multiplicative.ofAdd '' S) = Set.range ρ := by
  constructor
  · intro hS K _ _ ρ
    refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
    rintro _ ⟨x, rfl⟩
    let g : Gp p := x.toAdd
    let H : AddSubgroup (Gp p) := ρ.ker.toAddSubgroup
    let ψ : Gp p ⧸ H → K :=
      Quotient.lift (fun a : Gp p ↦ ρ (Multiplicative.ofAdd a)) fun a b hab ↦ by
        change (QuotientAddGroup.leftRel H) a b at hab
        rw [QuotientAddGroup.leftRel_apply] at hab
        have h1 : ρ (Multiplicative.ofAdd (-a + b)) = 1 := hab
        have hmul : (ρ (Multiplicative.ofAdd a))⁻¹ * ρ (Multiplicative.ofAdd b) = 1 := by
          simpa [ofAdd_add, ofAdd_neg, map_mul, map_inv] using h1
        exact inv_mul_eq_one.mp hmul
    have hψ_inj : Function.Injective ψ := by
      intro q₁ q₂ h12
      refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ ?_) h12
      apply QuotientAddGroup.eq.mpr
      change ρ (Multiplicative.ofAdd (-a + b)) = 1
      have hEq : ρ (Multiplicative.ofAdd a) = ρ (Multiplicative.ofAdd b) := hab
      simp [ofAdd_add, ofAdd_neg, map_mul, map_inv, hEq]
    have _ : Finite (Gp p ⧸ H) := Finite.of_injective ψ hψ_inj
    have hB : AddCommGroup.IsBohrNbhd (g +ᵥ (H : Set (Gp p))) :=
      isBohrNbhd_gp_iff_exists_finiteIndex.mpr ⟨g, H, inferInstance, Set.Subset.rfl⟩
    obtain ⟨s, hsS, hsB⟩ := (AddCommGroup.dense_toBohr_image_iff S).mp hS _ hB
    rcases Set.mem_vadd_set.mp hsB with ⟨h, hh, hgs⟩
    have hh_one : ρ (Multiplicative.ofAdd h) = 1 := hh
    refine ⟨Multiplicative.ofAdd s, ⟨s, hsS, rfl⟩, ?_⟩
    rw [← hgs, vadd_eq_add, ofAdd_add, map_mul, hh_one, mul_one]
    rfl
  · intro hall
    rw [AddCommGroup.dense_toBohr_image_iff]
    intro B hB
    rcases isBohrNbhd_gp_iff_exists_finiteIndex.mp hB with ⟨g, H, hfin, hsub⟩
    let ρ : Multiplicative (Gp p) →* Multiplicative (Gp p ⧸ H) :=
      (QuotientAddGroup.mk' H).toMultiplicative
    have himg := hall (Multiplicative (Gp p ⧸ H)) ρ
    have hmem : ρ (Multiplicative.ofAdd g) ∈ ρ '' (Multiplicative.ofAdd '' S) := by
      rw [himg]
      exact Set.mem_range_self _
    rcases hmem with ⟨_, ⟨s, hsS, rfl⟩, hsg⟩
    have hq : QuotientAddGroup.mk s = (QuotientAddGroup.mk g : Gp p ⧸ H) :=
      Multiplicative.ofAdd.injective hsg
    have hdiff : -g + s ∈ H := QuotientAddGroup.eq.mp hq.symm
    refine ⟨s, hsS, hsub ?_⟩
    exact Set.mem_vadd_set.mpr ⟨-g + s, hdiff, by simp [vadd_eq_add]⟩

/-- **Bohr-density criterion (finite additive abelian target group `K`)**: a subset `S ⊆ Gp p` is
dense in `Bohr (Gp p)` if and only if every additive homomorphism `ρ : Gp p →+ K` into a finite
abelian group `K` satisfies `ρ '' S = Set.range ρ`. -/
theorem dense_toBohr_iff_forall_finite_addCommGroup_hom (p : ℕ) [Fact p.Prime] (S : Set (Gp p)) :
    Dense (Bohr.toBohr '' S) ↔
      ∀ (K : Type) [AddCommGroup K] [Finite K] (ρ : Gp p →+ K),
        ρ '' S = Set.range ρ := by
  constructor
  · intro hS K _ _ ρ
    have himg :=
      (dense_toBohr_iff_forall_finite_group_hom p S).mp hS (Multiplicative K) ρ.toMultiplicative
    ext y
    constructor
    · rintro ⟨s, hsS, rfl⟩
      exact Set.mem_range_self s
    · rintro ⟨g, rfl⟩
      have hmem : (ρ.toMultiplicative) (Multiplicative.ofAdd g) ∈
          (ρ.toMultiplicative) '' (Multiplicative.ofAdd '' S) := by
        rw [himg]
        exact Set.mem_range_self _
      rcases hmem with ⟨_, ⟨s, hsS, rfl⟩, hsg⟩
      exact ⟨s, hsS, Multiplicative.ofAdd.injective hsg⟩
  · intro hall
    rw [AddCommGroup.dense_toBohr_image_iff]
    intro B hB
    rcases isBohrNbhd_gp_iff_exists_finiteIndex.mp hB with ⟨g, H, hfin, hsub⟩
    have himg := hall (Gp p ⧸ H) (QuotientAddGroup.mk' H)
    have hmem : QuotientAddGroup.mk' H g ∈ QuotientAddGroup.mk' H '' S := by
      rw [himg]
      exact Set.mem_range_self g
    rcases hmem with ⟨s, hsS, hsg⟩
    have hdiff : -g + s ∈ H := QuotientAddGroup.eq.mp hsg.symm
    refine ⟨s, hsS, hsub ?_⟩
    exact Set.mem_vadd_set.mpr ⟨-g + s, hdiff, by simp [vadd_eq_add]⟩

/-! ### Observation 5.4, Lemma 5.5, and Lemma 5.6: Hamming balls and Bohr density -/

/-- Every additive subgroup `H ≤ Gp p` is a $\mathbb{Z}/p\mathbb{Z}$-linear subspace of `Gp p`. -/
def addSubgroupToSubmodule (p : ℕ) [Fact p.Prime] (H : AddSubgroup (Gp p)) :
    Submodule (ZMod p) (Gp p) :=
  AddSubgroup.toZModSubmodule p H

lemma addSubgroupToSubmodule_def (p : ℕ) [Fact p.Prime] (H : AddSubgroup (Gp p)) :
    addSubgroupToSubmodule p H = AddSubgroup.toZModSubmodule p H := rfl

@[simp, grind =]
lemma mem_addSubgroupToSubmodule_iff {p : ℕ} [Fact p.Prime] (H : AddSubgroup (Gp p))
    (g : Gp p) : g ∈ addSubgroupToSubmodule p H ↔ g ∈ H := Iff.rfl

@[simp]
lemma coe_addSubgroupToSubmodule {p : ℕ} [Fact p.Prime] (H : AddSubgroup (Gp p)) :
    (addSubgroupToSubmodule p H : Set (Gp p)) = (H : Set (Gp p)) := rfl

@[simp]
lemma toAddSubgroup_addSubgroupToSubmodule {p : ℕ} [Fact p.Prime] (H : AddSubgroup (Gp p)) :
    (addSubgroupToSubmodule p H).toAddSubgroup = H := rfl

/-- The canonical $\mathbb{Z}/p\mathbb{Z}$-module structure on `Gp p ⧸ H`, induced by `p • x = 0` on
`Gp p`. -/
instance instModuleZModQuotientGp (p : ℕ) (H : AddSubgroup (Gp p)) :
    Module (ZMod p) (Gp p ⧸ H) :=
  QuotientAddGroup.zmodModule fun x ↦ by
    rw [ZModModule.char_nsmul_eq_zero p x]
    exact H.zero_mem

/-- The quotient homomorphism `Gp p →+ Gp p ⧸ H` viewed as a $\mathbb{Z}/p\mathbb{Z}$-linear
map. -/
def quotientMkLinearMap (p : ℕ) (H : AddSubgroup (Gp p)) :
    Gp p →ₗ[ZMod p] (Gp p ⧸ H) :=
  (QuotientAddGroup.mk' H).toZModLinearMap p

@[simp, grind =]
lemma quotientMkLinearMap_apply (p : ℕ) (H : AddSubgroup (Gp p)) (g : Gp p) :
    quotientMkLinearMap p H g = QuotientAddGroup.mk g := rfl

/-- Every finite quotient `Gp p ⧸ H` of `Gp p` is linearly isomorphic over
$\mathbb{Z}/p\mathbb{Z}$ to `Fin d → ZMod p` for some `d : ℕ`. -/
theorem exists_linearEquiv_fin_of_finite_quotient {p : ℕ} [Fact p.Prime]
    (H : AddSubgroup (Gp p)) [Finite (Gp p ⧸ H)] :
    ∃ d : ℕ, Nonempty ((Gp p ⧸ H) ≃ₗ[ZMod p] (Fin d → ZMod p)) := by
  have _ : Module.Finite (ZMod p) (Gp p ⧸ H) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (Gp p ⧸ H)
  exact ⟨Module.finrank (ZMod p) (Gp p ⧸ H), ⟨b.equivFun⟩⟩

/-- If a subset `F ⊆ (Fin d → ZMod p)` is closed under scalar multiplication and generates
`Fin d → ZMod p` as an additive subgroup, then every `v : Fin d → ZMod p` is the sum of a list
of at most `d` elements of `F`. -/
theorem exists_list_sum_le_dim_of_smul_mem_of_closure_eq_top {p d : ℕ} [Fact p.Prime]
    {F : Set (Fin d → ZMod p)} (hsmul : ∀ (c : ZMod p), ∀ f ∈ F, c • f ∈ F)
    (hgen : AddSubgroup.closure F = ⊤) (v : Fin d → ZMod p) :
    ∃ l : List (Fin d → ZMod p), l.length ≤ d ∧ (∀ x ∈ l, x ∈ F) ∧ l.sum = v := by
  classical
  have hspan : Submodule.span (ZMod p) F = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_cl : x ∈ AddSubgroup.closure F := hgen ▸ AddSubgroup.mem_top x
    have hsub : AddSubgroup.closure F ≤ (Submodule.span (ZMod p) F).toAddSubgroup := by
      rw [AddSubgroup.closure_le]
      exact Submodule.subset_span
    exact hsub hx_cl
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent (ZMod p) F
  have hb_top : Submodule.span (ZMod p) b = ⊤ := hb_span.trans hspan
  have hle_top : ⊤ ≤ Submodule.span (ZMod p) (Set.range ((↑) : b → Fin d → ZMod p)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_top]
  let basis : Module.Basis b (ZMod p) (Fin d → ZMod p) := Module.Basis.mk hb_li hle_top
  have _ : Fintype b := Fintype.ofFinite b
  have hcard_le : Fintype.card b ≤ d := by
    simpa [Module.finrank_fin_fun] using hb_li.fintype_card_le_finrank
  let l : List (Fin d → ZMod p) :=
    (Finset.univ : Finset b).toList.map fun x ↦ (basis.repr v) x • (x : Fin d → ZMod p)
  refine ⟨l, ?_, ?_, ?_⟩
  · simpa [l, Finset.length_toList] using hcard_le
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    exact hsmul ((basis.repr v) x) x.1 (hb_sub x.2)
  · have hsum : l.sum = ∑ x : b, (basis.repr v) x • (x : Fin d → ZMod p) := by
      simp [l]
    rw [hsum]
    simpa [basis] using basis.sum_repr v

private lemma exists_list_map_of_forall_mem_image {α β : Type*} (f : α → β) {S : Set α} :
    ∀ l : List β, (∀ y ∈ l, y ∈ f '' S) →
      ∃ l' : List α, l'.length = l.length ∧ (∀ x ∈ l', x ∈ S) ∧ l'.map f = l
  | [], _ => ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim, rfl⟩
  | y :: ys, h => by
    rcases h y List.mem_cons_self with ⟨x, hxS, rfl⟩
    obtain ⟨xs, hlen, hxs, hmap⟩ :=
      exists_list_map_of_forall_mem_image f ys (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))
    exact ⟨x :: xs, by simp [hlen], fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hxS
      · exact hxs z hzs, by simp [hmap]⟩

/-- For any sequence `g : ℕ → Gp p` and diverging sequences `n, k : ℕ → ℕ`, the union
$\bigcup_{i=0}^\infty (U(n_i, k_i) + g_i)$ is dense in `Bohr (Gp p)`. -/
theorem dense_toBohr_iUnion_hammingBall_add {p : ℕ} [Fact p.Prime] (g : ℕ → Gp p)
    {n k : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop) :
    Dense (Bohr.toBohr '' (⋃ i : ℕ, (· + g i) '' hammingBall p (n i) (k i))) := by
  classical
  rw [dense_toBohr_iff_forall_finite_addCommGroup_hom]
  intro K _ _ ρ
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  have _ : Finite (Gp p ⧸ ρ.ker) :=
    Finite.of_equiv ρ.range (QuotientAddGroup.quotientKerEquivRange ρ).symm.toEquiv
  obtain ⟨d, ⟨e⟩⟩ := exists_linearEquiv_fin_of_finite_quotient ρ.ker
  let φ : Gp p →+ (Fin d → ZMod p) := e.toAddMonoidHom.comp (QuotientAddGroup.mk' ρ.ker)
  have hφ_surj : Function.Surjective φ :=
    e.surjective.comp (QuotientAddGroup.mk'_surjective ρ.ker)
  have h_exists_lvl : ∀ v : Fin d → ZMod p, ∃ m : ℕ, ∃ x ∈ gpLevel p m, φ x = v := by
    intro v
    obtain ⟨x, rfl⟩ := hφ_surj v
    obtain ⟨m, hm⟩ := exists_mem_gpLevel x
    exact ⟨m, x, hm, rfl⟩
  choose m x hx_lvl hx_eq using h_exists_lvl
  let N : ℕ := Finset.univ.sup m
  have hN_surj : ∀ v : Fin d → ZMod p, ∃ y ∈ gpLevel p N, φ y = v := fun v ↦
    ⟨x v, gpLevel_mono (Finset.le_sup (Finset.mem_univ v)) (hx_lvl v), hx_eq v⟩
  have h_ev : ∀ᶠ i in Filter.atTop, N ≤ n i ∧ d ≤ k i :=
    (hn.eventually (Filter.eventually_ge_atTop N)).and
      (hk.eventually (Filter.eventually_ge_atTop d))
  obtain ⟨i, hni, hki⟩ := h_ev.exists
  let F : Set (Fin d → ZMod p) := φ '' hammingBall p (n i) 1
  have hsmul : ∀ (c : ZMod p), ∀ f ∈ F, c • f ∈ F := by
    rintro c _ ⟨u, hu, rfl⟩
    refine ⟨c • u, smul_mem_hammingBall_one c hu, ?_⟩
    exact ZMod.map_smul φ c u
  have hgen : AddSubgroup.closure F = ⊤ := by
    rw [← AddMonoidHom.map_closure, closure_hammingBall_one_eq p (n i), eq_top_iff]
    intro v _
    obtain ⟨y, hyN, rfl⟩ := hN_surj v
    exact ⟨y, gpLevel_mono hni hyN, rfl⟩
  rintro _ ⟨a, rfl⟩
  let target : Fin d → ZMod p := φ a - φ (g i)
  obtain ⟨lF, hlenF, hlF_mem, hlF_sum⟩ :=
    exists_list_sum_le_dim_of_smul_mem_of_closure_eq_top hsmul hgen target
  obtain ⟨lU, hlenU, hlU_mem, hlU_map⟩ := exists_list_map_of_forall_mem_image φ lF hlF_mem
  let u : Gp p := lU.sum
  have hu_ball : u ∈ hammingBall p (n i) (k i) :=
    list_sum_mem_hammingBall lU hlU_mem (hlenU.trans_le (hlenF.trans hki))
  have hφ_u : φ u = target := by
    change φ lU.sum = target
    rw [map_list_sum, hlU_map, hlF_sum]
  have hφ_ug : φ (u + g i) = φ a := by
    rw [map_add, hφ_u]
    simp [target]
  have hq : QuotientAddGroup.mk (u + g i) = (QuotientAddGroup.mk a : Gp p ⧸ ρ.ker) :=
    e.injective hφ_ug
  have hker : -(u + g i) + a ∈ ρ.ker := QuotientAddGroup.eq.mp hq
  have hρ_eq : ρ (u + g i) = ρ a := by
    have h0 : ρ (-(u + g i) + a) = 0 := hker
    rw [map_add, map_neg, neg_add_eq_zero] at h0
    exact h0
  refine ⟨u + g i, Set.mem_iUnion.mpr ⟨i, ⟨u, hu_ball, rfl⟩⟩, hρ_eq⟩

/-- Specialization of `dense_toBohr_iUnion_hammingBall_add` to shifted Hamming balls
$V(n_i, k_i) = U(n_i, k_i) + \mathbf{1}$. -/
theorem dense_toBohr_iUnion_shiftedHammingBall {p : ℕ} [Fact p.Prime] {n k : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop) :
    Dense (Bohr.toBohr '' (⋃ i : ℕ, shiftedHammingBall p (n i) (k i))) := by
  simp_rw [shiftedHammingBall_def]
  exact dense_toBohr_iUnion_hammingBall_add (fun _ ↦ constOne p) hn hk

/-! ### Observation 3.1: Følner sequence $G_p^{(n)}$ and density bound -/

/-- Each finite-level subgroup $G_p^{(n)}$ is finite as a subset of $G_p$ when `p ≠ 0`. -/
theorem finite_gpLevel (p : ℕ) [NeZero p] (n : ℕ) :
    (gpLevel p n : Set (Gp p)).Finite :=
  Set.finite_coe_iff.mpr (inferInstanceAs (Finite (gpLevel p n)))

/-- The finite level subgroup $G_p^{(n)}$ packaged as a `Finset (Gp p)` when `p ≠ 0`. -/
noncomputable def gpLevelFolnerSeq (p : ℕ) [NeZero p] (n : ℕ) : Finset (Gp p) :=
  (finite_gpLevel p n).toFinset

lemma gpLevelFolnerSeq_def (p : ℕ) [NeZero p] (n : ℕ) :
    gpLevelFolnerSeq p n = (finite_gpLevel p n).toFinset := rfl

@[simp]
lemma coe_gpLevelFolnerSeq (p : ℕ) [NeZero p] (n : ℕ) :
    (gpLevelFolnerSeq p n : Set (Gp p)) = (gpLevel p n : Set (Gp p)) := by
  rw [gpLevelFolnerSeq_def, Set.Finite.coe_toFinset]

@[simp, grind =]
lemma mem_gpLevelFolnerSeq_iff {p : ℕ} [NeZero p] {n : ℕ} {g : Gp p} :
    g ∈ gpLevelFolnerSeq p n ↔ g ∈ gpLevel p n := by
  rw [← Finset.mem_coe, coe_gpLevelFolnerSeq, SetLike.mem_coe]

/-- Cardinality of `gpLevelFolnerSeq p n` is $p^{2^n}$. -/
@[simp]
theorem card_gpLevelFolnerSeq (p : ℕ) [NeZero p] (n : ℕ) :
    (gpLevelFolnerSeq p n).card = p ^ (2 ^ n) := by
  rw [← Set.ncard_coe_finset, coe_gpLevelFolnerSeq, ← Nat.card_coe_set_eq,
    SetLike.coe_sort_coe, natCard_gpLevel]

/-- The sequence of finite-level subgroups $G_p^{(n)}$ forms an additive Følner sequence on
`Gp p`. -/
theorem isFolnerSeq_gpLevel (p : ℕ) [NeZero p] :
    AddGroup.IsFolnerSeq (gpLevelFolnerSeq p) := by
  have hfin : ∀ n : ℕ, ((gpLevel p n).toAddSubgroup : Set (Gp p)).Finite :=
    fun n ↦ finite_gpLevel p n
  have h := AddSubgroup.isFolnerSeq_of_monotone_iSup_eq_top
    (H := fun n ↦ (gpLevel p n).toAddSubgroup) (fun _ _ hmn ↦ gpLevel_mono hmn) hfin
    (iSup_gpLevel_eq_top p)
  have heq : (fun n ↦ (hfin n).toFinset) = gpLevelFolnerSeq p := by
    funext n
    apply Finset.coe_injective
    rw [coe_gpLevelFolnerSeq, Set.Finite.coe_toFinset]
    rfl
  rwa [← heq]

/-- The sequential upper density of `A ⊆ Gp p` along the Følner sequence $G_p^{(n)}$ is bounded
above by `AddGroup.folnerUpperBanachDensity (Gp p) A`. -/
theorem limsup_inter_gpLevel_le_folnerUpperBanachDensity (p : ℕ) [NeZero p] (A : Set (Gp p)) :
    Filter.limsup
        (fun n ↦ (((A ∩ (gpLevel p n : Set (Gp p))).ncard : ℝ) / ((p : ℝ) ^ (2 ^ n))))
        Filter.atTop ≤
      AddGroup.folnerUpperBanachDensity (Gp p) A := by
  have h := AddGroup.seqUpperDensity_le_folnerUpperBanachDensity (isFolnerSeq_gpLevel p) A
  rw [AddGroup.seqUpperDensity_def] at h
  simpa [coe_gpLevelFolnerSeq, card_gpLevelFolnerSeq, Nat.cast_pow] using h

/-! ### Lemma 5.2: Piecewise Bohr intersectivity and obstructions -/

/-- **Lemma 5.2**: in any abelian group `G`, if `S` is dense in the Bohr topology and `B` is
piecewise Bohr, then every translate `g + (B - B)` intersects `S`. -/
theorem bohrIntersective_vadd_sub_self {G : Type*} [AddCommGroup G] (g : G)
    {S B : Set G} (hS : Dense (Bohr.toBohr '' S)) (hB : AddCommGroup.IsPiecewiseBohr B) :
    ((g +ᵥ (B - B)) ∩ S).Nonempty := by
  have hnbhd : AddCommGroup.IsBohrNbhd (g +ᵥ (B - B)) :=
    ⟨g + 0, hB.sub_self_contains_bohrNbhdAt_zero.vadd_set g⟩
  obtain ⟨s, hsS, hsB⟩ := (AddCommGroup.dense_toBohr_image_iff S).mp hS _ hnbhd
  exact ⟨s, hsB, hsS⟩

/-- **Bohr-neighborhood disjointness criterion**: if `S ⊆ G` is dense in `Bohr G` and `B` is
disjoint from `S`, then `B` is not a Bohr neighborhood. -/
theorem not_isBohrNbhd_of_disjoint_bohrDense {G : Type*} [AddCommGroup G]
    {B S : Set G} (hS : Dense (Bohr.toBohr '' S)) (hdisj : Disjoint B S) :
    ¬ AddCommGroup.IsBohrNbhd B := by
  intro hB
  obtain ⟨x, hxS, hxB⟩ := (AddCommGroup.dense_toBohr_image_iff S).mp hS B hB
  exact Set.disjoint_left.mp hdisj hxB hxS

/-- If `S ⊆ G` is dense in `Bohr G` and `A - A` is disjoint from `S`, then `A` is not piecewise
Bohr. -/
theorem not_isPiecewiseBohr_of_disjoint_bohrDense {G : Type*} [AddCommGroup G]
    {A S : Set G} (hS : Dense (Bohr.toBohr '' S)) (hdisj : Disjoint (A - A) S) :
    ¬ AddCommGroup.IsPiecewiseBohr A := by
  intro hA
  obtain ⟨x, hxDiff, hxS⟩ := bohrIntersective_vadd_sub_self (0 : G) hS hA
  rw [zero_vadd] at hxDiff
  exact Set.disjoint_left.mp hdisj hxDiff hxS

/-! ### Finite-dimensional Hamming balls, Observation 5.4, and Lemma 5.5 -/

/-- Support $\mathrm{supp}(x) = \{i \in \mathrm{Fin}\, n \mid x_i \neq 0\}$ of a vector in
$\mathbb{F}_p^n$. -/
def finSupport {p n : ℕ} (x : Fin n → ZMod p) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i ≠ 0

lemma finSupport_def {p n : ℕ} (x : Fin n → ZMod p) :
    finSupport x = Finset.univ.filter fun i ↦ x i ≠ 0 := rfl

@[simp, grind =]
lemma mem_finSupport_iff {p n : ℕ} {x : Fin n → ZMod p} {i : Fin n} :
    i ∈ finSupport x ↔ x i ≠ 0 := by
  simp [finSupport_def]

/-- Hamming weight $|x| = |\mathrm{supp}(x)|$ of a vector in $\mathbb{F}_p^n$. -/
def finWeight {p n : ℕ} (x : Fin n → ZMod p) : ℕ := (finSupport x).card

lemma finWeight_def {p n : ℕ} (x : Fin n → ZMod p) : finWeight x = (finSupport x).card := rfl

@[simp]
lemma finWeight_zero (p n : ℕ) : finWeight (0 : Fin n → ZMod p) = 0 := by
  simp [finWeight_def, finSupport_def]

lemma finWeight_le (p n : ℕ) (x : Fin n → ZMod p) : finWeight x ≤ n := by
  simpa [finWeight_def] using (Finset.card_le_univ (finSupport x))

lemma finWeight_eq_zero_iff {p n : ℕ} {x : Fin n → ZMod p} : finWeight x = 0 ↔ x = 0 := by
  rw [finWeight_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_finSupport_iff, not_not, funext_iff, Pi.zero_apply]

lemma finWeight_add_le {p n : ℕ} (x y : Fin n → ZMod p) :
    finWeight (x + y) ≤ finWeight x + finWeight y := by
  have hsub : finSupport (x + y) ⊆ finSupport x ∪ finSupport y := by
    intro i hi
    simp only [mem_finSupport_iff, Pi.add_apply, Finset.mem_union] at hi ⊢
    by_contra h
    push Not at h
    exact hi (by rw [h.1, h.2, add_zero])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma finWeight_neg {p n : ℕ} (x : Fin n → ZMod p) : finWeight (-x) = finWeight x := by
  simp only [finWeight_def]
  congr 1; ext i; simp

lemma finWeight_sub_le {p n : ℕ} (x y : Fin n → ZMod p) :
    finWeight (x - y) ≤ finWeight x + finWeight y := by
  simpa [sub_eq_add_neg, finWeight_neg] using finWeight_add_le x (-y)

lemma finWeight_single_le_one {p n : ℕ} (i : Fin n) (c : ZMod p) :
    finWeight (Pi.single i c : Fin n → ZMod p) ≤ 1 := by
  have hsub : finSupport (Pi.single i c : Fin n → ZMod p) ⊆ {i} := by
    intro j hj
    rw [mem_finSupport_iff] at hj
    rw [Finset.mem_singleton]
    by_contra hne
    exact hj (by simp [hne])
  exact (Finset.card_le_card hsub).trans (by simp)

/-- The finite-dimensional Hamming ball $H_{n, k} = \{x \in \mathbb{F}_p^n : |x| \le k\}$. -/
def finHammingBall (p n k : ℕ) : Set (Fin n → ZMod p) :=
  {x : Fin n → ZMod p | finWeight x ≤ k}

lemma finHammingBall_def (p n k : ℕ) :
    finHammingBall p n k = {x : Fin n → ZMod p | finWeight x ≤ k} := rfl

@[simp, grind =]
lemma mem_finHammingBall_iff {p n k : ℕ} {x : Fin n → ZMod p} :
    x ∈ finHammingBall p n k ↔ finWeight x ≤ k := Iff.rfl

lemma finWeight_list_sum_le {p n : ℕ} (l : List (Fin n → ZMod p))
    (hl : ∀ x ∈ l, x ∈ finHammingBall p n 1) : finWeight l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : finWeight a ≤ 1 := hl a List.mem_cons_self
    have ht : finWeight t.sum ≤ t.length := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    have hle := finWeight_add_le a t.sum
    simp only [List.sum_cons, List.length_cons]
    omega

/-- **Observation 5.4**: if $E \subseteq \mathbb{F}_p^k$ generates $\mathbb{F}_p^k$ as an abelian
group, then every element of $\mathbb{F}_p^k$ is a sum of at most $pk$ elements of $E$. -/
theorem exists_list_sum_le_prime_mul_dim_of_closure_eq_top {p k : ℕ} [Fact p.Prime]
    {E : Set (Fin k → ZMod p)} (hgen : AddSubgroup.closure E = ⊤) (v : Fin k → ZMod p) :
    ∃ l : List (Fin k → ZMod p), l.length ≤ p * k ∧ (∀ x ∈ l, x ∈ E) ∧ l.sum = v := by
  classical
  have hspan : Submodule.span (ZMod p) E = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_cl : x ∈ AddSubgroup.closure E := hgen ▸ AddSubgroup.mem_top x
    have hsub : AddSubgroup.closure E ≤ (Submodule.span (ZMod p) E).toAddSubgroup := by
      rw [AddSubgroup.closure_le]
      exact Submodule.subset_span
    exact hsub hx_cl
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent (ZMod p) E
  have hb_top : Submodule.span (ZMod p) b = ⊤ := hb_span.trans hspan
  have hle_top : ⊤ ≤ Submodule.span (ZMod p) (Set.range ((↑) : b → Fin k → ZMod p)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_top]
  let basis : Module.Basis b (ZMod p) (Fin k → ZMod p) := Module.Basis.mk hb_li hle_top
  have _ : Fintype b := Fintype.ofFinite b
  have hcard_le : Fintype.card b ≤ k := by
    simpa [Module.finrank_fin_fun] using hb_li.fintype_card_le_finrank
  let pieces : List (List (Fin k → ZMod p)) :=
    (Finset.univ : Finset b).toList.map fun x ↦
      List.replicate ((basis.repr v) x).val (x : Fin k → ZMod p)
  let l : List (Fin k → ZMod p) := pieces.flatten
  refine ⟨l, ?_, ?_, ?_⟩
  · have hlen_eq : l.length = ∑ x : b, ((basis.repr v) x).val := by
      simp [l, pieces, List.length_flatten, List.map_map, Function.comp_def]
    rw [hlen_eq]
    have hsum_le : ∑ x : b, ((basis.repr v) x).val ≤ ∑ _x : b, p :=
      Finset.sum_le_sum fun x _ ↦ (ZMod.val_lt ((basis.repr v) x)).le
    have hconst : ∑ _x : b, p = Fintype.card b * p := by simp
    exact hsum_le.trans (hconst ▸ (Nat.mul_comm p k ▸ Nat.mul_le_mul_right p hcard_le))
  · intro y hy
    rcases List.mem_flatten.mp hy with ⟨piece, hpiece, hy_piece⟩
    rcases List.mem_map.mp hpiece with ⟨x, _, rfl⟩
    rw [List.mem_replicate] at hy_piece
    exact hy_piece.2 ▸ hb_sub x.2
  · have hsum : l.sum = ∑ x : b, (basis.repr v) x • (x : Fin k → ZMod p) := by
      have hflat : l.sum = (pieces.map List.sum).sum := List.sum_flatten
      rw [hflat]
      simp only [pieces, List.map_map, Function.comp_def, List.sum_replicate]
      have hcast : ∀ x : b, ((basis.repr v) x).val • (x : Fin k → ZMod p) =
          (basis.repr v) x • (x : Fin k → ZMod p) := fun x ↦ by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      simp_rw [hcast]
      simp
    rw [hsum]
    simpa [basis] using basis.sum_repr v

/-- A subset `S ⊆ (Fin n → ZMod p)` is **$k$-Bohr dense** if every surjective homomorphism
`ρ : (Fin n → ZMod p) →+ (Fin k → ZMod p)` satisfies `ρ '' S = Set.univ` (Section 5.2). -/
def IsKBohrDense (p n k : ℕ) (S : Set (Fin n → ZMod p)) : Prop :=
  ∀ ρ : (Fin n → ZMod p) →+ (Fin k → ZMod p), Function.Surjective ρ → ρ '' S = Set.univ

lemma isKBohrDense_def (p n k : ℕ) (S : Set (Fin n → ZMod p)) :
    IsKBohrDense p n k S =
      (∀ ρ : (Fin n → ZMod p) →+ (Fin k → ZMod p), Function.Surjective ρ → ρ '' S = Set.univ) :=
  rfl

/-- **Lemma 5.5**: for any prime $p$ and $n, k \in \mathbb{N}$, $H_{n, pk}$ is $k$-Bohr dense in
$\mathbb{F}_p^n$. -/
theorem isKBohrDense_finHammingBall (p n k : ℕ) [Fact p.Prime] :
    IsKBohrDense p n k (finHammingBall p n (p * k)) := by
  intro ρ hρ
  have hgen_dom : AddSubgroup.closure (finHammingBall p n 1) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin n, Pi.single i (x i) := by
      ext j; simp
    rw [hx]
    refine AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.subset_closure ?_
    exact finWeight_single_le_one i (x i)
  have hgen_cod : AddSubgroup.closure (ρ '' finHammingBall p n 1) = ⊤ := by
    rw [← AddMonoidHom.map_closure, hgen_dom, eq_top_iff]
    intro v _
    obtain ⟨x, rfl⟩ := hρ v
    exact ⟨x, AddSubgroup.mem_top x, rfl⟩
  refine Set.eq_univ_of_forall fun v ↦ ?_
  obtain ⟨l, hlen, hl_mem, hl_sum⟩ :=
    exists_list_sum_le_prime_mul_dim_of_closure_eq_top hgen_cod v
  obtain ⟨l', hlen', hl'_mem, hl'_map⟩ := exists_list_map_of_forall_mem_image ρ l hl_mem
  refine ⟨l'.sum, ?_, ?_⟩
  · exact (finWeight_list_sum_le l' hl'_mem).trans (hlen'.trans_le hlen)
  · rw [map_list_sum, hl'_map, hl_sum]

/-! ### Concrete `[Nontrivial]` checks on `p = 2` and `p = 3` -/

/-- Positive check on `p = 2`: $\bigcup_i V(i, i)$ is dense in `Bohr (Gp 2)`. -/
theorem dense_toBohr_iUnion_shiftedHammingBall_id_two :
    Dense (Bohr.toBohr '' (⋃ i : ℕ, shiftedHammingBall 2 i i)) :=
  dense_toBohr_iUnion_shiftedHammingBall tendsto_id tendsto_id

/-- Positive check on `p = 3`: $\bigcup_i V(i, i)$ is dense in `Bohr (Gp 3)`. -/
theorem dense_toBohr_iUnion_shiftedHammingBall_id_three :
    Dense (Bohr.toBohr '' (⋃ i : ℕ, shiftedHammingBall 3 i i)) :=
  dense_toBohr_iUnion_shiftedHammingBall tendsto_id tendsto_id

/-- Positive check on `p = 2`: $G_2^{(n)}$ is a Følner sequence on `Gp 2`. -/
theorem isFolnerSeq_gpLevel_two : AddGroup.IsFolnerSeq (gpLevelFolnerSeq 2) :=
  isFolnerSeq_gpLevel 2

/-- Positive check on `p = 3`: $G_3^{(n)}$ is a Følner sequence on `Gp 3`. -/
theorem isFolnerSeq_gpLevel_three : AddGroup.IsFolnerSeq (gpLevelFolnerSeq 3) :=
  isFolnerSeq_gpLevel 3

/-- Positive Bohr-neighborhood check on `p = 2`: the kernel of evaluation at `0` is a Bohr
neighborhood in `Gp 2`. -/
theorem isBohrNbhd_evalZeroKer_two :
    AddCommGroup.IsBohrNbhd {g : Gp 2 | (g : CantorSpace → ZMod 2) (fun _ ↦ 0) = 0} := by
  let ev : Gp 2 →+ ZMod 2 :=
    { toFun := fun g ↦ (g : CantorSpace → ZMod 2) (fun _ ↦ 0)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have _ : Finite (Gp 2 ⧸ ev.ker) :=
    Finite.of_equiv ev.range (QuotientAddGroup.quotientKerEquivRange ev).symm.toEquiv
  refine isBohrNbhd_gp_iff_exists_finiteIndex.mpr ⟨0, ev.ker, inferInstance, ?_⟩
  intro g hg
  rcases Set.mem_vadd_set.mp hg with ⟨h, hh, hhg⟩
  rw [← hhg, vadd_eq_add, zero_add]
  exact hh

/-- Negative piecewise-Bohr check on `p = 2`: the finite level $G_2^{(1)}$ is not piecewise Bohr
in `Gp 2`. -/
theorem not_isPiecewiseBohr_gpLevel_one_two :
    ¬ AddCommGroup.IsPiecewiseBohr (gpLevel 2 1 : Set (Gp 2)) := by
  intro hPW
  have hpos := hPW.folnerUpperBanachDensity_pos
  have hfin : (gpLevel 2 1 : Set (Gp 2)).Finite := finite_gpLevel 2 1
  have hzero := AddGroup.folnerUpperBanachDensity_eq_zero_of_finite (G := Gp 2) hfin
  linarith

/-- Negative piecewise-Bohr check on `p = 3`: the finite level $G_3^{(1)}$ is not piecewise Bohr
in `Gp 3`. -/
theorem not_isPiecewiseBohr_gpLevel_one_three :
    ¬ AddCommGroup.IsPiecewiseBohr (gpLevel 3 1 : Set (Gp 3)) := by
  intro hPW
  have hpos := hPW.folnerUpperBanachDensity_pos
  have hfin : (gpLevel 3 1 : Set (Gp 3)).Finite := finite_gpLevel 3 1
  have hzero := AddGroup.folnerUpperBanachDensity_eq_zero_of_finite (G := Gp 3) hfin
  linarith

/-- Negative Bohr-density check on `p = 2`: the kernel of evaluation at `0` is not dense in
`Bohr (Gp 2)`. -/
theorem not_dense_toBohr_evalZeroKer_two :
    ¬ Dense (Bohr.toBohr '' {g : Gp 2 | (g : CantorSpace → ZMod 2) (fun _ ↦ 0) = 0}) := by
  intro hdense
  let ev : Gp 2 →+ ZMod 2 :=
    { toFun := fun g ↦ (g : CantorSpace → ZMod 2) (fun _ ↦ 0)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have himg := (dense_toBohr_iff_forall_finite_addCommGroup_hom 2 _).mp hdense (ZMod 2) ev
  have hmem : ev (constOne 2) ∈ ev '' {g : Gp 2 | (g : CantorSpace → ZMod 2) (fun _ ↦ 0) = 0} := by
    rw [himg]
    exact Set.mem_range_self _
  rcases hmem with ⟨g, hg, hgev⟩
  have h1 : (1 : ZMod 2) = 0 := by
    simpa [ev, constOne_apply] using hgev.symm.trans hg
  exact one_ne_zero h1

/-- Cardinality check on `p = 2`: $|G_2^{(3)}| = 256$. -/
theorem card_gpLevelFolnerSeq_two_three : (gpLevelFolnerSeq 2 3).card = 256 := by
  rw [card_gpLevelFolnerSeq]
  norm_num

/-- Cardinality check on `p = 3`: $|G_3^{(2)}| = 81$. -/
theorem card_gpLevelFolnerSeq_three_two : (gpLevelFolnerSeq 3 2).card = 81 := by
  rw [card_gpLevelFolnerSeq]
  norm_num

/-- Negative piecewise-Bohr check on `p = 2` via Bohr-dense disjointness: `{0}` has difference
set `{0}` disjoint from $\bigcup_i V(i, i)$, hence is not piecewise Bohr. -/
theorem not_isPiecewiseBohr_singleton_zero_via_shiftedHammingBall_two :
    ¬ AddCommGroup.IsPiecewiseBohr ({0} : Set (Gp 2)) := by
  refine not_isPiecewiseBohr_of_disjoint_bohrDense
    dense_toBohr_iUnion_shiftedHammingBall_id_two ?_
  rw [Set.disjoint_left]
  intro x hxDiff hxUnion
  have hx0 : x = 0 := by simpa [Set.singleton_sub_singleton] using hxDiff
  subst hx0
  rcases Set.mem_iUnion.mp hxUnion with ⟨i, hi⟩
  rw [mem_shiftedHammingBall_iff] at hi
  have hpre : {ω : CantorSpace | ((0 : Gp 2) : CantorSpace → ZMod 2) ω ≠ 1} = Set.univ := by
    ext ω
    simp
  rw [hpre, cylContent_univ] at hi
  exact Nat.not_lt.mpr hi.2 Nat.lt_two_pow_self

end Papers.arxiv_1608_01014
