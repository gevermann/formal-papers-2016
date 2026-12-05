module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weng Kin Ho, Jean Goubault-Larrecq, Achim Jung, and Xiaoyong Xi, "The Ho-Zhao problem",
arXiv:1607.03286v2, https://arxiv.org/abs/1607.03286v2 (DOI: 10.23638/LMCS-14(1:7)2018).
Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Order Sobrification, Categorical Dual Adjunction, and $\Gamma$-Faithfulness

Formalization of Sections 1, 2.1, 2.2, and 2.3 of Ho, Goubault-Larrecq, Jung, and Xi, *The Ho-Zhao
problem* (`arXiv:1607.03286v2`, LMCS 14(1:7) 2018): lattice equivalence of topological spaces,
$\Gamma$-faithfulness of classes of posets, refutation of the Alghoussein--Ibrahim candidate pair
$(\Upsilon, \Psi)$, Scott-irreducible sets and strongly complete dcpos, the dual adjunction
$\Gamma \dashv \mathrm{irr}$ between $\mathbf{DCPO}$ and $\mathbf{coFrm}^{\mathrm{op}}$, the
concrete order sobrification monad $(\widehat{\,\cdot\,}, \eta, \mu)$, strong closedness of counit
images, and the equivalence $\widehat{D} \cong \widehat{E} \iff \Gamma(D) \cong \Gamma(E)$.

## Main declarations

- Lattice equivalence, $\Gamma$-faithfulness, and Alghoussein--Ibrahim (§1):
  `IsLatticeEquivalent`, `homeomorphClosedsOrderIso`, `isLatticeEquivalent_of_homeomorph`,
  `withScottHomeomorph`, `orderIsoOfWithScottHomeomorph`, `IsGammaFaithful`,
  `ClosedIntervalIccPsi`, `closedIntervalIccPsiOrderIsoIoc`,
  `isEmpty_closeds_withScott_unitInterval_orderIso_Ioc`,
  `isEmpty_closeds_withScott_unitInterval_orderIso_closedIntervalIccPsi`
- Irreducible sets and strong completeness (§2.1):
  `isIrreducible_withScott_of_directedOn`, `isClosed_and_directedOn_iff_exists_eq_Iic`,
  `IsStronglyCompleteDCPO`, `irredSup`, `isLUB_irredSup`, `IsStronglyCompleteDCPO.of_orderIso`,
  `IsStronglyClosed`, `isStronglyClosed_image_of_orderIso`
- Categorical setting and order sobrification monad (§2.2, Prop. 2.2 `\label{prop:union}`,
  Lem. 2.3 `\label{lem:strong}`):
  `ScottContinuousHom`, `DCPOCat`, `CoframeHom`, `CoframeCat`, `CoframeIrreducible`,
  `scottClosedsFunctor`, `coframeIrrFunctor`, `scottClosedsIrrAdjunction`, `OrderSobrification`,
  `OrderSobrification.orderIsoCoframeIrreducible`, `OrderSobrification.unit`,
  `OrderSobrification.map`, `OrderSobrification.counitCloseds`, `OrderSobrification.setBiUnion`,
  `OrderSobrification.isClosed_counitCloseds`, `OrderSobrification.isIrreducible_setBiUnion`,
  `OrderSobrification.isClosed_setBiUnion`, `OrderSobrification.instIsStronglyCompleteDCPO`,
  `OrderSobrification.isStronglyClosed_counitCloseds`, `OrderSobrification.join`,
  `OrderSobrification.subset_counitCloseds_setBiUnion`,
  `OrderSobrification.eq_counitCloseds_setBiUnion_of_isStronglyClosed`
- Order-isomorphism equivalence (§2.3, Prop. 2.4):
  `OrderSobrification.orderIsoOfClosedsOrderIso`, `OrderSobrification.closedsOrderIsoOfOrderIso`,
  `OrderSobrification.nonempty_orderIso_iff_closeds`
  (all under `namespace Papers.arxiv_1607_03286`, corresponding to
  `revision.tex` §§1, 2.1--2.3).
-/

@[expose] public section

universe u

open CategoryTheory Set Topology Order

namespace Papers.arxiv_1607_03286

/-! ### Section 1: Lattice equivalence, $\Gamma$-faithfulness, and Alghoussein--Ibrahim -/

/-- Two topological spaces `X` and `Y` are *lattice-equivalent* if their closed-set lattices
`TopologicalSpace.Closeds X` and `TopologicalSpace.Closeds Y` are order-isomorphic. -/
def IsLatticeEquivalent (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  Nonempty (TopologicalSpace.Closeds X ≃o TopologicalSpace.Closeds Y)

/-- Unfolding equation for `Papers.arxiv_1607_03286.IsLatticeEquivalent`. -/
theorem isLatticeEquivalent_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    IsLatticeEquivalent X Y =
      Nonempty (TopologicalSpace.Closeds X ≃o TopologicalSpace.Closeds Y) := rfl

@[simp, grind =]
theorem isLatticeEquivalent_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    IsLatticeEquivalent X Y ↔
      Nonempty (TopologicalSpace.Closeds X ≃o TopologicalSpace.Closeds Y) := Iff.rfl

/-- A homeomorphism `h : X ≃ₜ Y` induces an order isomorphism between the closed-set lattices
`TopologicalSpace.Closeds X` and `TopologicalSpace.Closeds Y` by direct image. -/
def homeomorphClosedsOrderIso {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) :
    TopologicalSpace.Closeds X ≃o TopologicalSpace.Closeds Y where
  toFun s := ⟨h '' s, h.isClosedMap s s.isClosed⟩
  invFun t := ⟨h.symm '' t, h.symm.isClosedMap t t.isClosed⟩
  left_inv s := TopologicalSpace.Closeds.ext (h.symm_image_image s)
  right_inv t := TopologicalSpace.Closeds.ext (h.image_symm_image t)
  map_rel_iff' := Set.image_subset_image_iff h.injective

@[simp] theorem homeomorphClosedsOrderIso_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (s : TopologicalSpace.Closeds X) :
    (homeomorphClosedsOrderIso h s : Set Y) = h '' s := rfl

@[simp] theorem homeomorphClosedsOrderIso_symm_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (t : TopologicalSpace.Closeds Y) :
    ((homeomorphClosedsOrderIso h).symm t : Set X) = h.symm '' t := rfl

/-- Homeomorphic topological spaces are lattice-equivalent. -/
theorem isLatticeEquivalent_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : IsLatticeEquivalent X Y := ⟨homeomorphClosedsOrderIso h⟩

private lemma isLUB_ofScott_image {P : Type*} [Preorder P] {S : Set (WithScott P)} {a : WithScott P}
    (ha : IsLUB S a) : IsLUB (WithScott.ofScott '' S) (WithScott.ofScott a) :=
  ⟨by rintro _ ⟨x, hx, rfl⟩; exact ha.1 hx,
   fun b hb ↦ @ha.2 (WithScott.toScott b) fun x hx ↦ hb (Set.mem_image_of_mem _ hx)⟩

private lemma continuous_withScott_of_scottContinuous {P Q : Type*} [Preorder P] [Preorder Q]
    {f : P → Q} (hf : ScottContinuous f) :
    Continuous (WithScott.toScott ∘ f ∘ WithScott.ofScott) := by
  have hsc : ScottContinuous (WithScott.toScott ∘ f ∘ WithScott.ofScott) := by
    intro D hne hdir a ha
    have hlub := hf (hne.image WithScott.ofScott) (directedOn_image.mpr hdir)
      (isLUB_ofScott_image ha)
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hlub.1 (Set.mem_image_of_mem f (Set.mem_image_of_mem WithScott.ofScott hx))
    · exact @hlub.2 (WithScott.ofScott b)
        (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hb ⟨x, hx, rfl⟩)
  rw [← scottContinuousOn_univ] at hsc
  exact (IsScott.scottContinuousOn_iff_continuous (D := univ) fun _ _ _ ↦ trivial).mp hsc

/-- An order isomorphism `e : P ≃o Q` between preorders induces a homeomorphism between their Scott
spaces `Topology.WithScott P` and `Topology.WithScott Q`. -/
def withScottHomeomorph {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    WithScott P ≃ₜ WithScott Q where
  toEquiv := WithScott.ofScott.trans (e.toEquiv.trans WithScott.toScott)
  continuous_toFun := by
    exact continuous_withScott_of_scottContinuous (f := e) fun _ _ _ a ha ↦
      e.isLUB_image.mpr (by rw [e.symm_apply_apply]; exact ha)
  continuous_invFun := by
    exact continuous_withScott_of_scottContinuous (f := e.symm) fun _ _ _ a ha ↦
      e.symm.isLUB_image.mpr (by rw [OrderIso.symm_symm, e.apply_symm_apply]; exact ha)

@[simp] theorem withScottHomeomorph_apply {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (x : WithScott P) :
    withScottHomeomorph e x = WithScott.toScott (e (WithScott.ofScott x)) := rfl

@[simp] theorem withScottHomeomorph_symm_apply {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (y : WithScott Q) :
    (withScottHomeomorph e).symm y =
      WithScott.toScott (e.symm (WithScott.ofScott y)) := rfl

/-- A homeomorphism between the Scott spaces `Topology.WithScott P` and `Topology.WithScott Q` of
two posets induces an order isomorphism `P ≃o Q` via specialization in the Scott topology. -/
def orderIsoOfWithScottHomeomorph {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (h : WithScott P ≃ₜ WithScott Q) : P ≃o Q where
  toEquiv := WithScott.toScott.trans (h.toEquiv.trans WithScott.ofScott)
  map_rel_iff' {x y} := by
    have hmono : Monotone h := IsScott.monotone_of_continuous (D := univ) h.continuous
    have hsymm : Monotone h.symm := IsScott.monotone_of_continuous (D := univ) h.continuous_symm
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ hmono hxy⟩
    have h1 : h (WithScott.toScott x) ≤ h (WithScott.toScott y) := hxy
    have h2 : h.symm (h (WithScott.toScott x)) ≤ h.symm (h (WithScott.toScott y)) := hsymm h1
    rw [h.symm_apply_apply, h.symm_apply_apply] at h2
    exact h2

@[simp] theorem orderIsoOfWithScottHomeomorph_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (h : WithScott P ≃ₜ WithScott Q) (x : P) :
    orderIsoOfWithScottHomeomorph h x = WithScott.ofScott (h (WithScott.toScott x)) := rfl

@[simp] theorem orderIsoOfWithScottHomeomorph_symm_apply {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] (h : WithScott P ≃ₜ WithScott Q) (y : Q) :
    (orderIsoOfWithScottHomeomorph h).symm y =
      WithScott.ofScott (h.symm (WithScott.toScott y)) := rfl

/-- A class `C` of posets is *$\Gamma$-faithful* if any two posets `P` and `Q` in `C` with
order-isomorphic Scott-closed set lattices are order-isomorphic. -/
def IsGammaFaithful (C : ∀ (P : Type u) [PartialOrder P], Prop) : Prop :=
  ∀ (P Q : Type u) [PartialOrder P] [PartialOrder Q], C P → C Q →
    Nonempty (TopologicalSpace.Closeds (WithScott P) ≃o TopologicalSpace.Closeds (WithScott Q)) →
    Nonempty (P ≃o Q)

/-- Unfolding equation for `Papers.arxiv_1607_03286.IsGammaFaithful`. -/
theorem isGammaFaithful_def (C : ∀ (P : Type u) [PartialOrder P], Prop) :
    IsGammaFaithful C = ∀ (P Q : Type u) [PartialOrder P] [PartialOrder Q], C P → C Q →
      Nonempty (TopologicalSpace.Closeds (WithScott P) ≃o TopologicalSpace.Closeds (WithScott Q)) →
      Nonempty (P ≃o Q) := rfl

@[simp, grind =]
theorem isGammaFaithful_iff {C : ∀ (P : Type u) [PartialOrder P], Prop} :
    IsGammaFaithful C ↔ ∀ (P Q : Type u) [PartialOrder P] [PartialOrder Q], C P → C Q →
      Nonempty (TopologicalSpace.Closeds (WithScott P) ≃o TopologicalSpace.Closeds (WithScott Q)) →
      Nonempty (P ≃o Q) := Iff.rfl

/-- The family $\Psi = \{[0, a] \mid 0 < a \le 1\}$ of compact real intervals, ordered by subset
inclusion via its subtype coercion. -/
def ClosedIntervalIccPsi : Set (Set ℝ) :=
  {S : Set ℝ | ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ S = Set.Icc 0 a}

/-- Unfolding equation for `Papers.arxiv_1607_03286.ClosedIntervalIccPsi`. -/
theorem closedIntervalIccPsi_def :
    ClosedIntervalIccPsi = {S : Set ℝ | ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ S = Set.Icc 0 a} := rfl

@[simp, grind =]
theorem mem_closedIntervalIccPsi_iff {S : Set ℝ} :
    S ∈ ClosedIntervalIccPsi ↔ ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ S = Set.Icc 0 a := Iff.rfl

/-- Order isomorphism $\Psi \cong (0, 1]$ between `Papers.arxiv_1607_03286.ClosedIntervalIccPsi`
(ordered by `⊆`) and `Set.Ioc (0 : ℝ) 1` (ordered by `≤`). -/
noncomputable def closedIntervalIccPsiOrderIsoIoc :
    ClosedIntervalIccPsi ≃o Set.Ioc (0 : ℝ) 1 where
  toFun S := ⟨sSup (S : Set ℝ), by
    obtain ⟨a, ha0, ha1, hS⟩ := S.2; rw [hS, csSup_Icc ha0.le]; exact ⟨ha0, ha1⟩⟩
  invFun x := ⟨Set.Icc 0 (x : ℝ), x.1, x.2.1, x.2.2, rfl⟩
  left_inv S := by obtain ⟨a, ha0, _, hS⟩ := S.2; ext1; dsimp only; rw [hS, csSup_Icc ha0.le]
  right_inv x := by ext1; exact csSup_Icc x.2.1.le
  map_rel_iff' {S₁ S₂} := by
    obtain ⟨a₁, ha₁, _, hS₁⟩ := S₁.2; obtain ⟨a₂, ha₂, _, hS₂⟩ := S₂.2
    change sSup (S₁ : Set ℝ) ≤ sSup (S₂ : Set ℝ) ↔ (S₁ : Set ℝ) ⊆ (S₂ : Set ℝ)
    rw [hS₁, hS₂, csSup_Icc ha₁.le, csSup_Icc ha₂.le]
    exact ⟨fun h ↦ Set.Icc_subset_Icc_right h, fun h ↦ (h ⟨ha₁.le, le_rfl⟩).2⟩

@[simp] theorem closedIntervalIccPsiOrderIsoIoc_apply (S : ClosedIntervalIccPsi) :
    (closedIntervalIccPsiOrderIsoIoc S : ℝ) = sSup (S : Set ℝ) := rfl

@[simp] theorem closedIntervalIccPsiOrderIsoIoc_symm_apply (x : Set.Ioc (0 : ℝ) 1) :
    (closedIntervalIccPsiOrderIsoIoc.symm x : Set ℝ) = Set.Icc 0 (x : ℝ) := rfl

/-- The half-open interval `(0, 1]` is directed-complete: every nonempty subset is bounded above by
`1` and has a positive supremum in `(0, 1]`. -/
scoped instance instIsDirectedCompleteIocZeroOne : IsDirectedComplete (Set.Ioc (0 : ℝ) 1) where
  exists_isLUB D hne _ := by
    obtain ⟨x₀, hx₀⟩ := hne
    have hDne : (Subtype.val '' D : Set ℝ).Nonempty := ⟨x₀.1, x₀, hx₀, rfl⟩
    have hDbdd : BddAbove (Subtype.val '' D : Set ℝ) := ⟨1, by rintro _ ⟨x, _, rfl⟩; exact x.2.2⟩
    refine ⟨⟨sSup (Subtype.val '' D : Set ℝ),
      lt_of_lt_of_le x₀.2.1 (le_csSup hDbdd ⟨x₀, hx₀, rfl⟩),
      csSup_le hDne (by rintro _ ⟨x, _, rfl⟩; exact x.2.2)⟩,
      fun x hx ↦ le_csSup hDbdd ⟨x, hx, rfl⟩,
      fun b hb ↦ csSup_le hDne (by rintro _ ⟨x, hx, rfl⟩; exact hb hx)⟩

/-- `Papers.arxiv_1607_03286.ClosedIntervalIccPsi` is directed-complete via its order isomorphism
with `(0, 1]`. -/
scoped instance instIsDirectedCompleteClosedIntervalIccPsi :
    IsDirectedComplete ClosedIntervalIccPsi :=
  IsDirectedComplete.of_orderIso closedIntervalIccPsiOrderIsoIoc.symm

/-- The Scott-closed set lattices of $\Upsilon = [0, 1]$ and $(0, 1]$ are not order-isomorphic:
$\{0\}$ is an atom in $\Gamma([0, 1])$, whereas $\Gamma((0, 1])$ is atomless. -/
theorem isEmpty_closeds_withScott_unitInterval_orderIso_Ioc :
    IsEmpty (TopologicalSpace.Closeds (WithScott unitInterval) ≃o
      TopologicalSpace.Closeds (WithScott (Set.Ioc (0 : ℝ) 1))) := by
  refine ⟨fun e ↦ ?_⟩
  let z0 : WithScott unitInterval := WithScott.toScott 0
  let s0 : TopologicalSpace.Closeds (WithScott unitInterval) := ⟨Set.Iic z0, isClosed_Iic⟩
  have hs0_atom : IsAtom s0 := by
    refine ⟨fun hbot ↦ ?_, fun t hlt ↦ ?_⟩
    · have hmem : z0 ∈ (s0 : Set (WithScott unitInterval)) := le_rfl
      rw [hbot] at hmem; exact hmem
    · ext x
      simp only [TopologicalSpace.Closeds.coe_bot, mem_empty_iff_false, iff_false]
      intro hxt
      have hx0 : WithScott.ofScott x ≤ (0 : unitInterval) := hlt.le hxt
      have hxeq : x = z0 := WithScott.ofScott_inj.mp (le_antisymm hx0 unitInterval.nonneg')
      apply hlt.ne; ext y
      refine ⟨fun hyt ↦ hlt.le hyt, fun hys0 ↦ ?_⟩
      have hy0 : WithScott.ofScott y ≤ (0 : unitInterval) := hys0
      have hyeq : y = z0 := WithScott.ofScott_inj.mp (le_antisymm hy0 unitInterval.nonneg')
      rw [hyeq, ← hxeq]
      exact hxt
  have hatom : IsAtom (e s0) := (OrderIso.isAtom_iff e s0).mpr hs0_atom
  obtain ⟨x, hx⟩ := TopologicalSpace.Closeds.coe_nonempty.mpr hatom.1
  let xsub : Set.Ioc (0 : ℝ) 1 := WithScott.ofScott x
  have hxv0 : 0 < xsub.val := xsub.2.1
  have hxv1 : xsub.val ≤ 1 := xsub.2.2
  let ysub : Set.Ioc (0 : ℝ) 1 := ⟨xsub.val / 2, by linarith, by linarith⟩
  let y : WithScott (Set.Ioc (0 : ℝ) 1) := WithScott.toScott ysub
  let u : TopologicalSpace.Closeds (WithScott (Set.Ioc (0 : ℝ) 1)) := ⟨Set.Iic y, isClosed_Iic⟩
  have hyx : y ≤ x := Subtype.mk_le_mk.mpr (show xsub.val / 2 ≤ xsub.val by linarith)
  have hlow : IsLowerSet (e s0 : Set (WithScott (Set.Ioc (0 : ℝ) 1))) :=
    IsScott.isLowerSet_of_isClosed (e s0).isClosed
  have hule : u ≤ e s0 := hlow.Iic_subset (hlow hyx hx)
  have hune : u ≠ e s0 := by
    intro heq
    have hxu : x ∈ u := heq.symm ▸ hx
    have hle : xsub ≤ ysub := hxu
    have hle' : xsub.val ≤ xsub.val / 2 := Subtype.mk_le_mk.mp hle
    linarith
  have hubot : u ≠ ⊥ := by
    intro hbot
    have hyu : y ∈ (u : Set (WithScott (Set.Ioc (0 : ℝ) 1))) := le_rfl
    rw [hbot] at hyu; exact hyu
  exact hubot (hatom.2 u (lt_of_le_of_ne hule hune))

/-- Refutation of the Alghoussein--Ibrahim claim: the Scott-closed set lattices of $\Upsilon =
[0, 1]$ and $\Psi = \{[0, a] \mid 0 < a \le 1\}$ are not order-isomorphic. -/
theorem isEmpty_closeds_withScott_unitInterval_orderIso_closedIntervalIccPsi :
    IsEmpty (TopologicalSpace.Closeds (WithScott unitInterval) ≃o
      TopologicalSpace.Closeds (WithScott ClosedIntervalIccPsi)) :=
  ⟨fun e ↦ isEmpty_closeds_withScott_unitInterval_orderIso_Ioc.false
    (e.trans (homeomorphClosedsOrderIso (withScottHomeomorph closedIntervalIccPsiOrderIsoIoc)))⟩

/-! ### Section 2.1: Irreducible sets and strongly complete dcpos -/

/-- Every nonempty upward-directed subset of `Topology.WithScott D` is irreducible. -/
theorem isIrreducible_withScott_of_directedOn {D : Type*} [Preorder D]
    {S : Set (WithScott D)} (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    IsIrreducible S := by
  refine ⟨hne, fun U V hU hV ⟨x, hxS, hxU⟩ ⟨y, hyS, hyV⟩ ↦ ?_⟩
  obtain ⟨z, hzS, hxz, hyz⟩ := hdir x hxS y hyS
  exact ⟨z, hzS, IsScott.isUpperSet_of_isOpen (D := univ) hU hxz hxU,
    IsScott.isUpperSet_of_isOpen (D := univ) hV hyz hyV⟩

/-- In a directed-complete partial order equipped with the Scott topology, a subset is closed,
nonempty, and upward-directed if and only if it is a principal ideal `Set.Iic x`. -/
theorem isClosed_and_directedOn_iff_exists_eq_Iic {D : Type*} [PartialOrder D]
    [IsDirectedComplete D] {A : Set (WithScott D)} :
    (IsClosed A ∧ A.Nonempty ∧ DirectedOn (· ≤ ·) A) ↔ ∃ x : WithScott D, A = Set.Iic x := by
  refine ⟨fun ⟨hcl, hne, hdir⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸
    ⟨isClosed_Iic, ⟨x, le_rfl⟩, fun _ ha _ hb ↦ ⟨x, le_rfl, ha, hb⟩⟩⟩
  have hlub := isLUB_directedSup (P := WithScott D) hne hdir
  have hxA := IsScott.dirSupClosed_of_isClosed hcl Subset.rfl hne hdir hlub
  exact ⟨_, Subset.antisymm (fun _ ha ↦ hlub.1 ha)
    ((IsScott.isLowerSet_of_isClosed hcl).Iic_subset hxA)⟩

/-- A directed-complete partial order `D` is *strongly complete* (an *scpo*) if every
Scott-irreducible subset `A` of `Topology.WithScott D` admits a least upper bound in `D`. -/
class IsStronglyCompleteDCPO (D : Type*) [PartialOrder D] : Prop extends IsDirectedComplete D where
  /-- Every Scott-irreducible subset has a least upper bound in `D`. -/
  exists_isLUB_of_isIrreducible :
    ∀ ⦃A : Set (WithScott D)⦄, IsIrreducible A → ∃ u : D, IsLUB (WithScott.ofScott '' A) u

@[simp, grind =]
theorem isStronglyCompleteDCPO_iff {D : Type*} [PartialOrder D] :
    IsStronglyCompleteDCPO D ↔
      ∀ ⦃A : Set (WithScott D)⦄, IsIrreducible A → ∃ u : D, IsLUB (WithScott.ofScott '' A) u := by
  refine ⟨fun h ↦ h.exists_isLUB_of_isIrreducible, fun h ↦ ?_⟩
  have hdc : IsDirectedComplete D := isDirectedComplete_iff.mpr fun S hne hdir ↦ by
    obtain ⟨u, hu⟩ := h (isIrreducible_withScott_of_directedOn
      (hne.image WithScott.toScott) (directedOn_image.mpr hdir))
    have himg : WithScott.ofScott '' (WithScott.toScott '' S) = S := by ext x; simp
    exact ⟨u, himg ▸ hu⟩
  exact @IsStronglyCompleteDCPO.mk D _ hdc h

/-- The supremum in `D` of a Scott-irreducible subset `A : Set (Topology.WithScott D)` of a
strongly complete dcpo. -/
noncomputable def irredSup {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D]
    (A : Set (WithScott D)) (hA : IsIrreducible A) : D :=
  (IsStronglyCompleteDCPO.exists_isLUB_of_isIrreducible hA).choose

/-- `Papers.arxiv_1607_03286.irredSup A hA` is the least upper bound of `Topology.WithScott.ofScott
'' A` in `D`. -/
theorem isLUB_irredSup {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D]
    {A : Set (WithScott D)} (hA : IsIrreducible A) :
    IsLUB (WithScott.ofScott '' A) (irredSup A hA) :=
  (IsStronglyCompleteDCPO.exists_isLUB_of_isIrreducible hA).choose_spec

private lemma image_ofScott_withScottHomeomorph_symm {D E : Type*} [Preorder D] [Preorder E]
    (e : D ≃o E) (A : Set (WithScott E)) :
    e '' (WithScott.ofScott '' ((withScottHomeomorph e).symm '' A)) =
      WithScott.ofScott '' A := by
  ext y; constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, ha, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨e.symm (WithScott.ofScott a),
      ⟨(withScottHomeomorph e).symm a, ⟨a, ha, rfl⟩, rfl⟩, e.apply_symm_apply _⟩

/-- Strong dcpo completeness transfers along an order isomorphism. -/
theorem IsStronglyCompleteDCPO.of_orderIso {D E : Type*} [PartialOrder D] [PartialOrder E]
    [IsStronglyCompleteDCPO D] (e : D ≃o E) : IsStronglyCompleteDCPO E := by
  rw [isStronglyCompleteDCPO_iff]
  intro A hA
  let h := (withScottHomeomorph e).symm
  have hA' : IsIrreducible (h '' A) := hA.image h h.continuous.continuousOn
  refine ⟨e (irredSup (h '' A) hA'), ?_⟩
  rw [← image_ofScott_withScottHomeomorph_symm e A]
  exact e.isLUB_image.mpr (by rw [e.symm_apply_apply]; exact isLUB_irredSup hA')

/-- A subset `B` of a strongly complete dcpo `D` is *strongly closed* if it is closed under suprema
of Scott-irreducible subsets contained in `B`. -/
def IsStronglyClosed {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D] (B : Set D) : Prop :=
  ∀ ⦃A : Set (WithScott D)⦄ (hA : IsIrreducible A),
    WithScott.ofScott '' A ⊆ B → irredSup A hA ∈ B

/-- Unfolding equation for `Papers.arxiv_1607_03286.IsStronglyClosed`. -/
theorem isStronglyClosed_def {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D] (B : Set D) :
    IsStronglyClosed B = ∀ ⦃A : Set (WithScott D)⦄ (hA : IsIrreducible A),
      WithScott.ofScott '' A ⊆ B → irredSup A hA ∈ B := rfl

@[simp, grind =]
theorem isStronglyClosed_iff {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D] {B : Set D} :
    IsStronglyClosed B ↔ ∀ ⦃A : Set (WithScott D)⦄ (hA : IsIrreducible A),
      WithScott.ofScott '' A ⊆ B → irredSup A hA ∈ B := Iff.rfl

/-- An order isomorphism between strongly complete dcpos preserves strongly closed subsets. -/
theorem isStronglyClosed_image_of_orderIso {D E : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D]
    [PartialOrder E] [IsStronglyCompleteDCPO E] (e : D ≃o E) {B : Set D}
    (hB : IsStronglyClosed B) : IsStronglyClosed (e '' B) := by
  rw [isStronglyClosed_iff]
  intro A hA hsub
  let h := (withScottHomeomorph e).symm
  have hA' : IsIrreducible (h '' A) := hA.image h h.continuous.continuousOn
  have hsub' : WithScott.ofScott '' (h '' A) ⊆ B := by
    rintro _ ⟨_, ⟨y, hyA, rfl⟩, rfl⟩
    obtain ⟨d, hdB, hdy⟩ := hsub ⟨y, hyA, rfl⟩
    have heq : e.symm (WithScott.ofScott y) = d := by rw [← hdy, e.symm_apply_apply]
    exact heq ▸ hdB
  have hlub : IsLUB (WithScott.ofScott '' A) (e (irredSup (h '' A) hA')) := by
    rw [← image_ofScott_withScottHomeomorph_symm e A]
    exact e.isLUB_image.mpr (by rw [e.symm_apply_apply]; exact isLUB_irredSup hA')
  exact ((isLUB_irredSup hA).unique hlub) ▸ ⟨irredSup (h '' A) hA', hB hA' hsub', rfl⟩

/-! ### Section 2.2: Categorical setting ($\mathbf{DCPO}$, $\mathbf{coFrm}$, adjunction) -/

/-- Bundled Scott-continuous morphisms between preorders `P` and `Q`. -/
structure ScottContinuousHom (P Q : Type*) [Preorder P] [Preorder Q] where
  /-- The underlying function. -/
  toFun : P → Q
  /-- Preservation of least upper bounds of nonempty upward-directed subsets. -/
  scottContinuous' : ScottContinuous toFun

namespace ScottContinuousHom

/-- Identity Scott-continuous morphism on a preorder `α`. -/
protected def id (α : Type*) [Preorder α] : ScottContinuousHom α α where
  toFun := _root_.id
  scottContinuous' _ _ _ _ ha := by simpa using ha

section Preorder

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- `FunLike` coercion for `Papers.arxiv_1607_03286.ScottContinuousHom`. -/
instance instFunLike : FunLike (ScottContinuousHom P Q) P Q where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every `Papers.arxiv_1607_03286.ScottContinuousHom` is Scott-continuous. -/
theorem scottContinuous (f : ScottContinuousHom P Q) : ScottContinuous f := f.scottContinuous'

/-- Every `Papers.arxiv_1607_03286.ScottContinuousHom` is monotone. -/
theorem monotone (f : ScottContinuousHom P Q) : Monotone f := f.scottContinuous.monotone

@[ext] theorem ext {f g : ScottContinuousHom P Q} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_mk (f : P → Q) (hf : ScottContinuous f) : ⇑(mk f hf) = f := rfl

@[simp] theorem coe_id : ⇑(ScottContinuousHom.id P) = _root_.id := rfl

/-- Composition of Scott-continuous morphisms. -/
def comp (g : ScottContinuousHom Q R) (f : ScottContinuousHom P Q) : ScottContinuousHom P R where
  toFun := g ∘ f
  scottContinuous' D hne hdir a ha := by
    rw [Set.image_comp]
    exact g.scottContinuous (hne.image f) (directedOn_image.mpr (hdir.mono f.monotone))
      (f.scottContinuous hne hdir ha)

@[simp] theorem comp_apply (g : ScottContinuousHom Q R) (f : ScottContinuousHom P Q) (x : P) :
    g.comp f x = g (f x) := rfl

/-- Every `Papers.arxiv_1607_03286.ScottContinuousHom` induces a continuous map between Scott
spaces. -/
theorem continuous_withScott (f : ScottContinuousHom P Q) :
    Continuous (WithScott.toScott ∘ f ∘ WithScott.ofScott) :=
  continuous_withScott_of_scottContinuous f.scottContinuous

end Preorder

end ScottContinuousHom

/-- The bundled category $\mathbf{DCPO}$ of directed-complete partial orders and Scott-continuous
maps. -/
structure DCPOCat : Type (u + 1) where
  /-- Bundle a directed-complete partial order into `Papers.arxiv_1607_03286.DCPOCat`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The partial-order structure on `carrier`. -/
  [instPartialOrder : PartialOrder carrier]
  /-- The directed-completeness structure on `carrier`. -/
  [instIsDirectedComplete : IsDirectedComplete carrier]

attribute [scoped instance] DCPOCat.instPartialOrder DCPOCat.instIsDirectedComplete

namespace DCPOCat

/-- Coercion from an object of `Papers.arxiv_1607_03286.DCPOCat` to its underlying type. -/
instance instCoeSort : CoeSort DCPOCat.{u} (Type u) := ⟨DCPOCat.carrier⟩

/-- Morphisms in `Papers.arxiv_1607_03286.DCPOCat`, wrapping
`Papers.arxiv_1607_03286.ScottContinuousHom`. -/
@[ext]
structure Hom (X Y : DCPOCat.{u}) where
  /-- Bundle a `ScottContinuousHom` into `Papers.arxiv_1607_03286.DCPOCat.Hom`. -/
  ofHom ::
  /-- The underlying `Papers.arxiv_1607_03286.ScottContinuousHom`. -/
  hom : ScottContinuousHom X Y

/-- Large category structure on `Papers.arxiv_1607_03286.DCPOCat`. -/
instance instLargeCategory : CategoryTheory.LargeCategory DCPOCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨ScottContinuousHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

/-- Bundle a `ScottContinuousHom` as a morphism `of X ⟶ of Y` in `Papers.arxiv_1607_03286.DCPOCat`.
-/
abbrev ofHom {X Y : Type u} [PartialOrder X] [IsDirectedComplete X]
    [PartialOrder Y] [IsDirectedComplete Y] (f : ScottContinuousHom X Y) : of X ⟶ of Y :=
  Hom.ofHom f

@[simp] theorem hom_id (X : DCPOCat.{u}) : (𝟙 X : X ⟶ X).hom = ScottContinuousHom.id X := rfl

@[simp] theorem hom_comp {X Y Z : DCPOCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[ext] theorem hom_ext {X Y : DCPOCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f.hom x = g.hom x) :
    f = g := Hom.ext (ScottContinuousHom.ext h)

end DCPOCat

/-- Bundled coframe homomorphisms between coframes `L` and `M`: maps preserving finite joins (`⊥`
and binary `⊔`) and arbitrary meets (`sInf`, hence also `⊤ = sInf ∅` and binary `⊓`). -/
structure CoframeHom (L M : Type*) [Coframe L] [Coframe M] extends SupBotHom L M where
  /-- Preservation of arbitrary infima. -/
  map_sInf' : ∀ s : Set L, toFun (sInf s) = sInf (toFun '' s)

namespace CoframeHom

/-- Identity coframe homomorphism on a coframe `α`. -/
protected def id (α : Type*) [Coframe α] : CoframeHom α α where
  toSupBotHom := SupBotHom.id α
  map_sInf' s := by simp

section Coframe

variable {L M N : Type*} [Coframe L] [Coframe M] [Coframe N]

/-- `FunLike` coercion for `Papers.arxiv_1607_03286.CoframeHom`. -/
instance instFunLike : FunLike (CoframeHom L M) L M where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f1 _ => cases g with | mk g1 _ => congr; exact DFunLike.coe_injective h

@[ext] theorem ext {f g : CoframeHom L M} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem coe_mk (f : SupBotHom L M) (hf : ∀ s : Set L, f (sInf s) = sInf (f '' s)) :
    ⇑(mk f hf) = f := rfl

/-- Every coframe homomorphism preserves arbitrary infima `sInf`. -/
@[simp] theorem map_sInf (h : CoframeHom L M) (s : Set L) : h (sInf s) = sInf (h '' s) :=
  h.map_sInf' s

/-- Every coframe homomorphism preserves `⊤`. -/
@[simp] theorem map_top (h : CoframeHom L M) : h ⊤ = ⊤ := by
  rw [← sInf_empty, h.map_sInf, Set.image_empty, sInf_empty]

/-- Every coframe homomorphism preserves binary joins `⊔`. -/
@[simp] theorem map_sup (h : CoframeHom L M) (a b : L) : h (a ⊔ b) = h a ⊔ h b := h.map_sup' a b

/-- Every coframe homomorphism preserves `⊥`. -/
@[simp] theorem map_bot (h : CoframeHom L M) : h ⊥ = ⊥ := h.map_bot'

/-- Every coframe homomorphism is monotone. -/
theorem monotone (h : CoframeHom L M) : Monotone h := by
  intro a b hab
  exact sup_eq_right.mp ((h.map_sup a b).symm.trans (congrArg h (sup_eq_right.mpr hab)))

@[simp] theorem coe_id : ⇑(CoframeHom.id L) = _root_.id := rfl

/-- Composition of coframe homomorphisms. -/
def comp (g : CoframeHom M N) (f : CoframeHom L M) : CoframeHom L N where
  toSupBotHom := g.toSupBotHom.comp f.toSupBotHom
  map_sInf' s := by
    change g (f (sInf s)) = sInf ((g ∘ f) '' s); rw [Set.image_comp, f.map_sInf, g.map_sInf]

@[simp] theorem comp_apply (g : CoframeHom M N) (f : CoframeHom L M) (x : L) :
    g.comp f x = g (f x) := rfl

/-- The Galois lower adjoint $\mathrm{irr}(h)(a) = \bigwedge \{x \in L \mid a \le h(x)\}$ of a
coframe homomorphism `h : L → M`. -/
def lowerAdjoint (h : CoframeHom L M) (a : M) : L := sInf {x : L | a ≤ h x}

/-- Unfolding equation for `Papers.arxiv_1607_03286.CoframeHom.lowerAdjoint`. -/
theorem lowerAdjoint_def (h : CoframeHom L M) (a : M) :
    h.lowerAdjoint a = sInf {x : L | a ≤ h x} := rfl

/-- `h.lowerAdjoint` is the Galois lower adjoint of `h : CoframeHom L M`. -/
theorem gc_lowerAdjoint (h : CoframeHom L M) : GaloisConnection h.lowerAdjoint h := by
  intro a x
  refine ⟨fun hle ↦ ?_, fun hle ↦ sInf_le hle⟩
  have h1 : h (sInf {y : L | a ≤ h y}) ≤ h x := h.monotone hle
  rw [h.map_sInf] at h1
  exact le_trans (le_sInf (by rintro _ ⟨y, hy, rfl⟩; exact hy)) h1

@[simp] theorem lowerAdjoint_id (a : L) : (CoframeHom.id L).lowerAdjoint a = a :=
  le_antisymm (sInf_le le_rfl) (le_sInf fun _ hx ↦ hx)

theorem lowerAdjoint_comp (g : CoframeHom M N) (f : CoframeHom L M) :
    (g.comp f).lowerAdjoint = f.lowerAdjoint ∘ g.lowerAdjoint := by
  funext a
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Function.comp_apply, (g.comp f).gc_lowerAdjoint, comp_apply, f.gc_lowerAdjoint,
    g.gc_lowerAdjoint]

end Coframe

end CoframeHom

/-- The bundled category $\mathbf{coFrm}$ of coframes and coframe homomorphisms. -/
structure CoframeCat : Type (u + 1) where
  /-- Bundle a coframe into `Papers.arxiv_1607_03286.CoframeCat`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The coframe structure on `carrier`. -/
  [instCoframe : Coframe carrier]

attribute [scoped instance] CoframeCat.instCoframe

namespace CoframeCat

/-- Coercion from an object of `Papers.arxiv_1607_03286.CoframeCat` to its underlying type. -/
instance instCoeSort : CoeSort CoframeCat.{u} (Type u) := ⟨CoframeCat.carrier⟩

/-- Morphisms in `Papers.arxiv_1607_03286.CoframeCat`, wrapping
`Papers.arxiv_1607_03286.CoframeHom`. -/
@[ext]
structure Hom (X Y : CoframeCat.{u}) where
  /-- Bundle a `CoframeHom` into `Papers.arxiv_1607_03286.CoframeCat.Hom`. -/
  ofHom ::
  /-- The underlying `Papers.arxiv_1607_03286.CoframeHom`. -/
  hom : CoframeHom X Y

/-- Large category structure on `Papers.arxiv_1607_03286.CoframeCat`. -/
instance instLargeCategory : CategoryTheory.LargeCategory CoframeCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨CoframeHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

/-- Bundle a `CoframeHom` as a morphism `of X ⟶ of Y` in `Papers.arxiv_1607_03286.CoframeCat`. -/
abbrev ofHom {X Y : Type u} [Coframe X] [Coframe Y] (f : CoframeHom X Y) : of X ⟶ of Y :=
  Hom.ofHom f

@[simp] theorem hom_id (X : CoframeCat.{u}) : (𝟙 X : X ⟶ X).hom = CoframeHom.id X := rfl

@[simp] theorem hom_comp {X Y Z : CoframeCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[ext] theorem hom_ext {X Y : CoframeCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f.hom x = g.hom x) :
    f = g := Hom.ext (CoframeHom.ext h)

end CoframeCat

/-- The poset $\mathrm{irr}(L)$ of (coprime) irreducible elements of a coframe `L`: nonzero elements
`a ≠ ⊥` satisfying `a ≤ b ⊔ c → a ≤ b ∨ a ≤ c`, ordered by the inherited order of `L`. -/
@[ext]
structure CoframeIrreducible (L : Type*) [Coframe L] where
  /-- The underlying element of `L`. -/
  val : L
  /-- Non-bottomness (`val ≠ ⊥`). -/
  ne_bot' : val ≠ ⊥
  /-- Join-primality (`val ≤ b ⊔ c → val ≤ b ∨ val ≤ c`). -/
  le_or_le_of_le_sup' : ∀ ⦃b c : L⦄, val ≤ b ⊔ c → val ≤ b ∨ val ≤ c

namespace CoframeIrreducible

variable {L M N : Type*} [Coframe L] [Coframe M] [Coframe N]

/-- Coercion from `Papers.arxiv_1607_03286.CoframeIrreducible L` to `L`. -/
instance instCoeOut : CoeOut (CoframeIrreducible L) L := ⟨CoframeIrreducible.val⟩

@[simp] theorem coe_mk (a : L) (h1 : a ≠ ⊥) (h2 : ∀ ⦃b c : L⦄, a ≤ b ⊔ c → a ≤ b ∨ a ≤ c) :
    ((mk a h1 h2 : CoframeIrreducible L) : L) = a := rfl

/-- Every element of `Papers.arxiv_1607_03286.CoframeIrreducible L` is strictly above `⊥`. -/
theorem ne_bot (a : CoframeIrreducible L) : (a : L) ≠ ⊥ := a.ne_bot'

/-- Join-primality of an element of `Papers.arxiv_1607_03286.CoframeIrreducible L`. -/
theorem le_or_le_of_le_sup (a : CoframeIrreducible L) {b c : L} (h : (a : L) ≤ b ⊔ c) :
    (a : L) ≤ b ∨ (a : L) ≤ c := a.le_or_le_of_le_sup' h

/-- Partial order on `Papers.arxiv_1607_03286.CoframeIrreducible L` inherited from `L`. -/
instance instPartialOrder : PartialOrder (CoframeIrreducible L) :=
  PartialOrder.lift CoframeIrreducible.val fun _ _ ↦ CoframeIrreducible.ext

@[simp] theorem coe_le_coe {a b : CoframeIrreducible L} : (a : L) ≤ (b : L) ↔ a ≤ b := Iff.rfl

private lemma isIrred_sSup {S : Set (CoframeIrreducible L)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) :
    sSup (CoframeIrreducible.val '' S) ≠ ⊥ ∧
      ∀ ⦃b c : L⦄, sSup (CoframeIrreducible.val '' S) ≤ b ⊔ c →
        sSup (CoframeIrreducible.val '' S) ≤ b ∨ sSup (CoframeIrreducible.val '' S) ≤ c := by
  obtain ⟨a₀, ha₀⟩ := hne
  refine ⟨fun hbot ↦ a₀.ne_bot <| le_bot_iff.mp <|
    hbot ▸ le_sSup (Set.mem_image_of_mem CoframeIrreducible.val ha₀), fun b c hubc ↦ ?_⟩
  by_contra! hnot; rcases hnot with ⟨hnb, hnc⟩
  have hex1 : ∃ a₁ ∈ S, ¬ (a₁ : L) ≤ b := by
    by_contra! hall; exact hnb (sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact hall a ha))
  have hex2 : ∃ a₂ ∈ S, ¬ (a₂ : L) ≤ c := by
    by_contra! hall; exact hnc (sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact hall a ha))
  obtain ⟨a₁, ha₁, hn₁⟩ := hex1; obtain ⟨a₂, ha₂, hn₂⟩ := hex2
  obtain ⟨a₃, ha₃, h₁₃, h₂₃⟩ := hdir a₁ ha₁ a₂ ha₂
  rcases a₃.le_or_le_of_le_sup
      ((le_sSup (Set.mem_image_of_mem CoframeIrreducible.val ha₃)).trans hubc) with h₃b | h₃c
  · exact hn₁ (le_trans h₁₃ h₃b)
  · exact hn₂ (le_trans h₂₃ h₃c)

/-- `Papers.arxiv_1607_03286.CoframeIrreducible L` is a directed-complete partial order, with
directed suprema computed directly in `L`. -/
instance instIsDirectedComplete : IsDirectedComplete (CoframeIrreducible L) where
  exists_isLUB S hne hdir :=
    let h := isIrred_sSup hne hdir
    ⟨⟨sSup (CoframeIrreducible.val '' S), h.1, h.2⟩,
      fun _ ha ↦ le_sSup (Set.mem_image_of_mem CoframeIrreducible.val ha),
      fun _ hb ↦ sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact hb ha)⟩

private lemma coe_eq_sSup_of_directedOn_isLUB {S : Set (CoframeIrreducible L)}
    (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) {w : CoframeIrreducible L}
    (hw : IsLUB S w) : (w : L) = sSup (CoframeIrreducible.val '' S) := by
  have h := isIrred_sSup hne hdir
  let u : CoframeIrreducible L := ⟨sSup (CoframeIrreducible.val '' S), h.1, h.2⟩
  have hu : IsLUB S u :=
    ⟨fun _ ha ↦ le_sSup (Set.mem_image_of_mem CoframeIrreducible.val ha),
      fun _ hb ↦ sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact hb ha)⟩
  exact congrArg CoframeIrreducible.val (hw.unique hu)

/-- Contravariant functorial action of a `CoframeHom` `h : L → M` on irreducible elements via its
Galois lower adjoint `h.lowerAdjoint`. -/
def map (h : CoframeHom L M) :
    ScottContinuousHom (CoframeIrreducible M) (CoframeIrreducible L) where
  toFun a :=
    { val := h.lowerAdjoint a
      ne_bot' := by
        intro hbot; apply a.ne_bot; rw [← le_bot_iff, ← h.map_bot]
        exact (h.gc_lowerAdjoint _ _).mp (le_of_eq hbot)
      le_or_le_of_le_sup' := by
        intro b c hbc
        have habc : (a : M) ≤ h b ⊔ h c := by
          rw [← h.map_sup]; exact (h.gc_lowerAdjoint _ _).mp hbc
        exact (a.le_or_le_of_le_sup habc).imp
          (h.gc_lowerAdjoint _ _).mpr (h.gc_lowerAdjoint _ _).mpr }
  scottContinuous' := by
    intro S hne hdir w hw
    have hcoe : (w : M) = sSup (CoframeIrreducible.val '' S) :=
      coe_eq_sSup_of_directedOn_isLUB hne hdir hw
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨a, ha, rfl⟩; exact h.gc_lowerAdjoint.monotone_l (hw.1 ha)
    · change h.lowerAdjoint (w : M) ≤ (b : L)
      rw [hcoe, h.gc_lowerAdjoint.l_sSup]
      refine iSup₂_le ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hb (Set.mem_image_of_mem _ hy)

@[simp] theorem coe_map_apply (h : CoframeHom L M) (a : CoframeIrreducible M) :
    ((map h a : CoframeIrreducible L) : L) = h.lowerAdjoint a := rfl

@[simp] theorem map_id : map (CoframeHom.id L) = ScottContinuousHom.id (CoframeIrreducible L) := by
  ext a; exact CoframeHom.lowerAdjoint_id (a : L)

theorem map_comp (g : CoframeHom M N) (f : CoframeHom L M) :
    map (g.comp f) = (map f).comp (map g) := by
  ext a; exact congrFun (CoframeHom.lowerAdjoint_comp g f) (a : N)

end CoframeIrreducible

/-- Preimage of Scott-closed sets along a `ScottContinuousHom` as a `CoframeHom`. -/
def ScottContinuousHom.closedsPreimage {P Q : Type*} [Preorder P] [Preorder Q]
    (f : ScottContinuousHom P Q) :
    CoframeHom (TopologicalSpace.Closeds (WithScott Q))
      (TopologicalSpace.Closeds (WithScott P)) where
  toFun B := B.preimage f.continuous_withScott
  map_sup' _ _ := rfl
  map_bot' := rfl
  map_sInf' S := by ext x; simp

/-- The functor $\Gamma : \mathbf{DCPO} \to \mathbf{coFrm}^{\mathrm{op}}$ sending a dcpo to its
coframe of Scott-closed subsets and a Scott-continuous map to closed-set preimage. -/
def scottClosedsFunctor : DCPOCat.{u} ⥤ (CoframeCat.{u})ᵒᵖ where
  obj D := Opposite.op (CoframeCat.of (TopologicalSpace.Closeds (WithScott D)))
  map f := Opposite.op (CoframeCat.ofHom f.hom.closedsPreimage)
  map_id _ := by apply Opposite.unop_injective; ext B x; rfl
  map_comp _ _ := by apply Opposite.unop_injective; ext B x; rfl

/-- The functor $\mathrm{irr} : \mathbf{coFrm}^{\mathrm{op}} \to \mathbf{DCPO}$ sending a coframe to
its dcpo of irreducible elements and a coframe homomorphism to its Galois lower adjoint. -/
def coframeIrrFunctor : (CoframeCat.{u})ᵒᵖ ⥤ DCPOCat.{u} where
  obj L := DCPOCat.of (CoframeIrreducible (Opposite.unop L).carrier)
  map φ := DCPOCat.ofHom (CoframeIrreducible.map φ.unop.hom)
  map_id L := by ext a; exact CoframeHom.lowerAdjoint_id (a : (Opposite.unop L).carrier)
  map_comp φ₁ φ₂ := by
    ext a; exact congrFun (CoframeHom.lowerAdjoint_comp φ₁.unop.hom φ₂.unop.hom) a

/-- Unit component $x \mapsto \mathrm{Iic}(\mathrm{toScott}\ x)$ of the dual adjunction
$\Gamma \dashv \mathrm{irr}$ on a partial order `D`. -/
def scottClosedsIrrUnitHom (D : Type u) [PartialOrder D] :
    ScottContinuousHom D (CoframeIrreducible (TopologicalSpace.Closeds (WithScott D))) where
  toFun x :=
    { val := ⟨Set.Iic (WithScott.toScott x), isClosed_Iic⟩
      ne_bot' := by exact TopologicalSpace.Closeds.coe_nonempty.mp ⟨WithScott.toScott x, le_rfl⟩
      le_or_le_of_le_sup' := by
        intro B C hBC
        rcases hBC (le_rfl : WithScott.toScott x ≤ WithScott.toScott x) with hxB | hxC
        · exact Or.inl ((IsScott.isLowerSet_of_isClosed B.isClosed).Iic_subset hxB)
        · exact Or.inr ((IsScott.isLowerSet_of_isClosed C.isClosed).Iic_subset hxC) }
  scottContinuous' := by
    intro S hne hdir a ha
    refine ⟨?_, fun B hB y hy ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ z hz; exact le_trans hz (ha.1 hx)
    · have hcl : IsClosed (B.val : Set (WithScott D)) := B.val.isClosed
      have hlow : IsLowerSet (B.val : Set (WithScott D)) := IsScott.isLowerSet_of_isClosed hcl
      have hdsc : DirSupClosed (B.val : Set (WithScott D)) := IsScott.dirSupClosed_of_isClosed hcl
      have hsub : WithScott.toScott '' S ⊆ B.val := by
        rintro _ ⟨x, hx, rfl⟩; exact hB (Set.mem_image_of_mem _ hx) le_rfl
      have haB : WithScott.toScott a ∈ B.val :=
        hdsc hsub (hne.image _) (directedOn_image.mpr hdir)
          ⟨by rintro _ ⟨x, hx, rfl⟩; exact ha.1 hx,
           fun c hc ↦ @ha.2 (WithScott.ofScott c) fun x hx ↦ hc (Set.mem_image_of_mem _ hx)⟩
      exact hlow hy haB

/-- Counit component $b \mapsto \{a \in \mathrm{irr}(L) \mid a \le b\}$ of the dual adjunction
$\Gamma \dashv \mathrm{irr}$ on a coframe `L`. -/
def scottClosedsIrrCounitHom (L : Type u) [Coframe L] :
    CoframeHom L (TopologicalSpace.Closeds (WithScott (CoframeIrreducible L))) where
  toFun b :=
    { carrier := {a : WithScott (CoframeIrreducible L) |
        ((WithScott.ofScott a : CoframeIrreducible L) : L) ≤ b}
      isClosed' := by
        rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
        refine ⟨fun x y hyx hx ↦ le_trans hyx hx, fun S hS hne hdir w hw ↦ ?_⟩
        have hcoe := CoframeIrreducible.coe_eq_sSup_of_directedOn_isLUB
          (hne.image WithScott.ofScott) (directedOn_image.mpr hdir) (isLUB_ofScott_image hw)
        change ((WithScott.ofScott w : CoframeIrreducible L) : L) ≤ b
        rw [hcoe]
        refine sSup_le ?_
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact hS hx }
  map_sup' := by
    intro b c; ext a
    exact ⟨fun h ↦ (WithScott.ofScott a).le_or_le_of_le_sup h,
      fun h ↦ h.elim (fun h1 ↦ le_trans h1 le_sup_left) (fun h2 ↦ le_trans h2 le_sup_right)⟩
  map_bot' := by
    ext a
    simp only [TopologicalSpace.Closeds.coe_mk, Set.mem_ofPred_eq, TopologicalSpace.Closeds.coe_bot,
      mem_empty_iff_false, iff_false]
    exact fun h ↦ (WithScott.ofScott a).ne_bot (le_bot_iff.mp h)
  map_sInf' := by
    intro S; apply TopologicalSpace.Closeds.ext; ext a
    simp only [TopologicalSpace.Closeds.coe_mk, Set.mem_ofPred_eq,
      TopologicalSpace.Closeds.coe_sInf, Set.mem_iInter, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact le_sInf_iff

/-- The dual adjunction $\Gamma \dashv \mathrm{irr}$ between $\mathbf{DCPO}$ and
$\mathbf{coFrm}^{\mathrm{op}}$. -/
def scottClosedsIrrAdjunction : scottClosedsFunctor.{u} ⊣ coframeIrrFunctor.{u} where
  unit :=
    { app := fun D ↦ DCPOCat.Hom.ofHom (scottClosedsIrrUnitHom D.carrier)
      naturality := by
        intro D E f; apply DCPOCat.hom_ext; intro x; apply CoframeIrreducible.ext
        refine eq_of_forall_ge_iff fun (C : TopologicalSpace.Closeds (WithScott E.carrier)) ↦ ?_
        change ({ carrier := Set.Iic (WithScott.toScott (f.hom x)), isClosed' := isClosed_Iic } :
          TopologicalSpace.Closeds (WithScott E.carrier)) ≤ C ↔
          f.hom.closedsPreimage.lowerAdjoint
            { carrier := Set.Iic (WithScott.toScott x), isClosed' := isClosed_Iic } ≤ C
        rw [f.hom.closedsPreimage.gc_lowerAdjoint]
        exact ⟨fun h y hy ↦ h (f.hom.monotone hy),
          fun h ↦ (IsScott.isLowerSet_of_isClosed C.isClosed).Iic_subset
            (h (le_rfl : WithScott.toScott x ≤ WithScott.toScott x))⟩ }
  counit :=
    { app := fun L ↦
        Opposite.op (CoframeCat.Hom.ofHom (scottClosedsIrrCounitHom (Opposite.unop L).carrier))
      naturality := by
        intro L₁ L₂ φ; apply Opposite.unop_injective; apply CoframeCat.hom_ext; intro b
        apply TopologicalSpace.Closeds.ext; ext a
        exact φ.unop.hom.gc_lowerAdjoint _ _ }
  left_triangle_components := by
    intro D; apply Opposite.unop_injective; apply CoframeCat.hom_ext; intro B
    apply TopologicalSpace.Closeds.ext; ext x
    exact ⟨fun h ↦ h (le_rfl : x ≤ x),
      fun hx y hy ↦ IsScott.isLowerSet_of_isClosed B.isClosed hy hx⟩
  right_triangle_components := by
    intro L; apply DCPOCat.hom_ext; intro a; apply CoframeIrreducible.ext
    refine eq_of_forall_ge_iff fun (b : (Opposite.unop L).carrier) ↦ ?_
    change (scottClosedsIrrCounitHom (Opposite.unop L).carrier).lowerAdjoint
        { carrier := Set.Iic (WithScott.toScott a), isClosed' := isClosed_Iic } ≤ b ↔ a.val ≤ b
    rw [(scottClosedsIrrCounitHom (Opposite.unop L).carrier).gc_lowerAdjoint]
    exact ⟨fun h ↦ h (le_rfl : WithScott.toScott a ≤ WithScott.toScott a),
      fun hab y hy ↦ le_trans hy hab⟩

/-! ### Concrete order sobrification, Proposition 2.2, monad structure, and Lemma 2.3 -/

/-- The *order sobrification* $\widehat{D}$ of a preorder `D`: the poset of Scott-closed,
Scott-irreducible subsets of `Topology.WithScott D`, ordered by inclusion. -/
structure OrderSobrification (D : Type*) [Preorder D] where
  /-- The underlying subset of `Topology.WithScott D`. -/
  carrier : Set (WithScott D)
  /-- Closedness of `carrier` in the Scott topology on `D`. -/
  isClosed' : IsClosed carrier
  /-- Irreducibility of `carrier` in the Scott topology on `D`. -/
  isIrreducible' : IsIrreducible carrier

namespace OrderSobrification

section Preorder

variable {D E : Type*} [Preorder D] [Preorder E]

/-- `SetLike` structure on `Papers.arxiv_1607_03286.OrderSobrification D` over `Topology.WithScott
D`. -/
instance instSetLike : SetLike (OrderSobrification D) (WithScott D) where
  coe := carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Partial order on `Papers.arxiv_1607_03286.OrderSobrification D` given by subset inclusion. -/
instance instPartialOrder : PartialOrder (OrderSobrification D) :=
  .ofSetLike (OrderSobrification D)

@[ext] protected theorem ext {A B : OrderSobrification D}
    (h : (A : Set (WithScott D)) = B) : A = B := SetLike.ext' h

@[simp] theorem coe_mk (s : Set (WithScott D)) (hcl : IsClosed s) (hirr : IsIrreducible s) :
    (mk s hcl hirr : Set (WithScott D)) = s := rfl

/-- Every element of `Papers.arxiv_1607_03286.OrderSobrification D` is Scott-closed. -/
theorem isClosed (A : OrderSobrification D) : IsClosed (A : Set (WithScott D)) := A.isClosed'

/-- Every element of `Papers.arxiv_1607_03286.OrderSobrification D` is Scott-irreducible. -/
theorem isIrreducible (A : OrderSobrification D) : IsIrreducible (A : Set (WithScott D)) :=
  A.isIrreducible'

/-- Every element of `Papers.arxiv_1607_03286.OrderSobrification D` is nonempty. -/
theorem nonempty (A : OrderSobrification D) : (A : Set (WithScott D)).Nonempty :=
  A.isIrreducible.nonempty

/-- Every element of `Papers.arxiv_1607_03286.OrderSobrification D` is a lower set. -/
theorem isLowerSet (A : OrderSobrification D) : IsLowerSet (A : Set (WithScott D)) :=
  IsScott.isLowerSet_of_isClosed A.isClosed

/-- Every element of `Papers.arxiv_1607_03286.OrderSobrification D` is closed under directed
suprema. -/
theorem dirSupClosed (A : OrderSobrification D) : DirSupClosed (A : Set (WithScott D)) :=
  IsScott.dirSupClosed_of_isClosed A.isClosed

/-- Order isomorphism $\widehat{D} \cong \mathrm{irr}(\Gamma(D))$ identifying the concrete order
sobrification with the irreducible elements of the Scott-closed set coframe. -/
def orderIsoCoframeIrreducible :
    OrderSobrification D ≃o CoframeIrreducible (TopologicalSpace.Closeds (WithScott D)) where
  toFun A :=
    { val := ⟨A, A.isClosed⟩
      ne_bot' := by exact TopologicalSpace.Closeds.coe_nonempty.mp A.nonempty
      le_or_le_of_le_sup' := by
        intro B C hBC
        exact isPreirreducible_iff_isClosed_union_isClosed.mp A.isIrreducible.isPreirreducible
          B C B.isClosed C.isClosed hBC }
  invFun B :=
    { carrier := B.val
      isClosed' := B.val.isClosed
      isIrreducible' := by
        refine ⟨TopologicalSpace.Closeds.coe_nonempty.mpr B.ne_bot,
          isPreirreducible_iff_isClosed_union_isClosed.mpr fun C₁ C₂ hC₁ hC₂ hsub ↦ ?_⟩
        exact B.le_or_le_of_le_sup (b := ⟨C₁, hC₁⟩) (c := ⟨C₂, hC₂⟩) hsub }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem coe_orderIsoCoframeIrreducible_apply (A : OrderSobrification D) :
    ((orderIsoCoframeIrreducible A :
      TopologicalSpace.Closeds (WithScott D)) : Set (WithScott D)) = A := rfl

@[simp] theorem coe_orderIsoCoframeIrreducible_symm_apply
    (B : CoframeIrreducible (TopologicalSpace.Closeds (WithScott D))) :
    (orderIsoCoframeIrreducible.symm B : Set (WithScott D)) = B.val := rfl

/-- Monad unit $\eta_D : D \to \widehat{D}$ sending `x : D` to its principal ideal
`Set.Iic (Topology.WithScott.toScott x)`. -/
def unit (x : D) : OrderSobrification D where
  carrier := Set.Iic (WithScott.toScott x)
  isClosed' := isClosed_Iic
  isIrreducible' := isIrreducible_withScott_of_directedOn
    ⟨WithScott.toScott x, le_rfl⟩ fun _ ha _ hb ↦ ⟨_, le_rfl, ha, hb⟩

@[simp] theorem coe_unit (x : D) :
    (unit x : Set (WithScott D)) = Set.Iic (WithScott.toScott x) := rfl

@[simp, grind =] theorem mem_unit_iff {x : D} {y : WithScott D} :
    y ∈ unit x ↔ WithScott.ofScott y ≤ x := Iff.rfl

/-- `Papers.arxiv_1607_03286.OrderSobrification.unit` is Scott-continuous. -/
theorem scottContinuous_unit : ScottContinuous (unit (D := D)) := by
  intro S hne hdir a ha
  refine ⟨?_, fun B hB y hy ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ y hy; exact le_trans hy (ha.1 hx)
  · have hsub : WithScott.toScott '' S ⊆ B := by
      rintro _ ⟨x, hx, rfl⟩; exact hB (Set.mem_image_of_mem _ hx) le_rfl
    have haB : WithScott.toScott a ∈ B :=
      B.dirSupClosed hsub (hne.image _) (directedOn_image.mpr hdir)
        ⟨by rintro _ ⟨x, hx, rfl⟩; exact ha.1 hx,
         fun c hc ↦ @ha.2 (WithScott.ofScott c) fun x hx ↦ hc (Set.mem_image_of_mem _ hx)⟩
    exact B.isLowerSet hy haB

/-- `Papers.arxiv_1607_03286.OrderSobrification.unit` is continuous between Scott spaces. -/
theorem continuous_unit :
    Continuous (WithScott.toScott ∘ unit (D := D) ∘ WithScott.ofScott) :=
  continuous_withScott_of_scottContinuous scottContinuous_unit

/-- Functorial action $\widehat{f} : \widehat{D} \to \widehat{E}$ of a Scott-continuous map
`f : D → E`, sending `A` to the Scott closure of its direct image under `f`. -/
def map (f : D → E) (hf : ScottContinuous f) (A : OrderSobrification D) : OrderSobrification E where
  carrier := closure ((WithScott.toScott ∘ f ∘ WithScott.ofScott) '' A)
  isClosed' := isClosed_closure
  isIrreducible' := by
    exact
      (A.isIrreducible.image _ (continuous_withScott_of_scottContinuous hf).continuousOn).closure

@[simp] theorem coe_map (f : D → E) (hf : ScottContinuous f) (A : OrderSobrification D) :
    (map f hf A : Set (WithScott E)) =
      closure ((WithScott.toScott ∘ f ∘ WithScott.ofScott) '' A) := rfl

/-- Monotonicity of `Papers.arxiv_1607_03286.OrderSobrification.map`. -/
theorem monotone_map {f : D → E} (hf : ScottContinuous f) : Monotone (map f hf) :=
  fun _ _ hAB ↦ closure_mono (Set.image_mono hAB)

/-- Concrete counit map $\varepsilon_{\Gamma(D)}(B) = \{A \in \widehat{D} \mid A \subseteq B\}$ on
subsets `B : Set (Topology.WithScott D)`. -/
def counitCloseds (B : Set (WithScott D)) : Set (WithScott (OrderSobrification D)) :=
  {A | ((WithScott.ofScott A : OrderSobrification D) : Set (WithScott D)) ⊆ B}

/-- Unfolding equation for `Papers.arxiv_1607_03286.OrderSobrification.counitCloseds`. -/
theorem counitCloseds_def (B : Set (WithScott D)) :
    counitCloseds B =
      {A | ((WithScott.ofScott A : OrderSobrification D) : Set (WithScott D)) ⊆ B} := rfl

@[simp, grind =] theorem mem_counitCloseds_iff {B : Set (WithScott D)}
    {A : WithScott (OrderSobrification D)} :
    A ∈ counitCloseds B ↔ ((WithScott.ofScott A : OrderSobrification D) : Set (WithScott D)) ⊆ B :=
  Iff.rfl

/-- Union $\bigcup \mathcal{A}$ of a collection $\mathcal{A}$ of elements of $\widehat{D}$. -/
def setBiUnion (𝒜 : Set (WithScott (OrderSobrification D))) : Set (WithScott D) :=
  ⋃ A ∈ 𝒜, ((WithScott.ofScott A : OrderSobrification D) : Set (WithScott D))

/-- Unfolding equation for `Papers.arxiv_1607_03286.OrderSobrification.setBiUnion`. -/
theorem setBiUnion_def (𝒜 : Set (WithScott (OrderSobrification D))) :
    setBiUnion 𝒜 = ⋃ A ∈ 𝒜, ((WithScott.ofScott A : OrderSobrification D) : Set (WithScott D)) :=
  rfl

@[simp, grind =] theorem mem_setBiUnion_iff {𝒜 : Set (WithScott (OrderSobrification D))}
    {x : WithScott D} :
    x ∈ setBiUnion 𝒜 ↔ ∃ A ∈ 𝒜, x ∈ (WithScott.ofScott A : OrderSobrification D) := by
  simp only [setBiUnion, Set.mem_iUnion, exists_prop, SetLike.mem_coe]

private lemma isIrreducible_setBiUnion_of_directedOn
    {𝒮 : Set (WithScott (OrderSobrification D))} (hne : 𝒮.Nonempty) (hdir : DirectedOn (· ≤ ·) 𝒮) :
    IsIrreducible (setBiUnion 𝒮) := by
  obtain ⟨A₀, hA₀⟩ := hne; obtain ⟨x₀, hx₀⟩ := (WithScott.ofScott A₀).nonempty
  refine ⟨⟨x₀, mem_setBiUnion_iff.mpr ⟨A₀, hA₀, hx₀⟩⟩,
    isPreirreducible_iff_isClosed_union_isClosed.mpr fun F₁ F₂ hF₁ hF₂ hsub ↦ ?_⟩
  by_contra! hnot; rcases hnot with ⟨hn₁, hn₂⟩
  obtain ⟨x₁, hx₁U, hx₁F₁⟩ := Set.not_subset.mp hn₁
  obtain ⟨A₁, hA₁, hx₁A₁⟩ := mem_setBiUnion_iff.mp hx₁U
  obtain ⟨x₂, hx₂U, hx₂F₂⟩ := Set.not_subset.mp hn₂
  obtain ⟨A₂, hA₂, hx₂A₂⟩ := mem_setBiUnion_iff.mp hx₂U
  obtain ⟨A₃, hA₃, h₁₃, h₂₃⟩ := hdir A₁ hA₁ A₂ hA₂
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp
      (WithScott.ofScott A₃).isIrreducible.isPreirreducible F₁ F₂ hF₁ hF₂
      (fun z hz ↦ hsub (mem_setBiUnion_iff.mpr ⟨A₃, hA₃, hz⟩)) with h₃F₁ | h₃F₂
  · exact hx₁F₁ (h₃F₁ (h₁₃ hx₁A₁))
  · exact hx₂F₂ (h₃F₂ (h₂₃ hx₂A₂))

/-- If `B` is Scott-closed in `D`, then $\varepsilon_{\Gamma(D)}(B)$ is Scott-closed in
$\widehat{D}$. -/
theorem isClosed_counitCloseds {B : Set (WithScott D)} (hB : IsClosed B) :
    IsClosed (counitCloseds B) := by
  rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  refine ⟨fun A₁ A₂ hle hA₂ ↦ Subset.trans hle hA₂, fun 𝒮 h𝒮 hne hdir A hA ↦ ?_⟩
  let supElem : OrderSobrification D :=
    ⟨closure (setBiUnion 𝒮), isClosed_closure,
      (isIrreducible_setBiUnion_of_directedOn hne hdir).closure⟩
  have hub : WithScott.toScott supElem ∈ upperBounds 𝒮 :=
    fun C hC x hx ↦ subset_closure (mem_setBiUnion_iff.mpr ⟨C, hC, hx⟩)
  have hAle : ((WithScott.ofScott A : OrderSobrification D) :
      Set (WithScott D)) ⊆ closure (setBiUnion 𝒮) := hA.2 hub
  exact hAle.trans (hB.closure_subset_iff.mpr fun x hx ↦ by
    obtain ⟨C, hC, hxC⟩ := mem_setBiUnion_iff.mp hx; exact h𝒮 hC hxC)

/-- If $\mathcal{A}$ is Scott-irreducible in $\widehat{D}$, then $\bigcup \mathcal{A}$ is
Scott-irreducible in `D`. -/
theorem isIrreducible_setBiUnion {𝒜 : Set (WithScott (OrderSobrification D))}
    (h𝒜 : IsIrreducible 𝒜) : IsIrreducible (setBiUnion 𝒜) := by
  obtain ⟨A₀, hA₀⟩ := h𝒜.nonempty; obtain ⟨x₀, hx₀⟩ := (WithScott.ofScott A₀).nonempty
  refine ⟨⟨x₀, mem_setBiUnion_iff.mpr ⟨A₀, hA₀, hx₀⟩⟩,
    isPreirreducible_iff_isClosed_union_isClosed.mpr fun B C hB hC hsub ↦ ?_⟩
  have hcov : 𝒜 ⊆ counitCloseds B ∪ counitCloseds C := fun A hA ↦
    isPreirreducible_iff_isClosed_union_isClosed.mp
      (WithScott.ofScott A).isIrreducible.isPreirreducible B C hB hC
      fun x hx ↦ hsub (mem_setBiUnion_iff.mpr ⟨A, hA, hx⟩)
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp h𝒜.isPreirreducible
      (counitCloseds B) (counitCloseds C) (isClosed_counitCloseds hB)
      (isClosed_counitCloseds hC) hcov with hAB | hAC
  · exact Or.inl fun x hx ↦ by obtain ⟨A, hA, hxA⟩ := mem_setBiUnion_iff.mp hx; exact hAB hA hxA
  · exact Or.inr fun x hx ↦ by obtain ⟨A, hA, hxA⟩ := mem_setBiUnion_iff.mp hx; exact hAC hA hxA

/-- If $\mathcal{A}$ is Scott-closed in $\widehat{D}$, then $\bigcup \mathcal{A}$ is Scott-closed in
`D`. -/
theorem isClosed_setBiUnion {𝒜 : Set (WithScott (OrderSobrification D))}
    (h𝒜 : IsClosed 𝒜) : IsClosed (setBiUnion 𝒜) := by
  have hlow𝒜 : IsLowerSet 𝒜 := IsScott.isLowerSet_of_isClosed h𝒜
  have hdsc𝒜 : DirSupClosed 𝒜 := IsScott.dirSupClosed_of_isClosed h𝒜
  rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  refine ⟨fun x y hyx hx ↦ ?_, fun S hS hne hdir a ha ↦ ?_⟩
  · obtain ⟨A, hA, hxA⟩ := mem_setBiUnion_iff.mp hx
    exact mem_setBiUnion_iff.mpr ⟨A, hA, (WithScott.ofScott A).isLowerSet hyx hxA⟩
  · let u_scott := WithScott.toScott ∘ unit (D := D) ∘ WithScott.ofScott
    have hsub : u_scott '' S ⊆ 𝒜 := by
      rintro _ ⟨x, hxS, rfl⟩
      obtain ⟨A, hA, hxA⟩ := mem_setBiUnion_iff.mp (hS hxS)
      exact hlow𝒜 ((WithScott.ofScott A).isLowerSet.Iic_subset hxA) hA
    have hlub0 := scottContinuous_unit (hne.image WithScott.ofScott)
      (directedOn_image.mpr hdir) (isLUB_ofScott_image ha)
    have hlub : IsLUB (u_scott '' S) (u_scott a) :=
      ⟨by rintro _ ⟨x, hx, rfl⟩
          exact hlub0.1 (Set.mem_image_of_mem unit (Set.mem_image_of_mem WithScott.ofScott hx)),
       fun B hB ↦ @hlub0.2 (WithScott.ofScott B)
          (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hB ⟨x, hx, rfl⟩)⟩
    have ha𝒜 : u_scott a ∈ 𝒜 := hdsc𝒜 hsub (hne.image u_scott)
      (directedOn_image.mpr (hdir.mono fun _ _ hxy _ hz ↦ le_trans hz hxy)) hlub
    exact mem_setBiUnion_iff.mpr ⟨u_scott a, ha𝒜, le_rfl⟩

/-- For any Scott-irreducible collection $\mathcal{A}$ in $\widehat{D}$, the closure
$\overline{\bigcup \mathcal{A}}$ is the supremum of $\mathcal{A}$ in $\widehat{D}$. -/
theorem isLUB_closure_setBiUnion {𝒜 : Set (WithScott (OrderSobrification D))}
    (h𝒜 : IsIrreducible 𝒜) :
    IsLUB (WithScott.ofScott '' 𝒜)
      ⟨closure (setBiUnion 𝒜), isClosed_closure, (isIrreducible_setBiUnion h𝒜).closure⟩ := by
  refine ⟨?_, fun B hB ↦ B.isClosed.closure_subset_iff.mpr fun x hx ↦ ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ x hx; exact subset_closure (mem_setBiUnion_iff.mpr ⟨A, hA, hx⟩)
  · obtain ⟨A, hA, hxA⟩ := mem_setBiUnion_iff.mp hx; exact hB (Set.mem_image_of_mem _ hA) hxA

/-- For any Scott-closed and Scott-irreducible collection $\mathcal{A}$ in $\widehat{D}$, the union
$\bigcup \mathcal{A}$ itself (without taking closure) is the supremum of $\mathcal{A}$ in
$\widehat{D}$. -/
theorem isLUB_setBiUnion_of_isClosed {𝒜 : Set (WithScott (OrderSobrification D))}
    (h𝒜cl : IsClosed 𝒜) (h𝒜irr : IsIrreducible 𝒜) :
    IsLUB (WithScott.ofScott '' 𝒜)
      ⟨setBiUnion 𝒜, isClosed_setBiUnion h𝒜cl, isIrreducible_setBiUnion h𝒜irr⟩ := by
  have heq : (⟨setBiUnion 𝒜, isClosed_setBiUnion h𝒜cl, isIrreducible_setBiUnion h𝒜irr⟩ :
      OrderSobrification D) =
      ⟨closure (setBiUnion 𝒜), isClosed_closure, (isIrreducible_setBiUnion h𝒜irr).closure⟩ :=
    OrderSobrification.ext (isClosed_setBiUnion h𝒜cl).closure_eq.symm
  exact heq ▸ isLUB_closure_setBiUnion h𝒜irr

/-- The order sobrification $\widehat{D}$ is a strongly complete dcpo. -/
instance instIsStronglyCompleteDCPO : IsStronglyCompleteDCPO (OrderSobrification D) :=
  isStronglyCompleteDCPO_iff.mpr fun _ h𝒜 ↦ ⟨_, isLUB_closure_setBiUnion h𝒜⟩

/-- The order sobrification $\widehat{D}$ is a directed-complete partial order. -/
instance instIsDirectedComplete : IsDirectedComplete (OrderSobrification D) :=
  instIsStronglyCompleteDCPO.toIsDirectedComplete

/-- `Papers.arxiv_1607_03286.OrderSobrification.map f hf` is Scott-continuous for every
Scott-continuous `f : D → E`. -/
theorem scottContinuous_map {f : D → E} (hf : ScottContinuous f) :
    ScottContinuous (map f hf) := by
  intro 𝒮 hne hdir A hA
  let 𝒮' : Set (WithScott (OrderSobrification D)) := WithScott.toScott '' 𝒮
  have h𝒮'irr : IsIrreducible 𝒮' :=
    isIrreducible_withScott_of_directedOn (hne.image _) (directedOn_image.mpr hdir)
  have himg : WithScott.ofScott '' 𝒮' = 𝒮 := by ext B; simp [𝒮']
  have hAeq : (A : Set (WithScott D)) = closure (setBiUnion 𝒮') :=
    congrArg SetLike.coe (hA.unique (himg ▸ isLUB_closure_setBiUnion h𝒮'irr))
  refine ⟨?_, fun C hC ↦ ?_⟩
  · rintro _ ⟨B, hB, rfl⟩; exact monotone_map hf (hA.1 hB)
  · let f_scott := WithScott.toScott ∘ f ∘ WithScott.ofScott
    have hf_cont : Continuous f_scott := continuous_withScott_of_scottContinuous hf
    change closure (f_scott '' A) ⊆ C
    rw [C.isClosed.closure_subset_iff, Set.image_subset_iff, hAeq,
      (C.isClosed.preimage hf_cont).closure_subset_iff]
    intro x hx
    obtain ⟨_, ⟨B₀, hB₀, rfl⟩, hxB⟩ := mem_setBiUnion_iff.mp hx
    exact hC ⟨B₀, hB₀, rfl⟩ (subset_closure ⟨x, hxB, rfl⟩)

/-- For any Scott-closed subset `B` of `D`, the subset $\{A \in \widehat{D} \mid A \subseteq B\}$ of
$\widehat{D}$ is strongly closed. -/
theorem isStronglyClosed_counitCloseds {B : Set (WithScott D)} (hB : IsClosed B) :
    IsStronglyClosed {A : OrderSobrification D | (A : Set (WithScott D)) ⊆ B} := by
  rw [isStronglyClosed_iff]
  intro 𝒜 h𝒜 hsub
  have heq : irredSup (D := OrderSobrification D) 𝒜 h𝒜 =
      ⟨closure (setBiUnion 𝒜), isClosed_closure, (isIrreducible_setBiUnion h𝒜).closure⟩ :=
    (isLUB_irredSup h𝒜).unique (isLUB_closure_setBiUnion h𝒜)
  change ((irredSup (D := OrderSobrification D) 𝒜 h𝒜 : OrderSobrification D) :
    Set (WithScott D)) ⊆ B
  rw [heq, coe_mk, hB.closure_subset_iff]
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_setBiUnion_iff.mp hx
  exact hsub (Set.mem_image_of_mem _ hA) hxA

/-- Monad multiplication $\mu_D : \widehat{\widehat{D}} \to \widehat{D}$ sending a closed
irreducible collection $\mathcal{A}$ to its union $\bigcup \mathcal{A}$ (without closure). -/
def join (𝒜 : OrderSobrification (OrderSobrification D)) : OrderSobrification D where
  carrier := setBiUnion (𝒜 : Set (WithScott (OrderSobrification D)))
  isClosed' := isClosed_setBiUnion 𝒜.isClosed
  isIrreducible' := isIrreducible_setBiUnion 𝒜.isIrreducible

@[simp] theorem coe_join (𝒜 : OrderSobrification (OrderSobrification D)) :
    (join 𝒜 : Set (WithScott D)) = setBiUnion (𝒜 : Set (WithScott (OrderSobrification D))) := rfl

@[simp, grind =] theorem mem_join_iff {𝒜 : OrderSobrification (OrderSobrification D)}
    {x : WithScott D} :
    x ∈ join 𝒜 ↔ ∃ A ∈ 𝒜, x ∈ (WithScott.ofScott A : OrderSobrification D) :=
  mem_setBiUnion_iff

/-- `Papers.arxiv_1607_03286.OrderSobrification.join` is Scott-continuous. -/
theorem scottContinuous_join : ScottContinuous (join (D := D)) := by
  intro 𝔖 hne hdir 𝒜 h𝒜
  let 𝔖' := WithScott.toScott '' 𝔖
  have h𝔖'irr : IsIrreducible 𝔖' :=
    isIrreducible_withScott_of_directedOn (hne.image _) (directedOn_image.mpr hdir)
  have himg : WithScott.ofScott '' 𝔖' = 𝔖 := by ext ℬ; simp [𝔖']
  have h𝒜eq : (𝒜 : Set (WithScott (OrderSobrification D))) = closure (setBiUnion 𝔖') :=
    congrArg SetLike.coe (h𝒜.unique (himg ▸ isLUB_closure_setBiUnion h𝔖'irr))
  refine ⟨?_, fun C hC ↦ ?_⟩
  · rintro _ ⟨ℬ, hℬ, rfl⟩ x hx
    obtain ⟨A, hA, hxA⟩ := mem_join_iff.mp hx
    exact mem_join_iff.mpr ⟨A, h𝒜.1 hℬ hA, hxA⟩
  · have hsub : (𝒜 : Set (WithScott (OrderSobrification D))) ⊆ counitCloseds C := by
      rw [h𝒜eq, (isClosed_counitCloseds C.isClosed).closure_subset_iff]
      intro A hA
      obtain ⟨_, ⟨ℬ₀, hℬ₀, rfl⟩, hAℬ₀⟩ := mem_setBiUnion_iff.mp hA
      exact fun x hx ↦ hC ⟨ℬ₀, hℬ₀, rfl⟩ (mem_join_iff.mpr ⟨A, hAℬ₀, hx⟩)
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_join_iff.mp hx
    exact hsub hA hxA

/-- Left unit law $\mu_D \circ \eta_{\widehat{D}} = \mathrm{id}_{\widehat{D}}$ of the order
sobrification monad. -/
@[simp] theorem join_unit (A : OrderSobrification D) : join (unit A) = A := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_join_iff.mpr
    ⟨WithScott.toScott A, mem_unit_iff.mpr le_rfl, hx⟩⟩
  obtain ⟨B, hBA, hxB⟩ := mem_join_iff.mp hx
  exact (mem_unit_iff.mp hBA) hxB

/-- Right unit law $\mu_D \circ \widehat{\eta_D} = \mathrm{id}_{\widehat{D}}$ of the order
sobrification monad. -/
@[simp] theorem join_map_unit (A : OrderSobrification D) :
    join (map unit scottContinuous_unit A) = A := by
  let u_scott := WithScott.toScott ∘ unit (D := D) ∘ WithScott.ofScott
  ext x; constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_join_iff.mp hx
    have hsub : closure (u_scott '' (A : Set (WithScott D))) ⊆ counitCloseds A := by
      rw [(isClosed_counitCloseds A.isClosed).closure_subset_iff]
      rintro _ ⟨y, hyA, rfl⟩; exact A.isLowerSet.Iic_subset hyA
    exact hsub hB hxB
  · exact fun hx ↦ mem_join_iff.mpr ⟨u_scott x, subset_closure ⟨x, hx, rfl⟩, le_rfl⟩

/-- Associativity law $\mu_D \circ \widehat{\mu_D} = \mu_D \circ \mu_{\widehat{D}}$ of the order
sobrification monad. -/
@[simp] theorem join_map_join
    (𝔄 : OrderSobrification (OrderSobrification (OrderSobrification D))) :
    join (map join scottContinuous_join 𝔄) = join (join 𝔄) := by
  let j_scott := WithScott.toScott ∘ join (D := D) ∘ WithScott.ofScott
  ext x; constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_join_iff.mp hx
    have hsub : closure (j_scott ''
        (𝔄 : Set (WithScott (OrderSobrification (OrderSobrification D))))) ⊆
        counitCloseds (join (join 𝔄)) := by
      rw [(isClosed_counitCloseds (join (join 𝔄)).isClosed).closure_subset_iff]
      rintro _ ⟨𝒜, h𝒜, rfl⟩ z hz
      obtain ⟨A, hA, hzA⟩ := mem_join_iff.mp hz
      exact mem_join_iff.mpr ⟨A, mem_join_iff.mpr ⟨𝒜, h𝒜, hA⟩, hzA⟩
    exact hsub hB hxB
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_join_iff.mp hx
    obtain ⟨𝒜, h𝒜, hA𝒜⟩ := mem_join_iff.mp hA
    exact mem_join_iff.mpr ⟨j_scott 𝒜, subset_closure ⟨𝒜, h𝒜, rfl⟩,
      mem_join_iff.mpr ⟨A, hA𝒜, hxA⟩⟩

/-- Every collection $\mathcal{B}$ of elements of $\widehat{D}$ is contained in
$\varepsilon_{\Gamma(D)}(\bigcup \mathcal{B})$. -/
theorem subset_counitCloseds_setBiUnion (ℬ : Set (WithScott (OrderSobrification D))) :
    ℬ ⊆ counitCloseds (setBiUnion ℬ) :=
  fun A hA _ hx ↦ mem_setBiUnion_iff.mpr ⟨A, hA, hx⟩

/-- If $\mathcal{B} \in \Gamma(\widehat{D})$ is Scott-closed and strongly closed, then
$\mathcal{B} = \varepsilon_{\Gamma(D)}(\bigcup \mathcal{B})$. -/
theorem eq_counitCloseds_setBiUnion_of_isStronglyClosed
    {ℬ : Set (WithScott (OrderSobrification D))} (hℬcl : IsClosed ℬ)
    (hℬsc : IsStronglyClosed (WithScott.ofScott '' ℬ)) :
    ℬ = counitCloseds (setBiUnion ℬ) := by
  refine Subset.antisymm (subset_counitCloseds_setBiUnion ℬ) fun A_s hA_s ↦ ?_
  let A : OrderSobrification D := WithScott.ofScott A_s
  let u_scott := WithScott.toScott ∘ unit (D := D) ∘ WithScott.ofScott
  let 𝒜 : Set (WithScott (OrderSobrification D)) := u_scott '' (A : Set (WithScott D))
  have h𝒜irr : IsIrreducible 𝒜 := A.isIrreducible.image u_scott continuous_unit.continuousOn
  have hlowℬ : IsLowerSet ℬ := IsScott.isLowerSet_of_isClosed hℬcl
  have hsub : WithScott.ofScott '' 𝒜 ⊆ WithScott.ofScott '' ℬ := by
    rintro _ ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
    obtain ⟨C, hC, hxC⟩ := mem_setBiUnion_iff.mp (hA_s hxA)
    exact ⟨u_scott x, hlowℬ ((WithScott.ofScott C).isLowerSet.Iic_subset hxC) hC, rfl⟩
  have hsup_mem : irredSup (D := OrderSobrification D) 𝒜 h𝒜irr ∈ WithScott.ofScott '' ℬ :=
    hℬsc h𝒜irr hsub
  have hUeq : setBiUnion 𝒜 = (A : Set (WithScott D)) := by
    ext x; constructor
    · intro hx; obtain ⟨_, ⟨y, hyA, rfl⟩, hxy⟩ := mem_setBiUnion_iff.mp hx
      exact A.isLowerSet hxy hyA
    · exact fun hx ↦ mem_setBiUnion_iff.mpr ⟨u_scott x, ⟨x, hx, rfl⟩, le_rfl⟩
  have hAlub : IsLUB (WithScott.ofScott '' 𝒜) A := by
    have heq : A = ⟨closure (setBiUnion 𝒜), isClosed_closure,
        (isIrreducible_setBiUnion h𝒜irr).closure⟩ :=
      OrderSobrification.ext (by
        change (A : Set (WithScott D)) = closure (setBiUnion 𝒜)
        rw [hUeq, A.isClosed.closure_eq])
    exact heq ▸ isLUB_closure_setBiUnion h𝒜irr
  have hAeq : A = irredSup (D := OrderSobrification D) 𝒜 h𝒜irr :=
    hAlub.unique (isLUB_irredSup h𝒜irr)
  obtain ⟨B_s, hB_s, hBeq⟩ := hAeq ▸ hsup_mem
  exact (WithScott.ofScott_inj.mp hBeq) ▸ hB_s

@[simp]
private lemma setBiUnion_counitCloseds_eq {B : Set (WithScott D)} (hB : IsClosed B) :
    setBiUnion (counitCloseds B) = B := by
  have hlow : IsLowerSet B := IsScott.isLowerSet_of_isClosed hB
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ mem_setBiUnion_iff.mpr
    ⟨WithScott.toScott (unit (WithScott.ofScott x)), hlow.Iic_subset hx, le_rfl⟩⟩
  obtain ⟨A, hA, hxA⟩ := mem_setBiUnion_iff.mp hx
  exact hA hxA

end Preorder

section PartialOrder

variable {D : Type*} [PartialOrder D]

/-- On a partial order `D`, the monad unit $\eta_D : D \hookrightarrow \widehat{D}$ is an order
embedding. -/
def unitOrderEmbedding : D ↪o OrderSobrification D where
  toFun := unit
  inj' _ _ h := le_antisymm
    ((SetLike.ext_iff.mp h (WithScott.toScott _)).mp le_rfl)
    ((SetLike.ext_iff.mp h (WithScott.toScott _)).mpr le_rfl)
  map_rel_iff' := ⟨fun h ↦ h le_rfl, fun h _ hy ↦ le_trans hy h⟩

@[simp] theorem unitOrderEmbedding_apply (x : D) : unitOrderEmbedding x = unit x := rfl

end PartialOrder

/-! ### Section 2.3: Equivalence of $\widehat{D} \cong \widehat{E}$ and $\Gamma(D) \cong \Gamma(E)$
-/

section IsoEquivalence

variable {D E : Type*} [Preorder D] [Preorder E]

private lemma orderIso_apply_ne_bot {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) {x : α} (hx : x ≠ ⊥) : e x ≠ ⊥ := fun h ↦
  hx (e.injective (h.trans e.map_bot.symm))

/-- An order isomorphism $\Gamma(D) \cong \Gamma(E)$ between Scott-closed set lattices induces an
order isomorphism $\widehat{D} \cong \widehat{E}$ between order sobrifications. -/
def orderIsoOfClosedsOrderIso
    (e : TopologicalSpace.Closeds (WithScott D) ≃o TopologicalSpace.Closeds (WithScott E)) :
    OrderSobrification D ≃o OrderSobrification E :=
  let irrIso : CoframeIrreducible (TopologicalSpace.Closeds (WithScott D)) ≃o
      CoframeIrreducible (TopologicalSpace.Closeds (WithScott E)) :=
    { toFun := fun a ↦
        { val := e a
          ne_bot' := by exact orderIso_apply_ne_bot e a.ne_bot
          le_or_le_of_le_sup' := by
            intro b c hbc
            have habc : (a : TopologicalSpace.Closeds (WithScott D)) ≤ e.symm b ⊔ e.symm c := by
              rw [← map_sup e.symm]; exact e.le_symm_apply.mpr hbc
            exact (a.le_or_le_of_le_sup habc).imp e.le_symm_apply.mp e.le_symm_apply.mp }
      invFun := fun a ↦
        { val := e.symm a
          ne_bot' := by exact orderIso_apply_ne_bot e.symm a.ne_bot
          le_or_le_of_le_sup' := by
            intro b c hbc
            have habc : (a : TopologicalSpace.Closeds (WithScott E)) ≤ e b ⊔ e c := by
              rw [← map_sup e]; exact e.symm_apply_le.mp hbc
            exact (a.le_or_le_of_le_sup habc).imp e.symm_apply_le.mpr e.symm_apply_le.mpr }
      left_inv := fun a ↦ CoframeIrreducible.ext (e.symm_apply_apply a)
      right_inv := fun a ↦ CoframeIrreducible.ext (e.apply_symm_apply a)
      map_rel_iff' := e.map_rel_iff' }
  orderIsoCoframeIrreducible.trans (irrIso.trans orderIsoCoframeIrreducible.symm)

@[simp] theorem coe_orderIsoOfClosedsOrderIso_apply
    (e : TopologicalSpace.Closeds (WithScott D) ≃o TopologicalSpace.Closeds (WithScott E))
    (A : OrderSobrification D) :
    (orderIsoOfClosedsOrderIso e A : Set (WithScott E)) = e ⟨A, A.isClosed⟩ := rfl

private lemma closedsMap_left_inv {P Q : Type*} [Preorder P] [Preorder Q]
    (i : OrderSobrification P ≃o OrderSobrification Q)
    (B : TopologicalSpace.Closeds (WithScott P)) :
    setBiUnion ((withScottHomeomorph i.symm) ''
      counitCloseds (setBiUnion ((withScottHomeomorph i) '' counitCloseds B))) =
      (B : Set (WithScott P)) := by
  let i_scott := withScottHomeomorph i
  let ℳ : Set (WithScott (OrderSobrification Q)) := i_scott '' counitCloseds B
  have hℳcl : IsClosed ℳ := i_scott.isClosedMap _ (isClosed_counitCloseds B.isClosed)
  have himg : WithScott.ofScott '' ℳ =
      i '' {A : OrderSobrification P | (A : Set (WithScott P)) ⊆ B} := by
    ext A'; constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨WithScott.ofScott A, hA, rfl⟩
    · rintro ⟨A, hA, rfl⟩; exact ⟨i_scott (WithScott.toScott A),
        ⟨WithScott.toScott A, hA, rfl⟩, rfl⟩
  have hℳsc : IsStronglyClosed (WithScott.ofScott '' ℳ) :=
    himg ▸ isStronglyClosed_image_of_orderIso i (isStronglyClosed_counitCloseds B.isClosed)
  have hlem : counitCloseds (setBiUnion ℳ) = ℳ :=
    (eq_counitCloseds_setBiUnion_of_isStronglyClosed hℳcl hℳsc).symm
  have hsymm : (withScottHomeomorph i.symm) '' ℳ = counitCloseds B :=
    i_scott.symm_image_image (counitCloseds B)
  rw [hlem, hsymm, setBiUnion_counitCloseds_eq B.isClosed]

/-- An order isomorphism $\widehat{D} \cong \widehat{E}$ between order sobrifications induces an
order isomorphism $\Gamma(D) \cong \Gamma(E)$ between Scott-closed set lattices via
$B \mapsto \bigcup i(\varepsilon_{\Gamma(D)}(B))$. -/
def closedsOrderIsoOfOrderIso (i : OrderSobrification D ≃o OrderSobrification E) :
    TopologicalSpace.Closeds (WithScott D) ≃o TopologicalSpace.Closeds (WithScott E) where
  toFun B := ⟨setBiUnion ((withScottHomeomorph i) '' counitCloseds B), by
    exact isClosed_setBiUnion
      ((withScottHomeomorph i).isClosedMap _ (isClosed_counitCloseds B.isClosed))⟩
  invFun C := ⟨setBiUnion ((withScottHomeomorph i.symm) '' counitCloseds C), by
    exact isClosed_setBiUnion
      ((withScottHomeomorph i.symm).isClosedMap _ (isClosed_counitCloseds C.isClosed))⟩
  left_inv B := by exact TopologicalSpace.Closeds.ext (closedsMap_left_inv i B)
  right_inv C := by exact TopologicalSpace.Closeds.ext (closedsMap_left_inv i.symm C)
  map_rel_iff' {B₁ B₂} := by
    refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
    · change (B₁ : Set (WithScott D)) ⊆ B₂
      rw [← closedsMap_left_inv i B₁, ← closedsMap_left_inv i B₂]
      intro x hx
      obtain ⟨_, ⟨A, hA, rfl⟩, hxA⟩ := mem_setBiUnion_iff.mp hx
      exact mem_setBiUnion_iff.mpr ⟨_, ⟨A, Subset.trans hA h, rfl⟩, hxA⟩
    · obtain ⟨_, ⟨A, hA, rfl⟩, hxA⟩ := mem_setBiUnion_iff.mp hx
      exact mem_setBiUnion_iff.mpr ⟨_, ⟨A, Subset.trans hA h, rfl⟩, hxA⟩

/-- Two order sobrifications $\widehat{D}$ and $\widehat{E}$ are order-isomorphic if and only if the
Scott-closed set lattices $\Gamma(D)$ and $\Gamma(E)$ are order-isomorphic. -/
theorem nonempty_orderIso_iff_closeds :
    Nonempty (OrderSobrification D ≃o OrderSobrification E) ↔
      Nonempty (TopologicalSpace.Closeds (WithScott D) ≃o
        TopologicalSpace.Closeds (WithScott E)) :=
  ⟨fun ⟨i⟩ ↦ ⟨closedsOrderIsoOfOrderIso i⟩, fun ⟨e⟩ ↦ ⟨orderIsoOfClosedsOrderIso e⟩⟩

end IsoEquivalence

end OrderSobrification

end Papers.arxiv_1607_03286
