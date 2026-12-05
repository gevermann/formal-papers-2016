module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weng Kin Ho, Jean Goubault-Larrecq, Achim Jung, and Xiaoyong Xi, "The Ho-Zhao problem",
arXiv:1607.03286v2, https://arxiv.org/abs/1607.03286v2 (DOI: 10.23638/LMCS-14(1:7)2018).
Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1607_03286.HoXiIrreducibles
public import Papers.arxiv_1607_03286.JohnstoneDCPO
public import Papers.arxiv_1607_03286.OrderSobrification

/-!
# Order Sobrifications of $\mathcal{S}$ and $\mathcal{H}$, and the Ho--Zhao Problem

Formalization of the end of Section 3, Section 4, and Section 5.7 of Ho, Goubault-Larrecq, Jung,
and Xi, *The Ho-Zhao problem* (`arXiv:1607.03286v2`, LMCS 14(1:7) 2018):

1. **Order sobrification $\widehat{\mathcal{S}}$ of Johnstone's dcpo and non-idempotence**:
   the isomorphism $\widehat{\mathcal{S}} \cong \mathcal{S}^\top$, compactness of the top element
   of $\widehat{\mathcal{S}}$, Scott-closedness and irreducibility of the image of
   $\eta_{\mathcal{S}}$, separation of $\Gamma(\mathcal{S})$ from
   $\Gamma(\widehat{\mathcal{S}})$ via compactness of their top elements, and non-idempotence of
   the order sobrification monad ($\mu_{\mathcal{S}}$ is not injective and
   $\widehat{\widehat{\mathcal{S}}} \not\cong \widehat{\mathcal{S}}$).
2. **Order sobrification $\widehat{\mathcal{H}}$ of the Ho--Xi poset and resolution of the
   Ho--Zhao problem**:
   the classification $\widehat{\mathcal{H}} = \eta_{\mathcal{H}}(\mathcal{H}) \sqcup
   \{\mathord{\downarrow} L_s \mid s \in \mathbb{N}^*\}$, the order embedding
   $\mathcal{T} \hookrightarrow \widehat{\mathcal{H}}$, failure of compactness for all level
   downsets $\mathord{\downarrow} L_s$, density and non-closedness of
   $\eta_{\mathcal{H}}(\mathcal{H})$ in $\widehat{\mathcal{H}}$, the lattice isomorphism
   $\Gamma(\mathcal{H}) \cong \Gamma(\widehat{\mathcal{H}})$ (and frame isomorphism
   $\mathcal{O}(\mathcal{H}) \cong \mathcal{O}(\widehat{\mathcal{H}})$), non-isomorphism
   $\mathcal{H} \not\cong \widehat{\mathcal{H}}$, and refutation of $\Gamma$-faithfulness for
   $\mathbf{DCPO}$.

## Main declarations

- `Papers.arxiv_1607_03286.JohnstoneDCPO.orderSobrificationTop`,
  `Papers.arxiv_1607_03286.JohnstoneDCPO.instOrderTopOrderSobrification`,
  `Papers.arxiv_1607_03286.JohnstoneDCPO.orderSobrificationOrderIso`,
  `Papers.arxiv_1607_03286.JohnstoneDCPO.isCompactElement_top_orderSobrification`,
  `Papers.arxiv_1607_03286.JohnstoneDCPO.isClosed_range_unit`,
  `Papers.arxiv_1607_03286.JohnstoneDCPO.isIrreducible_range_unit`,
  `Papers.arxiv_1607_03286.JohnstoneDCPO.isCompactElement_top_closeds_orderSobrification`,
  `Papers.arxiv_1607_03286.JohnstoneDCPO.not_isCompactElement_top_closeds`,
  `Papers.arxiv_1607_03286.JohnstoneDCPO.not_injective_join`,
  `Papers.arxiv_1607_03286.JohnstoneDCPO.not_bijective_join`,
  `Papers.arxiv_1607_03286.JohnstoneDCPO.isEmpty_double_orderSobrification_orderIso`
- `Papers.arxiv_1607_03286.HoXiPoset.levelDownsetSobr`,
  `Papers.arxiv_1607_03286.HoXiPoset.orderSobrificationTop`,
  `Papers.arxiv_1607_03286.HoXiPoset.instOrderTopOrderSobrification`,
  `Papers.arxiv_1607_03286.HoXiPoset.eq_unit_or_eq_levelDownsetSobr`,
  `Papers.arxiv_1607_03286.HoXiPoset.unit_ne_levelDownsetSobr`,
  `Papers.arxiv_1607_03286.HoXiPoset.levelDownsetOrderEmbedding`,
  `Papers.arxiv_1607_03286.HoXiPoset.isLUB_range_levelDownsetSobr_cons`,
  `Papers.arxiv_1607_03286.HoXiPoset.not_isCompactElement_levelDownsetSobr`,
  `Papers.arxiv_1607_03286.HoXiPoset.closure_range_unit_eq_univ`,
  `Papers.arxiv_1607_03286.HoXiPoset.not_isClosed_range_unit`
- `Papers.arxiv_1607_03286.HoXiPoset.scottClosedsOrderIsoSobrification`,
  `Papers.arxiv_1607_03286.HoXiPoset.scottOpensOrderIsoSobrification`,
  `Papers.arxiv_1607_03286.HoXiPoset.isEmpty_orderIso_sobrification`
- `Papers.arxiv_1607_03286.exists_dcpo_scottCloseds_orderIso_and_isEmpty_orderIso`,
  `Papers.arxiv_1607_03286.not_isGammaFaithful_isDirectedComplete`,
  `Papers.arxiv_1607_03286.not_isGammaFaithful_isDirectedComplete_univ`

## Source correspondence

- `revision.tex`:
  - Section 3 (`\label{sec:johnstone's-countereg}`, lines 598--608):
    `Papers.arxiv_1607_03286.JohnstoneDCPO.orderSobrificationTop`,
    `Papers.arxiv_1607_03286.JohnstoneDCPO.instOrderTopOrderSobrification`,
    `Papers.arxiv_1607_03286.JohnstoneDCPO.orderSobrificationOrderIso`,
    `Papers.arxiv_1607_03286.JohnstoneDCPO.isCompactElement_top_orderSobrification`,
    `Papers.arxiv_1607_03286.JohnstoneDCPO.isClosed_range_unit`,
    `Papers.arxiv_1607_03286.JohnstoneDCPO.isIrreducible_range_unit`,
    `Papers.arxiv_1607_03286.JohnstoneDCPO.isCompactElement_top_closeds_orderSobrification`,
    `Papers.arxiv_1607_03286.JohnstoneDCPO.not_isCompactElement_top_closeds`,
    `Papers.arxiv_1607_03286.JohnstoneDCPO.not_injective_join`,
    `Papers.arxiv_1607_03286.JohnstoneDCPO.not_bijective_join`,
    `Papers.arxiv_1607_03286.JohnstoneDCPO.isEmpty_double_orderSobrification_orderIso`
  - Section 4 (`\label{sec:hoxi-informal}`, lines 657--671):
    `Papers.arxiv_1607_03286.HoXiPoset.levelDownsetSobr`,
    `Papers.arxiv_1607_03286.HoXiPoset.orderSobrificationTop`,
    `Papers.arxiv_1607_03286.HoXiPoset.instOrderTopOrderSobrification`,
    `Papers.arxiv_1607_03286.HoXiPoset.eq_unit_or_eq_levelDownsetSobr`,
    `Papers.arxiv_1607_03286.HoXiPoset.unit_ne_levelDownsetSobr`,
    `Papers.arxiv_1607_03286.HoXiPoset.levelDownsetOrderEmbedding`,
    `Papers.arxiv_1607_03286.HoXiPoset.isLUB_range_levelDownsetSobr_cons`,
    `Papers.arxiv_1607_03286.HoXiPoset.not_isCompactElement_levelDownsetSobr`,
    `Papers.arxiv_1607_03286.HoXiPoset.closure_range_unit_eq_univ`,
    `Papers.arxiv_1607_03286.HoXiPoset.not_isClosed_range_unit`
  - Section 4 & Section 5.7 (Theorem 4.1 `\label{thm:H=sobH}`,
    `\label{subsec: sobrification of hoxi}`, lines 678--680 & 851--888):
    `Papers.arxiv_1607_03286.HoXiPoset.scottClosedsOrderIsoSobrification`,
    `Papers.arxiv_1607_03286.HoXiPoset.scottOpensOrderIsoSobrification`
  - Section 4 (Corollary 4.2 `\label{cor:DCPO-not-faithful}`, lines 682--689):
    `Papers.arxiv_1607_03286.HoXiPoset.isEmpty_orderIso_sobrification`,
    `Papers.arxiv_1607_03286.exists_dcpo_scottCloseds_orderIso_and_isEmpty_orderIso`,
    `Papers.arxiv_1607_03286.not_isGammaFaithful_isDirectedComplete`,
    `Papers.arxiv_1607_03286.not_isGammaFaithful_isDirectedComplete_univ`
-/

@[expose] public section

universe u

open Set Topology Order

namespace Papers.arxiv_1607_03286

/-! ### Section 3: Order Sobrification of $\mathcal{S}$ and Non-Idempotence -/

namespace JohnstoneDCPO

/-- The top element `Set.univ` of `Papers.arxiv_1607_03286.OrderSobrification
Papers.arxiv_1607_03286.JohnstoneDCPO`. -/
def orderSobrificationTop : OrderSobrification JohnstoneDCPO :=
  ⟨Set.univ, isClosed_univ, isIrreducible_univ⟩

/-- Unfolding equation for `Papers.arxiv_1607_03286.JohnstoneDCPO.orderSobrificationTop`. -/
theorem orderSobrificationTop_def :
    orderSobrificationTop = ⟨Set.univ, isClosed_univ, isIrreducible_univ⟩ := rfl

@[simp]
theorem coe_orderSobrificationTop :
    (orderSobrificationTop : Set (WithScott JohnstoneDCPO)) = Set.univ := rfl

/-- `Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.JohnstoneDCPO` has greatest
element `Set.univ`. -/
instance instOrderTopOrderSobrification : OrderTop (OrderSobrification JohnstoneDCPO) where
  top := orderSobrificationTop
  le_top _ := Set.subset_univ _

private lemma coe_top_sobr :
    ((⊤ : OrderSobrification JohnstoneDCPO) : Set (WithScott JohnstoneDCPO)) = Set.univ := rfl

private lemma unit_ne_top (x : JohnstoneDCPO) :
    OrderSobrification.unit x ≠ (⊤ : OrderSobrification JohnstoneDCPO) := by
  intro h
  refine not_exists_isTop ⟨x, fun y ↦ ?_⟩
  have hy : WithScott.toScott y ∈ (⊤ : OrderSobrification JohnstoneDCPO) := trivial
  rw [← h, OrderSobrification.mem_unit_iff, WithScott.ofScott_toScott] at hy
  exact hy

private lemma eq_top_or_exists_unit (A : OrderSobrification JohnstoneDCPO) :
    A = ⊤ ∨ ∃ x : JohnstoneDCPO, A = OrderSobrification.unit x := by
  rcases isClosed_and_isIrreducible_iff_Iic.mp ⟨A.isClosed, A.isIrreducible⟩ with huniv | ⟨x, hx⟩
  · exact Or.inl (OrderSobrification.ext huniv)
  · refine Or.inr ⟨WithScott.ofScott x, OrderSobrification.ext ?_⟩
    rw [hx, OrderSobrification.coe_unit, WithScott.toScott_ofScott]

private lemma recTopCoe_unit_le_iff {a b : WithTop JohnstoneDCPO} :
    (WithTop.recTopCoe (⊤ : OrderSobrification JohnstoneDCPO) OrderSobrification.unit a :
      OrderSobrification JohnstoneDCPO) ≤
      WithTop.recTopCoe (⊤ : OrderSobrification JohnstoneDCPO) OrderSobrification.unit b ↔
      a ≤ b := by
  cases a with
  | top =>
    cases b with
    | top => simp
    | coe y =>
      simp only [WithTop.recTopCoe_top, WithTop.recTopCoe_coe, _root_.top_le_iff,
        WithTop.coe_ne_top, iff_false]
      exact unit_ne_top y
  | coe x =>
    cases b with
    | top => simp
    | coe y =>
      simp only [WithTop.recTopCoe_coe, WithTop.coe_le_coe]
      exact OrderSobrification.unitOrderEmbedding.le_iff_le

private lemma recTopCoe_unit_surjective :
    Function.Surjective (fun a : WithTop JohnstoneDCPO ↦
      (WithTop.recTopCoe (⊤ : OrderSobrification JohnstoneDCPO) OrderSobrification.unit a :
        OrderSobrification JohnstoneDCPO)) := by
  intro A
  rcases eq_top_or_exists_unit A with rfl | ⟨x, rfl⟩
  · exact ⟨⊤, rfl⟩
  · exact ⟨(x : WithTop JohnstoneDCPO), rfl⟩

/-- Order isomorphism $\widehat{\mathcal{S}} \cong \mathcal{S}^\top$ identifying the order
sobrification of Johnstone's dcpo with `WithTop Papers.arxiv_1607_03286.JohnstoneDCPO`, sending `⊤`
to `⊤` and `Papers.arxiv_1607_03286.OrderSobrification.unit x` to `(x : WithTop
Papers.arxiv_1607_03286.JohnstoneDCPO)`. -/
noncomputable def orderSobrificationOrderIso :
    OrderSobrification JohnstoneDCPO ≃o WithTop JohnstoneDCPO :=
  (RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun a : WithTop JohnstoneDCPO ↦
      (WithTop.recTopCoe (⊤ : OrderSobrification JohnstoneDCPO) OrderSobrification.unit a :
        OrderSobrification JohnstoneDCPO))
      (by intro _ _; exact recTopCoe_unit_le_iff))
      (by exact recTopCoe_unit_surjective)).symm

@[simp]
theorem orderSobrificationOrderIso_symm_coe (x : JohnstoneDCPO) :
    orderSobrificationOrderIso.symm (x : WithTop JohnstoneDCPO) = OrderSobrification.unit x := rfl

@[simp]
theorem orderSobrificationOrderIso_unit (x : JohnstoneDCPO) :
    orderSobrificationOrderIso (OrderSobrification.unit x) = (x : WithTop JohnstoneDCPO) :=
  orderSobrificationOrderIso.symm.injective (by simp)

/-- The top element `⊤` of `Papers.arxiv_1607_03286.OrderSobrification
Papers.arxiv_1607_03286.JohnstoneDCPO` is compact in the domain-theoretic sense: no directed family
of principal downsets can reach `⊤`. -/
theorem isCompactElement_top_orderSobrification :
    IsCompactElement (⊤ : OrderSobrification JohnstoneDCPO) := by
  intro S u hne hdir hlub hle
  by_contra! hnot
  have hall : ∀ A ∈ S, ∃ x : JohnstoneDCPO, A = OrderSobrification.unit x := by
    intro A hAS
    refine (eq_top_or_exists_unit A).resolve_left ?_
    rintro rfl
    exact hnot ⊤ hAS le_rfl
  let D₀ : Set JohnstoneDCPO := OrderSobrification.unit ⁻¹' S
  have hD₀ne : D₀.Nonempty := by
    obtain ⟨A₀, hA₀⟩ := hne
    obtain ⟨x₀, rfl⟩ := hall A₀ hA₀
    exact ⟨x₀, hA₀⟩
  have hD₀dir : DirectedOn (· ≤ ·) D₀ := by
    intro x hx y hy
    obtain ⟨C, hCS, hxC, hyC⟩ := hdir _ hx _ hy
    obtain ⟨z, rfl⟩ := hall C hCS
    exact ⟨z, hCS, OrderSobrification.unitOrderEmbedding.le_iff_le.mp hxC,
      OrderSobrification.unitOrderEmbedding.le_iff_le.mp hyC⟩
  obtain ⟨x_sup, hx_sup⟩ := IsDirectedComplete.exists_isLUB hD₀ne hD₀dir
  have himg : OrderSobrification.unit '' D₀ = S := by
    ext A
    refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hAS ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hall A hAS
    exact ⟨x, hAS, rfl⟩
  have hlub' : IsLUB S (OrderSobrification.unit x_sup) :=
    himg ▸ OrderSobrification.scottContinuous_unit hD₀ne hD₀dir hx_sup
  have hueq : u = OrderSobrification.unit x_sup := hlub.unique hlub'
  exact unit_ne_top x_sup (hueq.symm.trans (_root_.top_le_iff.mp hle))

private lemma mem_toScott_image_range_unit_iff
    {A : WithScott (OrderSobrification JohnstoneDCPO)} :
    A ∈ WithScott.toScott '' Set.range (OrderSobrification.unit (D := JohnstoneDCPO)) ↔
      WithScott.ofScott A ≠ ⊤ := by
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [WithScott.ofScott_toScott]
    exact unit_ne_top x
  · intro hne
    obtain ⟨x, hx⟩ := (eq_top_or_exists_unit (WithScott.ofScott A)).resolve_left hne
    exact ⟨OrderSobrification.unit x, ⟨x, rfl⟩,
      WithScott.ofScott.injective (by rw [WithScott.ofScott_toScott, hx])⟩

/-- The image of $\mathcal{S}$ under the monad unit $\eta_{\mathcal{S}}$ is Scott-closed in
`Topology.WithScott (Papers.arxiv_1607_03286.OrderSobrification
Papers.arxiv_1607_03286.JohnstoneDCPO)`. -/
theorem isClosed_range_unit :
    IsClosed (WithScott.toScott '' Set.range (OrderSobrification.unit (D := JohnstoneDCPO))) := by
  rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  refine ⟨fun A_hi A_lo hle hhi ↦ ?_, fun 𝒮 h𝒮 hne hdir w hw ↦ ?_⟩
  · rw [mem_toScott_image_range_unit_iff] at hhi ⊢
    intro htop
    apply hhi
    have hle' : WithScott.ofScott A_lo ≤ WithScott.ofScott A_hi := hle
    rw [htop, _root_.top_le_iff] at hle'
    exact hle'
  · rw [mem_toScott_image_range_unit_iff]
    intro htop
    have hlub : IsLUB (WithScott.ofScott '' 𝒮) (⊤ : OrderSobrification JohnstoneDCPO) := by
      refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact htop ▸ hw.1 hx, fun b hb ↦ ?_⟩
      exact htop ▸ @hw.2 (WithScott.toScott b) fun x hx ↦ hb (Set.mem_image_of_mem _ hx)
    obtain ⟨_, ⟨A, hA𝒮, rfl⟩, htop_le⟩ := isCompactElement_top_orderSobrification
      (WithScott.ofScott '' 𝒮) ⊤ (hne.image _) (directedOn_image.mpr hdir) hlub le_rfl
    exact (mem_toScott_image_range_unit_iff.mp (h𝒮 hA𝒮)) (_root_.top_le_iff.mp htop_le)

/-- The image of $\mathcal{S}$ under the monad unit $\eta_{\mathcal{S}}$ is Scott-irreducible in
`Topology.WithScott (Papers.arxiv_1607_03286.OrderSobrification
Papers.arxiv_1607_03286.JohnstoneDCPO)`. -/
theorem isIrreducible_range_unit :
    IsIrreducible
      (WithScott.toScott '' Set.range (OrderSobrification.unit (D := JohnstoneDCPO))) := by
  have himg : (WithScott.toScott ∘ OrderSobrification.unit (D := JohnstoneDCPO) ∘
      WithScott.ofScott) '' (Set.univ : Set (WithScott JohnstoneDCPO)) =
      WithScott.toScott '' Set.range (OrderSobrification.unit (D := JohnstoneDCPO)) := by
    ext A
    simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply, Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨WithScott.ofScott x, rfl⟩, hx⟩,
      fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨WithScott.toScott x, by simpa using hx⟩⟩
  rw [← himg]
  exact isIrreducible_univ.image _ OrderSobrification.continuous_unit.continuousOn

/-- The largest element `⊤` of the Scott-closed set lattice
$\Gamma(\widehat{\mathcal{S}})$ is compact. -/
theorem isCompactElement_top_closeds_orderSobrification :
    IsCompactElement
      (⊤ : TopologicalSpace.Closeds (WithScott (OrderSobrification JohnstoneDCPO))) := by
  intro S u hne hdir hlub hle
  by_contra! hnot
  let Bcl : TopologicalSpace.Closeds (WithScott (OrderSobrification JohnstoneDCPO)) :=
    ⟨WithScott.toScott '' Set.range (OrderSobrification.unit (D := JohnstoneDCPO)),
      isClosed_range_unit⟩
  have hBne_top : ¬ ⊤ ≤ Bcl := by
    intro htop
    have hmem : WithScott.toScott (⊤ : OrderSobrification JohnstoneDCPO) ∈ Bcl :=
      htop (Set.mem_univ _)
    exact (mem_toScott_image_range_unit_iff.mp hmem) rfl
  have hub : Bcl ∈ upperBounds S := by
    intro C hCS A hAC
    change A ∈ WithScott.toScott '' Set.range (OrderSobrification.unit (D := JohnstoneDCPO))
    rw [mem_toScott_image_range_unit_iff]
    intro hAtop
    apply hnot C hCS
    intro y _
    have hlow : IsLowerSet (C : Set (WithScott (OrderSobrification JohnstoneDCPO))) :=
      IsScott.isLowerSet_of_isClosed C.isClosed
    have hyA : y ≤ A := by
      change WithScott.ofScott y ≤ WithScott.ofScott A
      rw [hAtop]
      exact le_top
    exact hlow hyA hAC
  exact hBne_top (hle.trans (hlub.2 hub))

private lemma isClosed_boundedFiniteLevel (n : ℕ) :
    IsClosed {x : WithScott JohnstoneDCPO |
      ∃ m k : ℕ, k ≤ n ∧ WithScott.ofScott x = ⟨m, (k : WithTop ℕ)⟩} := by
  rw [isClosed_iff]
  refine ⟨fun x y hyx ⟨m, k, hkn, hx⟩ ↦ ?_, fun m N hNinf hNA ↦ ?_⟩
  · rcases hy : WithScott.ofScott y with ⟨m', l⟩
    have hle : (⟨m', l⟩ : JohnstoneDCPO) ≤ ⟨m, (k : WithTop ℕ)⟩ := by
      rw [← hy, ← hx]
      exact hyx
    cases l with
    | top =>
      exact absurd (congrArg JohnstoneDCPO.level (top_le_iff.mp hle)) WithTop.coe_ne_top
    | coe j =>
      obtain ⟨rfl, hjk⟩ := coe_le_coe_iff.mp hle
      exact ⟨m', j, hjk.trans hkn, hy⟩
  · have hsub : N ⊆ Set.Iic n := by
      intro j hjN
      obtain ⟨_, k, hkn, heq⟩ := hNA j hjN
      rw [WithScott.ofScott_toScott] at heq
      have hjk : j = k := WithTop.coe_inj.mp (congrArg JohnstoneDCPO.level heq)
      exact hjk ▸ hkn
    exact (hNinf ((Set.finite_le_nat n).subset hsub)).elim

/-- The largest element `⊤` of the Scott-closed set lattice $\Gamma(\mathcal{S})$ is not compact:
it is the directed supremum of the proper Scott-closed finite-level downsets
$\mathord{\downarrow} L_n$. -/
theorem not_isCompactElement_top_closeds :
    ¬ IsCompactElement (⊤ : TopologicalSpace.Closeds (WithScott JohnstoneDCPO)) := by
  intro hcomp
  let C : ℕ → TopologicalSpace.Closeds (WithScott JohnstoneDCPO) := fun n ↦
    ⟨{x | ∃ m k : ℕ, k ≤ n ∧ WithScott.ofScott x = ⟨m, (k : WithTop ℕ)⟩},
      isClosed_boundedFiniteLevel n⟩
  have hmono : Monotone C := fun n₁ n₂ hn x ⟨m, k, hk, hx⟩ ↦ ⟨m, k, hk.trans hn, hx⟩
  let S : Set (TopologicalSpace.Closeds (WithScott JohnstoneDCPO)) := Set.range C
  have hne : S.Nonempty := ⟨C 0, 0, rfl⟩
  have hdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    exact ⟨C (max n₁ n₂), ⟨max n₁ n₂, rfl⟩, hmono (le_max_left n₁ n₂),
      hmono (le_max_right n₁ n₂)⟩
  have hlub : IsLUB S ⊤ := by
    refine ⟨fun _ _ ↦ le_top, fun B hB x _ ↦ ?_⟩
    have hfinB : ∀ m k : ℕ, WithScott.toScott ⟨m, (k : WithTop ℕ)⟩ ∈ B := fun m k ↦
      hB ⟨k, rfl⟩ ⟨m, k, le_rfl, rfl⟩
    rcases hx : WithScott.ofScott x with ⟨m, l⟩
    rw [WithScott.ofScott.injective hx]
    cases l with
    | coe k => exact hfinB m k
    | top =>
      exact (isClosed_iff.mp B.isClosed).2 m Set.univ Set.infinite_univ fun k _ ↦ hfinB m k
  obtain ⟨_, ⟨n, rfl⟩, htop_le⟩ := hcomp S ⊤ hne hdir hlub le_rfl
  obtain ⟨_, k, _, heq⟩ := htop_le (Set.mem_univ (WithScott.toScott ⟨0, ⊤⟩))
  rw [WithScott.ofScott_toScott] at heq
  exact WithTop.top_ne_coe (congrArg JohnstoneDCPO.level heq)

private def rangeUnitSobr : OrderSobrification (OrderSobrification JohnstoneDCPO) :=
  ⟨WithScott.toScott '' Set.range (OrderSobrification.unit (D := JohnstoneDCPO)),
    isClosed_range_unit, isIrreducible_range_unit⟩

private lemma rangeUnitSobr_ne_unit_top :
    rangeUnitSobr ≠ OrderSobrification.unit (⊤ : OrderSobrification JohnstoneDCPO) := by
  intro heq
  have hmem : WithScott.toScott (⊤ : OrderSobrification JohnstoneDCPO) ∈
      OrderSobrification.unit (⊤ : OrderSobrification JohnstoneDCPO) :=
    OrderSobrification.mem_unit_iff.mpr le_rfl
  rw [← heq] at hmem
  exact (mem_toScott_image_range_unit_iff.mp hmem) rfl

/-- Non-idempotence of the order sobrification monad: the multiplication map
$\mu_{\mathcal{S}} : \widehat{\widehat{\mathcal{S}}} \to \widehat{\mathcal{S}}$ is not
injective. -/
theorem not_injective_join :
    ¬ Function.Injective (OrderSobrification.join (D := JohnstoneDCPO)) := by
  intro hinj
  have hjoin : OrderSobrification.join rangeUnitSobr = (⊤ : OrderSobrification JohnstoneDCPO) := by
    apply OrderSobrification.ext
    ext x
    simp only [SetLike.mem_coe, OrderSobrification.mem_join_iff, coe_top_sobr, Set.mem_univ,
      iff_true]
    exact ⟨WithScott.toScott (OrderSobrification.unit (WithScott.ofScott x)),
      ⟨OrderSobrification.unit (WithScott.ofScott x), ⟨WithScott.ofScott x, rfl⟩, rfl⟩,
      OrderSobrification.mem_unit_iff.mpr le_rfl⟩
  have heq : OrderSobrification.join rangeUnitSobr =
      OrderSobrification.join (OrderSobrification.unit (⊤ : OrderSobrification JohnstoneDCPO)) := by
    rw [hjoin, OrderSobrification.join_unit]
  exact rangeUnitSobr_ne_unit_top (hinj heq)

/-- Non-idempotence of the order sobrification monad: the multiplication map
$\mu_{\mathcal{S}} : \widehat{\widehat{\mathcal{S}}} \to \widehat{\mathcal{S}}$ is not
bijective. -/
theorem not_bijective_join :
    ¬ Function.Bijective (OrderSobrification.join (D := JohnstoneDCPO)) :=
  fun h ↦ not_injective_join h.1

/-- Non-idempotence of order sobrification up to order isomorphism: the double order sobrification
$\widehat{\widehat{\mathcal{S}}}$ is not order-isomorphic to $\widehat{\mathcal{S}}$, since
$\widehat{\widehat{\mathcal{S}}}$ possesses a greatest element strictly below its top element
whereas $\widehat{\mathcal{S}}$ does not. -/
theorem isEmpty_double_orderSobrification_orderIso :
    IsEmpty (OrderSobrification (OrderSobrification JohnstoneDCPO) ≃o
      OrderSobrification JohnstoneDCPO) := by
  refine ⟨fun e ↦ ?_⟩
  let T₂ : OrderSobrification (OrderSobrification JohnstoneDCPO) :=
    OrderSobrification.unit (⊤ : OrderSobrification JohnstoneDCPO)
  have hle_T₂ : ∀ X : OrderSobrification (OrderSobrification JohnstoneDCPO), X ≤ T₂ :=
    fun _ _ _ ↦ OrderSobrification.mem_unit_iff.mpr le_top
  have hB_lt_T₂ : rangeUnitSobr < T₂ :=
    lt_of_le_of_ne (hle_T₂ rangeUnitSobr) rangeUnitSobr_ne_unit_top
  have hlt_T₂_le : ∀ X : OrderSobrification (OrderSobrification JohnstoneDCPO),
      X < T₂ → X ≤ rangeUnitSobr := by
    intro X hlt A hAX
    change A ∈ WithScott.toScott '' Set.range (OrderSobrification.unit (D := JohnstoneDCPO))
    rw [mem_toScott_image_range_unit_iff]
    intro hAtop
    refine hlt.not_ge fun y _ ↦ ?_
    have hyA : y ≤ A := by
      change WithScott.ofScott y ≤ WithScott.ofScott A
      rw [hAtop]
      exact le_top
    exact X.isLowerSet hyA hAX
  have heT₂ : e T₂ = ⊤ :=
    le_antisymm le_top (e.symm_apply_le.mp (hle_T₂ (e.symm ⊤)))
  have heB_lt : e rangeUnitSobr < ⊤ := by
    rw [← heT₂]
    exact e.lt_iff_lt.mpr hB_lt_T₂
  obtain ⟨x, hx⟩ := (eq_top_or_exists_unit (e rangeUnitSobr)).resolve_left heB_lt.ne
  refine not_exists_isTop ⟨x, fun z ↦ ?_⟩
  have hz_lt : OrderSobrification.unit z < (⊤ : OrderSobrification JohnstoneDCPO) :=
    lt_of_le_of_ne le_top (unit_ne_top z)
  have hsymm_lt : e.symm (OrderSobrification.unit z) < T₂ := by
    have hsymm_T₂ : e.symm ⊤ = T₂ := e.injective (by rw [e.apply_symm_apply, heT₂])
    rw [← hsymm_T₂]
    exact e.symm.lt_iff_lt.mpr hz_lt
  have hle_B : e.symm (OrderSobrification.unit z) ≤ rangeUnitSobr :=
    hlt_T₂_le _ hsymm_lt
  have hunit_le : OrderSobrification.unit z ≤ OrderSobrification.unit x := by
    rw [← hx]
    exact e.symm_apply_le.mp hle_B
  exact OrderSobrification.unitOrderEmbedding.le_iff_le.mp hunit_le

end JohnstoneDCPO

/-! ### Section 4 & Section 5.7: Order Sobrification of $\mathcal{H}$ and Theorem 4.1 -/

namespace HoXiPoset

/-- The level downset $\mathord{\downarrow} L_s$ viewed as an element of the order sobrification
`Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.HoXiPoset`. -/
def levelDownsetSobr (s : List ℕ) : OrderSobrification HoXiPoset :=
  ⟨levelDownset s, isClosed_levelDownset s, isIrreducible_levelDownset s⟩

/-- Unfolding equation for `Papers.arxiv_1607_03286.HoXiPoset.levelDownsetSobr`. -/
theorem levelDownsetSobr_def (s : List ℕ) :
    levelDownsetSobr s = ⟨levelDownset s, isClosed_levelDownset s, isIrreducible_levelDownset s⟩ :=
  rfl

@[simp]
theorem coe_levelDownsetSobr (s : List ℕ) :
    (levelDownsetSobr s : Set (WithScott HoXiPoset)) = levelDownset s := rfl

@[simp, grind =]
theorem mem_levelDownsetSobr_iff {s : List ℕ} {x : WithScott HoXiPoset} :
    x ∈ levelDownsetSobr s ↔ ∃ m : ℕ, WithScott.ofScott x ≤ ⟨m, s⟩ := Iff.rfl

/-- The top element $\mathord{\downarrow} L_\varepsilon = \mathcal{H}$ of
`Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.HoXiPoset`. -/
def orderSobrificationTop : OrderSobrification HoXiPoset :=
  levelDownsetSobr []

/-- Unfolding equation for `Papers.arxiv_1607_03286.HoXiPoset.orderSobrificationTop`. -/
theorem orderSobrificationTop_def : orderSobrificationTop = levelDownsetSobr [] := rfl

@[simp]
theorem coe_orderSobrificationTop :
    (orderSobrificationTop : Set (WithScott HoXiPoset)) = Set.univ :=
  levelDownset_nil

/-- `Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.HoXiPoset` has greatest
element `levelDownsetSobr []`. -/
instance instOrderTopOrderSobrification : OrderTop (OrderSobrification HoXiPoset) where
  top := orderSobrificationTop
  le_top _ x _ := by
    change x ∈ levelDownset []
    rw [levelDownset_nil]
    exact Set.mem_univ x

@[simp]
theorem coe_top_orderSobrification :
    ((⊤ : OrderSobrification HoXiPoset) : Set (WithScott HoXiPoset)) = Set.univ :=
  levelDownset_nil

/-- Every element of `Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.HoXiPoset`
is either a principal ideal `Papers.arxiv_1607_03286.OrderSobrification.unit x` or a level downset
`levelDownsetSobr s`. -/
theorem eq_unit_or_eq_levelDownsetSobr (A : OrderSobrification HoXiPoset) :
    (∃ x : HoXiPoset, A = OrderSobrification.unit x) ∨
      ∃ s : List ℕ, A = levelDownsetSobr s := by
  rcases isClosed_and_isIrreducible_iff_Iic.mp ⟨A.isClosed, A.isIrreducible⟩ with
    ⟨x, hx⟩ | ⟨s, hs⟩
  · refine Or.inl ⟨WithScott.ofScott x, OrderSobrification.ext ?_⟩
    rw [hx, OrderSobrification.coe_unit, WithScott.toScott_ofScott]
  · exact Or.inr ⟨s, OrderSobrification.ext hs⟩

/-- No principal ideal `Papers.arxiv_1607_03286.OrderSobrification.unit x` in
`Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.HoXiPoset` is equal to a level
downset `levelDownsetSobr s`. -/
theorem unit_ne_levelDownsetSobr (x : HoXiPoset) (s : List ℕ) :
    OrderSobrification.unit x ≠ levelDownsetSobr s :=
  fun h ↦ Iic_ne_levelDownset (WithScott.toScott x) s (congrArg SetLike.coe h)

/-- Order embedding $\mathcal{T} \hookrightarrow \widehat{\mathcal{H}}$ sending a tree node
`⟨s⟩ : Papers.arxiv_1607_03286.HoXiTree` to its level downset `levelDownsetSobr s`. -/
def levelDownsetOrderEmbedding : HoXiTree ↪o OrderSobrification HoXiPoset where
  toFun t := levelDownsetSobr t.word
  inj' := by
    rintro ⟨s₁⟩ ⟨s₂⟩ h
    exact congrArg HoXiTree.mk (levelDownset_injective (congrArg SetLike.coe h))
  map_rel_iff' := levelDownset_subset_levelDownset_iff

@[simp]
theorem levelDownsetOrderEmbedding_apply (t : HoXiTree) :
    levelDownsetOrderEmbedding t = levelDownsetSobr t.word := rfl

private lemma monotone_levelDownsetSobr_cons (s : List ℕ) :
    Monotone (fun n : ℕ ↦ levelDownsetSobr (n :: s)) := by
  intro n₁ n₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hpos : (⟨0, n₁ :: s⟩ : HoXiPoset) < ⟨0, n₂ :: s⟩ :=
      lt_iff_cases.mpr (Or.inl (lt1_iff.mpr ⟨n₁, n₂, s, rfl, rfl, rfl, hlt⟩))
    have htree : (⟨n₁ :: s⟩ : HoXiTree) ≤ ⟨n₂ :: s⟩ := by
      simpa only [levelProj_def] using monotone_levelProj hpos.le
    exact levelDownset_subset_levelDownset_iff.mpr htree

/-- For every word `s : List ℕ`, `levelDownsetSobr s` is the least upper bound in
`Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.HoXiPoset` of the ascending
chain `(levelDownsetSobr (n :: s))_{n : ℕ}`. -/
theorem isLUB_range_levelDownsetSobr_cons (s : List ℕ) :
    IsLUB (Set.range fun n : ℕ ↦ levelDownsetSobr (n :: s)) (levelDownsetSobr s) := by
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩ x hx
    change x ∈ levelDownset s
    rw [← closure_iUnion_levelDownset_cons s]
    exact subset_closure (Set.mem_iUnion.mpr ⟨n, hx⟩)
  · change levelDownset s ⊆ (B : Set (WithScott HoXiPoset))
    rw [← closure_iUnion_levelDownset_cons s]
    exact B.isClosed.closure_subset_iff.mpr (Set.iUnion_subset fun n ↦ hB ⟨n, rfl⟩)

/-- No level downset `levelDownsetSobr s` is a compact element of
`Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.HoXiPoset`. -/
theorem not_isCompactElement_levelDownsetSobr (s : List ℕ) :
    ¬ IsCompactElement (levelDownsetSobr s) := by
  intro hcomp
  let f : ℕ → OrderSobrification HoXiPoset := fun n ↦ levelDownsetSobr (n :: s)
  have hmono : Monotone f := monotone_levelDownsetSobr_cons s
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  have hdir : DirectedOn (· ≤ ·) (Set.range f) := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    exact ⟨f (max n₁ n₂), ⟨max n₁ n₂, rfl⟩, hmono (le_max_left n₁ n₂),
      hmono (le_max_right n₁ n₂)⟩
  have hlub : IsLUB (Set.range f) (levelDownsetSobr s) := isLUB_range_levelDownsetSobr_cons s
  obtain ⟨_, ⟨n, rfl⟩, hle⟩ := hcomp (Set.range f) (levelDownsetSobr s) hne hdir hlub le_rfl
  have heq : levelDownset (n :: s) = levelDownset s :=
    congrArg SetLike.coe (le_antisymm (hlub.1 ⟨n, rfl⟩) hle)
  have hlen : (n :: s).length = s.length :=
    congrArg List.length (levelDownset_injective heq)
  simp only [List.length_cons] at hlen
  omega

private lemma mem_of_isClosed_of_unit_mem_levelDownset
    {𝒞 : Set (WithScott (OrderSobrification HoXiPoset))} (h𝒞 : IsClosed 𝒞) (s : List ℕ)
    (hunit : ∀ x ∈ levelDownset s,
      WithScott.toScott (OrderSobrification.unit (WithScott.ofScott x)) ∈ 𝒞) :
    WithScott.toScott (levelDownsetSobr s) ∈ 𝒞 := by
  have hlow : IsLowerSet 𝒞 := IsScott.isLowerSet_of_isClosed h𝒞
  have hdsc : DirSupClosed 𝒞 := IsScott.dirSupClosed_of_isClosed h𝒞
  let g : ℕ → WithScott (OrderSobrification HoXiPoset) :=
    fun m ↦ WithScott.toScott (levelDownsetSobr (m :: s))
  have hsub : Set.range g ⊆ 𝒞 := by
    rintro _ ⟨m, rfl⟩
    have hm_mem : WithScott.toScott ⟨m, s⟩ ∈ levelDownset s :=
      mem_levelDownset_iff.mpr ⟨m, le_rfl⟩
    have hm_unit : WithScott.toScott (OrderSobrification.unit ⟨m, s⟩) ∈ 𝒞 := by
      simpa only [WithScott.ofScott_toScott] using hunit (WithScott.toScott ⟨m, s⟩) hm_mem
    have hle : levelDownsetSobr (m :: s) ≤ OrderSobrification.unit ⟨m, s⟩ :=
      levelDownset_cons_subset m s
    exact hlow hle hm_unit
  have hmono : Monotone (fun m : ℕ ↦ levelDownsetSobr (m :: s)) :=
    monotone_levelDownsetSobr_cons s
  have hdir : DirectedOn (· ≤ ·) (Set.range g) := by
    rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩
    exact ⟨g (max m₁ m₂), ⟨max m₁ m₂, rfl⟩, hmono (le_max_left m₁ m₂),
      hmono (le_max_right m₁ m₂)⟩
  have hlub₀ := isLUB_range_levelDownsetSobr_cons s
  have hlub : IsLUB (Set.range g) (WithScott.toScott (levelDownsetSobr s)) :=
    ⟨by rintro _ ⟨m, rfl⟩; exact hlub₀.1 ⟨m, rfl⟩,
     fun B hB ↦ @hlub₀.2 (WithScott.ofScott B) (by rintro _ ⟨m, rfl⟩; exact hB ⟨m, rfl⟩)⟩
  exact hdsc hsub ⟨g 0, 0, rfl⟩ hdir hlub

/-- The Scott closure of the image of $\eta_{\mathcal{H}}$ in `Topology.WithScott
(Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.HoXiPoset)` is the entire space
`Set.univ`. -/
theorem closure_range_unit_eq_univ :
    closure (WithScott.toScott '' Set.range (OrderSobrification.unit (D := HoXiPoset))) =
      Set.univ := by
  let B : Set (WithScott (OrderSobrification HoXiPoset)) :=
    WithScott.toScott '' Set.range (OrderSobrification.unit (D := HoXiPoset))
  have htop : WithScott.toScott (levelDownsetSobr []) ∈ closure B :=
    mem_of_isClosed_of_unit_mem_levelDownset isClosed_closure [] fun x _ ↦
      subset_closure ⟨OrderSobrification.unit (WithScott.ofScott x),
        ⟨WithScott.ofScott x, rfl⟩, rfl⟩
  have hlow : IsLowerSet (closure B) := IsScott.isLowerSet_of_isClosed isClosed_closure
  refine Set.eq_univ_of_forall fun A ↦ ?_
  have hle : A ≤ WithScott.toScott (levelDownsetSobr []) :=
    le_top (a := WithScott.ofScott A)
  exact hlow hle htop

/-- Unlike in Johnstone's dcpo $\mathcal{S}$, the image of $\mathcal{H}$ under $\eta_{\mathcal{H}}$
is not Scott-closed in `Topology.WithScott (Papers.arxiv_1607_03286.OrderSobrification
Papers.arxiv_1607_03286.HoXiPoset)`. -/
theorem not_isClosed_range_unit :
    ¬ IsClosed (WithScott.toScott '' Set.range (OrderSobrification.unit (D := HoXiPoset))) := by
  intro hcl
  have huniv : WithScott.toScott '' Set.range (OrderSobrification.unit (D := HoXiPoset)) =
      Set.univ := by
    rw [← hcl.closure_eq, closure_range_unit_eq_univ]
  have hmem : WithScott.toScott (levelDownsetSobr []) ∈
      WithScott.toScott '' Set.range (OrderSobrification.unit (D := HoXiPoset)) := by
    rw [huniv]
    exact Set.mem_univ _
  obtain ⟨_, ⟨x, rfl⟩, heq⟩ := hmem
  exact unit_ne_levelDownsetSobr x [] (WithScott.toScott.injective heq)

/-- Order isomorphism $\Gamma(\mathcal{H}) \cong \Gamma(\widehat{\mathcal{H}})$ between the
Scott-closed set lattices of `Papers.arxiv_1607_03286.HoXiPoset` and its order sobrification
`Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.HoXiPoset`, given in the forward
direction by the counit map $C \mapsto \{A \in \widehat{\mathcal{H}} \mid A \subseteq C\}$ and in
the inverse direction by preimage under $\eta_{\mathcal{H}}$. -/
def scottClosedsOrderIsoSobrification :
    TopologicalSpace.Closeds (WithScott HoXiPoset) ≃o
      TopologicalSpace.Closeds (WithScott (OrderSobrification HoXiPoset)) where
  toFun C := ⟨OrderSobrification.counitCloseds C,
    OrderSobrification.isClosed_counitCloseds C.isClosed⟩
  invFun 𝒞 :=
    ⟨(WithScott.toScott ∘ OrderSobrification.unit ∘ WithScott.ofScott) ⁻¹' 𝒞,
      𝒞.isClosed.preimage OrderSobrification.continuous_unit⟩
  left_inv C := by
    ext x
    simp only [TopologicalSpace.Closeds.coe_mk, Set.mem_preimage, Function.comp_apply,
      OrderSobrification.mem_counitCloseds_iff, WithScott.ofScott_toScott,
      OrderSobrification.coe_unit, WithScott.toScott_ofScott]
    exact ⟨fun h ↦ h (Set.mem_Iic.mpr le_rfl),
      fun hx ↦ (IsScott.isLowerSet_of_isClosed C.isClosed).Iic_subset hx⟩
  right_inv 𝒞 := by
    ext A_s
    simp only [TopologicalSpace.Closeds.coe_mk, OrderSobrification.mem_counitCloseds_iff]
    refine ⟨fun hsub ↦ ?_, fun hmem x hxA ↦ ?_⟩
    · rcases eq_unit_or_eq_levelDownsetSobr (WithScott.ofScott A_s) with ⟨x, hx⟩ | ⟨s, hs⟩
      · have hxA : WithScott.toScott x ∈
            ((WithScott.ofScott A_s : OrderSobrification HoXiPoset) :
              Set (WithScott HoXiPoset)) := by
          rw [hx, SetLike.mem_coe, OrderSobrification.mem_unit_iff, WithScott.ofScott_toScott]
        have hmem := hsub hxA
        simp only [Set.mem_preimage, Function.comp_apply, WithScott.ofScott_toScott, ← hx,
          WithScott.toScott_ofScott] at hmem
        exact hmem
      · have hmem : WithScott.toScott (levelDownsetSobr s) ∈ 𝒞 :=
          mem_of_isClosed_of_unit_mem_levelDownset 𝒞.isClosed s fun x hx ↦ by
            apply hsub
            rw [hs]
            exact hx
        rwa [← hs, WithScott.toScott_ofScott] at hmem
    · simp only [Set.mem_preimage, Function.comp_apply]
      have hlow : IsLowerSet (𝒞 : Set (WithScott (OrderSobrification HoXiPoset))) :=
        IsScott.isLowerSet_of_isClosed 𝒞.isClosed
      have hle : OrderSobrification.unit (WithScott.ofScott x) ≤ WithScott.ofScott A_s :=
        fun _ hy ↦ (WithScott.ofScott A_s).isLowerSet hy hxA
      exact hlow hle hmem
  map_rel_iff' {C₁ C₂} := by
    change OrderSobrification.counitCloseds (C₁ : Set (WithScott HoXiPoset)) ⊆
        OrderSobrification.counitCloseds (C₂ : Set (WithScott HoXiPoset)) ↔
      (C₁ : Set (WithScott HoXiPoset)) ⊆ (C₂ : Set (WithScott HoXiPoset))
    refine ⟨fun h x hx ↦ ?_, fun h A hA x hx ↦ h (hA hx)⟩
    have hu : WithScott.toScott (OrderSobrification.unit (WithScott.ofScott x)) ∈
        OrderSobrification.counitCloseds (C₁ : Set (WithScott HoXiPoset)) := by
      rw [OrderSobrification.mem_counitCloseds_iff, WithScott.ofScott_toScott,
        OrderSobrification.coe_unit, WithScott.toScott_ofScott]
      exact (IsScott.isLowerSet_of_isClosed C₁.isClosed).Iic_subset hx
    have hu₂ := h hu
    rw [OrderSobrification.mem_counitCloseds_iff, WithScott.ofScott_toScott] at hu₂
    exact hu₂ (OrderSobrification.mem_unit_iff.mpr le_rfl)

@[simp]
theorem scottClosedsOrderIsoSobrification_apply
    (C : TopologicalSpace.Closeds (WithScott HoXiPoset)) :
    (scottClosedsOrderIsoSobrification C :
      Set (WithScott (OrderSobrification HoXiPoset))) = OrderSobrification.counitCloseds C := rfl

@[simp]
theorem scottClosedsOrderIsoSobrification_symm_apply
    (𝒞 : TopologicalSpace.Closeds (WithScott (OrderSobrification HoXiPoset))) :
    (scottClosedsOrderIsoSobrification.symm 𝒞 : Set (WithScott HoXiPoset)) =
      (WithScott.toScott ∘ OrderSobrification.unit ∘ WithScott.ofScott) ⁻¹' 𝒞 := rfl

/-- Order isomorphism $\mathcal{O}(\mathcal{H}) \cong \mathcal{O}(\widehat{\mathcal{H}})$ between
the frames of Scott-open subsets of `Papers.arxiv_1607_03286.HoXiPoset` and its order sobrification
`Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.HoXiPoset`. -/
def scottOpensOrderIsoSobrification :
    TopologicalSpace.Opens (WithScott HoXiPoset) ≃o
      TopologicalSpace.Opens (WithScott (OrderSobrification HoXiPoset)) where
  toFun U := (scottClosedsOrderIsoSobrification U.compl).compl
  invFun V := (scottClosedsOrderIsoSobrification.symm V.compl).compl
  left_inv U := by
    dsimp only
    rw [TopologicalSpace.Closeds.compl_compl, OrderIso.symm_apply_apply,
      TopologicalSpace.Opens.compl_compl]
  right_inv V := by
    dsimp only
    rw [TopologicalSpace.Closeds.compl_compl, OrderIso.apply_symm_apply,
      TopologicalSpace.Opens.compl_compl]
  map_rel_iff' {U₁ U₂} := by
    change ((scottClosedsOrderIsoSobrification U₁.compl :
        Set (WithScott (OrderSobrification HoXiPoset)))ᶜ ⊆
      (scottClosedsOrderIsoSobrification U₂.compl :
        Set (WithScott (OrderSobrification HoXiPoset)))ᶜ) ↔
      (U₁ : Set (WithScott HoXiPoset)) ⊆ (U₂ : Set (WithScott HoXiPoset))
    rw [compl_subset_compl]
    exact scottClosedsOrderIsoSobrification.le_iff_le.trans compl_subset_compl

@[simp]
theorem scottOpensOrderIsoSobrification_apply
    (U : TopologicalSpace.Opens (WithScott HoXiPoset)) :
    (scottOpensOrderIsoSobrification U :
      Set (WithScott (OrderSobrification HoXiPoset))) =
      (OrderSobrification.counitCloseds (U : Set (WithScott HoXiPoset))ᶜ)ᶜ := rfl

@[simp]
theorem scottOpensOrderIsoSobrification_symm_apply
    (V : TopologicalSpace.Opens (WithScott (OrderSobrification HoXiPoset))) :
    (scottOpensOrderIsoSobrification.symm V : Set (WithScott HoXiPoset)) =
      (WithScott.toScott ∘ OrderSobrification.unit ∘ WithScott.ofScott) ⁻¹'
        (V : Set (WithScott (OrderSobrification HoXiPoset))) := by
  change ((WithScott.toScott ∘ OrderSobrification.unit ∘ WithScott.ofScott) ⁻¹'
    (V : Set (WithScott (OrderSobrification HoXiPoset)))ᶜ)ᶜ = _
  rw [← Set.preimage_compl, compl_compl]

/-! ### Corollary 4.2: Negative Answer to the Ho--Zhao Problem -/

/-- `Papers.arxiv_1607_03286.HoXiPoset` and its order sobrification
`Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.HoXiPoset` are not
order-isomorphic, because the latter has a greatest element whereas the former does not. -/
theorem isEmpty_orderIso_sobrification :
    IsEmpty (HoXiPoset ≃o OrderSobrification HoXiPoset) := by
  refine ⟨fun e ↦ ?_⟩
  exact not_exists_isTop ⟨e.symm ⊤, fun x ↦ e.le_symm_apply.mpr le_top⟩

end HoXiPoset

/-- Existence of two directed-complete partial orders with order-isomorphic Scott-closed set
lattices that are not order-isomorphic, witnessed by $\mathcal{H}$ and $\widehat{\mathcal{H}}$. -/
theorem exists_dcpo_scottCloseds_orderIso_and_isEmpty_orderIso :
    ∃ (D E : Type) (_ : PartialOrder D) (_ : PartialOrder E),
      IsDirectedComplete D ∧ IsDirectedComplete E ∧
      Nonempty (TopologicalSpace.Closeds (Topology.WithScott D) ≃o
        TopologicalSpace.Closeds (Topology.WithScott E)) ∧
      IsEmpty (D ≃o E) :=
  ⟨HoXiPoset, OrderSobrification HoXiPoset, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨HoXiPoset.scottClosedsOrderIsoSobrification⟩,
    HoXiPoset.isEmpty_orderIso_sobrification⟩

/-- Negative answer to the Ho--Zhao problem in `Type`: the class of directed-complete partial
orders is not $\Gamma$-faithful. -/
theorem not_isGammaFaithful_isDirectedComplete :
    ¬ IsGammaFaithful.{0} (fun P _ ↦ IsDirectedComplete P) := by
  intro h
  obtain ⟨e⟩ := h HoXiPoset (OrderSobrification HoXiPoset) inferInstance inferInstance
    ⟨HoXiPoset.scottClosedsOrderIsoSobrification⟩
  exact HoXiPoset.isEmpty_orderIso_sobrification.false e

/-- Universe-polymorphic negative answer to the Ho--Zhao problem: in every universe `Type u`, the
class of directed-complete partial orders is not $\Gamma$-faithful. -/
theorem not_isGammaFaithful_isDirectedComplete_univ :
    ¬ IsGammaFaithful.{u} (fun P _ ↦ IsDirectedComplete P) := by
  intro h
  let eP : HoXiPoset ≃o ULift.{u} HoXiPoset := ULift.orderIso.symm
  let eQ : OrderSobrification HoXiPoset ≃o ULift.{u} (OrderSobrification HoXiPoset) :=
    ULift.orderIso.symm
  have hdcP : IsDirectedComplete (ULift.{u} HoXiPoset) := IsDirectedComplete.of_orderIso eP
  have hdcQ : IsDirectedComplete (ULift.{u} (OrderSobrification HoXiPoset)) :=
    IsDirectedComplete.of_orderIso eQ
  let clIso : TopologicalSpace.Closeds (WithScott (ULift.{u} HoXiPoset)) ≃o
      TopologicalSpace.Closeds (WithScott (ULift.{u} (OrderSobrification HoXiPoset))) :=
    (homeomorphClosedsOrderIso (withScottHomeomorph eP.symm)).trans
      (HoXiPoset.scottClosedsOrderIsoSobrification.trans
        (homeomorphClosedsOrderIso (withScottHomeomorph eQ)))
  obtain ⟨e⟩ := h (ULift.{u} HoXiPoset) (ULift.{u} (OrderSobrification HoXiPoset)) hdcP hdcQ
    ⟨clIso⟩
  exact HoXiPoset.isEmpty_orderIso_sobrification.false (eP.trans (e.trans eQ.symm))

end Papers.arxiv_1607_03286
