module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weng Kin Ho, Jean Goubault-Larrecq, Achim Jung, and Xiaoyong Xi, "The Ho-Zhao problem",
arXiv:1607.03286v2, https://arxiv.org/abs/1607.03286v2 (DOI: 10.23638/LMCS-14(1:7)2018).
Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Order.Domain.Algebraic
public import Papers.arxiv_1607_03286.HoXiOrder

/-!
# Johnstone's Non-Sober DCPO and the Quotient Realization of the Ho--Xi Poset

Formalization of Section 3 (up to the classification of closed irreducible subsets), the
Section 5.1 embedded-copy remark (Remark 5.2), and the Section 4 quotient-order and
quotient-Scott-topology realizations of Ho, Goubault-Larrecq, Jung, and Xi, *The Ho-Zhao problem*
(`arXiv:1607.03286v2`, LMCS 14(1:7) 2018).

We construct Johnstone's non-sober dcpo $\mathcal{S} = \mathbb{N} \times \overline{\mathbb{N}}$
(`Papers.arxiv_1607_03286.JohnstoneDCPO`) and its positive-integer variant
`Papers.arxiv_1607_03286.JohnstoneDCPOPNat`, prove directed completeness, failure of compactness
and continuity/algebraicity, characterize Scott-closed subsets and Principle $(\dagger)$, prove
irreducibility of $\mathcal{S}$ and non-sobriety of its Scott topology, and classify all closed
irreducible subsets of $\mathcal{S}$ as either $\mathcal{S}$ itself or singleton closures. We then
formalize the order-isomorphic embedded copies $S_s \subseteq \mathcal{H}$
(`Papers.arxiv_1607_03286.HoXiPoset.johnstoneCopyOrderIso`) and the disjoint union
$\mathcal{H}' = \bigsqcup_{s \in \mathbb{N}^*} \mathcal{S}_s$
(`Papers.arxiv_1607_03286.HoXiRawPoset`), proving that the partial order on $\mathcal{H}$ is the
smallest preorder making the quotient projection $\mathcal{H}' \to \mathcal{H}$ monotone and that
the Scott topology on $\mathcal{H}$ is the quotient topology of the Scott topology on
$\mathcal{H}'$.

## Main declarations & source correspondence (`revision.tex`)

All declarations live under `namespace Papers.arxiv_1607_03286`:

- Section 3 (`\label{sec:johnstone's-countereg}`): `JohnstoneDCPO`, `JohnstoneDCPO.lt1`,
  `JohnstoneDCPO.lt2`, `JohnstoneDCPO.lt3`, `JohnstoneDCPO.ltRel`, `JohnstoneDCPO.leRel`,
  `JohnstoneDCPO.instPartialOrder`, `JohnstoneDCPO.isMax_top`, `JohnstoneDCPO.instNoTopOrder`,
  `JohnstoneDCPO.not_exists_isTop`, `JohnstoneDCPOPNat`, `JohnstoneDCPO.pnatOrderIso`,
  `JohnstoneDCPO.exists_cofinal_of_isChain`, `JohnstoneDCPO.isLUB_image_coe_of_infinite`,
  `JohnstoneDCPO.instIsChainComplete`, `JohnstoneDCPO.instIsDirectedComplete`,
  `JohnstoneDCPO.not_isCompactElement`, `JohnstoneDCPO.not_wayBelow_self`,
  `JohnstoneDCPO.not_isAlgebraicPreorder`, `JohnstoneDCPO.not_isContinuousPreorder`,
  `JohnstoneDCPO.isClosed_iff`, `JohnstoneDCPO.eq_univ_of_isClosed_of_infinite_limits`,
  `JohnstoneDCPO.isIrreducible_univ`, `JohnstoneDCPO.not_quasiSober_withScott`
- Section 3 (Proposition 3.1 `\label{p:irrS}`): `JohnstoneDCPO.isClosed_and_isIrreducible_iff`,
  `JohnstoneDCPO.isClosed_and_isIrreducible_iff_Iic`
- Section 4 (`\label{sec:hoxi-informal}`): `HoXiRawPoset`, `HoXiRawPoset.instPartialOrder`,
  `HoXiRawPoset.instIsChainComplete`, `HoXiRawPoset.instIsDirectedComplete`,
  `HoXiRawPoset.equivHoXiRaw`, `hoXiRawPosetProj`, `surjective_hoXiRawPosetProj`,
  `monotone_hoXiRawPosetProj`, `hoXiPoset_le_iff_reflTransGen`,
  `hoXiPoset_le_of_monotone_hoXiRawPosetProj`, `hoXiPoset_le_iff_forall_preorder`,
  `scottContinuous_hoXiRawPosetProj`, `continuous_hoXiRawPosetProj`,
  `isQuotientMap_hoXiRawPosetProj`
- Section 5.1 (Remark 5.2): `HoXiPoset.johnstoneCopy`, `HoXiPoset.johnstoneCopyOrderIso`,
  `HoXiPoset.lt1_johnstoneCopyOrderIso_iff`, `HoXiPoset.lt2_johnstoneCopyOrderIso_iff`,
  `HoXiPoset.lt3_johnstoneCopyOrderIso_iff`
-/

@[expose] public section

open Set Topology Order

namespace Papers.arxiv_1607_03286

/-! ### Johnstone's Non-Sober DCPO $\mathcal{S}$ -/

private lemma exists_mem_gt_of_infinite {N : Set ℕ} (hN : N.Infinite) (K : ℕ) :
    ∃ n ∈ N, K < n := by
  by_contra! hle
  exact hN ((Set.finite_le_nat K).subset fun n hn ↦ hle n hn)

/-- Carrier $\mathbb{N} \times \overline{\mathbb{N}}$ of Johnstone's non-sober dcpo
$\mathcal{S}$. -/
@[ext]
structure JohnstoneDCPO where
  /-- Component index in $\mathbb{N}$. -/
  comp : ℕ
  /-- Level index in $\overline{\mathbb{N}} = \mathbb{N} \cup \{\infty\}$. -/
  level : WithTop ℕ
deriving DecidableEq

namespace JohnstoneDCPO

/-- `Papers.arxiv_1607_03286.JohnstoneDCPO` is countable. -/
instance instCountable : Countable JohnstoneDCPO :=
  Countable.of_equiv (ℕ × WithTop ℕ)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.comp, x.level), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Papers.arxiv_1607_03286.JohnstoneDCPO` is nontrivial. -/
instance instNontrivial : Nontrivial JohnstoneDCPO :=
  ⟨⟨⟨0, ⊤⟩, ⟨1, ⊤⟩, by simp [JohnstoneDCPO.ext_iff]⟩⟩

/-- Default inhabitant `⟨0, ⊤⟩` of `Papers.arxiv_1607_03286.JohnstoneDCPO`. -/
instance instInhabited : Inhabited JohnstoneDCPO := ⟨⟨0, ⊤⟩⟩

/-- First generating relation on $\mathcal{S}$: `(m, ↑n) <_1 (m, ↑n')` for `n < n'`. -/
def lt1 (x y : JohnstoneDCPO) : Prop :=
  ∃ m n n' : ℕ, x = ⟨m, (n : WithTop ℕ)⟩ ∧ y = ⟨m, (n' : WithTop ℕ)⟩ ∧ n < n'

/-- Second generating relation on $\mathcal{S}$: `(m, ↑n) <_2 (m, ⊤)`. -/
def lt2 (x y : JohnstoneDCPO) : Prop :=
  ∃ m n : ℕ, x = ⟨m, (n : WithTop ℕ)⟩ ∧ y = ⟨m, ⊤⟩

/-- Third generating relation on $\mathcal{S}$: `(m, ↑n) <_3 (m', ⊤)` for `n ≤ m'`. -/
def lt3 (x y : JohnstoneDCPO) : Prop :=
  ∃ m m' n : ℕ, x = ⟨m, (n : WithTop ℕ)⟩ ∧ y = ⟨m', ⊤⟩ ∧ n ≤ m'

theorem lt1_def (x y : JohnstoneDCPO) :
    lt1 x y = (∃ m n n' : ℕ, x = ⟨m, (n : WithTop ℕ)⟩ ∧ y = ⟨m, (n' : WithTop ℕ)⟩ ∧ n < n') := rfl

theorem lt2_def (x y : JohnstoneDCPO) :
    lt2 x y = (∃ m n : ℕ, x = ⟨m, (n : WithTop ℕ)⟩ ∧ y = ⟨m, ⊤⟩) := rfl

theorem lt3_def (x y : JohnstoneDCPO) :
    lt3 x y = (∃ m m' n : ℕ, x = ⟨m, (n : WithTop ℕ)⟩ ∧ y = ⟨m', ⊤⟩ ∧ n ≤ m') := rfl

@[simp, grind =]
theorem lt1_iff {x y : JohnstoneDCPO} :
    lt1 x y ↔ ∃ n n' : ℕ, x.comp = y.comp ∧ x.level = ↑n ∧ y.level = ↑n' ∧ n < n' :=
  ⟨fun ⟨_, n, n', hx, hy, h⟩ ↦ ⟨n, n', by simp [hx, hy], by simp [hx], by simp [hy], h⟩,
   fun ⟨n, n', hc, hx, hy, h⟩ ↦
     ⟨y.comp, n, n', JohnstoneDCPO.ext hc hx, JohnstoneDCPO.ext rfl hy, h⟩⟩

@[simp, grind =]
theorem lt2_iff {x y : JohnstoneDCPO} :
    lt2 x y ↔ ∃ n : ℕ, x.comp = y.comp ∧ x.level = ↑n ∧ y.level = ⊤ :=
  ⟨fun ⟨_, n, hx, hy⟩ ↦ ⟨n, by simp [hx, hy], by simp [hx], by simp [hy]⟩,
   fun ⟨n, hc, hx, hy⟩ ↦ ⟨y.comp, n, JohnstoneDCPO.ext hc hx, JohnstoneDCPO.ext rfl hy⟩⟩

@[simp, grind =]
theorem lt3_iff {x y : JohnstoneDCPO} :
    lt3 x y ↔ ∃ n : ℕ, x.level = ↑n ∧ y.level = ⊤ ∧ n ≤ y.comp :=
  ⟨fun ⟨_, _, n, hx, hy, hm⟩ ↦ ⟨n, by simp [hx], by simp [hy], by simpa [hy] using hm⟩,
   fun ⟨n, hx, hy, hm⟩ ↦
     ⟨x.comp, y.comp, n, JohnstoneDCPO.ext rfl hx, JohnstoneDCPO.ext rfl hy, hm⟩⟩

/-- Strict order relation `lt1 ⊔ lt2 ⊔ lt3` on $\mathcal{S}$. -/
def ltRel : JohnstoneDCPO → JohnstoneDCPO → Prop := lt1 ⊔ lt2 ⊔ lt3

/-- Unfolding equation for `Papers.arxiv_1607_03286.JohnstoneDCPO.ltRel`. -/
theorem ltRel_def : ltRel = (lt1 ⊔ lt2 ⊔ lt3) := rfl

/-- `Papers.arxiv_1607_03286.JohnstoneDCPO.ltRel` is irreflexive. -/
theorem ltRel_irrefl (x : JohnstoneDCPO) : ¬ ltRel x x := by
  rintro ((h₁ | h₂) | h₃)
  · rcases lt1_iff.mp h₁ with ⟨n, n', _, hn, hn', hlt⟩
    have heq : n = n' := WithTop.coe_inj.mp (hn.symm.trans hn')
    exact Nat.lt_irrefl n (heq ▸ hlt)
  · rcases lt2_iff.mp h₂ with ⟨_, _, hn, htop⟩
    exact WithTop.coe_ne_top (hn.symm.trans htop)
  · rcases lt3_iff.mp h₃ with ⟨_, hn, htop, _⟩
    exact WithTop.coe_ne_top (hn.symm.trans htop)

/-- `Papers.arxiv_1607_03286.JohnstoneDCPO.ltRel` is transitive. -/
theorem ltRel_trans {x y z : JohnstoneDCPO} (hxy : ltRel x y) (hyz : ltRel y z) : ltRel x z := by
  have hy_not_top : y.level = ⊤ → False := fun htop ↦ by
    rcases hyz with (h₁ | h₂) | h₃
    · rcases lt1_iff.mp h₁ with ⟨_, _, _, hy, _⟩; exact WithTop.coe_ne_top (hy.symm.trans htop)
    · rcases lt2_iff.mp h₂ with ⟨_, _, hy, _⟩; exact WithTop.coe_ne_top (hy.symm.trans htop)
    · rcases lt3_iff.mp h₃ with ⟨_, hy, _⟩; exact WithTop.coe_ne_top (hy.symm.trans htop)
  rcases hxy with (h₁ | h₂) | h₃
  · rcases lt1_iff.mp h₁ with ⟨n₁, n₂, hc₁, hx₁, hy₁, hlt₁⟩
    rcases hyz with (g₁ | g₂) | g₃
    · rcases lt1_iff.mp g₁ with ⟨m₁, m₂, hc₂, hy₂, hz₂, hlt₂⟩
      have heq : n₂ = m₁ := WithTop.coe_inj.mp (hy₁.symm.trans hy₂)
      exact Or.inl (Or.inl (lt1_iff.mpr
        ⟨n₁, m₂, hc₁.trans hc₂, hx₁, hz₂, hlt₁.trans (heq.symm ▸ hlt₂)⟩))
    · rcases lt2_iff.mp g₂ with ⟨_, hc₂, _, hz₂⟩
      exact Or.inl (Or.inr (lt2_iff.mpr ⟨n₁, hc₁.trans hc₂, hx₁, hz₂⟩))
    · rcases lt3_iff.mp g₃ with ⟨m₁, hy₂, hz₂, hle⟩
      have heq : n₂ = m₁ := WithTop.coe_inj.mp (hy₁.symm.trans hy₂)
      exact Or.inr (lt3_iff.mpr ⟨n₁, hx₁, hz₂, hlt₁.le.trans (heq.symm ▸ hle)⟩)
  · exact (hy_not_top (lt2_iff.mp h₂).choose_spec.2.2).elim
  · exact (hy_not_top (lt3_iff.mp h₃).choose_spec.2.1).elim

/-- Reflexive closure of `Papers.arxiv_1607_03286.JohnstoneDCPO.ltRel`. -/
def leRel (x y : JohnstoneDCPO) : Prop := x = y ∨ ltRel x y

/-- Unfolding equation for `Papers.arxiv_1607_03286.JohnstoneDCPO.leRel`. -/
theorem leRel_def (x y : JohnstoneDCPO) : leRel x y = (x = y ∨ ltRel x y) := rfl

/-- Partial-order instance on `Papers.arxiv_1607_03286.JohnstoneDCPO` generated by `leRel` and
`ltRel`. -/
instance instPartialOrder : PartialOrder JohnstoneDCPO where
  le := leRel
  lt := ltRel
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | hxy; · exact hyz
    rcases hyz with rfl | hyz; · exact Or.inr hxy
    exact Or.inr (ltRel_trans hxy hyz)
  lt_iff_le_not_ge a b := ⟨fun hab ↦ ⟨Or.inr hab, fun h ↦ by
      rcases h with heq | hba
      · subst heq; exact ltRel_irrefl b hab
      · exact ltRel_irrefl a (ltRel_trans hab hba)⟩,
    fun ⟨hab, hnot⟩ ↦ by
      rcases hab with rfl | hab
      · exact absurd (Or.inl rfl) hnot
      · exact hab⟩
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab; · rfl
    rcases hba with rfl | hba; · rfl
    exact absurd (ltRel_trans hab hba) (ltRel_irrefl a)

/-- Characterization of `<` on `Papers.arxiv_1607_03286.JohnstoneDCPO` as `ltRel`. -/
theorem lt_iff_ltRel {x y : JohnstoneDCPO} : x < y ↔ ltRel x y := Iff.rfl

/-- Characterization of `≤` on `Papers.arxiv_1607_03286.JohnstoneDCPO` as `leRel`. -/
theorem le_iff_leRel {x y : JohnstoneDCPO} : x ≤ y ↔ x = y ∨ ltRel x y := Iff.rfl

/-- Case expansion for `<` on `Papers.arxiv_1607_03286.JohnstoneDCPO`. -/
theorem lt_iff_cases {x y : JohnstoneDCPO} : x < y ↔ lt1 x y ∨ lt2 x y ∨ lt3 x y := by
  simp only [lt_iff_ltRel, ltRel_def, Pi.sup_apply, sup_Prop_eq]; tauto

private lemma of_lt2 {x y : JohnstoneDCPO} (h : lt2 x y) : x < y := Or.inl (Or.inr h)

@[simp]
theorem coe_lt_coe_iff {m m' n n' : ℕ} :
    (⟨m, (n : WithTop ℕ)⟩ : JohnstoneDCPO) < ⟨m', (n' : WithTop ℕ)⟩ ↔ m = m' ∧ n < n' := by
  rw [lt_iff_cases]; simp

@[simp]
theorem coe_le_coe_iff {m m' n n' : ℕ} :
    (⟨m, (n : WithTop ℕ)⟩ : JohnstoneDCPO) ≤ ⟨m', (n' : WithTop ℕ)⟩ ↔ m = m' ∧ n ≤ n' := by
  rw [le_iff_leRel, JohnstoneDCPO.ext_iff, ← lt_iff_ltRel, coe_lt_coe_iff]
  simp only [Nat.cast_inj]; omega

@[simp]
theorem coe_lt_top_iff {m m' n : ℕ} :
    (⟨m, (n : WithTop ℕ)⟩ : JohnstoneDCPO) < ⟨m', ⊤⟩ ↔ m = m' ∨ n ≤ m' := by
  rw [lt_iff_cases]; simp

@[simp]
theorem coe_le_top_iff {m m' n : ℕ} :
    (⟨m, (n : WithTop ℕ)⟩ : JohnstoneDCPO) ≤ ⟨m', ⊤⟩ ↔ m = m' ∨ n ≤ m' := by
  rw [le_iff_leRel, JohnstoneDCPO.ext_iff, ← lt_iff_ltRel, coe_lt_top_iff]; simp

/-- Every limit point `⟨m, ⊤⟩` is maximal in `Papers.arxiv_1607_03286.JohnstoneDCPO`. -/
theorem isMax_top (m : ℕ) : IsMax (⟨m, ⊤⟩ : JohnstoneDCPO) := by
  intro y hy
  rcases hy with rfl | ((h₁ | h₂) | h₃)
  · exact le_rfl
  · rcases lt1_iff.mp h₁ with ⟨_, _, _, hx, _⟩; exact absurd hx.symm WithTop.coe_ne_top
  · rcases lt2_iff.mp h₂ with ⟨_, _, hx, _⟩; exact absurd hx.symm WithTop.coe_ne_top
  · rcases lt3_iff.mp h₃ with ⟨_, hx, _⟩; exact absurd hx.symm WithTop.coe_ne_top

@[simp]
theorem top_le_iff {m : ℕ} {y : JohnstoneDCPO} : (⟨m, ⊤⟩ : JohnstoneDCPO) ≤ y ↔ y = ⟨m, ⊤⟩ :=
  ⟨fun h ↦ (isMax_top m).eq_of_ge h, fun h ↦ h ▸ le_rfl⟩

/-- `Papers.arxiv_1607_03286.JohnstoneDCPO` has no greatest element. -/
instance instNoTopOrder : NoTopOrder JohnstoneDCPO where
  exists_not_le x := by
    by_cases h0 : (⟨0, ⊤⟩ : JohnstoneDCPO) ≤ x
    · have hx0 : x = ⟨0, ⊤⟩ := top_le_iff.mp h0
      refine ⟨⟨1, ⊤⟩, fun h1 ↦ ?_⟩
      have hx1 : x = ⟨1, ⊤⟩ := top_le_iff.mp h1
      have : (0 : ℕ) = 1 := congrArg JohnstoneDCPO.comp (hx0.symm.trans hx1)
      omega
    · exact ⟨⟨0, ⊤⟩, h0⟩

/-- `Papers.arxiv_1607_03286.JohnstoneDCPO` has no greatest element. -/
theorem not_exists_isTop : ¬ ∃ t : JohnstoneDCPO, IsTop t := by
  rintro ⟨t, ht⟩; obtain ⟨b, hb⟩ := NoTopOrder.exists_not_le t; exact hb (ht b)

end JohnstoneDCPO

/-- Positive-integer variant $\mathbb{N}_+ \times (\mathbb{N}_+ \cup \{\infty\})$ of Johnstone's
non-sober dcpo. -/
@[ext]
structure JohnstoneDCPOPNat where
  /-- Component index in $\mathbb{N}_+$. -/
  comp : ℕ+
  /-- Level index in $\mathbb{N}_+ \cup \{\infty\}$. -/
  level : WithTop ℕ+
deriving DecidableEq

namespace JohnstoneDCPOPNat

/-- First generating relation on `Papers.arxiv_1607_03286.JohnstoneDCPOPNat`. -/
def lt1 (x y : JohnstoneDCPOPNat) : Prop :=
  ∃ m n n' : ℕ+, x = ⟨m, (n : WithTop ℕ+)⟩ ∧ y = ⟨m, (n' : WithTop ℕ+)⟩ ∧ n < n'

/-- Second generating relation on `Papers.arxiv_1607_03286.JohnstoneDCPOPNat`. -/
def lt2 (x y : JohnstoneDCPOPNat) : Prop :=
  ∃ m n : ℕ+, x = ⟨m, (n : WithTop ℕ+)⟩ ∧ y = ⟨m, ⊤⟩

/-- Third generating relation on `Papers.arxiv_1607_03286.JohnstoneDCPOPNat`. -/
def lt3 (x y : JohnstoneDCPOPNat) : Prop :=
  ∃ m m' n : ℕ+, x = ⟨m, (n : WithTop ℕ+)⟩ ∧ y = ⟨m', ⊤⟩ ∧ n ≤ m'

/-- Strict order relation on `Papers.arxiv_1607_03286.JohnstoneDCPOPNat`. -/
def ltRel : JohnstoneDCPOPNat → JohnstoneDCPOPNat → Prop := lt1 ⊔ lt2 ⊔ lt3

/-- Partial-order relation on `Papers.arxiv_1607_03286.JohnstoneDCPOPNat`. -/
def leRel (x y : JohnstoneDCPOPNat) : Prop := x = y ∨ ltRel x y

/-- Shift equivalence from `Papers.arxiv_1607_03286.JohnstoneDCPO` to
`Papers.arxiv_1607_03286.JohnstoneDCPOPNat`. -/
def shiftEquiv : JohnstoneDCPO ≃ JohnstoneDCPOPNat where
  toFun x := ⟨x.comp.succPNat, x.level.map Nat.succPNat⟩
  invFun y := ⟨y.comp.natPred, y.level.map PNat.natPred⟩
  left_inv x := by rcases x with ⟨m, k⟩; cases k <;> simp [Nat.natPred_succPNat]
  right_inv y := by rcases y with ⟨m, k⟩; cases k <;> simp [PNat.succPNat_natPred]

private lemma shift_eq_iff {x : JohnstoneDCPO} {m : ℕ+} {k : WithTop ℕ+} :
    shiftEquiv x = ⟨m, k⟩ ↔ x = ⟨m.natPred, k.map PNat.natPred⟩ :=
  ⟨fun h ↦ by have h' := congrArg shiftEquiv.symm h; rw [Equiv.symm_apply_apply] at h'; exact h',
   fun h ↦ by rw [h]; exact shiftEquiv.apply_symm_apply ⟨m, k⟩⟩

private lemma lt1_shift {x y : JohnstoneDCPO} :
    lt1 (shiftEquiv x) (shiftEquiv y) ↔ JohnstoneDCPO.lt1 x y := by
  constructor
  · rintro ⟨m, n, n', hx, hy, hlt⟩; rw [shift_eq_iff] at hx hy
    exact ⟨m.natPred, n.natPred, n'.natPred, by simpa using hx, by simpa using hy,
      PNat.natPred_lt_natPred.mpr hlt⟩
  · rintro ⟨m, n, n', rfl, rfl, hlt⟩
    exact ⟨m.succPNat, n.succPNat, n'.succPNat, rfl, rfl,
      PNat.natPred_lt_natPred.mp (by simpa [Nat.natPred_succPNat] using hlt)⟩

private lemma lt2_shift {x y : JohnstoneDCPO} :
    lt2 (shiftEquiv x) (shiftEquiv y) ↔ JohnstoneDCPO.lt2 x y := by
  constructor
  · rintro ⟨m, n, hx, hy⟩; rw [shift_eq_iff] at hx hy
    exact ⟨m.natPred, n.natPred, by simpa using hx, by simpa using hy⟩
  · rintro ⟨m, n, rfl, rfl⟩; exact ⟨m.succPNat, n.succPNat, rfl, rfl⟩

private lemma lt3_shift {x y : JohnstoneDCPO} :
    lt3 (shiftEquiv x) (shiftEquiv y) ↔ JohnstoneDCPO.lt3 x y := by
  constructor
  · rintro ⟨m, m', n, hx, hy, hle⟩; rw [shift_eq_iff] at hx hy
    exact ⟨m.natPred, m'.natPred, n.natPred, by simpa using hx, by simpa using hy,
      PNat.natPred_le_natPred.mpr hle⟩
  · rintro ⟨m, m', n, rfl, rfl, hle⟩
    exact ⟨m.succPNat, m'.succPNat, n.succPNat, rfl, rfl,
      PNat.natPred_le_natPred.mp (by simpa [Nat.natPred_succPNat] using hle)⟩

/-- Equivalence of `ltRel` on `Papers.arxiv_1607_03286.JohnstoneDCPOPNat` with
`Papers.arxiv_1607_03286.JohnstoneDCPO.ltRel` under `shiftEquiv`. -/
theorem ltRel_shift_iff (x y : JohnstoneDCPO) :
    ltRel (shiftEquiv x) (shiftEquiv y) ↔ JohnstoneDCPO.ltRel x y := by
  simp only [ltRel, JohnstoneDCPO.ltRel_def, Pi.sup_apply, sup_Prop_eq, lt1_shift, lt2_shift,
    lt3_shift]

/-- Equivalence of `leRel` on `Papers.arxiv_1607_03286.JohnstoneDCPOPNat` with `≤` on
`Papers.arxiv_1607_03286.JohnstoneDCPO` under `shiftEquiv`. -/
theorem leRel_shift_iff (x y : JohnstoneDCPO) : leRel (shiftEquiv x) (shiftEquiv y) ↔ x ≤ y := by
  simp only [leRel, JohnstoneDCPO.le_iff_leRel, shiftEquiv.injective.eq_iff, ltRel_shift_iff]

/-- Equivalence of `leRel` on `Papers.arxiv_1607_03286.JohnstoneDCPOPNat` with `≤` on
`shiftEquiv.symm`. -/
theorem leRel_symm_iff (x y : JohnstoneDCPOPNat) :
    leRel x y ↔ shiftEquiv.symm x ≤ shiftEquiv.symm y := by
  simpa only [Equiv.apply_symm_apply] using leRel_shift_iff (shiftEquiv.symm x) (shiftEquiv.symm y)

/-- Equivalence of `ltRel` on `Papers.arxiv_1607_03286.JohnstoneDCPOPNat` with `<` on
`shiftEquiv.symm`. -/
theorem ltRel_symm_iff (x y : JohnstoneDCPOPNat) :
    ltRel x y ↔ shiftEquiv.symm x < shiftEquiv.symm y := by
  simpa only [Equiv.apply_symm_apply] using
    (ltRel_shift_iff (shiftEquiv.symm x) (shiftEquiv.symm y)).trans JohnstoneDCPO.lt_iff_ltRel.symm

/-- Partial-order instance on `Papers.arxiv_1607_03286.JohnstoneDCPOPNat`. -/
instance instPartialOrder : PartialOrder JohnstoneDCPOPNat where
  le := leRel
  lt := ltRel
  le_refl x := (leRel_symm_iff x x).mpr le_rfl
  le_trans _ _ _ hxy hyz :=
    (leRel_symm_iff _ _).mpr (((leRel_symm_iff _ _).mp hxy).trans ((leRel_symm_iff _ _).mp hyz))
  lt_iff_le_not_ge x y := by simp only [ltRel_symm_iff, leRel_symm_iff]; exact lt_iff_le_not_ge
  le_antisymm _ _ hxy hyx := shiftEquiv.symm.injective
    (le_antisymm ((leRel_symm_iff _ _).mp hxy) ((leRel_symm_iff _ _).mp hyx))

end JohnstoneDCPOPNat

namespace JohnstoneDCPO

/-- Explicit order isomorphism between `Papers.arxiv_1607_03286.JohnstoneDCPO` and
`Papers.arxiv_1607_03286.JohnstoneDCPOPNat`. -/
def pnatOrderIso : JohnstoneDCPO ≃o JohnstoneDCPOPNat where
  toEquiv := JohnstoneDCPOPNat.shiftEquiv
  map_rel_iff' := JohnstoneDCPOPNat.leRel_shift_iff _ _

@[simp]
theorem pnatOrderIso_apply (x : JohnstoneDCPO) :
    pnatOrderIso x = ⟨x.comp.succPNat, x.level.map Nat.succPNat⟩ := rfl

@[simp]
theorem pnatOrderIso_symm_apply (y : JohnstoneDCPOPNat) :
    pnatOrderIso.symm y = ⟨y.comp.natPred, y.level.map PNat.natPred⟩ := rfl

/-! ### Chain Completeness, DCPO Structure, and Non-Algebraicity -/

/-- Every nonempty chain in `Papers.arxiv_1607_03286.JohnstoneDCPO` with no greatest element is
contained in a single component `m` and consists of an infinite family `(m, ↑n)_{n ∈ N}`. -/
theorem exists_cofinal_of_isChain {C : Set JohnstoneDCPO} (hCne : C.Nonempty)
    (hCchain : IsChain (· ≤ ·) C) (hCnoTop : ¬ ∃ x ∈ C, ∀ y ∈ C, y ≤ x) :
    ∃ (m : ℕ) (N : Set ℕ), N.Infinite ∧
      (fun n : ℕ ↦ JohnstoneDCPO.mk m (n : WithTop ℕ)) '' N ⊆ C ∧
      ∀ y ∈ C, ∃ n ∈ N, y ≤ JohnstoneDCPO.mk m (n : WithTop ℕ) := by
  classical
  have hno_limit : ∀ z ∈ C, z.level ≠ ⊤ := by
    rintro ⟨m, k⟩ hzC rfl
    refine hCnoTop ⟨⟨m, ⊤⟩, hzC, fun y hyC ↦ ?_⟩
    rcases hCchain.total hyC hzC with hyz | hzy
    · exact hyz
    · exact (top_le_iff.mp hzy) ▸ le_rfl
  obtain ⟨x₀, hx₀C⟩ := hCne
  let m := x₀.comp
  have hx₀fin : ∃ n₀ : ℕ, x₀ = ⟨m, (n₀ : WithTop ℕ)⟩ := by
    rcases hx₀ : x₀ with ⟨m', k⟩
    cases k with
    | top => exact (hno_limit _ hx₀C (by simp [hx₀])).elim
    | coe n₀ => exact ⟨n₀, by simp [m, hx₀]⟩
  obtain ⟨n₀, hx₀eq⟩ := hx₀fin
  have hall_comp : ∀ y ∈ C, ∃ n : ℕ, y = ⟨m, (n : WithTop ℕ)⟩ := by
    intro y hyC
    rcases hy : y with ⟨m', k⟩
    cases k with
    | top => exact (hno_limit _ hyC (by simp [hy])).elim
    | coe n =>
      have hy' : y = ⟨m', (n : WithTop ℕ)⟩ := by simpa [WithTop.coe_eq_coe] using hy
      rcases hCchain.total hx₀C hyC with hxy | hyx
      · rw [hx₀eq, hy', coe_le_coe_iff] at hxy; exact ⟨n, JohnstoneDCPO.ext hxy.1.symm rfl⟩
      · rw [hx₀eq, hy', coe_le_coe_iff] at hyx; exact ⟨n, JohnstoneDCPO.ext hyx.1 rfl⟩
  let N : Set ℕ := {n : ℕ | JohnstoneDCPO.mk m (n : WithTop ℕ) ∈ C}
  have hcof : ∀ y ∈ C, ∃ n ∈ N, y ≤ JohnstoneDCPO.mk m (n : WithTop ℕ) := by
    intro y hyC; obtain ⟨n, rfl⟩ := hall_comp y hyC; exact ⟨n, hyC, le_rfl⟩
  have hNinf : N.Infinite := by
    intro hNfin
    have hn₀N : n₀ ∈ N := by change ⟨m, (n₀ : WithTop ℕ)⟩ ∈ C; rw [← hx₀eq]; exact hx₀C
    let nmax := hNfin.toFinset.max' ⟨n₀, hNfin.mem_toFinset.mpr hn₀N⟩
    have hnmaxN : nmax ∈ N := hNfin.mem_toFinset.mp (Finset.max'_mem _ _)
    refine hCnoTop ⟨⟨m, (nmax : WithTop ℕ)⟩, hnmaxN, fun y hyC ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hall_comp y hyC
    exact coe_le_coe_iff.mpr ⟨rfl, Finset.le_max' _ n (hNfin.mem_toFinset.mpr hyC)⟩
  exact ⟨m, N, hNinf, fun _ ⟨_, hn, heq⟩ ↦ heq ▸ hn, hcof⟩

/-- For any `m : ℕ` and infinite `N : Set ℕ`, the least upper bound of `(m, ↑n)_{n ∈ N}` in
`Papers.arxiv_1607_03286.JohnstoneDCPO` is `(m, ⊤)`. -/
theorem isLUB_image_coe_of_infinite (m : ℕ) {N : Set ℕ} (hN : N.Infinite) :
    IsLUB ((fun n : ℕ ↦ JohnstoneDCPO.mk m (n : WithTop ℕ)) '' N) (JohnstoneDCPO.mk m ⊤) := by
  refine ⟨fun _ ⟨n, _, heq⟩ ↦ heq ▸ (of_lt2 ⟨m, n, rfl, rfl⟩).le, fun ⟨m', k⟩ hb ↦ ?_⟩
  cases k with
  | coe n' =>
    obtain ⟨n, hnN, hnn'⟩ := exists_mem_gt_of_infinite hN n'
    have hle := coe_le_coe_iff.mp (hb ⟨n, hnN, rfl⟩)
    omega
  | top =>
    obtain ⟨n, hnN, hnm'⟩ := exists_mem_gt_of_infinite hN m'
    rcases coe_le_top_iff.mp (hb ⟨n, hnN, rfl⟩) with rfl | hle
    · exact le_rfl
    · omega

private lemma chain_coe (m : ℕ) (N : Set ℕ) :
    IsChain (· ≤ ·) ((fun n : ℕ ↦ JohnstoneDCPO.mk m (n : WithTop ℕ)) '' N) := by
  rintro _ ⟨n₁, _, rfl⟩ _ ⟨n₂, _, rfl⟩ _
  rcases le_total n₁ n₂ with hle | hle
  · exact Or.inl (coe_le_coe_iff.mpr ⟨rfl, hle⟩)
  · exact Or.inr (coe_le_coe_iff.mpr ⟨rfl, hle⟩)

/-- Chain-completeness instance for `Papers.arxiv_1607_03286.JohnstoneDCPO`. -/
instance instIsChainComplete : IsChainComplete JohnstoneDCPO where
  exists_isLUB C hCne hCch := by
    by_cases htop : ∃ x ∈ C, ∀ y ∈ C, y ≤ x
    · obtain ⟨x, hxC, hx⟩ := htop
      exact ⟨x, hx, fun _ hb ↦ hb hxC⟩
    · obtain ⟨m, N, hNinf, hsub, hcof⟩ := exists_cofinal_of_isChain hCne hCch htop
      have hlub := isLUB_image_coe_of_infinite m hNinf
      exact ⟨⟨m, ⊤⟩,
        fun y hy ↦ let ⟨n, hn, hyn⟩ := hcof y hy; hyn.trans (hlub.1 ⟨n, hn, rfl⟩),
        fun _ hb ↦ hlub.2 fun _ hx ↦ hb (hsub hx)⟩

/-- Directed-completeness (dcpo) instance for `Papers.arxiv_1607_03286.JohnstoneDCPO`. -/
instance instIsDirectedComplete : IsDirectedComplete JohnstoneDCPO :=
  isDirectedComplete_of_isChainComplete

/-- No element of `Papers.arxiv_1607_03286.JohnstoneDCPO` is compact in the domain-theoretic sense.
-/
theorem not_isCompactElement (x : JohnstoneDCPO) : ¬ IsCompactElement x := by
  intro hx
  rcases x with ⟨m, k⟩
  cases k with
  | top =>
    let D : Set JohnstoneDCPO := (fun n : ℕ ↦ JohnstoneDCPO.mk m (n : WithTop ℕ)) '' Set.univ
    have hne : D.Nonempty := ⟨⟨m, (0 : WithTop ℕ)⟩, 0, trivial, rfl⟩
    have hdir : DirectedOn (· ≤ ·) D := (chain_coe m Set.univ).directedOn
    have hlub : IsLUB D ⟨m, ⊤⟩ := isLUB_image_coe_of_infinite m Set.infinite_univ
    obtain ⟨_, ⟨n, _, rfl⟩, htop_le⟩ := hx D ⟨m, ⊤⟩ hne hdir hlub le_rfl
    exact WithTop.coe_ne_top (congrArg JohnstoneDCPO.level (top_le_iff.mp htop_le))
  | coe n =>
    let m' : ℕ := m + n + 1
    let D : Set JohnstoneDCPO := (fun j : ℕ ↦ JohnstoneDCPO.mk m' (j : WithTop ℕ)) '' Set.univ
    have hne : D.Nonempty := ⟨⟨m', (0 : WithTop ℕ)⟩, 0, trivial, rfl⟩
    have hdir : DirectedOn (· ≤ ·) D := (chain_coe m' Set.univ).directedOn
    have hlub : IsLUB D ⟨m', ⊤⟩ := isLUB_image_coe_of_infinite m' Set.infinite_univ
    have hle_sup : (⟨m, (n : WithTop ℕ)⟩ : JohnstoneDCPO) ≤ ⟨m', ⊤⟩ :=
      coe_le_top_iff.mpr (Or.inr (by omega))
    obtain ⟨_, ⟨j, _, rfl⟩, hle⟩ := hx D ⟨m', ⊤⟩ hne hdir hlub hle_sup
    have hmm' : m = m' := (coe_le_coe_iff.mp hle).1
    omega

/-- No element of `Papers.arxiv_1607_03286.JohnstoneDCPO` is way below itself (`¬ WayBelow x x`). -/
theorem not_wayBelow_self (x : JohnstoneDCPO) : ¬ WayBelow x x := by
  rw [wayBelow_self_iff_isCompactElement]
  exact not_isCompactElement x

/-- `Papers.arxiv_1607_03286.JohnstoneDCPO` is not an algebraic preorder. -/
theorem not_isAlgebraicPreorder : ¬ IsAlgebraicPreorder JohnstoneDCPO := by
  intro h
  obtain ⟨x, hxc, _⟩ := @IsAlgebraicPreorder.nonempty_compact_wayBelow JohnstoneDCPO _ h ⟨0, ⊤⟩
  exact not_isCompactElement x hxc

/-- `Papers.arxiv_1607_03286.JohnstoneDCPO` is not a continuous preorder (`WayBelow x y` never
holds). -/
theorem not_isContinuousPreorder : ¬ IsContinuousPreorder JohnstoneDCPO := by
  intro h
  obtain ⟨x, hxa⟩ := @IsContinuousPreorder.nonempty_wayBelow JohnstoneDCPO _ h ⟨0, (0 : WithTop ℕ)⟩
  have hxle : x ≤ ⟨0, (0 : WithTop ℕ)⟩ := hxa.le_of_preorder
  rcases x with ⟨m, k⟩
  cases k with
  | top =>
    exact WithTop.coe_ne_top (congrArg JohnstoneDCPO.level (top_le_iff.mp hxle))
  | coe n =>
    obtain ⟨hm, hn⟩ := coe_le_coe_iff.mp hxle
    subst hm
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    exact not_wayBelow_self ⟨0, (0 : WithTop ℕ)⟩ hxa

/-! ### Scott Topology, Principle $(\dagger)$, and Closed Irreducible Subsets -/

/-- Characterization of Scott-closed subsets of `Topology.WithScott
Papers.arxiv_1607_03286.JohnstoneDCPO`: a set is Scott-closed iff it is a lower set and contains
`(m, ⊤)` whenever it contains `(m, ↑n)` for infinitely many `n : ℕ`. -/
theorem isClosed_iff {A : Set (Topology.WithScott JohnstoneDCPO)} :
    IsClosed A ↔ IsLowerSet A ∧ ∀ (m : ℕ) (N : Set ℕ), N.Infinite →
      (∀ n ∈ N, Topology.WithScott.toScott ⟨m, (n : WithTop ℕ)⟩ ∈ A) →
      Topology.WithScott.toScott ⟨m, ⊤⟩ ∈ A := by
  rw [Topology.IsScott.isClosed_iff_isLowerSet_and_chainSupClosed]
  refine and_congr_right fun _ ↦ ⟨fun hch m N hNinf hNA ↦ ?_, fun hseq C hCA hCne hCch v hv ↦ ?_⟩
  · let S : Set (WithScott JohnstoneDCPO) :=
      (fun n : ℕ ↦ WithScott.toScott ⟨m, (n : WithTop ℕ)⟩) '' N
    have hSsub : S ⊆ A := fun _ ⟨n, hn, heq⟩ ↦ heq ▸ hNA n hn
    have hSch : IsChain (· ≤ ·) S :=
      fun _ ⟨n₁, hn₁, ex⟩ _ ⟨n₂, hn₂, ey⟩ _ ↦
        ex ▸ ey ▸ (chain_coe m N).total ⟨n₁, hn₁, rfl⟩ ⟨n₂, hn₂, rfl⟩
    have hlub0 := isLUB_image_coe_of_infinite m hNinf
    have hSlub : IsLUB S (WithScott.toScott ⟨m, ⊤⟩) :=
      ⟨fun _ ⟨n, hn, ex⟩ ↦ ex ▸ hlub0.1 ⟨n, hn, rfl⟩,
       fun _ hb ↦ hlub0.2 fun _ ⟨n, hn, heq⟩ ↦ heq ▸ hb ⟨n, hn, rfl⟩⟩
    exact hch hSsub (hNinf.nonempty.image _) hSch hSlub
  · by_cases htop : ∃ x ∈ C, ∀ y ∈ C, y ≤ x
    · obtain ⟨x, hxC, hx⟩ := htop
      exact (hv.unique ⟨hx, fun _ hb ↦ hb hxC⟩) ▸ hCA hxC
    · have hC₀ch : IsChain (· ≤ ·) (WithScott.ofScott '' C) :=
        fun _ ⟨_, hx, ex⟩ _ ⟨_, hy, ey⟩ _ ↦ ex ▸ ey ▸ hCch.total hx hy
      have hC₀nt : ¬ ∃ x ∈ WithScott.ofScott '' C, ∀ y ∈ WithScott.ofScott '' C, y ≤ x := by
        rintro ⟨_, ⟨x', hx'C, rfl⟩, hx'⟩
        exact htop ⟨x', hx'C, fun y hyC ↦ hx' (WithScott.ofScott y) ⟨y, hyC, rfl⟩⟩
      obtain ⟨m, N, hNinf, hsub, hcof⟩ := exists_cofinal_of_isChain (hCne.image _) hC₀ch hC₀nt
      have hNA : ∀ n ∈ N, WithScott.toScott ⟨m, (n : WithTop ℕ)⟩ ∈ A := fun n hn ↦ by
        obtain ⟨y, hyC, hy⟩ := hsub ⟨n, hn, rfl⟩
        exact (WithScott.ofScott.injective hy.symm) ▸ hCA hyC
      have hlub0 := isLUB_image_coe_of_infinite m hNinf
      have hlub : IsLUB C (WithScott.toScott ⟨m, ⊤⟩) :=
        ⟨fun y hyC ↦ let ⟨n, hn, hyn⟩ := hcof _ ⟨y, hyC, rfl⟩
          hyn.trans (hlub0.1 ⟨n, hn, rfl⟩),
         fun _ hb ↦ hlub0.2 fun _ hxS ↦ let ⟨_, hyC, hy⟩ := hsub hxS; hy ▸ hb hyC⟩
      exact (hv.unique hlub) ▸ hseq m N hNinf hNA

/-- **Principle $(\dagger)$**: if a Scott-closed subset `A` of `Topology.WithScott
Papers.arxiv_1607_03286.JohnstoneDCPO` contains infinitely many limit points `(m, ⊤)`, then `A =
Set.univ`. -/
theorem eq_univ_of_isClosed_of_infinite_limits {A : Set (Topology.WithScott JohnstoneDCPO)}
    (hA : IsClosed A) (hinf : {m : ℕ | Topology.WithScott.toScott ⟨m, ⊤⟩ ∈ A}.Infinite) :
    A = Set.univ := by
  rw [isClosed_iff] at hA
  have hall_top : ∀ m : ℕ, WithScott.toScott ⟨m, ⊤⟩ ∈ A := fun m ↦
    hA.2 m {n : ℕ | WithScott.toScott ⟨n, ⊤⟩ ∈ A} hinf fun n hnA ↦ by
      have hle : (⟨m, (n : WithTop ℕ)⟩ : JohnstoneDCPO) ≤ ⟨n, ⊤⟩ :=
        coe_le_top_iff.mpr (Or.inr le_rfl)
      exact hA.1 hle hnA
  ext x
  simp only [Set.mem_univ, iff_true]
  rcases hx : WithScott.ofScott x with ⟨m, k⟩
  rw [WithScott.ofScott.injective hx]
  cases k with
  | top => exact hall_top m
  | coe n =>
    have hle : (⟨m, (n : WithTop ℕ)⟩ : JohnstoneDCPO) ≤ ⟨m, ⊤⟩ :=
      coe_le_top_iff.mpr (Or.inl rfl)
    exact hA.1 hle (hall_top m)

/-- The whole space `Set.univ` of `Topology.WithScott Papers.arxiv_1607_03286.JohnstoneDCPO` is
irreducible. -/
theorem isIrreducible_univ : IsIrreducible (Set.univ : Set (Topology.WithScott JohnstoneDCPO)) := by
  refine ⟨⟨WithScott.toScott ⟨0, ⊤⟩, trivial⟩,
    isPreirreducible_iff_isClosed_union_isClosed.mpr fun B C hB hC hcov ↦ ?_⟩
  have hU :
      {m : ℕ | WithScott.toScott ⟨m, ⊤⟩ ∈ B} ∪ {m : ℕ | WithScott.toScott ⟨m, ⊤⟩ ∈ C} = univ := by
    ext m; simpa using hcov (mem_univ (WithScott.toScott ⟨m, ⊤⟩))
  have hinf : {m : ℕ | WithScott.toScott ⟨m, ⊤⟩ ∈ B}.Infinite ∨
      {m : ℕ | WithScott.toScott ⟨m, ⊤⟩ ∈ C}.Infinite := by
    by_contra! hfin; exact Set.infinite_univ (hU ▸ hfin.1.union hfin.2)
  rcases hinf with hBinf | hCinf
  · left; rw [eq_univ_of_isClosed_of_infinite_limits hB hBinf]
  · right; rw [eq_univ_of_isClosed_of_infinite_limits hC hCinf]

/-- Johnstone's theorem: `Topology.WithScott Papers.arxiv_1607_03286.JohnstoneDCPO` is not
quasi-sober (hence not sober). -/
theorem not_quasiSober_withScott : ¬ QuasiSober (Topology.WithScott JohnstoneDCPO) := by
  intro hQS
  obtain ⟨x, hx⟩ := @QuasiSober.sober (WithScott JohnstoneDCPO) _ hQS univ
    isIrreducible_univ isClosed_univ
  rw [isGenericPoint_def, IsScott.closure_singleton] at hx
  refine not_exists_isTop ⟨WithScott.ofScott x, fun b ↦ ?_⟩
  have hmem : WithScott.toScott b ∈ Set.Iic x := hx.symm ▸ mem_univ _
  exact hmem

private lemma exists_max_level_of_not_top {A : Set (Topology.WithScott JohnstoneDCPO)}
    (hA : IsClosed A) {m n₀ : ℕ} (hn₀ : WithScott.toScott ⟨m, (n₀ : WithTop ℕ)⟩ ∈ A)
    (hnot : WithScott.toScott ⟨m, ⊤⟩ ∉ A) :
    ∃ k : ℕ, WithScott.toScott ⟨m, (k : WithTop ℕ)⟩ ∈ A ∧
      ∀ n : ℕ, WithScott.toScott ⟨m, (n : WithTop ℕ)⟩ ∈ A → n ≤ k := by
  classical
  let N : Set ℕ := {n : ℕ | WithScott.toScott ⟨m, (n : WithTop ℕ)⟩ ∈ A}
  have hNfin : N.Finite := by
    by_contra hNinf; exact hnot ((isClosed_iff.mp hA).2 m N hNinf fun _ hn ↦ hn)
  let k := hNfin.toFinset.max' ⟨n₀, hNfin.mem_toFinset.mpr hn₀⟩
  exact ⟨k, hNfin.mem_toFinset.mp (Finset.max'_mem _ _),
    fun n hn ↦ Finset.le_max' _ n (hNfin.mem_toFinset.mpr hn)⟩

private lemma isClosed_of_isLowerSet_of_bdd {B : Set (Topology.WithScott JohnstoneDCPO)}
    (hlow : IsLowerSet B)
    (hbdd : ∀ m : ℕ, ∃ K : ℕ, ∀ n : ℕ, WithScott.toScott ⟨m, (n : WithTop ℕ)⟩ ∈ B → n ≤ K) :
    IsClosed B := by
  rw [isClosed_iff]
  refine ⟨hlow, fun m N hNinf hNB ↦ ?_⟩
  obtain ⟨K, hK⟩ := hbdd m
  obtain ⟨n, hnN, hnK⟩ := exists_mem_gt_of_infinite hNinf K
  exact absurd (hK n (hNB n hnN)) (not_le_of_gt hnK)

private lemma eq_Iic_of_no_limits {A : Set (Topology.WithScott JohnstoneDCPO)}
    (hAcl : IsClosed A) (hAirr : IsIrreducible A)
    (hno_top : ∀ m : ℕ, WithScott.toScott ⟨m, ⊤⟩ ∉ A) :
    ∃ x : Topology.WithScott JohnstoneDCPO, A = Set.Iic x := by
  classical
  have hlow : IsLowerSet A := (isClosed_iff.mp hAcl).1
  obtain ⟨x₀, hx₀A⟩ := hAirr.nonempty
  rcases hx₀ : WithScott.ofScott x₀ with ⟨m₀, k₀⟩
  have hx₀eq : x₀ = WithScott.toScott ⟨m₀, k₀⟩ := WithScott.ofScott.injective hx₀
  cases k₀ with
  | top => exact (hno_top m₀ (hx₀eq ▸ hx₀A)).elim
  | coe n₀ =>
    have hx₀eq' : x₀ = WithScott.toScott ⟨m₀, (n₀ : WithTop ℕ)⟩ := hx₀eq
    obtain ⟨k, hkA, hkmax⟩ := exists_max_level_of_not_top hAcl (hx₀eq' ▸ hx₀A) (hno_top m₀)
    let x : WithScott JohnstoneDCPO := WithScott.toScott ⟨m₀, (k : WithTop ℕ)⟩
    let B : Set (WithScott JohnstoneDCPO) := A \ Set.Iic x
    have hBlow : IsLowerSet B := by
      rintro z y hyz ⟨hzA, hznle⟩
      refine ⟨hlow hyz hzA, fun hyx ↦ ?_⟩
      rcases hz : WithScott.ofScott z with ⟨mz, kz⟩
      have hzeq : z = WithScott.toScott ⟨mz, kz⟩ := WithScott.ofScott.injective hz
      cases kz with
      | top => exact hno_top mz (hzeq ▸ hzA)
      | coe nz =>
        have hzeq' : z = WithScott.toScott ⟨mz, (nz : WithTop ℕ)⟩ := hzeq
        rcases hy : WithScott.ofScott y with ⟨my, ky⟩
        have hyeq : y = WithScott.toScott ⟨my, ky⟩ := WithScott.ofScott.injective hy
        cases ky with
        | top =>
          have hyx' : (⟨my, ⊤⟩ : JohnstoneDCPO) ≤ ⟨m₀, (k : WithTop ℕ)⟩ := by
            rw [hyeq] at hyx; exact hyx
          exact WithTop.coe_ne_top (congrArg JohnstoneDCPO.level (top_le_iff.mp hyx'))
        | coe ny =>
          have hyeq' : y = WithScott.toScott ⟨my, (ny : WithTop ℕ)⟩ := hyeq
          have hyz' : (⟨my, (ny : WithTop ℕ)⟩ : JohnstoneDCPO) ≤ ⟨mz, (nz : WithTop ℕ)⟩ := by
            rw [hyeq', hzeq'] at hyz; exact hyz
          have hyx' : (⟨my, (ny : WithTop ℕ)⟩ : JohnstoneDCPO) ≤ ⟨m₀, (k : WithTop ℕ)⟩ := by
            rw [hyeq'] at hyx; exact hyx
          have hmz : mz = m₀ := (coe_le_coe_iff.mp hyz').1.symm.trans (coe_le_coe_iff.mp hyx').1
          subst hmz
          have hnz_le : nz ≤ k := hkmax nz (hzeq' ▸ hzA)
          have hzx : z ≤ x := by
            rw [hzeq']; exact coe_le_coe_iff.mpr ⟨rfl, hnz_le⟩
          exact hznle hzx
    have hBbdd : ∀ m : ℕ, ∃ K : ℕ,
        ∀ n : ℕ, WithScott.toScott ⟨m, (n : WithTop ℕ)⟩ ∈ B → n ≤ K := by
      intro m
      by_cases hm : ∃ j : ℕ, WithScott.toScott ⟨m, (j : WithTop ℕ)⟩ ∈ A
      · obtain ⟨j, hjA⟩ := hm
        obtain ⟨K, _, hK⟩ := exists_max_level_of_not_top hAcl hjA (hno_top m)
        exact ⟨K, fun n hnB ↦ hK n hnB.1⟩
      · push Not at hm; exact ⟨0, fun n hnB ↦ (hm n hnB.1).elim⟩
    have hBcl : IsClosed B := isClosed_of_isLowerSet_of_bdd hBlow hBbdd
    have hcov : A ⊆ B ∪ Set.Iic x := fun z hzA ↦
      if hzx : z ≤ x then Or.inr hzx else Or.inl ⟨hzA, hzx⟩
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hAirr.isPreirreducible
        B (Set.Iic x) hBcl isClosed_Iic hcov with hAB | hAx
    · exact ((hAB hkA).2 (Set.mem_Iic.mpr le_rfl)).elim
    · exact ⟨x, Subset.antisymm hAx (hlow.Iic_subset hkA)⟩

/-- Classification of closed irreducible subsets of `Topology.WithScott
Papers.arxiv_1607_03286.JohnstoneDCPO` in principal-downset form: `A` is closed and irreducible iff
`A = Set.univ` or `A = Set.Iic x` for some `x`. -/
theorem isClosed_and_isIrreducible_iff_Iic {A : Set (Topology.WithScott JohnstoneDCPO)} :
    (IsClosed A ∧ IsIrreducible A) ↔
      A = Set.univ ∨ ∃ x : Topology.WithScott JohnstoneDCPO, A = Set.Iic x := by
  constructor
  · rintro ⟨hAcl, hAirr⟩
    classical
    by_cases hAuniv : A = Set.univ
    · exact Or.inl hAuniv
    · right
      have hlow : IsLowerSet A := (isClosed_iff.mp hAcl).1
      let M : Set ℕ := {m : ℕ | WithScott.toScott ⟨m, ⊤⟩ ∈ A}
      have hMfin : M.Finite := by
        by_contra hMinf; exact hAuniv (eq_univ_of_isClosed_of_infinite_limits hAcl hMinf)
      by_cases hMne : M.Nonempty
      · let B : Set (WithScott JohnstoneDCPO) :=
          {z ∈ A | ∃ m n : ℕ, m ∉ M ∧ z = WithScott.toScott ⟨m, (n : WithTop ℕ)⟩}
        have hBlow : IsLowerSet B := by
          rintro z y hyz ⟨hzA, m, n, hmM, rfl⟩
          rcases hy : WithScott.ofScott y with ⟨m', k⟩
          have hyeq : y = WithScott.toScott ⟨m', k⟩ := WithScott.ofScott.injective hy
          have hyz' : (⟨m', k⟩ : JohnstoneDCPO) ≤ ⟨m, (n : WithTop ℕ)⟩ := by
            rw [hyeq] at hyz; exact hyz
          cases k with
          | top =>
            exact absurd (congrArg JohnstoneDCPO.level (top_le_iff.mp hyz')) WithTop.coe_ne_top
          | coe n' =>
            have hyz'' : (⟨m', (n' : WithTop ℕ)⟩ : JohnstoneDCPO) ≤ ⟨m, (n : WithTop ℕ)⟩ := hyz'
            obtain ⟨rfl, _⟩ := coe_le_coe_iff.mp hyz''
            exact ⟨hlow hyz hzA, m', n', hmM, hyeq⟩
        have hBbdd : ∀ m : ℕ, ∃ K : ℕ,
            ∀ n : ℕ, WithScott.toScott ⟨m, (n : WithTop ℕ)⟩ ∈ B → n ≤ K := by
          intro m
          by_cases hm : ∃ n₀ : ℕ, WithScott.toScott ⟨m, (n₀ : WithTop ℕ)⟩ ∈ B
          · obtain ⟨n₀, hn₀A, m', _, hm'M, heq⟩ := hm
            have hmm' : m = m' :=
              congrArg JohnstoneDCPO.comp (WithScott.ofScott.injective heq)
            subst hmm'
            obtain ⟨K, _, hK⟩ := exists_max_level_of_not_top hAcl hn₀A hm'M
            exact ⟨K, fun n hnB ↦ hK n hnB.1⟩
          · push Not at hm; exact ⟨0, fun n hnB ↦ (hm n hnB).elim⟩
        have hBcl : IsClosed B := isClosed_of_isLowerSet_of_bdd hBlow hBbdd
        let F : Finset (Set (WithScott JohnstoneDCPO)) :=
          insert B (hMfin.toFinset.image fun m : ℕ ↦ Set.Iic (WithScott.toScott ⟨m, ⊤⟩))
        have hFcl : ∀ Z ∈ F, IsClosed Z := by
          intro Z hZ
          rcases Finset.mem_insert.mp hZ with rfl | hZ'
          · exact hBcl
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hZ'; exact isClosed_Iic
        have hFcov : A ⊆ ⋃₀ (F : Set (Set (WithScott JohnstoneDCPO))) := by
          intro z hzA
          rcases hz : WithScott.ofScott z with ⟨m, k⟩
          have hzeq : z = WithScott.toScott ⟨m, k⟩ := WithScott.ofScott.injective hz
          cases k with
          | top =>
            have hmM : m ∈ M := by change WithScott.toScott ⟨m, ⊤⟩ ∈ A; rw [← hzeq]; exact hzA
            exact ⟨Set.Iic (WithScott.toScott ⟨m, ⊤⟩), Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hMfin.mem_toFinset.mpr hmM))),
              hzeq.le⟩
          | coe n =>
            by_cases hmM : m ∈ M
            · refine ⟨Set.Iic (WithScott.toScott ⟨m, ⊤⟩), Finset.mem_coe.mpr
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hMfin.mem_toFinset.mpr hmM))),
                ?_⟩
              rw [hzeq]; exact (of_lt2 ⟨m, n, rfl, rfl⟩).le
            · exact ⟨B, Finset.mem_coe.mpr (Finset.mem_insert_self B _), hzA, m, n, hmM, hzeq⟩
        obtain ⟨Z, hZF, hAZ⟩ := (isIrreducible_iff_sUnion_isClosed.mp hAirr) F hFcl hFcov
        rcases Finset.mem_insert.mp hZF with rfl | hZ'
        · obtain ⟨m₀, hm₀M⟩ := hMne
          obtain ⟨_, _, _, _, hbad⟩ := hAZ hm₀M
          exact absurd (congrArg JohnstoneDCPO.level (WithScott.ofScott.injective hbad))
            WithTop.top_ne_coe
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hZ'
          have hmA : WithScott.toScott ⟨m, ⊤⟩ ∈ A := hMfin.mem_toFinset.mp hm
          exact ⟨WithScott.toScott ⟨m, ⊤⟩, Subset.antisymm hAZ (hlow.Iic_subset hmA)⟩
      · exact eq_Iic_of_no_limits hAcl hAirr fun m hm ↦ hMne ⟨m, hm⟩
  · rintro (rfl | ⟨x, rfl⟩)
    · exact ⟨isClosed_univ, isIrreducible_univ⟩
    · rw [← IsScott.closure_singleton]
      exact ⟨isClosed_closure, isIrreducible_singleton.closure⟩

/-- Classification of closed irreducible subsets of `Topology.WithScott
Papers.arxiv_1607_03286.JohnstoneDCPO`: a subset `A` is Scott-closed and irreducible if and only if
`A = Set.univ` or `A = closure {x}` for some `x`. -/
theorem isClosed_and_isIrreducible_iff {A : Set (Topology.WithScott JohnstoneDCPO)} :
    (IsClosed A ∧ IsIrreducible A) ↔
      A = Set.univ ∨ ∃ x : Topology.WithScott JohnstoneDCPO, A = closure {x} := by
  simp_rw [IsScott.closure_singleton]
  exact isClosed_and_isIrreducible_iff_Iic

end JohnstoneDCPO

/-! ### Embedded Copies of $\mathcal{S}$ inside $\mathcal{H}$ -/

namespace HoXiPoset

/-- Embedded copy $S_s = \{(m, s) \mid m \in \mathbb{N}\} \cup \{(m, n :: s) \mid m, n \in
\mathbb{N}\}$ of Johnstone's dcpo $\mathcal{S}$ at word `s` inside
`Papers.arxiv_1607_03286.HoXiPoset`. -/
def johnstoneCopy (s : List ℕ) : Set HoXiPoset :=
  {x | x.word = s ∨ ∃ n : ℕ, x.word = n :: s}

theorem johnstoneCopy_def (s : List ℕ) :
    johnstoneCopy s = {x | x.word = s ∨ ∃ n : ℕ, x.word = n :: s} := rfl

@[simp, grind =]
theorem mem_johnstoneCopy_iff {s : List ℕ} {x : HoXiPoset} :
    x ∈ johnstoneCopy s ↔ x.word = s ∨ ∃ n : ℕ, x.word = n :: s := Iff.rfl

/-- Forward map from `Papers.arxiv_1607_03286.JohnstoneDCPO` to `Papers.arxiv_1607_03286.HoXiPoset`
at word `s` via `hoXiRawProj`. -/
def johnstoneCopyVal (s : List ℕ) (x : JohnstoneDCPO) : HoXiPoset :=
  hoXiRawProj (x.comp, x.level, s)

@[simp]
theorem johnstoneCopyVal_top (s : List ℕ) (m : ℕ) : johnstoneCopyVal s ⟨m, ⊤⟩ = ⟨m, s⟩ := rfl

@[simp]
theorem johnstoneCopyVal_coe (s : List ℕ) (m n : ℕ) :
    johnstoneCopyVal s ⟨m, (n : WithTop ℕ)⟩ = ⟨m, n :: s⟩ := rfl

theorem johnstoneCopyVal_mem (s : List ℕ) (x : JohnstoneDCPO) :
    johnstoneCopyVal s x ∈ johnstoneCopy s := by
  rcases x with ⟨m, k⟩
  cases k with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

/-- Bijection between `Papers.arxiv_1607_03286.JohnstoneDCPO` and
`Papers.arxiv_1607_03286.HoXiPoset.johnstoneCopy s` sending `⟨m, ⊤⟩ ↦ ⟨m, s⟩` and `⟨m, ↑n⟩ ↦ ⟨m, n
:: s⟩`. -/
def johnstoneCopyEquiv (s : List ℕ) : JohnstoneDCPO ≃ johnstoneCopy s where
  toFun x := ⟨johnstoneCopyVal s x, johnstoneCopyVal_mem s x⟩
  invFun y :=
    if y.1.word.length = s.length then ⟨y.1.comp, ⊤⟩
    else ⟨y.1.comp, (y.1.word.headD 0 : WithTop ℕ)⟩
  left_inv x := by
    rcases x with ⟨m, k⟩
    cases k with
    | top => simp [johnstoneCopyVal]
    | coe n =>
      change (if (n :: s).length = s.length then (⟨m, ⊤⟩ : JohnstoneDCPO)
        else ⟨m, (n : WithTop ℕ)⟩) = ⟨m, (n : WithTop ℕ)⟩
      simp
  right_inv y := by
    ext1
    change johnstoneCopyVal s
      (if y.1.word.length = s.length then ⟨y.1.comp, ⊤⟩
        else ⟨y.1.comp, (y.1.word.headD 0 : WithTop ℕ)⟩) = y.1
    rcases y.2 with hw | ⟨n, hw⟩
    · rw [hw, ite_eq_left rfl]
      exact HoXiPoset.ext rfl hw.symm
    · rw [hw]
      have hne : (n :: s).length ≠ s.length := by simp
      rw [ite_eq_right hne]
      exact HoXiPoset.ext rfl hw.symm

@[simp]
theorem johnstoneCopyEquiv_apply_top (s : List ℕ) (m : ℕ) :
    (johnstoneCopyEquiv s ⟨m, ⊤⟩).1 = ⟨m, s⟩ := rfl

@[simp]
theorem johnstoneCopyEquiv_apply_coe (s : List ℕ) (m n : ℕ) :
    (johnstoneCopyEquiv s ⟨m, (n : WithTop ℕ)⟩).1 = ⟨m, n :: s⟩ := rfl

private lemma lt1_johnstoneCopyEquiv_iff (s : List ℕ) (x y : JohnstoneDCPO) :
    lt1 (johnstoneCopyEquiv s x).1 (johnstoneCopyEquiv s y).1 ↔ JohnstoneDCPO.lt1 x y := by
  rcases x with ⟨m₁, _ | n₁⟩ <;> rcases y with ⟨m₂, _ | n₂⟩
  · change lt1 ⟨m₁, s⟩ ⟨m₂, s⟩ ↔ JohnstoneDCPO.lt1 ⟨m₁, ⊤⟩ ⟨m₂, ⊤⟩
    rw [lt1_iff, JohnstoneDCPO.lt1_iff]; constructor
    · rintro ⟨a, _, _, _, h₁, h₂, hab⟩
      obtain ⟨rfl, _⟩ := List.cons.inj (h₁.symm.trans h₂); exact (Nat.lt_irrefl a hab).elim
    · rintro ⟨_, _, _, hn, _⟩; exact (WithTop.top_ne_coe hn).elim
  · change lt1 ⟨m₁, s⟩ ⟨m₂, n₂ :: s⟩ ↔ _
    rw [lt1_iff, JohnstoneDCPO.lt1_iff]; constructor
    · rintro ⟨_, _, _, _, h₁, h₂, _⟩
      have l₁ := congrArg List.length h₁; have l₂ := congrArg List.length h₂
      simp only [List.length_cons] at l₁ l₂; omega
    · rintro ⟨_, _, _, hn, _⟩; exact (WithTop.top_ne_coe hn).elim
  · change lt1 ⟨m₁, n₁ :: s⟩ ⟨m₂, s⟩ ↔ _
    rw [lt1_iff, JohnstoneDCPO.lt1_iff]; constructor
    · rintro ⟨_, _, _, _, h₁, h₂, _⟩
      have l₁ := congrArg List.length h₁; have l₂ := congrArg List.length h₂
      simp only [List.length_cons] at l₁ l₂; omega
    · rintro ⟨_, _, _, _, hn', _⟩; exact (WithTop.top_ne_coe hn').elim
  · change lt1 ⟨m₁, n₁ :: s⟩ ⟨m₂, n₂ :: s⟩ ↔ _
    rw [lt1_iff, JohnstoneDCPO.lt1_iff]; constructor
    · rintro ⟨a, b, _, hc, h₁, h₂, hab⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj h₁; obtain ⟨rfl, _⟩ := List.cons.inj h₂
      exact ⟨n₁, n₂, hc, rfl, rfl, hab⟩
    · rintro ⟨a, b, hc, h₁, h₂, hab⟩
      obtain rfl : n₁ = a := WithTop.coe_inj.mp h₁
      obtain rfl : n₂ = b := WithTop.coe_inj.mp h₂
      exact ⟨n₁, n₂, s, hc, rfl, rfl, hab⟩

private lemma lt2_johnstoneCopyEquiv_iff (s : List ℕ) (x y : JohnstoneDCPO) :
    lt2 (johnstoneCopyEquiv s x).1 (johnstoneCopyEquiv s y).1 ↔ JohnstoneDCPO.lt2 x y := by
  rcases x with ⟨m₁, _ | n₁⟩ <;> rcases y with ⟨m₂, _ | n₂⟩
  · change lt2 ⟨m₁, s⟩ ⟨m₂, s⟩ ↔ _
    rw [lt2_iff, JohnstoneDCPO.lt2_iff]; constructor
    · rintro ⟨t, ht, _, hw⟩
      have hlen := congrArg List.length hw; simp only [List.length_append] at hlen
      exact (ht (List.eq_nil_of_length_eq_zero (by omega))).elim
    · rintro ⟨_, _, hn, _⟩; exact (WithTop.top_ne_coe hn).elim
  · change lt2 ⟨m₁, s⟩ ⟨m₂, n₂ :: s⟩ ↔ _
    rw [lt2_iff, JohnstoneDCPO.lt2_iff]; constructor
    · rintro ⟨t, _, _, hw⟩
      have hlen := congrArg List.length hw
      simp only [List.length_append, List.length_cons] at hlen; omega
    · rintro ⟨_, _, hn, _⟩; exact (WithTop.top_ne_coe hn).elim
  · change lt2 ⟨m₁, n₁ :: s⟩ ⟨m₂, s⟩ ↔ _
    rw [lt2_iff, JohnstoneDCPO.lt2_iff]; constructor
    · rintro ⟨_, _, hc, _⟩; exact ⟨n₁, hc, rfl, rfl⟩
    · rintro ⟨_, hc, _, _⟩; exact ⟨[n₁], List.cons_ne_nil _ _, hc, rfl⟩
  · change lt2 ⟨m₁, n₁ :: s⟩ ⟨m₂, n₂ :: s⟩ ↔ _
    rw [lt2_iff, JohnstoneDCPO.lt2_iff]; constructor
    · rintro ⟨t, ht, _, hw⟩
      have hlen := congrArg List.length hw
      simp only [List.length_append, List.length_cons] at hlen
      exact (ht (List.eq_nil_of_length_eq_zero (by omega))).elim
    · rintro ⟨_, _, _, htop⟩; exact (WithTop.coe_ne_top htop).elim

private lemma lt3_johnstoneCopyEquiv_iff (s : List ℕ) (x y : JohnstoneDCPO) :
    lt3 (johnstoneCopyEquiv s x).1 (johnstoneCopyEquiv s y).1 ↔ JohnstoneDCPO.lt3 x y := by
  rcases x with ⟨m₁, _ | n₁⟩ <;> rcases y with ⟨m₂, _ | n₂⟩
  · change lt3 ⟨m₁, s⟩ ⟨m₂, s⟩ ↔ _
    rw [lt3_iff, JohnstoneDCPO.lt3_iff]; constructor
    · rintro ⟨t, ht, hw, _⟩
      have hlen := congrArg List.length hw; simp only [List.length_append] at hlen
      exact (ht (List.eq_nil_of_length_eq_zero (by omega))).elim
    · rintro ⟨_, hn, _⟩; exact (WithTop.top_ne_coe hn).elim
  · change lt3 ⟨m₁, s⟩ ⟨m₂, n₂ :: s⟩ ↔ _
    rw [lt3_iff, JohnstoneDCPO.lt3_iff]; constructor
    · rintro ⟨t, _, hw, _⟩
      have hlen := congrArg List.length hw
      simp only [List.length_append, List.length_cons] at hlen; omega
    · rintro ⟨_, hn, _⟩; exact (WithTop.top_ne_coe hn).elim
  · change lt3 ⟨m₁, n₁ :: s⟩ ⟨m₂, s⟩ ↔ _
    rw [lt3_iff, JohnstoneDCPO.lt3_iff]; constructor
    · rintro ⟨t, ht, hw, hm⟩
      have hlen : t.length = 1 := by
        have h := congrArg List.length hw
        simp only [List.length_cons, List.length_append] at h; omega
      rcases t with _ | ⟨a, _ | _⟩
      · exact (ht rfl).elim
      · simp only [List.singleton_append] at hw
        obtain ⟨hns, _⟩ := List.cons.inj hw
        rcases (wordMin_le_iff ht).mp hm with ⟨b, hb, hbm⟩
        simp only [List.mem_singleton] at hb
        exact ⟨n₁, rfl, rfl, hns ▸ hb ▸ hbm⟩
      · simp at hlen
    · rintro ⟨n, hn, _, hle⟩
      obtain rfl : n₁ = n := WithTop.coe_inj.mp hn
      exact ⟨[n₁], List.cons_ne_nil _ _, rfl,
        (wordMin_le_iff _).mpr ⟨n₁, List.mem_cons_self, hle⟩⟩
  · change lt3 ⟨m₁, n₁ :: s⟩ ⟨m₂, n₂ :: s⟩ ↔ _
    rw [lt3_iff, JohnstoneDCPO.lt3_iff]; constructor
    · rintro ⟨t, ht, hw, _⟩
      have hlen := congrArg List.length hw
      simp only [List.length_append, List.length_cons] at hlen
      exact (ht (List.eq_nil_of_length_eq_zero (by omega))).elim
    · rintro ⟨_, _, htop, _⟩; exact (WithTop.coe_ne_top htop).elim

/-- Order isomorphism between `Papers.arxiv_1607_03286.JohnstoneDCPO` and the embedded copy
`Papers.arxiv_1607_03286.HoXiPoset.johnstoneCopy s` in `Papers.arxiv_1607_03286.HoXiPoset`, sending
`⟨m, ⊤⟩ ↦ ⟨m, s⟩` and `⟨m, ↑n⟩ ↦ ⟨m, n :: s⟩`. -/
def johnstoneCopyOrderIso (s : List ℕ) : JohnstoneDCPO ≃o johnstoneCopy s where
  toEquiv := johnstoneCopyEquiv s
  map_rel_iff' {x y} := by
    change (johnstoneCopyEquiv s x).1 ≤ (johnstoneCopyEquiv s y).1 ↔ x ≤ y
    rw [le_iff_leRel, JohnstoneDCPO.le_iff_leRel,
      Subtype.coe_inj.trans (johnstoneCopyEquiv s).injective.eq_iff]
    refine or_congr_right ?_
    rw [← lt_iff_ltRel, lt_iff_cases, ← JohnstoneDCPO.lt_iff_ltRel, JohnstoneDCPO.lt_iff_cases,
      lt1_johnstoneCopyEquiv_iff, lt2_johnstoneCopyEquiv_iff, lt3_johnstoneCopyEquiv_iff]
    refine ⟨?_, fun h ↦ h.elim Or.inl (·.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))⟩
    rintro (h₁ | h₂ | h₃ | ⟨z, hz₂, hz₁⟩ | ⟨z, hz₃, hz₁⟩)
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₂)
    · exact Or.inr (Or.inr h₃)
    · have hlen2 : z.word.length < (johnstoneCopyEquiv s x).1.word.length := by
        rcases lt2_iff.mp hz₂ with ⟨t, ht, _, hw⟩
        have hpos : 0 < t.length := List.length_pos_iff.mpr ht
        have heq := congrArg List.length hw; simp only [List.length_append] at heq; omega
      have hlen1 : (johnstoneCopyEquiv s y).1.word.length = z.word.length := by
        rcases lt1_iff.mp hz₁ with ⟨_, _, _, _, hzw, hyw, _⟩; simp [hzw, hyw]
      rcases x with ⟨m₁, _ | n₁⟩ <;> rcases y with ⟨m₂, _ | n₂⟩
      · change z.word.length < s.length at hlen2; change s.length = z.word.length at hlen1; omega
      · change z.word.length < s.length at hlen2; change (n₂ :: s).length = z.word.length at hlen1
        simp only [List.length_cons] at hlen1; omega
      · rcases lt2_iff.mp hz₂ with ⟨_, _, hc₂, _⟩
        rcases lt1_iff.mp hz₁ with ⟨_, _, _, hc₁, _, _, _⟩
        have hm : m₁ = m₂ := hc₂.trans hc₁
        exact Or.inr (Or.inl ⟨m₁, n₁, rfl, JohnstoneDCPO.ext hm.symm rfl⟩)
      · change z.word.length < (n₁ :: s).length at hlen2
        change (n₂ :: s).length = z.word.length at hlen1
        simp only [List.length_cons] at hlen2 hlen1; omega
    · have hlen3 : z.word.length < (johnstoneCopyEquiv s x).1.word.length := by
        rcases lt3_iff.mp hz₃ with ⟨t, ht, hw, _⟩
        have hpos : 0 < t.length := List.length_pos_iff.mpr ht
        have heq := congrArg List.length hw; simp only [List.length_append] at heq; omega
      have hlen1 : (johnstoneCopyEquiv s y).1.word.length = z.word.length := by
        rcases lt1_iff.mp hz₁ with ⟨_, _, _, _, hzw, hyw, _⟩; simp [hzw, hyw]
      rcases x with ⟨m₁, _ | n₁⟩ <;> rcases y with ⟨m₂, _ | n₂⟩
      · change z.word.length < s.length at hlen3; change s.length = z.word.length at hlen1; omega
      · change z.word.length < s.length at hlen3; change (n₂ :: s).length = z.word.length at hlen1
        simp only [List.length_cons] at hlen1; omega
      · rcases lt3_iff.mp hz₃ with ⟨t, ht, hw, hm⟩
        rcases lt1_iff.mp hz₁ with ⟨_, _, _, hc₁, _, _, _⟩
        change n₁ :: s = t ++ z.word at hw
        have hlen_t : t.length = 1 := by
          have heq := congrArg List.length hw; change s.length = z.word.length at hlen1
          simp only [List.length_cons, List.length_append] at heq; omega
        rcases t with _ | ⟨c, _ | _⟩
        · exact (ht rfl).elim
        · simp only [List.singleton_append] at hw
          obtain ⟨hns, _⟩ := List.cons.inj hw
          rcases (wordMin_le_iff ht).mp hm with ⟨d, hd, hdm⟩
          simp only [List.mem_singleton] at hd
          have hm₂ : z.comp = m₂ := hc₁
          exact Or.inr (Or.inr ⟨m₁, m₂, n₁, rfl, rfl, hns ▸ hd ▸ hm₂ ▸ hdm⟩)
        · simp at hlen_t
      · change z.word.length < (n₁ :: s).length at hlen3
        change (n₂ :: s).length = z.word.length at hlen1
        simp only [List.length_cons] at hlen3 hlen1; omega

@[simp]
theorem johnstoneCopyOrderIso_apply_top (s : List ℕ) (m : ℕ) :
    (johnstoneCopyOrderIso s ⟨m, ⊤⟩).1 = ⟨m, s⟩ := rfl

@[simp]
theorem johnstoneCopyOrderIso_apply_coe (s : List ℕ) (m n : ℕ) :
    (johnstoneCopyOrderIso s ⟨m, (n : WithTop ℕ)⟩).1 = ⟨m, n :: s⟩ := rfl

@[simp]
theorem johnstoneCopyOrderIso_symm_mk_eq (s : List ℕ) (m : ℕ) :
    (johnstoneCopyOrderIso s).symm ⟨⟨m, s⟩, Or.inl rfl⟩ = ⟨m, ⊤⟩ := by
  apply (johnstoneCopyOrderIso s).injective; ext1; simp

@[simp]
theorem johnstoneCopyOrderIso_symm_mk_cons (s : List ℕ) (m n : ℕ) :
    (johnstoneCopyOrderIso s).symm ⟨⟨m, n :: s⟩, Or.inr ⟨n, rfl⟩⟩ = ⟨m, (n : WithTop ℕ)⟩ := by
  apply (johnstoneCopyOrderIso s).injective; ext1; simp

/-- Exact correspondence between `Papers.arxiv_1607_03286.HoXiPoset.lt1` restricted to
`johnstoneCopy s` and `Papers.arxiv_1607_03286.JohnstoneDCPO.lt1`. -/
@[simp, grind =]
theorem lt1_johnstoneCopyOrderIso_iff (s : List ℕ) (x y : JohnstoneDCPO) :
    lt1 (johnstoneCopyOrderIso s x).1 (johnstoneCopyOrderIso s y).1 ↔ JohnstoneDCPO.lt1 x y :=
  lt1_johnstoneCopyEquiv_iff s x y

/-- Exact correspondence between `Papers.arxiv_1607_03286.HoXiPoset.lt2` restricted to
`johnstoneCopy s` and `Papers.arxiv_1607_03286.JohnstoneDCPO.lt2`. -/
@[simp, grind =]
theorem lt2_johnstoneCopyOrderIso_iff (s : List ℕ) (x y : JohnstoneDCPO) :
    lt2 (johnstoneCopyOrderIso s x).1 (johnstoneCopyOrderIso s y).1 ↔ JohnstoneDCPO.lt2 x y :=
  lt2_johnstoneCopyEquiv_iff s x y

/-- Exact correspondence between `Papers.arxiv_1607_03286.HoXiPoset.lt3` restricted to
`johnstoneCopy s` and `Papers.arxiv_1607_03286.JohnstoneDCPO.lt3`. -/
@[simp, grind =]
theorem lt3_johnstoneCopyOrderIso_iff (s : List ℕ) (x y : JohnstoneDCPO) :
    lt3 (johnstoneCopyOrderIso s x).1 (johnstoneCopyOrderIso s y).1 ↔ JohnstoneDCPO.lt3 x y :=
  lt3_johnstoneCopyEquiv_iff s x y

end HoXiPoset

/-! ### Disjoint Union $\mathcal{H}'$, Quotient Order, and Quotient Scott Topology -/

/-- Ordered disjoint union $\mathcal{H}' = \bigsqcup_{s \in \mathbb{N}^*} \mathcal{S}_s$ indexing
one copy of `Papers.arxiv_1607_03286.JohnstoneDCPO` by each word `s : List ℕ`. -/
@[ext]
structure HoXiRawPoset where
  /-- Indexing word in $\mathbb{N}^*$. -/
  word : List ℕ
  /-- Point in the `word`-copy of Johnstone's dcpo $\mathcal{S}$. -/
  point : JohnstoneDCPO
deriving DecidableEq

namespace HoXiRawPoset

/-- `Papers.arxiv_1607_03286.HoXiRawPoset` is countable. -/
instance instCountable : Countable HoXiRawPoset :=
  Countable.of_equiv (List ℕ × JohnstoneDCPO)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.word, x.point), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Papers.arxiv_1607_03286.HoXiRawPoset` is nontrivial. -/
instance instNontrivial : Nontrivial HoXiRawPoset :=
  ⟨⟨⟨[], ⟨0, ⊤⟩⟩, ⟨[0], ⟨0, ⊤⟩⟩, by simp [HoXiRawPoset.ext_iff]⟩⟩

/-- Default inhabitant `⟨[], ⟨0, ⊤⟩⟩` of `Papers.arxiv_1607_03286.HoXiRawPoset`. -/
instance instInhabited : Inhabited HoXiRawPoset := ⟨⟨[], ⟨0, ⊤⟩⟩⟩

/-- Disjoint-union partial order on `Papers.arxiv_1607_03286.HoXiRawPoset`: `x ≤ y` iff `x.word =
y.word` and `x.point ≤ y.point`. -/
instance instPartialOrder : PartialOrder HoXiRawPoset where
  le x y := x.word = y.word ∧ x.point ≤ y.point
  lt x y := x.word = y.word ∧ x.point < y.point
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ hxy hyz := ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩
  lt_iff_le_not_ge x y := by
    refine ⟨fun ⟨hw, hlt⟩ ↦ ⟨⟨hw, hlt.le⟩, fun ⟨_, hge⟩ ↦ hlt.not_ge hge⟩, ?_⟩
    rintro ⟨⟨hw, hle⟩, hnot⟩
    exact ⟨hw, lt_of_le_not_ge hle fun hge ↦ hnot ⟨hw.symm, hge⟩⟩
  le_antisymm _ _ hxy hyx := HoXiRawPoset.ext hxy.1 (le_antisymm hxy.2 hyx.2)

@[simp, grind =]
theorem le_iff {x y : HoXiRawPoset} : x ≤ y ↔ x.word = y.word ∧ x.point ≤ y.point := Iff.rfl

@[simp, grind =]
theorem lt_iff {x y : HoXiRawPoset} : x < y ↔ x.word = y.word ∧ x.point < y.point := Iff.rfl

/-- Canonical bijection between `Papers.arxiv_1607_03286.HoXiRawPoset` and the triple carrier
`Papers.arxiv_1607_03286.HoXiRaw`. -/
def equivHoXiRaw : HoXiRawPoset ≃ HoXiRaw where
  toFun x := (x.point.comp, x.point.level, x.word)
  invFun t := ⟨t.2.2, ⟨t.1, t.2.1⟩⟩
  left_inv x := by ext <;> rfl
  right_inv _ := rfl

@[simp]
theorem equivHoXiRaw_apply (x : HoXiRawPoset) :
    equivHoXiRaw x = (x.point.comp, x.point.level, x.word) := rfl

@[simp]
theorem equivHoXiRaw_symm_apply (t : HoXiRaw) :
    equivHoXiRaw.symm t = ⟨t.2.2, ⟨t.1, t.2.1⟩⟩ := rfl

/-- Chain-completeness instance on the disjoint union `Papers.arxiv_1607_03286.HoXiRawPoset`. -/
instance instIsChainComplete : IsChainComplete HoXiRawPoset where
  exists_isLUB C hCne hCch := by
    obtain ⟨x₀, hx₀C⟩ := hCne
    let s := x₀.word
    have hall_word : ∀ y ∈ C, y.word = s := fun y hyC ↦ by
      rcases hCch.total hx₀C hyC with hxy | hyx
      · exact hxy.1.symm
      · exact hyx.1
    let P : Set JohnstoneDCPO := HoXiRawPoset.point '' C
    have hPne : P.Nonempty := Set.Nonempty.image _ ⟨x₀, hx₀C⟩
    have hPch : IsChain (· ≤ ·) P := by
      rintro _ ⟨a, haC, rfl⟩ _ ⟨b, hbC, rfl⟩ _
      rcases hCch.total haC hbC with hab | hba
      · exact Or.inl hab.2
      · exact Or.inr hba.2
    obtain ⟨u, hu⟩ := IsChainComplete.exists_isLUB hPne hPch
    refine ⟨⟨s, u⟩, fun y hyC ↦ ⟨hall_word y hyC, hu.1 ⟨y, hyC, rfl⟩⟩, fun b hb ↦ ?_⟩
    have hbs : s = b.word := (hb hx₀C).1
    exact ⟨hbs, hu.2 fun _ ⟨y, hyC, hyeq⟩ ↦ hyeq ▸ (hb hyC).2⟩

/-- Directed-completeness (dcpo) instance on `Papers.arxiv_1607_03286.HoXiRawPoset`. -/
instance instIsDirectedComplete : IsDirectedComplete HoXiRawPoset :=
  isDirectedComplete_of_isChainComplete

/-- Characterization of Scott-closed subsets of `Topology.WithScott
Papers.arxiv_1607_03286.HoXiRawPoset`: a subset is Scott-closed iff its slice in every copy `s :
List ℕ` is Scott-closed in `Topology.WithScott Papers.arxiv_1607_03286.JohnstoneDCPO`. -/
theorem isClosed_iff {F : Set (Topology.WithScott HoXiRawPoset)} :
    IsClosed F ↔ ∀ s : List ℕ,
      IsClosed {p : Topology.WithScott JohnstoneDCPO |
        Topology.WithScott.toScott (⟨s, Topology.WithScott.ofScott p⟩ : HoXiRawPoset) ∈ F} := by
  constructor
  · intro hF s
    let emb : WithScott JohnstoneDCPO → WithScott HoXiRawPoset :=
      fun p ↦ WithScott.toScott ⟨s, WithScott.ofScott p⟩
    have hsc : ScottContinuous (fun p : JohnstoneDCPO ↦ (⟨s, p⟩ : HoXiRawPoset)) := by
      intro D hDne hDdir u hu
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨d, hdD, rfl⟩; exact ⟨rfl, hu.1 hdD⟩
      · obtain ⟨d₀, hd₀D⟩ := hDne
        exact ⟨(hb ⟨d₀, hd₀D, rfl⟩).1, hu.2 fun d hdD ↦ (hb ⟨d, hdD, rfl⟩).2⟩
    have hemb_sc : ScottContinuous emb := fun D hDne hDdir u hu ↦ hsc hDne hDdir hu
    have hemb_cont : Continuous emb :=
      (IsScott.scottContinuousOn_iff_continuous (D := univ) fun _ _ _ ↦ trivial).mp
        (scottContinuousOn_univ.mpr hemb_sc)
    exact hF.preimage hemb_cont
  · intro hslice
    rw [IsScott.isClosed_iff_isLowerSet_and_chainSupClosed]
    refine ⟨?_, fun C hCF hCne hCch u hu ↦ ?_⟩
    · intro x y hyx hxF
      have hw : (WithScott.ofScott y).word = (WithScott.ofScott x).word := hyx.1
      have hp : (WithScott.ofScott y).point ≤ (WithScott.ofScott x).point := hyx.2
      let s := (WithScott.ofScott x).word
      have hcl := (JohnstoneDCPO.isClosed_iff.mp (hslice s)).1
      have hxeq : WithScott.toScott (⟨s, (WithScott.ofScott x).point⟩ : HoXiRawPoset) = x :=
        WithScott.ofScott.injective (HoXiRawPoset.ext rfl rfl)
      have hx_mem : WithScott.toScott (WithScott.ofScott x).point ∈
          {p : WithScott JohnstoneDCPO |
            WithScott.toScott (⟨s, WithScott.ofScott p⟩ : HoXiRawPoset) ∈ F} := by
        change WithScott.toScott ⟨s, (WithScott.ofScott x).point⟩ ∈ F
        rw [hxeq]; exact hxF
      have hy_mem : WithScott.toScott (⟨s, (WithScott.ofScott y).point⟩ : HoXiRawPoset) ∈ F :=
        hcl hp hx_mem
      have hyeq : WithScott.toScott (⟨s, (WithScott.ofScott y).point⟩ : HoXiRawPoset) = y :=
        WithScott.ofScott.injective (HoXiRawPoset.ext hw.symm rfl)
      rw [← hyeq]; exact hy_mem
    · obtain ⟨x₀, hx₀C⟩ := hCne
      let s := (WithScott.ofScott x₀).word
      have hall_word : ∀ y ∈ C, (WithScott.ofScott y).word = s := fun y hyC ↦ by
        rcases hCch.total hx₀C hyC with hxy | hyx
        · exact hxy.1.symm
        · exact hyx.1
      have hus : (WithScott.ofScott u).word = s := (hu.1 hx₀C).1.symm
      let C' : Set (WithScott JohnstoneDCPO) :=
        (fun y ↦ WithScott.toScott (WithScott.ofScott y).point) '' C
      have hC'sub : C' ⊆ {p : WithScott JohnstoneDCPO |
          WithScott.toScott (⟨s, WithScott.ofScott p⟩ : HoXiRawPoset) ∈ F} := by
        rintro _ ⟨y, hyC, rfl⟩
        have hyeq : WithScott.toScott (⟨s, (WithScott.ofScott y).point⟩ : HoXiRawPoset) = y :=
          WithScott.ofScott.injective (HoXiRawPoset.ext (hall_word y hyC).symm rfl)
        change WithScott.toScott ⟨s, (WithScott.ofScott y).point⟩ ∈ F
        rw [hyeq]; exact hCF hyC
      have hC'ch : IsChain (· ≤ ·) C' := by
        rintro _ ⟨a, haC, rfl⟩ _ ⟨b, hbC, rfl⟩ _
        rcases hCch.total haC hbC with hab | hba
        · exact Or.inl hab.2
        · exact Or.inr hba.2
      have hC'lub : IsLUB C' (WithScott.toScott (WithScott.ofScott u).point) := by
        refine ⟨?_, fun q hq ↦ ?_⟩
        · rintro _ ⟨y, hyC, rfl⟩; exact (hu.1 hyC).2
        · have hub : WithScott.toScott (⟨s, WithScott.ofScott q⟩ : HoXiRawPoset) ∈
              upperBounds C := fun y hyC ↦ ⟨hall_word y hyC, hq ⟨y, hyC, rfl⟩⟩
          exact (hu.2 hub).2
      have hch_slice :=
        (IsScott.isClosed_iff_isLowerSet_and_chainSupClosed.mp (hslice s)).2
      have hu_mem : WithScott.toScott (⟨s, (WithScott.ofScott u).point⟩ : HoXiRawPoset) ∈ F :=
        hch_slice hC'sub (Set.Nonempty.image _ ⟨x₀, hx₀C⟩) hC'ch hC'lub
      have hueq : WithScott.toScott (⟨s, (WithScott.ofScott u).point⟩ : HoXiRawPoset) = u :=
        WithScott.ofScott.injective (HoXiRawPoset.ext hus.symm rfl)
      rw [← hueq]; exact hu_mem

end HoXiRawPoset

/-- Quotient projection $\mathcal{H}' \to \mathcal{H}$ sending `(s, ⟨m, ⊤⟩) ↦ ⟨m, s⟩` and
`(s, ⟨m, ↑n⟩) ↦ ⟨m, n :: s⟩`. -/
def hoXiRawPosetProj (x : HoXiRawPoset) : HoXiPoset :=
  hoXiRawProj (HoXiRawPoset.equivHoXiRaw x)

theorem hoXiRawPosetProj_def (x : HoXiRawPoset) :
    hoXiRawPosetProj x = hoXiRawProj (HoXiRawPoset.equivHoXiRaw x) := rfl

@[simp]
theorem hoXiRawPosetProj_top (s : List ℕ) (m : ℕ) :
    hoXiRawPosetProj ⟨s, ⟨m, ⊤⟩⟩ = ⟨m, s⟩ := rfl

@[simp]
theorem hoXiRawPosetProj_coe (s : List ℕ) (m n : ℕ) :
    hoXiRawPosetProj ⟨s, ⟨m, (n : WithTop ℕ)⟩⟩ = ⟨m, n :: s⟩ := rfl

/-- `Papers.arxiv_1607_03286.hoXiRawPosetProj` agrees on copy `s` with
`Papers.arxiv_1607_03286.HoXiPoset.johnstoneCopyOrderIso s`. -/
@[simp]
theorem hoXiRawPosetProj_eq_johnstoneCopyOrderIso (s : List ℕ) (p : JohnstoneDCPO) :
    hoXiRawPosetProj ⟨s, p⟩ = (HoXiPoset.johnstoneCopyOrderIso s p).1 := by
  rcases p with ⟨m, k⟩
  cases k <;> simp

/-- Two elements of `Papers.arxiv_1607_03286.HoXiRawPoset` have equal `hoXiRawPosetProj` image iff
their images in `Papers.arxiv_1607_03286.HoXiRaw` are identified by
`Papers.arxiv_1607_03286.hoXiRawSetoid`. -/
theorem hoXiRawPosetProj_eq_iff_setoid {x y : HoXiRawPoset} :
    hoXiRawPosetProj x = hoXiRawPosetProj y ↔
      hoXiRawSetoid.r (HoXiRawPoset.equivHoXiRaw x) (HoXiRawPoset.equivHoXiRaw y) :=
  hoXiRawRel_iff_proj_eq.symm

/-- `Papers.arxiv_1607_03286.hoXiRawPosetProj` is surjective. -/
theorem surjective_hoXiRawPosetProj : Function.Surjective hoXiRawPosetProj :=
  fun x ↦ ⟨⟨x.word, ⟨x.comp, ⊤⟩⟩, rfl⟩

/-- `Papers.arxiv_1607_03286.hoXiRawPosetProj` is monotone. -/
theorem monotone_hoXiRawPosetProj : Monotone hoXiRawPosetProj := by
  rintro ⟨s, p₁⟩ ⟨s', p₂⟩ ⟨rfl, hp⟩
  rw [hoXiRawPosetProj_eq_johnstoneCopyOrderIso, hoXiRawPosetProj_eq_johnstoneCopyOrderIso]
  exact Subtype.coe_le_coe.mpr ((HoXiPoset.johnstoneCopyOrderIso s).monotone hp)

private lemma reflTransGen_rawProj_of_lt2 :
    ∀ (t : List ℕ), t ≠ [] → ∀ (m : ℕ) (s : List ℕ),
      Relation.ReflTransGen
        (fun u v : HoXiPoset ↦ ∃ a b : HoXiRawPoset,
          a ≤ b ∧ hoXiRawPosetProj a = u ∧ hoXiRawPosetProj b = v)
        ⟨m, t ++ s⟩ ⟨m, s⟩
  | [], ht, _, _ => (ht rfl).elim
  | [n], _, m, s =>
    Relation.ReflTransGen.single ⟨⟨s, ⟨m, (n : WithTop ℕ)⟩⟩, ⟨s, ⟨m, ⊤⟩⟩,
      ⟨rfl, JohnstoneDCPO.coe_le_top_iff.mpr (Or.inl rfl)⟩, rfl, rfl⟩
  | n :: n' :: t', _, m, s => by
    have hstep : ∃ x₁ x₂ : HoXiRawPoset, x₁ ≤ x₂ ∧
        hoXiRawPosetProj x₁ = ⟨m, n :: (n' :: t') ++ s⟩ ∧
        hoXiRawPosetProj x₂ = ⟨m, (n' :: t') ++ s⟩ :=
      ⟨⟨(n' :: t') ++ s, ⟨m, (n : WithTop ℕ)⟩⟩, ⟨(n' :: t') ++ s, ⟨m, ⊤⟩⟩,
        ⟨rfl, JohnstoneDCPO.coe_le_top_iff.mpr (Or.inl rfl)⟩, rfl, rfl⟩
    exact Relation.ReflTransGen.head hstep
      (reflTransGen_rawProj_of_lt2 (n' :: t') (List.cons_ne_nil _ _) m s)

private lemma reflTransGen_rawProj_of_lt3 :
    ∀ (t : List ℕ) (ht : t ≠ []) (m m' : ℕ) (s : List ℕ), wordMin t ht ≤ m' →
      Relation.ReflTransGen
        (fun u v : HoXiPoset ↦ ∃ a b : HoXiRawPoset,
          a ≤ b ∧ hoXiRawPosetProj a = u ∧ hoXiRawPosetProj b = v)
        ⟨m, t ++ s⟩ ⟨m', s⟩
  | [], ht, _, _, _, _ => (ht rfl).elim
  | [n], ht, m, m', s, hm => by
    have hnm' : n ≤ m' := by
      rcases (wordMin_le_iff ht).mp hm with ⟨c, hc, hcm⟩
      simp only [List.mem_singleton] at hc; exact hc ▸ hcm
    exact Relation.ReflTransGen.single ⟨⟨s, ⟨m, (n : WithTop ℕ)⟩⟩, ⟨s, ⟨m', ⊤⟩⟩,
      ⟨rfl, JohnstoneDCPO.coe_le_top_iff.mpr (Or.inr hnm')⟩, rfl, rfl⟩
  | n :: n' :: t', ht, m, m', s, hm => by
    rcases (wordMin_le_iff ht).mp hm with ⟨c, hc, hcm⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · have hstep3 : ∃ x₁ x₂ : HoXiRawPoset, x₁ ≤ x₂ ∧
          hoXiRawPosetProj x₁ = ⟨m, c :: (n' :: t') ++ s⟩ ∧
          hoXiRawPosetProj x₂ = ⟨m', (n' :: t') ++ s⟩ :=
        ⟨⟨(n' :: t') ++ s, ⟨m, (c : WithTop ℕ)⟩⟩, ⟨(n' :: t') ++ s, ⟨m', ⊤⟩⟩,
          ⟨rfl, JohnstoneDCPO.coe_le_top_iff.mpr (Or.inr hcm)⟩, rfl, rfl⟩
      exact Relation.ReflTransGen.head hstep3
        (reflTransGen_rawProj_of_lt2 (n' :: t') (List.cons_ne_nil _ _) m' s)
    · have hstep2 : ∃ x₁ x₂ : HoXiRawPoset, x₁ ≤ x₂ ∧
          hoXiRawPosetProj x₁ = ⟨m, n :: (n' :: t') ++ s⟩ ∧
          hoXiRawPosetProj x₂ = ⟨m, (n' :: t') ++ s⟩ :=
        ⟨⟨(n' :: t') ++ s, ⟨m, (n : WithTop ℕ)⟩⟩, ⟨(n' :: t') ++ s, ⟨m, ⊤⟩⟩,
          ⟨rfl, JohnstoneDCPO.coe_le_top_iff.mpr (Or.inl rfl)⟩, rfl, rfl⟩
      have hm' : wordMin (n' :: t') (List.cons_ne_nil _ _) ≤ m' :=
        (wordMin_le_iff _).mpr ⟨c, hc', hcm⟩
      exact Relation.ReflTransGen.head hstep2
        (reflTransGen_rawProj_of_lt3 (n' :: t') (List.cons_ne_nil _ _) m m' s hm')

/-- **Quotient Order Theorem**: `x ≤ y` in `Papers.arxiv_1607_03286.HoXiPoset` holds if and only if
`(x, y)` lies in the reflexive-transitive closure of the image of `(· ≤ ·)` on
`Papers.arxiv_1607_03286.HoXiRawPoset` under `Papers.arxiv_1607_03286.hoXiRawPosetProj`. -/
theorem hoXiPoset_le_iff_reflTransGen {x y : HoXiPoset} :
    x ≤ y ↔ Relation.ReflTransGen
      (fun u v : HoXiPoset ↦ ∃ a b : HoXiRawPoset,
        a ≤ b ∧ hoXiRawPosetProj a = u ∧ hoXiRawPosetProj b = v) x y := by
  let R : HoXiPoset → HoXiPoset → Prop := fun u v ↦
    ∃ a b : HoXiRawPoset, a ≤ b ∧ hoXiRawPosetProj a = u ∧ hoXiRawPosetProj b = v
  have hlt1 : ∀ {u v : HoXiPoset}, HoXiPoset.lt1 u v → Relation.ReflTransGen R u v := by
    rintro _ _ ⟨m, n, n', s, rfl, rfl, hlt⟩
    exact Relation.ReflTransGen.single
      ⟨⟨s, ⟨m, (n : WithTop ℕ)⟩⟩, ⟨s, ⟨m, (n' : WithTop ℕ)⟩⟩,
        ⟨rfl, JohnstoneDCPO.coe_le_coe_iff.mpr ⟨rfl, hlt.le⟩⟩, rfl, rfl⟩
  constructor
  · intro hxy
    rcases HoXiPoset.le_iff_leRel.mp hxy with rfl | hlt
    · exact Relation.ReflTransGen.refl
    · rcases HoXiPoset.lt_iff_cases.mp hlt with h₁ | h₂ | h₃ | ⟨_, h₂, h₁⟩ | ⟨_, h₃, h₁⟩
      · exact hlt1 h₁
      · rcases h₂ with ⟨m, t, s, ht, rfl, rfl⟩
        exact reflTransGen_rawProj_of_lt2 t ht m s
      · rcases h₃ with ⟨m, m', t, s, ht, rfl, rfl, hm⟩
        exact reflTransGen_rawProj_of_lt3 t ht m m' s hm
      · rcases h₂ with ⟨m, t, s, ht, rfl, rfl⟩
        exact (reflTransGen_rawProj_of_lt2 t ht m s).trans (hlt1 h₁)
      · rcases h₃ with ⟨m, m', t, s, ht, rfl, rfl, hm⟩
        exact (reflTransGen_rawProj_of_lt3 t ht m m' s hm).trans (hlt1 h₁)
  · intro hrt
    induction hrt with
    | refl => exact le_rfl
    | tail _ hstep ih =>
      rcases hstep with ⟨a, b, hab, rfl, rfl⟩
      exact ih.trans (monotone_hoXiRawPosetProj hab)

/-- Universal property of the quotient order on `Papers.arxiv_1607_03286.HoXiPoset`: for any
preorder `P` on the carrier `HoXiPoset` with respect to which `hoXiRawPosetProj` is monotone, `x ≤
y` in the canonical order on `HoXiPoset` implies `P.le x y`. -/
theorem hoXiPoset_le_of_monotone_hoXiRawPosetProj (P : Preorder HoXiPoset)
    (hmono : @Monotone HoXiRawPoset HoXiPoset _ P hoXiRawPosetProj) {x y : HoXiPoset}
    (hxy : @LE.le HoXiPoset HoXiPoset.instPartialOrder.toLE x y) : P.le x y := by
  have hgen : ∀ {u v : HoXiPoset},
      Relation.ReflTransGen
        (fun u v : HoXiPoset ↦ ∃ a b : HoXiRawPoset,
          a ≤ b ∧ hoXiRawPosetProj a = u ∧ hoXiRawPosetProj b = v) u v →
      P.le u v := by
    intro u v h
    induction h with
    | refl => exact P.le_refl u
    | tail _ hstep ih =>
      rcases hstep with ⟨a, b, hab, rfl, rfl⟩
      exact P.le_trans _ _ _ ih (hmono hab)
  exact hgen (hoXiPoset_le_iff_reflTransGen.mp hxy)

/-- Universal characterization of the partial order on `Papers.arxiv_1607_03286.HoXiPoset` as the
smallest preorder making `Papers.arxiv_1607_03286.hoXiRawPosetProj` monotone. -/
theorem hoXiPoset_le_iff_forall_preorder {x y : HoXiPoset} :
    x ≤ y ↔ ∀ P : Preorder HoXiPoset,
      @Monotone HoXiRawPoset HoXiPoset _ P hoXiRawPosetProj → P.le x y :=
  ⟨fun hxy P hmono ↦ hoXiPoset_le_of_monotone_hoXiRawPosetProj P hmono hxy,
   fun hall ↦ hall HoXiPoset.instPartialOrder.toPreorder monotone_hoXiRawPosetProj⟩

/-- `Papers.arxiv_1607_03286.hoXiRawPosetProj` is continuous for the Scott topologies on
`HoXiRawPoset` and `HoXiPoset`. -/
theorem continuous_hoXiRawPosetProj :
    Continuous (Topology.WithScott.toScott ∘ hoXiRawPosetProj ∘ Topology.WithScott.ofScott) := by
  rw [continuous_iff_isClosed]
  intro A hA
  rw [HoXiPoset.isClosed_iff] at hA
  rw [HoXiRawPoset.isClosed_iff]
  intro s
  rw [JohnstoneDCPO.isClosed_iff]
  refine ⟨?_, fun m N hNinf hNA ↦ hA.2 m s N hNinf hNA⟩
  intro x y hyx hx
  exact hA.1 (monotone_hoXiRawPosetProj (a := ⟨s, WithScott.ofScott y⟩)
    (b := ⟨s, WithScott.ofScott x⟩) ⟨rfl, hyx⟩) hx

/-- `Papers.arxiv_1607_03286.hoXiRawPosetProj` is Scott-continuous. -/
theorem scottContinuous_hoXiRawPosetProj : ScottContinuous hoXiRawPosetProj := by
  have hsc : ScottContinuous (WithScott.toScott ∘ hoXiRawPosetProj ∘ WithScott.ofScott) := by
    rw [← scottContinuousOn_univ]
    exact (IsScott.scottContinuousOn_iff_continuous (D := univ) fun _ _ _ ↦ trivial).mpr
      continuous_hoXiRawPosetProj
  intro D hDne hDdir a ha
  exact hsc hDne hDdir ha

/-- **Quotient Scott Topology Theorem**: the Scott topology on `Papers.arxiv_1607_03286.HoXiPoset`
is the quotient topology of the Scott topology on `Papers.arxiv_1607_03286.HoXiRawPoset` along
`Papers.arxiv_1607_03286.hoXiRawPosetProj`. -/
theorem isQuotientMap_hoXiRawPosetProj :
    Topology.IsQuotientMap
      (Topology.WithScott.toScott ∘ hoXiRawPosetProj ∘ Topology.WithScott.ofScott) := by
  rw [Topology.isQuotientMap_iff_isClosed]
  refine ⟨?_, fun A ↦ ⟨fun hA ↦ hA.preimage continuous_hoXiRawPosetProj, fun hpre ↦ ?_⟩⟩
  · intro y
    obtain ⟨x, hx⟩ := surjective_hoXiRawPosetProj (WithScott.ofScott y)
    exact ⟨WithScott.toScott x, WithScott.ofScott.injective hx⟩
  · rw [HoXiRawPoset.isClosed_iff] at hpre
    rw [HoXiPoset.isClosed_iff]
    refine ⟨?_, fun m s N hNinf hNA ↦ (JohnstoneDCPO.isClosed_iff.mp (hpre s)).2 m N hNinf hNA⟩
    intro x y hyx hxA
    have hlow_slice : ∀ s : List ℕ, IsLowerSet
        {p : WithScott JohnstoneDCPO |
          WithScott.toScott (⟨s, WithScott.ofScott p⟩ : HoXiRawPoset) ∈
            (WithScott.toScott ∘ hoXiRawPosetProj ∘ WithScott.ofScott) ⁻¹' A} :=
      fun s ↦ (JohnstoneDCPO.isClosed_iff.mp (hpre s)).1
    have hstep : ∀ {u v : HoXiPoset},
        (∃ a b : HoXiRawPoset, a ≤ b ∧ hoXiRawPosetProj a = u ∧ hoXiRawPosetProj b = v) →
        WithScott.toScott v ∈ A → WithScott.toScott u ∈ A := by
      rintro _ _ ⟨⟨s, p₁⟩, ⟨s', p₂⟩, ⟨rfl, hp⟩, rfl, rfl⟩ hvA
      exact hlow_slice s (a := WithScott.toScott p₂) (b := WithScott.toScott p₁) hp hvA
    have hrt := hoXiPoset_le_iff_reflTransGen.mp
      (show WithScott.ofScott y ≤ WithScott.ofScott x from hyx)
    have htrans : ∀ {u v : HoXiPoset},
        Relation.ReflTransGen
          (fun u v : HoXiPoset ↦ ∃ a b : HoXiRawPoset,
            a ≤ b ∧ hoXiRawPosetProj a = u ∧ hoXiRawPosetProj b = v) u v →
        WithScott.toScott v ∈ A → WithScott.toScott u ∈ A := by
      intro u v h
      induction h with
      | refl => exact id
      | tail _ hs ih => exact fun hvA ↦ ih (hstep hs hvA)
    exact htrans hrt hxA

end Papers.arxiv_1607_03286
