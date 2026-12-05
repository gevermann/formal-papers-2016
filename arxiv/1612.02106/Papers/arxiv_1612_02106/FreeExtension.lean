module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1612_02106.MainResult
public import Papers.arxiv_1612_02106.CompletionInstance

/-!
# Free Extension by a Submonad of $I_\omega$ (Theorem 3.2)

Formalizes the free-extension construction by a submonad $K$ of $I_\omega$ from Section 3
(`Regalg.tex`, lines 209–269) and its application in Theorem 5.1 (`thm:main`, lines 557–570) of
Zoltán Ésik and Dexter Kozen, "On Free $\omega$-Continuous and Regular Ordered Algebras"
(`arXiv:1612.02106v5`):

1. **Submonads of $I_\omega$** (`OmegaIdealSubmonad`, `OmegaIdealAlgSubmonad`,
   `OmegaIdealAlgSubmonad.ofPosetSubmonad`): submonads $K \subseteq I_\omega$ satisfying
   condition `\eqref{eq:continuous}` (`Regalg.tex:215`).
2. **$K$-continuous algebras and the free extension $KA$** (`FreeExtension`,
   `IsKContinuousAlgebra`, `KContinuousHom`, `FreeExtension.join`,
   `FreeExtension.instIsKContinuousAlgebra`): $KA$ is $K$-continuous with suprema given by union.
3. **Theorem 3.2 (`thm:univ`)** (`FreeExtension.lift`, `FreeExtension.existsUnique_lift`,
   `FreeExtension.liftEquiv`): every ordered $\Sigma$-algebra morphism $h : A \to B$ into a
   $K$-continuous algebra $B$ extends uniquely to a $K$-continuous morphism $\hat h : KA \to B$
   satisfying $\hat h \circ \downarrow\{-\} = h$.
4. **Canonical instantiations ($K = I_\omega$, $K = I_\Delta$) and Section 5 wiring**:
   `OmegaIdealAlgSubmonad.omegaIdeal` and `OmegaIdealAlgSubmonad.deltaIdeal` recover
   $\omega$-continuous and $\Delta$-regular algebras/morphisms and yield the Theorem 3.2 proof of
   $F_\Delta(X) \cong I_\Delta F(X)$ (`freeDeltaAlgebraIsoDeltaIdeal_of_thm_univ`), plus a
   non-degenerate witness (`thm_univ_nonvacuous`).

All results are proved under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1612_02106

universe u

/-! ### 1. Submonads of $I_\omega$ on Pointed Posets and Ordered $\Sigma$-Algebras -/

/-- A submonad $K$ of $I_\omega$ on pointed posets (`BotPartOrd`): a family
$K P \subseteq I_\omega P$ closed under $\eta_P$, $I_\omega f$, and $\mu_P = \bigcup$
(`Regalg.tex:209–217`). -/
structure OmegaIdealSubmonad : Type (u + 1) where
  /-- The subset $K P \subseteq I_\omega P$ of $K$-ideals of a pointed poset $P$. -/
  carrier : ∀ (P : Type u) [PartialOrder P] [OrderBot P], Set (OmegaIdeal P)
  /-- Closure under the unit $\eta_P : p \mapsto \downarrow\{p\}$. -/
  principal_mem' : ∀ {P : Type u} [PartialOrder P] [OrderBot P] (p : P),
    OmegaIdeal.principal p ∈ carrier P
  /-- Functoriality under strict monotone maps. -/
  map_mem' : ∀ {P Q : Type u} [PartialOrder P] [OrderBot P] [PartialOrder Q] [OrderBot Q]
    (f : StrictOrderHom P Q) {C : OmegaIdeal P}, C ∈ carrier P → OmegaIdeal.map f C ∈ carrier Q
  /-- Closure under monad multiplication $\mu_P = \bigcup$ on $K(KP)$. -/
  join_mem' : ∀ {P : Type u} [PartialOrder P] [OrderBot P],
    let _ : OrderBot { C : OmegaIdeal P // C ∈ carrier P } :=
      { bot := ⟨⊥, by rw [OmegaIdeal.bot_eq_principal]; exact principal_mem' ⊥⟩
        bot_le := fun C ↦ bot_le (a := C.1) }
    ∀ (𝒜 : OmegaIdeal { C : OmegaIdeal P // C ∈ carrier P }),
      𝒜 ∈ carrier { C : OmegaIdeal P // C ∈ carrier P } →
        OmegaIdeal.join (OmegaIdeal.map ⟨⟨Subtype.val, fun _ _ h ↦ h⟩, rfl⟩ 𝒜) ∈ carrier P

/-- A submonad $K$ of $I_\omega$ on ordered $\Sigma$-algebras satisfying `\eqref{eq:continuous}`
(`Regalg.tex:209–218`): each $K A$ is an ordered subalgebra of $I_\omega A$ closed under $\eta_A$,
$I_\omega h$, and $\mu_A = \bigcup$ on $K^2 A$. -/
structure OmegaIdealAlgSubmonad (Sig : RankedAlphabet.{u}) : Type (u + 1) where
  /-- The ordered subalgebra $K A \subseteq I_\omega A$ encoding `\eqref{eq:continuous}`. -/
  subalg : ∀ (A : Type u) [OrderedAlgebra Sig A], OrderedSubalgebra Sig (OmegaIdeal A)
  /-- Closure under the unit $\eta_A = \downarrow\{-\}$. -/
  principal_mem' : ∀ {A : Type u} [OrderedAlgebra Sig A] (a : A),
    OmegaIdeal.principal a ∈ subalg A
  /-- Functoriality on ordered $\Sigma$-algebra morphisms $h : A \to B$. -/
  map_mem' : ∀ {A B : Type u} [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    (h : OrderedAlgebraHom Sig A B) {C : OmegaIdeal A},
    C ∈ subalg A → OmegaIdeal.map h.toStrictOrderHom C ∈ subalg B
  /-- Closure under monad multiplication $\mu_A = \bigcup$ on $K^2 A = K(K A)$. -/
  join_mem' : ∀ {A : Type u} [OrderedAlgebra Sig A] (𝒜 : OmegaIdeal ↥(subalg A)),
    𝒜 ∈ subalg ↥(subalg A) →
      OmegaIdeal.join (OmegaIdeal.map (subalg A).subtype.toStrictOrderHom 𝒜) ∈ subalg A

namespace OmegaIdealAlgSubmonad
variable {Sig : RankedAlphabet.{u}}

@[ext] theorem ext {K₁ K₂ : OmegaIdealAlgSubmonad Sig}
    (h : ∀ (A : Type u) [OrderedAlgebra Sig A] (C : OmegaIdeal A),
      C ∈ K₁.subalg A ↔ C ∈ K₂.subalg A) : K₁ = K₂ := by
  cases K₁ with | mk s₁ _ _ _ => cases K₂ with | mk s₂ _ _ _ =>
  have hs : s₁ = s₂ := by funext A _; exact OrderedSubalgebra.ext fun C ↦ h A C
  cases hs; rfl

/-- Every principal ideal $\downarrow\{a\}$ belongs to $K A$. -/
@[simp] theorem principal_mem (K : OmegaIdealAlgSubmonad Sig) {A : Type u} [OrderedAlgebra Sig A]
    (a : A) : OmegaIdeal.principal a ∈ K.subalg A := K.principal_mem' a
/-- Condition `\eqref{eq:continuous}` (`Regalg.tex:215`): $K A$ is closed under lifted ops. -/
theorem op_mem (K : OmegaIdealAlgSubmonad Sig) {A : Type u} [OrderedAlgebra Sig A]
    {n : ℕ} (f : Sig.ops n) {C : Fin n → OmegaIdeal A} (hC : ∀ i, C i ∈ K.subalg A) :
    OrderedAlgebra.op f C ∈ K.subalg A := (K.subalg A).op_mem f hC
/-- Functoriality of $K$: for $h : A \to B$ and $C \in K A$, $K h(C) \in K B$. -/
theorem map_mem (K : OmegaIdealAlgSubmonad Sig) {A B : Type u}
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    (h : OrderedAlgebraHom Sig A B) {C : OmegaIdeal A} (hC : C ∈ K.subalg A) :
    OmegaIdeal.map h.toStrictOrderHom C ∈ K.subalg B := K.map_mem' h hC
/-- Closure of $K$ under union $\bigcup \mathcal{A}$ for $\mathcal{A} \in K^2 A$. -/
theorem join_mem (K : OmegaIdealAlgSubmonad Sig) {A : Type u} [OrderedAlgebra Sig A]
    (𝒜 : OmegaIdeal ↥(K.subalg A)) (h𝒜 : 𝒜 ∈ K.subalg ↥(K.subalg A)) :
    OmegaIdeal.join (OmegaIdeal.map (K.subalg A).subtype.toStrictOrderHom 𝒜) ∈ K.subalg A :=
  K.join_mem' 𝒜 h𝒜

/-- Construct an `OmegaIdealAlgSubmonad Sig` from a pointed-poset submonad `K` of $I_\omega$
satisfying condition `\eqref{eq:continuous}` (`Regalg.tex:213–217`). -/
@[expose] def ofPosetSubmonad (K : OmegaIdealSubmonad.{u})
    (hcont : ∀ {A : Type u} [OrderedAlgebra Sig A] {n : ℕ} (f : Sig.ops n)
      (C : Fin n → OmegaIdeal A), (∀ i, C i ∈ K.carrier A) →
        OrderedAlgebra.op f C ∈ K.carrier A) : OmegaIdealAlgSubmonad Sig where
  subalg A _ :=
    { carrier := K.carrier A
      bot_mem' := by rw [OmegaIdeal.bot_eq_principal]; exact K.principal_mem' ⊥
      op_mem' := fun f _ hC ↦ hcont f _ hC }
  principal_mem' a := K.principal_mem' a
  map_mem' h _ hC := K.map_mem' h.toStrictOrderHom hC
  join_mem' 𝒜 h𝒜 := K.join_mem' 𝒜 h𝒜

@[simp] theorem mem_ofPosetSubmonad (K : OmegaIdealSubmonad.{u})
    (hcont : ∀ {A : Type u} [OrderedAlgebra Sig A] {n : ℕ} (f : Sig.ops n)
      (C : Fin n → OmegaIdeal A), (∀ i, C i ∈ K.carrier A) →
        OrderedAlgebra.op f C ∈ K.carrier A)
    {A : Type u} [OrderedAlgebra Sig A] {C : OmegaIdeal A} :
    C ∈ (ofPosetSubmonad (Sig := Sig) K hcont).subalg A ↔ C ∈ K.carrier A := Iff.rfl

end OmegaIdealAlgSubmonad

/-! ### 2. $K$-Continuous Algebras, Morphisms, and the Free Extension $KA$ -/

/-- The free extension $KA$ of an ordered $\Sigma$-algebra $A$ by a submonad $K$ of $I_\omega$
(`Regalg.tex:213–218`). -/
abbrev FreeExtension {Sig : RankedAlphabet.{u}} (K : OmegaIdealAlgSubmonad Sig)
    (A : Type u) [OrderedAlgebra Sig A] : Type u := ↥(K.subalg A)

/-- An ordered $\Sigma$-algebra $A$ is $K$-continuous if every ideal $C \in KA$ has a supremum
in $A$ and every algebraic operation preserves suprema of ideals in $KA$ (`Regalg.tex:210–211`). -/
class IsKContinuousAlgebra {Sig : RankedAlphabet.{u}} (K : OmegaIdealAlgSubmonad Sig)
    (A : Type u) [OrderedAlgebra Sig A] : Prop where
  /-- Every $K$-ideal in $KA$ admits a least upper bound in $A$. -/
  exists_isLUB_mem : ∀ ⦃C : OmegaIdeal A⦄, C ∈ K.subalg A → ∃ u : A, IsLUB (C : Set A) u
  /-- Every $n$-ary operation preserves least upper bounds of $K$-ideals. -/
  map_op_isLUB_mem : ∀ {n : ℕ} (f : Sig.ops n) (C : Fin n → OmegaIdeal A),
    (∀ i, C i ∈ K.subalg A) → ∀ (u : Fin n → A), (∀ i, IsLUB (C i : Set A) (u i)) →
      IsLUB { y : A | ∃ a : Fin n → A, (∀ i, a i ∈ (C i : Set A)) ∧ y = OrderedAlgebra.op f a }
        (OrderedAlgebra.op f u)

/-- A $K$-continuous morphism between $K$-continuous $\Sigma$-algebras (`Regalg.tex:210–225`). -/
structure KContinuousHom {Sig : RankedAlphabet.{u}} (K : OmegaIdealAlgSubmonad Sig)
    (A B : Type u) [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
    [IsKContinuousAlgebra K A] [IsKContinuousAlgebra K B]
    extends OrderedAlgebraHom Sig A B where
  /-- Preservation of suprema of ideals in $KA$. -/
  map_isLUB_mem' : ∀ ⦃C : OmegaIdeal A⦄, C ∈ K.subalg A → ∀ ⦃u : A⦄,
    IsLUB (C : Set A) u → IsLUB (toFun '' (C : Set A)) (toFun u)

section PrivateHelpers

private theorem coe_map_eq_downClosure {P Q : Type*} [PartialOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] (f : StrictOrderHom P Q) (I : OmegaIdeal P) :
    (OmegaIdeal.map f I : Set Q) = downClosure (f '' (I : Set P)) := by
  rw [← OmegaIdeal.mapStrictHom_def, OmegaIdeal.coe_mapStrictHom]

private theorem isLUB_image_downClosure_iff {P Q : Type*} [Preorder P] [Preorder Q]
    {f : P → Q} (hf : Monotone f) {S : Set P} {u : Q} :
    IsLUB (f '' downClosure S) u ↔ IsLUB (f '' S) u := by
  suffices h : upperBounds (f '' downClosure S) = upperBounds (f '' S) by
    simp only [IsLUB, IsLeast, h]
  ext q; constructor
  · rintro hq _ ⟨a, ha, rfl⟩; exact hq ⟨a, subset_downClosure S ha, rfl⟩
  · rintro hq _ ⟨_, ⟨a, ha, hxa⟩, rfl⟩; exact (hf hxa).trans (hq ⟨a, ha, rfl⟩)

private theorem isLUB_opImage_of_eq_downClosure {Sig : RankedAlphabet.{u}}
    {A : Type u} [OrderedAlgebra Sig A] {n : ℕ} (f : Sig.ops n)
    {C D : Fin n → Set A} (hCD : ∀ i, C i = downClosure (D i)) {u : A} :
    IsLUB { y : A | ∃ a : Fin n → A, (∀ i, a i ∈ C i) ∧ y = OrderedAlgebra.op f a } u ↔
      IsLUB { y : A | ∃ a : Fin n → A, (∀ i, a i ∈ D i) ∧ y = OrderedAlgebra.op f a } u := by
  suffices h :
      upperBounds { y : A | ∃ a : Fin n → A, (∀ i, a i ∈ C i) ∧ y = OrderedAlgebra.op f a } =
      upperBounds { y : A | ∃ a : Fin n → A, (∀ i, a i ∈ D i) ∧ y = OrderedAlgebra.op f a } by
    simp only [IsLUB, IsLeast, h]
  ext v; constructor
  · rintro hv _ ⟨a, ha, rfl⟩
    exact hv ⟨a, fun i ↦ by rw [hCD i]; exact subset_downClosure _ (ha i), rfl⟩
  · rintro hv _ ⟨a, ha, rfl⟩
    have hmem : ∀ i, ∃ b ∈ D i, a i ≤ b := fun i ↦ by
      have hi := ha i; rw [hCD i, mem_downClosure] at hi; exact hi
    choose b hb hab using hmem
    exact (OrderedAlgebra.op_mono f hab).trans (hv ⟨b, hb, rfl⟩)

private theorem mem_join_map_subtype {Sig : RankedAlphabet.{u}}
    {A : Type u} [OrderedAlgebra Sig A] (S : OrderedSubalgebra Sig (OmegaIdeal A))
    (𝒜 : OmegaIdeal ↥S) {x : A} :
    x ∈ OmegaIdeal.join (OmegaIdeal.map S.subtype.toStrictOrderHom 𝒜) ↔
      ∃ C ∈ (𝒜 : Set ↥S), x ∈ C.1 := by
  rw [OmegaIdeal.mem_join]; constructor
  · rintro ⟨I, hI, hxI⟩
    rcases OmegaIdeal.mem_map.mp hI with ⟨C, hC, hIC⟩; exact ⟨C, hC, hIC hxI⟩
  · rintro ⟨C, hC, hxC⟩
    exact ⟨C.1, OmegaIdeal.mem_map.mpr ⟨C, hC, le_rfl⟩, hxC⟩

end PrivateHelpers

namespace KContinuousHom
variable {Sig : RankedAlphabet.{u}} {K : OmegaIdealAlgSubmonad Sig}
variable {A B C : Type u} [OrderedAlgebra Sig A] [OrderedAlgebra Sig B] [OrderedAlgebra Sig C]
variable [IsKContinuousAlgebra K A] [IsKContinuousAlgebra K B] [IsKContinuousAlgebra K C]

/-- Function coercion for $K$-continuous morphisms. -/
instance instFunLike : FunLike (KContinuousHom K A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f₀ _ => cases g with | mk g₀ _ =>
    have : f₀ = g₀ := DFunLike.coe_injective h; cases this; rfl
/-- $K$-continuous morphisms are monotone. -/
instance instOrderHomClass : OrderHomClass (KContinuousHom K A B) A B where
  map_rel f _ _ h := f.monotone' h
/-- $K$-continuous morphisms preserve $\bot$. -/
instance instBotHomClass : BotHomClass (KContinuousHom K A B) A B where
  map_bot f := f.map_bot'

@[simp] theorem coe_toOrderedAlgebraHom (f : KContinuousHom K A B) :
    (f.toOrderedAlgebraHom : A → B) = f := rfl
@[ext] theorem ext {f g : KContinuousHom K A B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h
/-- Monotonicity of a $K$-continuous morphism. -/
theorem monotone (f : KContinuousHom K A B) : Monotone f := OrderHomClass.monotone f
/-- A $K$-continuous morphism is strict. -/
@[grind =] theorem map_bot (f : KContinuousHom K A B) : f ⊥ = ⊥ := f.map_bot'
@[simp, grind =] theorem map_op (f : KContinuousHom K A B) {n : ℕ} (σ : Sig.ops n)
    (a : Fin n → A) : f (OrderedAlgebra.op σ a) = OrderedAlgebra.op σ (fun i ↦ f (a i)) :=
  f.map_op' σ a
/-- A $K$-continuous morphism preserves suprema of ideals in $KA$. -/
theorem map_isLUB_mem (f : KContinuousHom K A B) {I : OmegaIdeal A} (hI : I ∈ K.subalg A)
    {u : A} (hu : IsLUB (I : Set A) u) : IsLUB (f '' (I : Set A)) (f u) :=
  f.map_isLUB_mem' hI hu

variable (K A) in
/-- The identity $K$-continuous morphism. -/
def id : KContinuousHom K A A where
  toOrderedAlgebraHom := OrderedAlgebraHom.id Sig A
  map_isLUB_mem' _ _ _ hu := by
    have hid : (OrderedAlgebraHom.id Sig A : A → A) = _root_.id := by ext a; rfl
    simpa [hid] using hu

@[simp, grind =] theorem id_apply (a : A) : id K A a = a := by rfl

/-- Composition of $K$-continuous morphisms. -/
def comp (g : KContinuousHom K B C) (f : KContinuousHom K A B) : KContinuousHom K A C where
  toOrderedAlgebraHom := g.toOrderedAlgebraHom.comp f.toOrderedAlgebraHom
  map_isLUB_mem' I hI u hu := by
    have hcoe := coe_map_eq_downClosure f.toOrderedAlgebraHom.toStrictOrderHom I
    have hfu' : IsLUB (OmegaIdeal.map f.toOrderedAlgebraHom.toStrictOrderHom I : Set B) (f u) := by
      rw [hcoe, isLUB_downClosure_iff]; exact f.map_isLUB_mem hI hu
    have hg := g.map_isLUB_mem (K.map_mem f.toOrderedAlgebraHom hI) hfu'
    rw [hcoe, isLUB_image_downClosure_iff g.monotone, Set.image_image] at hg; exact hg

@[simp, grind =] theorem comp_apply (g : KContinuousHom K B C) (f : KContinuousHom K A B)
    (a : A) : (g.comp f) a = g (f a) := by rfl
@[simp] theorem id_comp (f : KContinuousHom K A B) : (id K B).comp f = f := by ext a; rfl
@[simp] theorem comp_id (f : KContinuousHom K A B) : f.comp (id K A) = f := by ext a; rfl
/-- Associativity of composition of $K$-continuous morphisms. -/
theorem comp_assoc {D : Type u} [OrderedAlgebra Sig D] [IsKContinuousAlgebra K D]
    (h : KContinuousHom K C D) (g : KContinuousHom K B C) (f : KContinuousHom K A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext a; rfl

end KContinuousHom

/-! ### 3. $K$-Continuity of $KA$ and Theorem 3.2 (`thm:univ`) -/

namespace FreeExtension
variable {Sig : RankedAlphabet.{u}} (K : OmegaIdealAlgSubmonad Sig)
variable {A B : Type u} [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]

/-- The principal $K$-ideal $\downarrow\{a\} \in KA$ of an element $a \in A$. -/
def principal (a : A) : FreeExtension K A := ⟨OmegaIdeal.principal a, K.principal_mem a⟩

@[simp, grind =] theorem coe_principal (a : A) :
    ((principal K a : FreeExtension K A) : OmegaIdeal A) = OmegaIdeal.principal a := by rfl
@[grind =] theorem mem_principal_iff {a x : A} :
    x ∈ ((principal K a : FreeExtension K A) : OmegaIdeal A) ↔ x ≤ a := by
  rw [coe_principal]; exact OmegaIdeal.mem_principal
@[simp] theorem principal_le_principal_iff {a₁ a₂ : A} :
    principal K a₁ ≤ principal K a₂ ↔ a₁ ≤ a₂ := by
  change (principal K a₁ : OmegaIdeal A) ≤ (principal K a₂ : OmegaIdeal A) ↔ a₁ ≤ a₂
  rw [coe_principal, coe_principal]; exact OmegaIdeal.principal_le_principal_iff
/-- The unit embedding $a \mapsto \downarrow\{a\}$ is injective. -/
theorem principal_injective : Function.Injective (principal K (A := A)) := fun _ _ h ↦
  OmegaIdeal.principal_injective (by simpa [coe_principal] using congrArg Subtype.val h)

variable (A) in
/-- The unit ordered $\Sigma$-algebra morphism $\eta_A = \downarrow\{-\} : A \to KA$. -/
def principalHom : OrderedAlgebraHom Sig A (FreeExtension K A) where
  toOrderHom := ⟨principal K, fun _ _ h ↦ (principal_le_principal_iff K).mpr h⟩
  map_bot' := Subtype.ext (by rw [coe_principal]; exact OmegaIdeal.bot_eq_principal.symm)
  map_op' f a := Subtype.ext (by
    change OmegaIdeal.principal (OrderedAlgebra.op f a) =
      OrderedAlgebra.op f (fun i ↦ OmegaIdeal.principal (a i))
    exact (OmegaIdeal.principalHom Sig A).map_op f a)

@[simp, grind =] theorem principalHom_apply (a : A) : principalHom K A a = principal K a := by rfl

/-- Functorial action $K h : KA \to KB$ on $K$-ideals. -/
def map (h : OrderedAlgebraHom Sig A B) (C : FreeExtension K A) : FreeExtension K B :=
  ⟨OmegaIdeal.map h.toStrictOrderHom C.1, K.map_mem h C.2⟩

@[simp, grind =] theorem coe_map (h : OrderedAlgebraHom Sig A B) (C : FreeExtension K A) :
    ((map K h C : FreeExtension K B) : OmegaIdeal B) =
      OmegaIdeal.map h.toStrictOrderHom C.1 := by rfl
@[grind =] theorem mem_map_iff (h : OrderedAlgebraHom Sig A B) (C : FreeExtension K A)
    {b : B} : b ∈ ((map K h C : FreeExtension K B) : OmegaIdeal B) ↔ ∃ a ∈ C.1, b ≤ h a := by
  rw [coe_map]; exact OmegaIdeal.mem_map

/-- Monad multiplication $\mu_A = \bigcup : K^2 A \to KA$ (`Regalg.tex`, line 218). -/
noncomputable def join (𝒜 : FreeExtension K (FreeExtension K A)) : FreeExtension K A :=
  ⟨OmegaIdeal.join (OmegaIdeal.map (K.subalg A).subtype.toStrictOrderHom 𝒜.1),
    K.join_mem 𝒜.1 𝒜.2⟩

@[simp, grind =] theorem coe_join (𝒜 : FreeExtension K (FreeExtension K A)) :
    ((join K 𝒜 : FreeExtension K A) : OmegaIdeal A) =
      OmegaIdeal.join (OmegaIdeal.map (K.subalg A).subtype.toStrictOrderHom 𝒜.1) := by rfl
@[grind =] theorem mem_join_iff (𝒜 : FreeExtension K (FreeExtension K A)) {x : A} :
    x ∈ ((join K 𝒜 : FreeExtension K A) : OmegaIdeal A) ↔
      ∃ C ∈ (𝒜.1 : Set (FreeExtension K A)), x ∈ C.1 := by
  rw [coe_join]; exact mem_join_map_subtype (K.subalg A) 𝒜.1

/-- The union $\bigcup \mathcal{A}$ is the least upper bound of $\mathcal{A} \in K^2 A$ in $KA$
(`Regalg.tex`, line 218). -/
theorem isLUB_join (𝒜 : FreeExtension K (FreeExtension K A)) :
    IsLUB (𝒜.1 : Set (FreeExtension K A)) (join K 𝒜) :=
  ⟨fun C hC x hx ↦ (mem_join_iff K 𝒜).mpr ⟨C, hC, hx⟩, fun D hD x hx ↦ by
    rcases (mem_join_iff K 𝒜).mp hx with ⟨C, hC, hxC⟩; exact hD hC hxC⟩

/-- The free extension $KA$ is a $K$-continuous $\Sigma$-algebra (`Regalg.tex`, line 218). -/
instance instIsKContinuousAlgebra : IsKContinuousAlgebra K (FreeExtension K A) where
  exists_isLUB_mem 𝒜 h𝒜 := ⟨join K ⟨𝒜, h𝒜⟩, isLUB_join K ⟨𝒜, h𝒜⟩⟩
  map_op_isLUB_mem f 𝒜 h𝒜 U hU := by
    have hUeq : ∀ i, U i = join K ⟨𝒜 i, h𝒜 i⟩ := fun i ↦
      (hU i).unique (isLUB_join K ⟨𝒜 i, h𝒜 i⟩)
    refine ⟨by rintro _ ⟨C, hC, rfl⟩; exact OrderedAlgebra.op_mono f fun i ↦ (hU i).1 (hC i),
      fun W hW x hx ↦ ?_⟩
    rcases (OmegaIdeal.mem_op f _).mp hx with ⟨a, ha, hxa⟩
    have hex : ∀ i, ∃ C ∈ (𝒜 i : Set (FreeExtension K A)), a i ∈ C.1 := fun i ↦ by
      have hi := ha i; rw [hUeq i] at hi; exact (mem_join_iff K ⟨𝒜 i, h𝒜 i⟩).mp hi
    choose C hC haC using hex
    exact hW ⟨C, hC, rfl⟩ ((OmegaIdeal.mem_op f _).mpr ⟨a, haC, hxa⟩)

/-- Every $C \in KA$ is the supremum of $K(\eta_A)(C) = \downarrow\{\downarrow\{a\} \mid a \in C\}$
in $KA$ (`Regalg.tex`, line 261). -/
theorem isLUB_map_principal (C : FreeExtension K A) :
    IsLUB ((map K (principalHom K A) C).1 : Set (FreeExtension K A)) C :=
  ⟨fun D hD x hxD ↦ by
      rcases (mem_map_iff K (principalHom K A) C).mp hD with ⟨a, haC, hDa⟩
      have h1 : D ≤ principal K a := by rwa [principalHom_apply] at hDa
      exact C.1.lower ((mem_principal_iff K).mp (h1 hxD)) haC,
   fun E hE a haC ↦ by
     have hpa : principal K a ∈ (map K (principalHom K A) C).1 :=
       (mem_map_iff K (principalHom K A) C).mpr ⟨a, haC, by rw [principalHom_apply]⟩
     exact hE hpa ((mem_principal_iff K).mpr le_rfl)⟩

section UniversalProperty
variable [IsKContinuousAlgebra K B]

/-- For $h : A \to B$ into a $K$-continuous algebra $B$ and $C \in KA$, $\{h(a) \mid a \in C\}$
has a least upper bound in $B$ (`Regalg.tex`, line 231). -/
theorem exists_isLUB_image (h : OrderedAlgebraHom Sig A B) (C : FreeExtension K A) :
    ∃ u : B, IsLUB (h '' (C.1 : Set A)) u := by
  obtain ⟨u, hu⟩ := IsKContinuousAlgebra.exists_isLUB_mem (K.map_mem h C.2)
  rw [coe_map_eq_downClosure, isLUB_downClosure_iff] at hu; exact ⟨u, hu⟩

/-- Underlying function $\hat h(C) = \bigvee \{h(a) \mid a \in C\}$ of Theorem 3.2
(`Regalg.tex:229`). -/
noncomputable def liftFun (h : OrderedAlgebraHom Sig A B) (C : FreeExtension K A) : B :=
  (exists_isLUB_image K h C).choose

/-- `liftFun K h C` is the least upper bound of $\{h(a) \mid a \in C\}$ in $B$. -/
theorem isLUB_liftFun (h : OrderedAlgebraHom Sig A B) (C : FreeExtension K A) :
    IsLUB (h '' (C.1 : Set A)) (liftFun K h C) := (exists_isLUB_image K h C).choose_spec

@[simp, grind =] theorem liftFun_principal (h : OrderedAlgebraHom Sig A B) (a : A) :
    liftFun K h (principal K a) = h a :=
  (isLUB_liftFun K h (principal K a)).unique
    ⟨by rintro _ ⟨x, hx, rfl⟩; exact h.monotone ((mem_principal_iff K).mp hx),
     fun b hb ↦ hb ⟨a, (mem_principal_iff K).mpr le_rfl, rfl⟩⟩

/-- Monotonicity of $\hat h$ (`Regalg.tex:231–234`). -/
theorem liftFun_mono (h : OrderedAlgebraHom Sig A B) : Monotone (liftFun K h) := fun C D hCD ↦
  (isLUB_liftFun K h C).2 fun _ ⟨a, ha, hb⟩ ↦ hb ▸ (isLUB_liftFun K h D).1 ⟨a, hCD ha, rfl⟩

/-- Commutation of $\hat h$ with the algebraic operations (`Regalg.tex:237–246`). -/
theorem liftFun_op (h : OrderedAlgebraHom Sig A B) {n : ℕ} (f : Sig.ops n)
    (C : Fin n → FreeExtension K A) :
    liftFun K h (OrderedAlgebra.op f C) = OrderedAlgebra.op f (fun i ↦ liftFun K h (C i)) := by
  let D : Fin n → OmegaIdeal B := fun i ↦ OmegaIdeal.map h.toStrictOrderHom (C i).1
  have hD_lub : ∀ i, IsLUB (D i : Set B) (liftFun K h (C i)) := fun i ↦ by
    rw [coe_map_eq_downClosure, isLUB_downClosure_iff]; exact isLUB_liftFun K h (C i)
  have hop := IsKContinuousAlgebra.map_op_isLUB_mem f D (fun i ↦ K.map_mem h (C i).2)
    (fun i ↦ liftFun K h (C i)) hD_lub
  apply (isLUB_liftFun K h (OrderedAlgebra.op f C)).unique
  refine ⟨?_, fun u hu ↦ hop.2 ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases (OmegaIdeal.mem_op f _).mp hx with ⟨a, ha, hxa⟩
    exact (h.monotone hxa).trans <| (h.map_op f a).le.trans <| hop.1
      ⟨fun i ↦ h (a i), fun i ↦ OmegaIdeal.mem_map.mpr ⟨a i, ha i, le_rfl⟩, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩
    have hex : ∀ i, ∃ a ∈ (C i).1, b i ≤ h a := fun i ↦ OmegaIdeal.mem_map.mp (hb i)
    choose a ha hba using hex
    have hmem : OrderedAlgebra.op f a ∈ (OrderedAlgebra.op f C).1 :=
      (OmegaIdeal.mem_op f _).mpr ⟨a, ha, le_rfl⟩
    exact (OrderedAlgebra.op_mono f hba).trans <|
      (h.map_op f a).symm.le.trans (hu ⟨OrderedAlgebra.op f a, hmem, rfl⟩)

/-- $K$-continuity of $\hat h$ (`Regalg.tex:248–257`). -/
theorem liftFun_isLUB (h : OrderedAlgebraHom Sig A B) {𝒜 : OmegaIdeal (FreeExtension K A)}
    (h𝒜 : 𝒜 ∈ K.subalg (FreeExtension K A)) {U : FreeExtension K A}
    (hU : IsLUB (𝒜 : Set (FreeExtension K A)) U) :
    IsLUB (liftFun K h '' (𝒜 : Set (FreeExtension K A))) (liftFun K h U) := by
  have hUeq : U = join K ⟨𝒜, h𝒜⟩ := hU.unique (isLUB_join K ⟨𝒜, h𝒜⟩)
  refine ⟨by rintro _ ⟨C, hC, rfl⟩; exact liftFun_mono K h (hU.1 hC), fun b hb ↦ ?_⟩
  apply (isLUB_liftFun K h U).2
  rintro _ ⟨a, haU, rfl⟩
  rw [hUeq] at haU
  rcases (mem_join_iff K ⟨𝒜, h𝒜⟩).mp haU with ⟨C, hC, haC⟩
  exact ((isLUB_liftFun K h C).1 ⟨a, haC, rfl⟩).trans (hb ⟨C, hC, rfl⟩)

/-- **Theorem 3.2 (`thm:univ`, existence, `Regalg.tex:222–257`)**:
the unique $K$-continuous extension $\hat h : KA \to B$ of $h : A \to B$. -/
noncomputable def lift (h : OrderedAlgebraHom Sig A B) :
    KContinuousHom K (FreeExtension K A) B where
  toOrderHom := ⟨liftFun K h, liftFun_mono K h⟩
  map_bot' := by
    have hbot : (⊥ : FreeExtension K A) = principal K ⊥ :=
      Subtype.ext (by rw [OrderedSubalgebra.coe_bot, coe_principal, OmegaIdeal.bot_eq_principal])
    change liftFun K h (⊥ : FreeExtension K A) = ⊥
    rw [hbot, liftFun_principal, h.map_bot]
  map_op' f C := liftFun_op K h f C
  map_isLUB_mem' _ h𝒜 _ hU := liftFun_isLUB K h h𝒜 hU

/-- Definitional unfolding of `FreeExtension.lift`. -/
theorem lift_def (h : OrderedAlgebraHom Sig A B) (C : FreeExtension K A) :
    lift K h C = liftFun K h C := by rfl
@[simp, grind =] theorem lift_principal (h : OrderedAlgebraHom Sig A B) (a : A) :
    lift K h (principal K a) = h a := liftFun_principal K h a
@[simp] theorem lift_comp_principalHom (h : OrderedAlgebraHom Sig A B) :
    (lift K h).toOrderedAlgebraHom.comp (principalHom K A) = h := by
  ext a; exact lift_principal K h a

/-- **Theorem 3.2 (`thm:univ`, uniqueness, `Regalg.tex:259–268`)**:
two $K$-continuous morphisms $KA \to B$ agreeing on principal ideals are equal. -/
theorem hom_ext {g₁ g₂ : KContinuousHom K (FreeExtension K A) B}
    (h : ∀ a : A, g₁ (principal K a) = g₂ (principal K a)) : g₁ = g₂ := by
  ext C
  let 𝒜 : FreeExtension K (FreeExtension K A) := map K (principalHom K A) C
  have hset : (𝒜.1 : Set (FreeExtension K A)) =
      downClosure (principalHom K A '' (C.1 : Set A)) := by
    change (OmegaIdeal.map (principalHom K A).toStrictOrderHom C.1 : Set (FreeExtension K A)) = _
    exact coe_map_eq_downClosure (principalHom K A).toStrictOrderHom C.1
  have hg₁ := g₁.map_isLUB_mem 𝒜.2 (isLUB_map_principal K C)
  have hg₂ := g₂.map_isLUB_mem 𝒜.2 (isLUB_map_principal K C)
  rw [hset, isLUB_image_downClosure_iff g₁.monotone, Set.image_image] at hg₁
  rw [hset, isLUB_image_downClosure_iff g₂.monotone, Set.image_image] at hg₂
  have heq : (fun x ↦ g₁ (principalHom K A x)) '' (C.1 : Set A) =
      (fun x ↦ g₂ (principalHom K A x)) '' (C.1 : Set A) := by ext b; simp [h]
  rw [heq] at hg₁; exact hg₁.unique hg₂

/-- **Theorem 3.2 (`thm:univ`, `Regalg.tex:222–269`)**:
every ordered $\Sigma$-algebra morphism $h : A \to B$ into a $K$-continuous algebra $B$ extends
uniquely to a $K$-continuous morphism $\hat h : KA \to B$ with $\hat h \circ \downarrow\{-\} =
  h$. -/
theorem existsUnique_lift (h : OrderedAlgebraHom Sig A B) :
    ∃! g : KContinuousHom K (FreeExtension K A) B,
      g.toOrderedAlgebraHom.comp (principalHom K A) = h :=
  ⟨lift K h, lift_comp_principalHom K h, fun g hg ↦
    hom_ext K fun a ↦ by simpa using (DFunLike.congr_fun hg a).trans (lift_principal K h a).symm⟩

/-- Universal property of $KA$ (Theorem 3.2, `thm:univ`) as an equivalence
$\mathrm{Hom}_{\Sigma}(A, B) \simeq \mathrm{Hom}_{K}(KA, B)$. -/
noncomputable def liftEquiv :
    OrderedAlgebraHom Sig A B ≃ KContinuousHom K (FreeExtension K A) B where
  toFun := lift K
  invFun g := g.toOrderedAlgebraHom.comp (principalHom K A)
  left_inv := lift_comp_principalHom K
  right_inv g := hom_ext K fun a ↦
    lift_principal K (g.toOrderedAlgebraHom.comp (principalHom K A)) a

@[simp, grind =] theorem liftEquiv_apply (h : OrderedAlgebraHom Sig A B) (C : FreeExtension K A) :
    liftEquiv K h C = lift K h C := by rfl
@[simp, grind =] theorem liftEquiv_symm_apply (g : KContinuousHom K (FreeExtension K A) B)
    (a : A) : (liftEquiv K).symm g a = g (principal K a) := by rfl

end UniversalProperty
end FreeExtension

/-! ### 4. Canonical Instantiations ($K = I_\omega$, $K = I_\Delta$) and Section 5 Wiring -/

section CanonicalInstantiations
variable {Sig : RankedAlphabet.{u}}

/-- The full $\omega$-ideal monad $K = I_\omega$ (`Regalg.tex`, line 220). -/
@[expose] def OmegaIdealAlgSubmonad.omegaIdeal (Sig : RankedAlphabet.{u}) :
    OmegaIdealAlgSubmonad Sig where
  subalg _ _ := { carrier := Set.univ, bot_mem' := trivial, op_mem' := fun _ _ _ ↦ trivial }
  principal_mem' _ := trivial
  map_mem' _ _ _ := trivial
  join_mem' _ _ := trivial

@[simp] theorem OmegaIdealAlgSubmonad.mem_omegaIdeal {A : Type u} [OrderedAlgebra Sig A]
    (C : OmegaIdeal A) : C ∈ (OmegaIdealAlgSubmonad.omegaIdeal Sig).subalg A := trivial

/-- An ordered $\Sigma$-algebra is $I_\omega$-continuous iff it is $\omega$-continuous
(`Regalg.tex:210–211, 220`). -/
theorem isKContinuousAlgebra_omegaIdeal_iff (A : Type u) [OrderedAlgebra Sig A] :
    IsKContinuousAlgebra (OmegaIdealAlgSubmonad.omegaIdeal Sig) A ↔
      IsOmegaContinuousAlgebra Sig A := by
  constructor
  · intro hK
    have _ : Order.IsOmegaChainComplete A := isOmegaChainComplete_of_countable_directedOn
      fun D hne hcnt hdir ↦ by
        obtain ⟨u, hu⟩ := hK.exists_isLUB_mem
          (C := OmegaIdeal.ofCountableDirected D hne hcnt hdir) trivial
        rw [OmegaIdeal.coe_ofCountableDirected, isLUB_downClosure_iff] at hu; exact ⟨u, hu⟩
    refine ⟨fun f D hne hcnt hdir u hu ↦ ?_⟩
    let C : Fin _ → OmegaIdeal A := fun i ↦
      OmegaIdeal.ofCountableDirected (D i) (hne i) (hcnt i) (hdir i)
    have hCD : ∀ i, (C i : Set A) = downClosure (D i) := fun i ↦
      OmegaIdeal.coe_ofCountableDirected (D i) (hne i) (hcnt i) (hdir i)
    exact (isLUB_opImage_of_eq_downClosure f hCD).mp <| hK.map_op_isLUB_mem f C (fun _ ↦ trivial) u
      fun i ↦ by rw [hCD i, isLUB_downClosure_iff]; exact hu i
  · intro hω
    refine ⟨fun C _ ↦ ⟨OmegaIdeal.supOfOmegaComplete C, OmegaIdeal.isLUB_supOfOmegaComplete C⟩,
      fun f C _ u hu ↦ ?_⟩
    choose D hne hcnt hdir hCD using fun i ↦ (C i).exists_countable_gen
    have hCD' : ∀ i, (C i : Set A) = downClosure (D i) := fun i ↦ by
      rw [← OmegaIdeal.coe_toIdeal]; exact hCD i
    exact (isLUB_opImage_of_eq_downClosure f hCD').mpr <|
      hω.map_op_isLUB f D hne hcnt hdir u fun i ↦ by
        have hi := hu i; rw [hCD' i, isLUB_downClosure_iff] at hi; exact hi

/-- Every $\omega$-continuous algebra is $I_\omega$-continuous. -/
instance instIsKContinuousAlgebraOmegaIdeal (A : Type u) [OrderedAlgebra Sig A]
    [IsOmegaContinuousAlgebra Sig A] :
    IsKContinuousAlgebra (OmegaIdealAlgSubmonad.omegaIdeal Sig) A :=
  (isKContinuousAlgebra_omegaIdeal_iff A).mpr inferInstance

section OmegaHomEquiv
variable {A B : Type u} [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
variable [IsOmegaContinuousAlgebra Sig A] [IsOmegaContinuousAlgebra Sig B]

variable (A B) in
/-- Equivalence between $I_\omega$-continuous morphisms and $\omega$-continuous morphisms. -/
def kContinuousHomOmegaIdealEquiv :
    KContinuousHom (OmegaIdealAlgSubmonad.omegaIdeal Sig) A B ≃ OmegaContinuousHom Sig A B where
  toFun g :=
    { toOrderedAlgebraHom := g.toOrderedAlgebraHom
      map_isLUB' := fun D hne hcnt hdir u hu ↦ by
        let C := OmegaIdeal.ofCountableDirected D hne hcnt hdir
        have hg := g.map_isLUB_mem (I := C) trivial
          (by rw [OmegaIdeal.coe_ofCountableDirected, isLUB_downClosure_iff]; exact hu)
        rwa [OmegaIdeal.coe_ofCountableDirected, isLUB_image_downClosure_iff g.monotone] at hg }
  invFun g :=
    { toOrderedAlgebraHom := g.toOrderedAlgebraHom
      map_isLUB_mem' := fun C _ u hu ↦ by
        rcases C.exists_countable_gen with ⟨D, hne, hcnt, hdir, hCD⟩
        rw [OmegaIdeal.coe_toIdeal] at hCD; rw [hCD, isLUB_downClosure_iff] at hu
        change IsLUB (g '' (C : Set A)) (g u)
        rw [hCD, isLUB_image_downClosure_iff g.monotone]; exact g.map_isLUB hne hcnt hdir hu }
  left_inv _ := by ext a; rfl
  right_inv _ := by ext a; rfl

@[simp, grind =] theorem kContinuousHomOmegaIdealEquiv_apply
    (g : KContinuousHom (OmegaIdealAlgSubmonad.omegaIdeal Sig) A B) (a : A) :
    kContinuousHomOmegaIdealEquiv A B g a = g a := by rfl
@[simp, grind =] theorem kContinuousHomOmegaIdealEquiv_symm_apply
    (g : OmegaContinuousHom Sig A B) (a : A) :
    (kContinuousHomOmegaIdealEquiv A B).symm g a = g a := by rfl

end OmegaHomEquiv

/-- The $\Delta$-ideal submonad $K = I_\Delta$ on ordered $\Sigma$-algebras associated to a
quasi-regular family $\Delta$ (`Regalg.tex`, Section 5, lines 557–567). -/
@[expose] noncomputable def OmegaIdealAlgSubmonad.deltaIdeal (Δ : QuasiRegularFamily Sig) :
    OmegaIdealAlgSubmonad Sig where
  subalg A _ := deltaIdealSubalgebra Δ A
  principal_mem' a := by
    rw [← DeltaIdeal.coe_principal Δ a]; exact (DeltaIdeal.principal Δ a).2
  map_mem' := fun {A _} _ _ h C hC ↦ by
    rw [mem_deltaIdealSubalgebra_iff, isDeltaIdeal_iff] at hC ⊢
    rcases hC with ⟨D, hD, hCD⟩; rcases isDeltaSet_iff.mp hD with ⟨t, ht, rfl⟩
    refine ⟨h '' Coterm.finApproxEval A t,
      by rw [Coterm.image_finApproxEval_eq h t]; exact isDeltaSet_finApproxEval (Δ.map_mem h ht),
      ?_⟩
    ext b; rw [SetLike.mem_coe, OmegaIdeal.mem_map, mem_downClosure]; constructor
    · rintro ⟨a, ha, hba⟩
      rcases mem_downClosure.mp (show a ∈ downClosure _ by rwa [← hCD]) with ⟨d, hd, had⟩
      exact ⟨h d, ⟨d, hd, rfl⟩, hba.trans (h.monotone had)⟩
    · rintro ⟨_, ⟨d, hd, rfl⟩, hbd⟩
      exact ⟨d, by change d ∈ (C : Set A); rw [hCD]; exact subset_downClosure _ hd, hbd⟩
  join_mem' 𝒜 h𝒜 := by
    let ℐ : DeltaIdeal Δ (DeltaIdeal Δ _) := ⟨𝒜, h𝒜⟩
    have heq :
        OmegaIdeal.join (OmegaIdeal.map (deltaIdealSubalgebra Δ _).subtype.toStrictOrderHom 𝒜) =
          (DeltaIdeal.join Δ _ ℐ : OmegaIdeal _) := by
      ext x; rw [mem_join_map_subtype (deltaIdealSubalgebra Δ _) 𝒜, DeltaIdeal.mem_join_iff]
    rw [heq]; exact (DeltaIdeal.join Δ _ ℐ).2

@[simp] theorem OmegaIdealAlgSubmonad.mem_deltaIdeal_iff (Δ : QuasiRegularFamily Sig)
    {A : Type u} [OrderedAlgebra Sig A] {C : OmegaIdeal A} :
    C ∈ (OmegaIdealAlgSubmonad.deltaIdeal Δ).subalg A ↔ IsDeltaIdeal Δ A C :=
  mem_deltaIdealSubalgebra_iff Δ

/-- An ordered $\Sigma$-algebra is $I_\Delta$-continuous iff it is a $\Delta$-regular algebra
(`Regalg.tex:210–211, 557–570`). -/
theorem isKContinuousAlgebra_deltaIdeal_iff (Δ : QuasiRegularFamily Sig)
    (A : Type u) [OrderedAlgebra Sig A] :
    IsKContinuousAlgebra (OmegaIdealAlgSubmonad.deltaIdeal Δ) A ↔
      IsDeltaRegularAlgebra Δ A := by
  constructor
  · intro hK
    refine ⟨fun D hD ↦ ?_, fun f D hD u hu ↦ ?_⟩
    · obtain ⟨u, hu⟩ := hK.exists_isLUB_mem (DeltaIdeal.ofDeltaSet Δ hD).2
      rw [DeltaIdeal.coe_ofDeltaSet, isLUB_downClosure_iff] at hu; exact ⟨u, hu⟩
    · let C : Fin _ → OmegaIdeal A := fun i ↦ (DeltaIdeal.ofDeltaSet Δ (hD i)).1
      have hCD : ∀ i, (C i : Set A) = downClosure (D i) := fun i ↦
        DeltaIdeal.coe_ofDeltaSet Δ (hD i)
      exact (isLUB_opImage_of_eq_downClosure f hCD).mp <| hK.map_op_isLUB_mem f C
        (fun i ↦ (DeltaIdeal.ofDeltaSet Δ (hD i)).2) u
        fun i ↦ by rw [hCD i, isLUB_downClosure_iff]; exact hu i
  · intro hΔ
    refine ⟨fun C hC ↦ ?_, fun f C hC u hu ↦ ?_⟩
    · rcases isDeltaIdeal_iff.mp ((OmegaIdealAlgSubmonad.mem_deltaIdeal_iff Δ).mp hC) with
        ⟨D, hD, hCD⟩
      obtain ⟨u, hu⟩ := hΔ.exists_isLUB_deltaSet hD
      exact ⟨u, by rw [hCD, isLUB_downClosure_iff]; exact hu⟩
    · choose D hD hCD using fun i ↦
        isDeltaIdeal_iff.mp ((OmegaIdealAlgSubmonad.mem_deltaIdeal_iff Δ).mp (hC i))
      exact (isLUB_opImage_of_eq_downClosure f hCD).mpr <|
        hΔ.map_op_isLUB_deltaSet f D hD u fun i ↦ by
          have hi := hu i; rw [hCD i, isLUB_downClosure_iff] at hi; exact hi

/-- Every $\Delta$-regular algebra is $I_\Delta$-continuous. -/
instance instIsKContinuousAlgebraDeltaIdeal (Δ : QuasiRegularFamily Sig)
    (A : Type u) [OrderedAlgebra Sig A] [IsDeltaRegularAlgebra Δ A] :
    IsKContinuousAlgebra (OmegaIdealAlgSubmonad.deltaIdeal Δ) A :=
  (isKContinuousAlgebra_deltaIdeal_iff Δ A).mpr inferInstance

section DeltaHomEquiv
variable (Δ : QuasiRegularFamily Sig) {A B : Type u} [OrderedAlgebra Sig A] [OrderedAlgebra Sig B]
variable [IsDeltaRegularAlgebra Δ A] [IsDeltaRegularAlgebra Δ B]

variable (A B) in
/-- Equivalence between $I_\Delta$-continuous morphisms and $\Delta$-regular morphisms. -/
def kContinuousHomDeltaIdealEquiv :
    KContinuousHom (OmegaIdealAlgSubmonad.deltaIdeal Δ) A B ≃ DeltaRegularHom Δ A B where
  toFun g := DeltaRegularHom.ofOrderedAlgebraHom g.toOrderedAlgebraHom fun D hD u hu ↦ by
    have hg := g.map_isLUB_mem (DeltaIdeal.ofDeltaSet Δ hD).2
      (by rw [DeltaIdeal.coe_ofDeltaSet, isLUB_downClosure_iff]; exact hu)
    rwa [DeltaIdeal.coe_ofDeltaSet, isLUB_image_downClosure_iff g.monotone] at hg
  invFun g :=
    { toOrderedAlgebraHom := g.toOrderedAlgebraHom
      map_isLUB_mem' := fun C hC u hu ↦ by
        rcases isDeltaIdeal_iff.mp ((OmegaIdealAlgSubmonad.mem_deltaIdeal_iff Δ).mp hC) with
          ⟨D, hD, hCD⟩
        rw [hCD, isLUB_downClosure_iff] at hu; change IsLUB (g '' (C : Set A)) (g u)
        rw [hCD, isLUB_image_downClosure_iff g.monotone]; exact g.map_isLUB_deltaSet hD hu }
  left_inv _ := by ext a; rfl
  right_inv _ := by ext a; rfl

@[simp, grind =] theorem kContinuousHomDeltaIdealEquiv_apply
    (g : KContinuousHom (OmegaIdealAlgSubmonad.deltaIdeal Δ) A B) (a : A) :
    kContinuousHomDeltaIdealEquiv Δ A B g a = g a := by rfl
@[simp, grind =] theorem kContinuousHomDeltaIdealEquiv_symm_apply
    (g : DeltaRegularHom Δ A B) (a : A) :
    (kContinuousHomDeltaIdealEquiv Δ A B).symm g a = g a := by rfl

end DeltaHomEquiv

/-- `FreeExtension (OmegaIdealAlgSubmonad.deltaIdeal Δ) A` coincides with `DeltaIdeal Δ A`. -/
theorem freeExtension_deltaIdeal_eq (Δ : QuasiRegularFamily Sig) (A : Type u)
    [OrderedAlgebra Sig A] :
    FreeExtension (OmegaIdealAlgSubmonad.deltaIdeal Δ) A = DeltaIdeal Δ A := rfl

/-- The free extension $I_\Delta A$ is a $\Delta$-regular algebra. -/
instance FreeExtension.instIsDeltaRegularAlgebraDeltaIdeal (Δ : QuasiRegularFamily Sig)
    (A : Type u) [OrderedAlgebra Sig A] :
    IsDeltaRegularAlgebra Δ (FreeExtension (OmegaIdealAlgSubmonad.deltaIdeal Δ) A) :=
  DeltaIdeal.instIsDeltaRegularAlgebra Δ

/-- **Theorem 5.1 (`thm:main`, `Regalg.tex:569–570`) via Theorem 3.2 (`thm:univ`)**:
constructs $F_\Delta(X) \cong I_\Delta F(X)$ via `FreeDeltaAlgebra.lift` ($h$) and
`FreeExtension.liftEquiv` ($\hat g$), proving $\hat g \circ h = \mathrm{id}$ and
$h \circ \hat g = \mathrm{id}$ by the two universal properties. -/
noncomputable def freeDeltaAlgebraIsoDeltaIdeal_of_thm_univ (Δ : QuasiRegularFamily Sig)
    (E : Set (Inequality Sig)) (X : Type u) :
    DeltaRegularIso Δ (FreeDeltaAlgebra Δ E X)
      (FreeExtension (OmegaIdealAlgSubmonad.deltaIdeal Δ) (FreeOrderedAlgebra Sig E X)) :=
  let K := OmegaIdealAlgSubmonad.deltaIdeal Δ
  let h : DeltaRegularHom Δ (FreeDeltaAlgebra Δ E X)
      (FreeExtension K (FreeOrderedAlgebra Sig E X)) :=
    FreeDeltaAlgebra.lift Δ
      (DeltaIdeal.satisfiesInequalities Δ FreeOrderedAlgebra.satisfiesInequalities)
      (fun x ↦ FreeExtension.principal K (FreeOrderedAlgebra.var x))
  let g := FreeOrderedAlgebra.lift (FreeDeltaAlgebra.satisfiesInequalities Δ (E := E) (X := X))
    (FreeDeltaAlgebra.var Δ)
  let gHatK := FreeExtension.liftEquiv K g
  let gHat := kContinuousHomDeltaIdealEquiv Δ _ _ gHatK
  have hgh : gHat.comp h = DeltaRegularHom.id Δ (FreeDeltaAlgebra Δ E X) :=
    FreeDeltaAlgebra.hom_ext Δ fun x ↦ by
      change gHatK (h (FreeDeltaAlgebra.var Δ x)) = FreeDeltaAlgebra.var Δ x
      rw [show h (FreeDeltaAlgebra.var Δ x) = FreeExtension.principal K (FreeOrderedAlgebra.var x)
        from FreeDeltaAlgebra.lift_var Δ _ _ x]
      exact (FreeExtension.lift_principal K g _).trans (FreeOrderedAlgebra.lift_var _ _ x)
  have hhg : ((kContinuousHomDeltaIdealEquiv Δ _ _).symm h).comp gHatK =
      KContinuousHom.id K (FreeExtension K (FreeOrderedAlgebra Sig E X)) :=
    FreeExtension.hom_ext K fun q ↦ by
      have hq : h.toOrderedAlgebraHom.comp g =
          FreeExtension.principalHom K (FreeOrderedAlgebra Sig E X) :=
        FreeOrderedAlgebra.hom_ext fun x ↦ by
          change h (g (FreeOrderedAlgebra.var x)) =
            FreeExtension.principal K (FreeOrderedAlgebra.var x)
          rw [show g (FreeOrderedAlgebra.var x) = FreeDeltaAlgebra.var Δ x from
            FreeOrderedAlgebra.lift_var _ _ x]
          exact FreeDeltaAlgebra.lift_var Δ _ _ x
      change h (gHatK (FreeExtension.principal K q)) = FreeExtension.principal K q
      rw [show gHatK (FreeExtension.principal K q) = g q from FreeExtension.lift_principal K g q]
      exact DFunLike.congr_fun hq q
  { toEquiv :=
      { toFun := h, invFun := gHat
        left_inv := fun r ↦ DFunLike.congr_fun hgh r
        right_inv := fun C ↦ DFunLike.congr_fun hhg C }
    map_rel_iff' := fun {r₁ r₂} ↦
      ⟨fun hle ↦ by have h1 : (gHat.comp h) r₁ ≤ (gHat.comp h) r₂ :=
        gHat.monotone hle; rwa [hgh] at h1,
       fun hle ↦ h.monotone hle⟩
    map_bot' := h.map_bot
    map_op' := fun f a ↦ h.map_op f a }

/-- `freeDeltaAlgebraIsoDeltaIdeal_of_thm_univ` coincides with `freeDeltaAlgebraIsoDeltaIdeal`. -/
theorem freeDeltaAlgebraIsoDeltaIdeal_of_thm_univ_eq (Δ : QuasiRegularFamily Sig)
    (E : Set (Inequality Sig)) (X : Type u) :
    freeDeltaAlgebraIsoDeltaIdeal_of_thm_univ Δ E X = freeDeltaAlgebraIsoDeltaIdeal Δ E X := by
  refine DeltaRegularIso.ext fun r ↦ DFunLike.congr_fun
    (show (freeDeltaAlgebraIsoDeltaIdeal_of_thm_univ Δ E X).toDeltaRegularHom =
      (freeDeltaAlgebraIsoDeltaIdeal Δ E X).toDeltaRegularHom from ?_) r
  apply FreeDeltaAlgebra.hom_ext Δ; intro x
  have hl : (freeDeltaAlgebraIsoDeltaIdeal_of_thm_univ Δ E X).toDeltaRegularHom
      (FreeDeltaAlgebra.var Δ x) =
      FreeExtension.principal (OmegaIdealAlgSubmonad.deltaIdeal Δ) (FreeOrderedAlgebra.var x) :=
    FreeDeltaAlgebra.lift_var Δ _ _ x
  have hpr : FreeExtension.principal (OmegaIdealAlgSubmonad.deltaIdeal Δ)
      (FreeOrderedAlgebra.var (Sig := Sig) (E := E) x) =
      DeltaIdeal.principal Δ (FreeOrderedAlgebra.var x) :=
    Subtype.ext (by rw [FreeExtension.coe_principal, DeltaIdeal.coe_principal])
  exact (hl.trans hpr).trans (FreeDeltaAlgebra.toDeltaIdealFreeIso_var Δ x).symm

/-- Non-degenerate standing-hypothesis witness for Theorem 3.2 (`thm:univ`):
for `nullaryConstAlphabet`, $K = I_{\mathrm{Reg}}$, $A = F_{\Sigma}(\mathrm{Bool})$, and
$B = \mathrm{CT}_{\Sigma}(\mathrm{Bool})$, `PartialTerm.toCoterm` extends uniquely to a
$K$-continuous morphism separating distinct generators. -/
theorem thm_univ_nonvacuous :
    let K := OmegaIdealAlgSubmonad.deltaIdeal (QuasiRegularFamily.regular nullaryConstAlphabet)
    let h : OrderedAlgebraHom nullaryConstAlphabet
        (PartialTerm nullaryConstAlphabet Bool) (Coterm nullaryConstAlphabet.ops Bool) :=
      PartialTerm.toCoterm
    ∃! g : KContinuousHom K (FreeExtension K (PartialTerm nullaryConstAlphabet Bool))
        (Coterm nullaryConstAlphabet.ops Bool),
      g.toOrderedAlgebraHom.comp
          (FreeExtension.principalHom K (PartialTerm nullaryConstAlphabet Bool)) = h ∧
        g (FreeExtension.principal K (.var false)) ≠
          g (FreeExtension.principal K (.var true)) := by
  let K := OmegaIdealAlgSubmonad.deltaIdeal (QuasiRegularFamily.regular nullaryConstAlphabet)
  let h : OrderedAlgebraHom nullaryConstAlphabet
      (PartialTerm nullaryConstAlphabet Bool) (Coterm nullaryConstAlphabet.ops Bool) :=
    PartialTerm.toCoterm
  refine ⟨FreeExtension.lift K h, ⟨FreeExtension.lift_comp_principalHom K h, fun heq ↦ ?_⟩,
    fun g ⟨hg, _⟩ ↦ (FreeExtension.existsUnique_lift K h).unique hg
      (FreeExtension.lift_comp_principalHom K h)⟩
  rw [FreeExtension.lift_principal, FreeExtension.lift_principal] at heq
  cases (PartialTerm.toCoterm_injective heq :
    (PartialTerm.var false : PartialTerm nullaryConstAlphabet Bool) = .var true)

end CanonicalInstantiations

end Papers.arxiv_1612_02106
