module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1612_02106.FreeCompletion
public import Papers.arxiv_1612_02106.OmegaIdeal

/-!
# The ω-Ideal Monad on Posets with Bottom and Its Eilenberg–Moore Algebras

Formalizes the $\omega$-ideal completion monad $D$ (`omegaIdealMonad`) on the category `BotPartOrd`
of partially ordered sets with least element $\bot$ and strict monotone maps, sending a poset $X$
to `OmegaIdeal X` with unit $\eta^D_X(a) = \{a\}\downarrow$ and multiplication
$\mu^D_X(\mathcal{I}) = \bigcup \mathcal{I}$, and identifies its Eilenberg–Moore algebras and
morphisms with $\omega$-chain complete posets with $\bot$ (`Order.IsOmegaChainComplete`) and
strict monotone maps preserving suprema of countable nonempty directed sets. All results are proved
under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `StrictOrderHom.directedOn_image`.
- `OmegaIdeal.join`, `OmegaIdeal.coe_join`, `OmegaIdeal.mem_join`, `OmegaIdeal.isLUB_join`,
  `OmegaIdeal.join_principal`, `OmegaIdeal.join_ofCountableDirected`.
- `OmegaIdeal.map`, `OmegaIdeal.mem_map`, `OmegaIdeal.mapStrictHom`,
  `OmegaIdeal.mapStrictHom_def`, `OmegaIdeal.coe_mapStrictHom`, `OmegaIdeal.mem_mapStrictHom`,
  `OmegaIdeal.mapStrictHom_principal`, `OmegaIdeal.mapStrictHom_ofCountableDirected`,
  `OmegaIdeal.mapStrictHom_id`, `OmegaIdeal.mapStrictHom_comp`, `OmegaIdeal.principalStrictHom`,
  `OmegaIdeal.joinStrictHom`, `OmegaIdeal.join_mapStrictHom_principal`, `OmegaIdeal.join_join`,
  `OmegaIdeal.mapStrictHom_join`.
- `omegaIdealMonad`, `omegaIdealMonad_obj`, `omegaIdealMonad_map_apply`,
  `omegaIdealMonad_η_app`, `omegaIdealMonad_μ_app`, `omegaIdealMonad_η_app_apply`,
  `omegaIdealMonad_μ_app_apply`, `mem_omegaIdealMonad_μ_app`,
  `omegaIdealMonad_μ_ofCountableDirected`, `coe_omegaIdealMonad_μ_ofCountableDirected`.
- `OmegaIdeal.supOfOmegaComplete`, `OmegaIdeal.isLUB_supOfOmegaComplete`,
  `OmegaIdeal.supStrictHom`, `omegaIdealAlgebraOfOmegaComplete`, `isLUB_omegaIdealAlgebra_a`,
  `isLUB_omegaIdealAlgebra_ofCountableDirected`, `isOmegaChainComplete_of_omegaIdealAlgebra`,
  `omegaIdealAlgebra_a_eq_supOfOmegaComplete`, `omegaIdealAlgebra_eq_ofOmegaComplete`,
  `omegaIdealAlgebra_hom_iff_map_isLUB`.

## Source correspondence

References `Regalg.tex` (`arXiv:1612.02106v5`):
- Section 3 (Free Extension, lines 154–182): `OmegaIdeal.join`,
  `OmegaIdeal.mapStrictHom`, `OmegaIdeal.principalStrictHom`, `OmegaIdeal.joinStrictHom`,
  `omegaIdealMonad`, `omegaIdealMonad_μ_ofCountableDirected`,
  `coe_omegaIdealMonad_μ_ofCountableDirected`, `OmegaIdeal.supOfOmegaComplete`,
  `OmegaIdeal.supStrictHom`, `omegaIdealAlgebraOfOmegaComplete`, `isLUB_omegaIdealAlgebra_a`,
  `isOmegaChainComplete_of_omegaIdealAlgebra`, `omegaIdealAlgebra_hom_iff_map_isLUB`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1612_02106

open CategoryTheory

universe u v w z

/-- The image of a directed subset under a `StrictOrderHom` is directed. -/
theorem StrictOrderHom.directedOn_image {P : Type v} {Q : Type w} [PartialOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] (f : StrictOrderHom P Q) {S : Set P}
    (hdir : DirectedOn (· ≤ ·) S) : DirectedOn (· ≤ ·) (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
  exact ⟨f z, ⟨z, hz, rfl⟩, f.monotone hxz, f.monotone hyz⟩

/-! ### 1. Functoriality, Unit, and Join on `OmegaIdeal` -/

namespace OmegaIdeal

section JoinPoset

variable {P : Type v} [PartialOrder P]

/-- Union $\bigcup_{I \in \mathcal{I}} I$ of an $\omega$-ideal $\mathcal{I}$ of
$\omega$-ideals. -/
def join (ℐ : OmegaIdeal (OmegaIdeal P)) : OmegaIdeal P where
  toIdeal :=
    { carrier := ⋃ I ∈ (ℐ : Set (OmegaIdeal P)), (I : Set P)
      lower' := fun _ _ hxy hx ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨I, hI, hxI⟩
        exact Set.mem_iUnion₂.mpr ⟨I, hI, I.lower hxy hxI⟩
      nonempty' := by
        obtain ⟨I, hI⟩ := ℐ.nonempty
        obtain ⟨x, hx⟩ := I.nonempty
        exact ⟨x, Set.mem_iUnion₂.mpr ⟨I, hI, hx⟩⟩
      directed' := fun x hx y hy ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨I, hI, hxI⟩
        rcases Set.mem_iUnion₂.mp hy with ⟨J, hJ, hyJ⟩
        obtain ⟨K, hK, hIK, hJK⟩ := ℐ.directed I hI J hJ
        obtain ⟨z, hzK, hxz, hyz⟩ := K.directed x (hIK hxI) y (hJK hyJ)
        exact ⟨z, Set.mem_iUnion₂.mpr ⟨K, hK, hzK⟩, hxz, hyz⟩ }
  exists_countable_gen := by
    obtain ⟨𝒜₀, hne, hcnt, hdir, hℐ⟩ := ℐ.exists_countable_gen
    obtain ⟨G, hG_ne, hG_cnt, hG_dir, hG_eq⟩ := (dirUnion 𝒜₀ hne hcnt hdir).exists_countable_gen
    refine ⟨G, hG_ne, hG_cnt, hG_dir, ?_⟩
    change (⋃ I ∈ (ℐ : Set (OmegaIdeal P)), (I : Set P)) = downClosure G
    rw [← hG_eq, coe_toIdeal, coe_dirUnion]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨I, hI, hxI⟩
      have hI' : I ∈ downClosure 𝒜₀ := by rw [← hℐ]; exact hI
      rcases mem_downClosure.mp hI' with ⟨J, hJ, hIJ⟩
      exact ⟨J, hJ, hIJ hxI⟩
    · rintro ⟨J, hJ, hxJ⟩
      refine ⟨J, ?_, hxJ⟩
      change J ∈ (ℐ.toIdeal : Set (OmegaIdeal P))
      rw [hℐ]
      exact subset_downClosure 𝒜₀ hJ

/-- Carrier set of `OmegaIdeal.join ℐ`. -/
theorem coe_join (ℐ : OmegaIdeal (OmegaIdeal P)) :
    (join ℐ : Set P) = ⋃ I ∈ (ℐ : Set (OmegaIdeal P)), (I : Set P) := rfl

/-- Membership characterization for `OmegaIdeal.join`. -/
@[simp, grind =]
theorem mem_join {ℐ : OmegaIdeal (OmegaIdeal P)} {x : P} :
    x ∈ join ℐ ↔ ∃ I ∈ ℐ, x ∈ I := by
  change x ∈ ⋃ I ∈ (ℐ : Set (OmegaIdeal P)), (I : Set P) ↔ _
  simp

/-- `OmegaIdeal.join ℐ` is the least upper bound of `ℐ` in `OmegaIdeal P`. -/
theorem isLUB_join (ℐ : OmegaIdeal (OmegaIdeal P)) : IsLUB (ℐ : Set (OmegaIdeal P)) (join ℐ) :=
  ⟨fun I hI _ hx ↦ mem_join.mpr ⟨I, hI, hx⟩,
   fun _ hB _ hx ↦ let ⟨_, hI, hxI⟩ := mem_join.mp hx; hB hI hxI⟩

/-- Left unit law for `OmegaIdeal.join`: joining a principal ideal recovers the ideal. -/
@[simp, grind =]
theorem join_principal (I : OmegaIdeal P) : join (principal I) = I := by
  ext x
  simp only [mem_join, mem_principal]
  exact ⟨fun ⟨_, hJI, hxJ⟩ ↦ hJI hxJ, fun hx ↦ ⟨I, le_rfl, hx⟩⟩

/-- On an $\omega$-ideal generated by a countable nonempty directed family $\mathcal{A}$, `join`
agrees with `dirUnion`. -/
theorem join_ofCountableDirected (𝒜 : Set (OmegaIdeal P)) (hne : 𝒜.Nonempty) (hcnt : 𝒜.Countable)
    (hdir : DirectedOn (· ≤ ·) 𝒜) :
    join (ofCountableDirected 𝒜 hne hcnt hdir) = dirUnion 𝒜 hne hcnt hdir := by
  ext x
  simp only [mem_join, mem_ofCountableDirected, mem_dirUnion]
  exact ⟨fun ⟨_, ⟨I, hI, hJI⟩, hxJ⟩ ↦ ⟨I, hI, hJI hxJ⟩,
    fun ⟨I, hI, hxI⟩ ↦ ⟨I, ⟨I, hI, le_rfl⟩, hxI⟩⟩

end JoinPoset

section FunctorStrict

variable {P : Type v} {Q : Type w} {R : Type z}
  [PartialOrder P] [OrderBot P] [PartialOrder Q] [OrderBot Q] [PartialOrder R] [OrderBot R]

/-- Image of an $\omega$-ideal along $f : P \to Q$, defined as $(f(I))\downarrow$. -/
def map (f : StrictOrderHom P Q) (I : OmegaIdeal P) : OmegaIdeal Q where
  toIdeal :=
    { carrier := downClosure (f '' (I : Set P))
      lower' := isLowerSet_downClosure _
      nonempty' := downClosure_nonempty.mpr (I.nonempty.image f)
      directed' := directedOn_downClosure (f.directedOn_image I.directed) }
  exists_countable_gen := by
    obtain ⟨C₀, hne, hcnt, hdir, hI⟩ := I.exists_countable_gen
    refine ⟨f '' C₀, hne.image f, hcnt.image f, f.directedOn_image hdir, ?_⟩
    change downClosure (f '' (I : Set P)) = downClosure (f '' C₀)
    ext y
    simp only [mem_downClosure, Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, hyx⟩
      have hx' : x ∈ downClosure C₀ := by rw [← hI]; exact hx
      rcases mem_downClosure.mp hx' with ⟨c, hc, hxc⟩
      exact ⟨c, hc, hyx.trans (f.monotone hxc)⟩
    · rintro ⟨c, hc, hyc⟩
      refine ⟨c, ?_, hyc⟩
      change c ∈ (I.toIdeal : Set P)
      rw [hI]
      exact subset_downClosure C₀ hc

/-- Membership characterization for `OmegaIdeal.map`. -/
@[simp, grind =]
theorem mem_map {f : StrictOrderHom P Q} {I : OmegaIdeal P} {y : Q} :
    y ∈ map f I ↔ ∃ a ∈ I, y ≤ f a := by
  change y ∈ downClosure (f '' (I : Set P)) ↔ _
  simp only [mem_downClosure, Set.mem_image, exists_exists_and_eq_and]
  rfl

/-- Functorial action of `f : StrictOrderHom P Q` on $\omega$-ideals as a `StrictOrderHom`. -/
def mapStrictHom (f : StrictOrderHom P Q) : StrictOrderHom (OmegaIdeal P) (OmegaIdeal Q) where
  toOrderHom := ⟨map f, fun _ _ hIJ _ hy ↦
    let ⟨a, ha, hya⟩ := mem_map.mp hy; mem_map.mpr ⟨a, hIJ ha, hya⟩⟩
  map_bot' := by
    ext y
    simp only [bot_eq_principal, mem_map, mem_principal]
    refine ⟨fun ⟨a, ha, hya⟩ ↦ ?_, fun hy ↦ ⟨⊥, le_rfl, hy.trans (map_bot f).ge⟩⟩
    have ha' : a = ⊥ := le_bot_iff.mp ha
    subst ha'
    exact hya.trans (map_bot f).le

/-- Definitional equation for `OmegaIdeal.mapStrictHom`. -/
theorem mapStrictHom_def (f : StrictOrderHom P Q) (I : OmegaIdeal P) :
    mapStrictHom f I = map f I := rfl

/-- Carrier set of `OmegaIdeal.mapStrictHom f I`. -/
theorem coe_mapStrictHom (f : StrictOrderHom P Q) (I : OmegaIdeal P) :
    (mapStrictHom f I : Set Q) = downClosure (f '' (I : Set P)) := rfl

/-- Membership characterization for `OmegaIdeal.mapStrictHom`. -/
@[simp, grind =]
theorem mem_mapStrictHom {f : StrictOrderHom P Q} {I : OmegaIdeal P} {y : Q} :
    y ∈ mapStrictHom f I ↔ ∃ a ∈ I, y ≤ f a := mem_map

/-- Action of `OmegaIdeal.mapStrictHom` on a principal $\omega$-ideal. -/
@[simp, grind =]
theorem mapStrictHom_principal (f : StrictOrderHom P Q) (a : P) :
    mapStrictHom f (principal a) = principal (f a) := by
  ext y
  simp only [mem_mapStrictHom, mem_principal]
  exact ⟨fun ⟨_, hba, hyb⟩ ↦ hyb.trans (f.monotone hba), fun hya ↦ ⟨a, le_rfl, hya⟩⟩

/-- Action of `mapStrictHom` on an $\omega$-ideal generated by a countable nonempty directed
set. -/
theorem mapStrictHom_ofCountableDirected (f : StrictOrderHom P Q) (C₀ : Set P) (hne : C₀.Nonempty)
    (hcnt : C₀.Countable) (hdir : DirectedOn (· ≤ ·) C₀) :
    mapStrictHom f (ofCountableDirected C₀ hne hcnt hdir) =
      ofCountableDirected (f '' C₀) (hne.image f) (hcnt.image f) (f.directedOn_image hdir) := by
  ext y
  simp only [mem_mapStrictHom, mem_ofCountableDirected, Set.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨_, ⟨c, hc, hxc⟩, hyx⟩ ↦ ⟨c, hc, hyx.trans (f.monotone hxc)⟩,
    fun ⟨c, hc, hyc⟩ ↦ ⟨c, ⟨c, hc, le_rfl⟩, hyc⟩⟩

/-- `OmegaIdeal.mapStrictHom` preserves the identity morphism. -/
@[simp, grind =]
theorem mapStrictHom_id :
    mapStrictHom (StrictOrderHom.id P) = StrictOrderHom.id (OmegaIdeal P) := by
  ext I x
  simp only [mem_mapStrictHom, StrictOrderHom.id_apply]
  exact ⟨fun ⟨_, ha, hxa⟩ ↦ I.lower hxa ha, fun hx ↦ ⟨x, hx, le_rfl⟩⟩

/-- `OmegaIdeal.mapStrictHom` preserves composition of morphisms. -/
@[simp, grind =]
theorem mapStrictHom_comp (g : StrictOrderHom Q R) (f : StrictOrderHom P Q) :
    mapStrictHom (g.comp f) = (mapStrictHom g).comp (mapStrictHom f) := by
  ext _ z
  simp only [StrictOrderHom.comp_apply, mem_mapStrictHom]
  exact ⟨fun ⟨a, ha, hza⟩ ↦ ⟨f a, ⟨a, ha, le_rfl⟩, hza⟩,
    fun ⟨_, ⟨a, ha, hbfa⟩, hzb⟩ ↦ ⟨a, ha, hzb.trans (g.monotone hbfa)⟩⟩

variable (P) in
/-- Principal-ideal embedding $a \mapsto \{a\}\downarrow$ as a `StrictOrderHom`. -/
def principalStrictHom : StrictOrderHom P (OmegaIdeal P) :=
  ⟨⟨principal, fun _ _ h ↦ principal_le_principal_iff.mpr h⟩, rfl⟩

/-- Pointwise evaluation of `OmegaIdeal.principalStrictHom`. -/
@[simp, grind =]
theorem principalStrictHom_apply (a : P) : principalStrictHom P a = principal a := rfl

variable (P) in
/-- Multiplication $\mu^D_P : I_\omega(I_\omega(P)) \to I_\omega(P)$ as a `StrictOrderHom`. -/
def joinStrictHom : StrictOrderHom (OmegaIdeal (OmegaIdeal P)) (OmegaIdeal P) where
  toOrderHom := ⟨join, fun _ _ h _ hx ↦
    let ⟨I, hI, hxI⟩ := mem_join.mp hx; mem_join.mpr ⟨I, h hI, hxI⟩⟩
  map_bot' := by
    ext x
    simp only [bot_eq_principal, mem_join, mem_principal]
    exact ⟨fun ⟨_, hI, hxI⟩ ↦ mem_principal.mp (hI hxI), fun hx ↦ ⟨principal ⊥, le_rfl, hx⟩⟩

/-- Definitional equation for `OmegaIdeal.joinStrictHom`. -/
theorem joinStrictHom_def (ℐ : OmegaIdeal (OmegaIdeal P)) : joinStrictHom P ℐ = join ℐ := rfl

/-- Membership characterization for `OmegaIdeal.joinStrictHom`. -/
@[simp, grind =]
theorem mem_joinStrictHom {ℐ : OmegaIdeal (OmegaIdeal P)} {x : P} :
    x ∈ joinStrictHom P ℐ ↔ ∃ I ∈ ℐ, x ∈ I := mem_join

/-- Right unit law for `OmegaIdeal.join`. -/
@[simp, grind =]
theorem join_mapStrictHom_principal (I : OmegaIdeal P) :
    join (mapStrictHom (principalStrictHom P) I) = I := by
  ext x
  simp only [mem_join, mem_mapStrictHom, principalStrictHom_apply]
  exact ⟨fun ⟨_, ⟨_, ha, hJa⟩, hxJ⟩ ↦ I.lower (mem_principal.mp (hJa hxJ)) ha,
    fun hx ↦ ⟨principal x, ⟨x, hx, le_rfl⟩, mem_principal.mpr le_rfl⟩⟩

/-- Associativity of `OmegaIdeal.join`. -/
theorem join_join (𝒦 : OmegaIdeal (OmegaIdeal (OmegaIdeal P))) :
    join (join 𝒦) = join (mapStrictHom (joinStrictHom P) 𝒦) := by
  ext x
  simp only [mem_join, mem_mapStrictHom, joinStrictHom_def]
  exact ⟨fun ⟨I, ⟨ℐ, hℐ, hIℐ⟩, hxI⟩ ↦ ⟨join ℐ, ⟨ℐ, hℐ, le_rfl⟩, mem_join.mpr ⟨I, hIℐ, hxI⟩⟩,
    fun ⟨_, ⟨ℐ, hℐ, hJ⟩, hxJ⟩ ↦ let ⟨I, hIℐ, hxI⟩ := mem_join.mp (hJ hxJ); ⟨I, ⟨ℐ, hℐ, hIℐ⟩, hxI⟩⟩

/-- Naturality of `OmegaIdeal.join` with respect to `mapStrictHom`. -/
theorem mapStrictHom_join (f : StrictOrderHom P Q) (ℐ : OmegaIdeal (OmegaIdeal P)) :
    mapStrictHom f (join ℐ) = join (mapStrictHom (mapStrictHom f) ℐ) := by
  ext y
  simp only [mem_mapStrictHom, mem_join]
  exact ⟨fun ⟨x, ⟨I, hI, hxI⟩, hyx⟩ ↦
      ⟨mapStrictHom f I, ⟨I, hI, le_rfl⟩, mem_mapStrictHom.mpr ⟨x, hxI, hyx⟩⟩,
    fun ⟨_, ⟨I, hI, hJI⟩, hyJ⟩ ↦
      let ⟨x, hxI, hyx⟩ := mem_mapStrictHom.mp (hJI hyJ); ⟨x, ⟨I, hI, hxI⟩, hyx⟩⟩

end FunctorStrict

end OmegaIdeal

/-! ### 2. The ω-Ideal Monad on `BotPartOrd` -/

section OmegaIdealMonad

/-- The $\omega$-ideal monad $(D, \mu^D, \eta^D)$ on `BotPartOrd.{u}` sending $X$ to
`OmegaIdeal X`, with unit $a \mapsto \{a\}\downarrow$ and multiplication
$\mathcal{I} \mapsto \bigcup \mathcal{I}$. -/
def omegaIdealMonad : CategoryTheory.Monad BotPartOrd.{u} where
  toFunctor :=
    { obj X := BotPartOrd.of (OmegaIdeal X)
      map f := BotPartOrd.ofHom (OmegaIdeal.mapStrictHom f.hom)
      map_id _ := BotPartOrd.ext fun _ ↦ by simp
      map_comp _ _ := BotPartOrd.ext fun _ ↦ by simp }
  η :=
    { app X := BotPartOrd.ofHom (OmegaIdeal.principalStrictHom X)
      naturality _ _ f := BotPartOrd.ext fun a ↦ (OmegaIdeal.mapStrictHom_principal f.hom a).symm }
  μ :=
    { app X := BotPartOrd.ofHom (OmegaIdeal.joinStrictHom X)
      naturality _ _ f := BotPartOrd.ext fun ℐ ↦ (OmegaIdeal.mapStrictHom_join f.hom ℐ).symm }
  assoc _ := BotPartOrd.ext fun 𝒦 ↦ (OmegaIdeal.join_join 𝒦).symm
  left_unit _ := BotPartOrd.ext fun I ↦ OmegaIdeal.join_principal I
  right_unit _ := BotPartOrd.ext fun I ↦ OmegaIdeal.join_mapStrictHom_principal I

/-- Object action of `omegaIdealMonad`. -/
@[grind =]
theorem omegaIdealMonad_obj (X : BotPartOrd.{u}) :
    omegaIdealMonad.obj X = BotPartOrd.of (OmegaIdeal X) := rfl

/-- Pointwise evaluation of `omegaIdealMonad.map f`. -/
@[simp, grind =]
theorem omegaIdealMonad_map_apply {X Y : BotPartOrd.{u}} (f : X ⟶ Y) (I : OmegaIdeal X) :
    omegaIdealMonad.map f I = OmegaIdeal.mapStrictHom f.hom I := rfl

/-- Component formula for `omegaIdealMonad.η.app X`. -/
@[simp, grind =]
theorem omegaIdealMonad_η_app (X : BotPartOrd.{u}) :
    omegaIdealMonad.η.app X = BotPartOrd.ofHom (OmegaIdeal.principalStrictHom X) := rfl

/-- Component formula for `omegaIdealMonad.μ.app X`. -/
@[simp, grind =]
theorem omegaIdealMonad_μ_app (X : BotPartOrd.{u}) :
    omegaIdealMonad.μ.app X = BotPartOrd.ofHom (OmegaIdeal.joinStrictHom X) := rfl

/-- Pointwise evaluation of `omegaIdealMonad.η.app X`. -/
@[grind =]
theorem omegaIdealMonad_η_app_apply (X : BotPartOrd.{u}) (a : X) :
    omegaIdealMonad.η.app X a = OmegaIdeal.principal a := rfl

/-- Pointwise evaluation of `omegaIdealMonad.μ.app X`. -/
@[grind =]
theorem omegaIdealMonad_μ_app_apply (X : BotPartOrd.{u}) (ℐ : OmegaIdeal (OmegaIdeal X)) :
    omegaIdealMonad.μ.app X ℐ = OmegaIdeal.join ℐ := rfl

/-- Membership in $\mu^D_X(\mathcal{I})$ holds iff $x \in I$ for some $I \in \mathcal{I}$. -/
theorem mem_omegaIdealMonad_μ_app {X : BotPartOrd.{u}} {ℐ : OmegaIdeal (OmegaIdeal X)} {x : X} :
    x ∈ (show OmegaIdeal X from omegaIdealMonad.μ.app X ℐ) ↔ ∃ I ∈ ℐ, x ∈ I :=
  OmegaIdeal.mem_join

/-- On countable nonempty directed $\mathcal{A} \subseteq I_\omega(X)$,
$\mu^D_X(\mathcal{A}\downarrow)$ equals `OmegaIdeal.dirUnion 𝒜`. -/
theorem omegaIdealMonad_μ_ofCountableDirected (X : BotPartOrd.{u}) (𝒜 : Set (OmegaIdeal X))
    (hne : 𝒜.Nonempty) (hcnt : 𝒜.Countable) (hdir : DirectedOn (· ≤ ·) 𝒜) :
    omegaIdealMonad.μ.app X (OmegaIdeal.ofCountableDirected 𝒜 hne hcnt hdir) =
      OmegaIdeal.dirUnion 𝒜 hne hcnt hdir :=
  OmegaIdeal.join_ofCountableDirected 𝒜 hne hcnt hdir

/-- Underlying set of $\mu^D_X(\mathcal{A}\downarrow)$ for countable nonempty directed
$\mathcal{A}$: both $\bigcup_{I \in \mathcal{A}} I$ and
$(\bigcup_{I \in \mathcal{A}} I)\downarrow$. -/
theorem coe_omegaIdealMonad_μ_ofCountableDirected (X : BotPartOrd.{u}) (𝒜 : Set (OmegaIdeal X))
    (hne : 𝒜.Nonempty) (hcnt : 𝒜.Countable) (hdir : DirectedOn (· ≤ ·) 𝒜) :
    ((show OmegaIdeal X from
        omegaIdealMonad.μ.app X (OmegaIdeal.ofCountableDirected 𝒜 hne hcnt hdir)) : Set X) =
      downClosure (⋃ I ∈ 𝒜, (I : Set X)) ∧
      downClosure (⋃ I ∈ 𝒜, (I : Set X)) = ⋃ I ∈ 𝒜, (I : Set X) := by
  have hlower : IsLowerSet (⋃ I ∈ 𝒜, (I : Set X)) := fun _ _ hxy hx ↦ by
    rcases Set.mem_iUnion₂.mp hx with ⟨I, hI, hxI⟩
    exact Set.mem_iUnion₂.mpr ⟨I, hI, I.lower hxy hxI⟩
  have hdown := downClosure_eq_self_of_isLowerSet hlower
  rw [omegaIdealMonad_μ_ofCountableDirected, OmegaIdeal.coe_dirUnion]
  exact ⟨hdown.symm, hdown⟩

end OmegaIdealMonad

/-! ### 3. Eilenberg–Moore Algebras for `omegaIdealMonad` and ω-Completeness -/

namespace OmegaIdeal

section SupOfOmegaComplete

variable {P : Type v} [PartialOrder P] [Order.IsOmegaChainComplete P]

/-- Supremum of an $\omega$-ideal $I$ in an $\omega$-chain complete poset $P$. -/
noncomputable def supOfOmegaComplete (I : OmegaIdeal P) : P :=
  let hspec := I.exists_countable_gen.choose_spec
  omegaDirSup I.exists_countable_gen.choose hspec.1 hspec.2.1 hspec.2.2.1

/-- `supOfOmegaComplete I` is the least upper bound of the underlying set of `I`. -/
theorem isLUB_supOfOmegaComplete (I : OmegaIdeal P) :
    IsLUB (I : Set P) (supOfOmegaComplete I) := by
  have hspec := I.exists_countable_gen.choose_spec
  change IsLUB (I.toIdeal : Set P) (supOfOmegaComplete I)
  rw [hspec.2.2.2]
  exact isLUB_downClosure_iff.mpr (isLUB_omegaDirSup hspec.1 hspec.2.1 hspec.2.2.1)

/-- `supOfOmegaComplete I` is the least upper bound of any $C_0$ with $I = C_0\downarrow$. -/
theorem isLUB_supOfOmegaComplete_of_eq_downClosure {I : OmegaIdeal P} {C₀ : Set P}
    (hI : (I : Set P) = downClosure C₀) : IsLUB C₀ (supOfOmegaComplete I) := by
  have hlub := isLUB_supOfOmegaComplete I
  rw [hI] at hlub
  exact isLUB_downClosure_iff.mp hlub

/-- `supOfOmegaComplete` on an ideal generated by a countable nonempty directed set agrees with
`omegaDirSup`. -/
@[simp, grind =]
theorem supOfOmegaComplete_ofCountableDirected (C₀ : Set P) (hne : C₀.Nonempty)
    (hcnt : C₀.Countable) (hdir : DirectedOn (· ≤ ·) C₀) :
    supOfOmegaComplete (ofCountableDirected C₀ hne hcnt hdir) = omegaDirSup C₀ hne hcnt hdir :=
  (omegaDirSup_eq_of_isLUB hne hcnt hdir (isLUB_supOfOmegaComplete_of_eq_downClosure rfl)).symm

/-- The supremum of a principal $\omega$-ideal is its generator. -/
@[simp, grind =]
theorem supOfOmegaComplete_principal (a : P) : supOfOmegaComplete (principal a) = a :=
  (isLUB_supOfOmegaComplete (principal a)).unique isLUB_Iic

/-- `supOfOmegaComplete` is monotone on `OmegaIdeal P`. -/
theorem supOfOmegaComplete_mono : Monotone (supOfOmegaComplete (P := P)) := fun I J hIJ ↦
  (isLUB_supOfOmegaComplete I).2 fun _ hx ↦ (isLUB_supOfOmegaComplete J).1 (hIJ hx)

variable (P) in
/-- Supremum operator `OmegaIdeal P → P` as a `StrictOrderHom` when `P` has `⊥`. -/
noncomputable def supStrictHom [OrderBot P] : StrictOrderHom (OmegaIdeal P) P :=
  ⟨⟨supOfOmegaComplete, supOfOmegaComplete_mono⟩, supOfOmegaComplete_principal ⊥⟩

/-- Pointwise evaluation of `OmegaIdeal.supStrictHom`. -/
@[simp, grind =]
theorem supStrictHom_apply [OrderBot P] (I : OmegaIdeal P) :
    supStrictHom P I = supOfOmegaComplete I := rfl

end SupOfOmegaComplete

end OmegaIdeal

section OmegaIdealAlgebras

/-- Canonical `omegaIdealMonad.Algebra` structure on an $\omega$-chain complete poset $X$ with
$\bot$. -/
noncomputable def omegaIdealAlgebraOfOmegaComplete (X : BotPartOrd.{u})
    [Order.IsOmegaChainComplete X] : omegaIdealMonad.{u}.Algebra where
  A := X
  a := BotPartOrd.ofHom (OmegaIdeal.supStrictHom X)
  unit := BotPartOrd.ext fun (a : X) ↦ OmegaIdeal.supOfOmegaComplete_principal (P := X) a
  assoc := BotPartOrd.ext fun ℐ ↦ by
    change OmegaIdeal.supOfOmegaComplete (OmegaIdeal.join ℐ) =
      OmegaIdeal.supOfOmegaComplete (OmegaIdeal.mapStrictHom (OmegaIdeal.supStrictHom X) ℐ)
    refine (OmegaIdeal.isLUB_supOfOmegaComplete (OmegaIdeal.join ℐ)).unique ?_
    let M := OmegaIdeal.mapStrictHom (OmegaIdeal.supStrictHom X) ℐ
    have hM := OmegaIdeal.isLUB_supOfOmegaComplete M
    refine ⟨fun x hx ↦ ?_, fun b hb ↦ hM.2 fun y hy ↦ ?_⟩
    · rcases OmegaIdeal.mem_join.mp hx with ⟨I, hI, hxI⟩
      exact ((OmegaIdeal.isLUB_supOfOmegaComplete I).1 hxI).trans
        (hM.1 (OmegaIdeal.mem_mapStrictHom.mpr ⟨I, hI, le_rfl⟩))
    · rcases OmegaIdeal.mem_mapStrictHom.mp hy with ⟨I, hI, hyI⟩
      exact hyI.trans ((OmegaIdeal.isLUB_supOfOmegaComplete I).2 fun x hxI ↦
        hb (OmegaIdeal.mem_join.mpr ⟨I, hI, hxI⟩))

/-- Underlying object of `omegaIdealAlgebraOfOmegaComplete X`. -/
@[grind =]
theorem omegaIdealAlgebraOfOmegaComplete_A (X : BotPartOrd.{u}) [Order.IsOmegaChainComplete X] :
    (omegaIdealAlgebraOfOmegaComplete X).A = X := rfl

/-- Pointwise evaluation of the structure morphism of `omegaIdealAlgebraOfOmegaComplete X`. -/
@[simp, grind =]
theorem omegaIdealAlgebraOfOmegaComplete_a_apply (X : BotPartOrd.{u})
    [Order.IsOmegaChainComplete X] (I : OmegaIdeal X) :
    (omegaIdealAlgebraOfOmegaComplete X).a I = OmegaIdeal.supOfOmegaComplete I := rfl

/-- For any `A : omegaIdealMonad.Algebra`, `A.a I` is the least upper bound of $I$ in $A.A$. -/
theorem isLUB_omegaIdealAlgebra_a (A : omegaIdealMonad.{u}.Algebra) (I : OmegaIdeal A.A) :
    IsLUB (I : Set A.A) (A.a I) :=
  have hunit : ∀ x : A.A, A.a (OmegaIdeal.principal x) = x :=
    fun x ↦ congrArg (fun g : A.A ⟶ A.A ↦ g x) A.unit
  ⟨fun x hx ↦ (hunit x).symm.trans_le
      (BotPartOrd.monotone A.a (OmegaIdeal.principal_le_iff.mpr hx)),
   fun b hb ↦ (BotPartOrd.monotone A.a (fun _ hx ↦ hb hx : I ≤ OmegaIdeal.principal b)).trans_eq
      (hunit b)⟩

/-- For any `A : omegaIdealMonad.Algebra` and countable nonempty directed $C_0 \subseteq A.A$,
`A.a (OmegaIdeal.ofCountableDirected C₀ ...)` is the least upper bound of $C_0$ in $A.A$. -/
theorem isLUB_omegaIdealAlgebra_ofCountableDirected (A : omegaIdealMonad.{u}.Algebra)
    {C₀ : Set A.A} (hne : C₀.Nonempty) (hcnt : C₀.Countable) (hdir : DirectedOn (· ≤ ·) C₀) :
    IsLUB C₀ (A.a (OmegaIdeal.ofCountableDirected C₀ hne hcnt hdir)) := by
  have hlub := isLUB_omegaIdealAlgebra_a A (OmegaIdeal.ofCountableDirected C₀ hne hcnt hdir)
  rw [OmegaIdeal.coe_ofCountableDirected] at hlub
  exact isLUB_downClosure_iff.mp hlub

/-- Every Eilenberg–Moore algebra for `omegaIdealMonad` has an $\omega$-chain complete
carrier. -/
theorem isOmegaChainComplete_of_omegaIdealAlgebra (A : omegaIdealMonad.{u}.Algebra) :
    Order.IsOmegaChainComplete A.A :=
  isOmegaChainComplete_of_countable_directedOn fun _ hne hcnt hdir ↦
    ⟨A.a (OmegaIdeal.ofCountableDirected _ hne hcnt hdir),
      isLUB_omegaIdealAlgebra_ofCountableDirected A hne hcnt hdir⟩

/-- Uniqueness of the `omegaIdealMonad`-algebra structure map on an $\omega$-chain complete
poset. -/
theorem omegaIdealAlgebra_a_eq_supOfOmegaComplete (A : omegaIdealMonad.{u}.Algebra)
    [Order.IsOmegaChainComplete A.A] (I : OmegaIdeal A.A) :
    A.a I = OmegaIdeal.supOfOmegaComplete I :=
  (isLUB_omegaIdealAlgebra_a A I).unique (OmegaIdeal.isLUB_supOfOmegaComplete I)

/-- Recovering `omegaIdealAlgebraOfOmegaComplete` from any `A : omegaIdealMonad.Algebra`. -/
theorem omegaIdealAlgebra_eq_ofOmegaComplete (A : omegaIdealMonad.{u}.Algebra) :
    let _ := isOmegaChainComplete_of_omegaIdealAlgebra A
    omegaIdealAlgebraOfOmegaComplete A.A = A := by
  let _ := isOmegaChainComplete_of_omegaIdealAlgebra A
  cases A with
  | mk X α hunit hassoc =>
    dsimp [omegaIdealAlgebraOfOmegaComplete]
    congr 1
    exact BotPartOrd.ext fun (I : OmegaIdeal X) ↦
      (OmegaIdeal.isLUB_supOfOmegaComplete I).unique
        (isLUB_omegaIdealAlgebra_a ⟨X, α, hunit, hassoc⟩ I)

/-- A morphism `f : A.A ⟶ B.A` in `BotPartOrd` is an `omegaIdealMonad`-algebra morphism iff `f`
preserves suprema of countable nonempty directed subsets. -/
theorem omegaIdealAlgebra_hom_iff_map_isLUB (A B : omegaIdealMonad.{u}.Algebra) (f : A.A ⟶ B.A) :
    omegaIdealMonad.map f ≫ B.a = A.a ≫ f ↔
      ∀ ⦃C₀ : Set A.A⦄, C₀.Nonempty → C₀.Countable → DirectedOn (· ≤ ·) C₀ →
        ∀ ⦃u : A.A⦄, IsLUB C₀ u → IsLUB (f '' C₀) (f u) := by
  constructor
  · intro hcomm C₀ hne hcnt hdir u hu
    let I := OmegaIdeal.ofCountableDirected C₀ hne hcnt hdir
    have hu_eq : u = A.a I :=
      hu.unique (isLUB_omegaIdealAlgebra_ofCountableDirected A hne hcnt hdir)
    have happ : B.a (OmegaIdeal.mapStrictHom f.hom I) = f (A.a I) :=
      congrArg (fun g : omegaIdealMonad.obj A.A ⟶ B.A ↦ g I) hcomm
    have hset : (OmegaIdeal.mapStrictHom f.hom I : Set B.A) = downClosure (f '' C₀) := by
      rw [OmegaIdeal.mapStrictHom_ofCountableDirected, OmegaIdeal.coe_ofCountableDirected]
    have hB_lub := isLUB_omegaIdealAlgebra_a B (OmegaIdeal.mapStrictHom f.hom I)
    rw [hset] at hB_lub
    have himg := isLUB_downClosure_iff.mp hB_lub
    rwa [happ, ← hu_eq] at himg
  · intro hpres
    refine BotPartOrd.ext fun (I : OmegaIdeal A.A) ↦ ?_
    change B.a (OmegaIdeal.mapStrictHom f.hom I) = f (A.a I)
    obtain ⟨C₀, hne, hcnt, hdir, hI⟩ := I.exists_countable_gen
    have hA_lub : IsLUB C₀ (A.a I) := by
      have h := isLUB_omegaIdealAlgebra_a A I
      rw [← OmegaIdeal.coe_toIdeal, hI] at h
      exact isLUB_downClosure_iff.mp h
    have hI_eq : I = OmegaIdeal.ofCountableDirected C₀ hne hcnt hdir := OmegaIdeal.ext fun x ↦ by
      change x ∈ (I.toIdeal : Set A.A) ↔ x ∈ downClosure C₀
      rw [hI]
    have hset : (OmegaIdeal.mapStrictHom f.hom I : Set B.A) = downClosure (f '' C₀) := by
      rw [hI_eq, OmegaIdeal.mapStrictHom_ofCountableDirected, OmegaIdeal.coe_ofCountableDirected]
    have hB_lub := isLUB_omegaIdealAlgebra_a B (OmegaIdeal.mapStrictHom f.hom I)
    rw [hset] at hB_lub
    exact (isLUB_downClosure_iff.mp hB_lub).unique (hpres hne hcnt hdir hA_lub)

end OmegaIdealAlgebras

end Papers.arxiv_1612_02106
