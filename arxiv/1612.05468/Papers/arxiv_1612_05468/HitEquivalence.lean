module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkon Robbestad Gylterud, "From Multisets
   to Sets in Homotopy Type Theory", arXiv:1612.05468v1, https://arxiv.org/abs/1612.05468
   (DOI: 10.1017/jsl.2017.84). Original paper copyright (c) 2016 Håkon Robbestad Gylterud,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/
public import PaperLib.Data.W.Basic
public import PaperLib.Data.W.Bisim
public import PaperLib.Data.W.Iso
public import Papers.arxiv_1612_05468.Model

/-!
# Equivalence with the HIT Formulation and Set-Universe Realizations

This module formalizes Section 8 (`iterative-sets/hit.tex`, together with the Variant A / Variant B
comparison of Section 1.1, `iterative-sets/introduction.tex`) of Håkon Robbestad Gylterud's
*From Multisets to Sets in Homotopy Type Theory* (`arXiv:1612.05468v1`), and establishes the
canonical relational isomorphism with `ZFSet.{u}` as well as the hereditarily finite realization
over `(ℕ, Fin)`:

1. **Multiset bisimulation (`MultisetBisim`, Definition 8:1)**: back-and-forth bisimulation
   `x ≈ y` on `IterMultiset U T`, equivalence-relation structure and setoid `multisetBisimSetoid`,
   recursive `IterMultiset.sup` characterizations (both in `Prop` and via `Type`-valued
   `MereExists`), and the quotient bridge `quotientMultisetBisimEquivWTypeQuotient`.
2. **Iterative image (`iterativeImage`, Definition 8:2)**: recursive deduplication map
   `iterativeImage : IterMultiset U T → IterSet U T` satisfying
   `iterativeImage (sup a f) = imageSet a (iterativeImage ∘ f)`, invariance under `MultisetBisim`,
   retraction `iterativeImage x.val = x` on `IterSet U T`, and concrete Variant A vs Variant B
   separation on `{∅, ∅}` vs `{∅}`.
3. **Equivalence with the bisimulation quotient (`iterSetEquivQuotientBisim`, Lemmas 8:3–8:4 &
   Proposition 8:5)**: `MultisetBisim x (iterativeImage x).val` for every multiset `x`,
   equivalence of `PLift (MultisetBisim x y)` with `MultisetEq x y` on iterative sets, and the
   canonical equivalences `IterSet U T ≃ Quotient (multisetBisimSetoid U T)` and
   `IterSet U T ≃ Quotient (PaperLib.WType.bisimSetoid T)`.
4. **Canonical realizations on `(Type u, id)` and `(ℕ, Fin)`**: the membership-preserving
   relational isomorphism `iterSetTypeRelIsoZFSet` between `(IterSet (Type u) id, ∈)` and
   `(ZFSet.{u}, ∈)`, and countability, finite-member-collection structure, and
   membership-preserving embeddings of `IterSet ℕ Fin` into `IterSet (Type 0) id` and `ZFSet.{0}`.

## Main declarations

* `Papers.arxiv_1612_05468.MultisetBisim`, `Papers.arxiv_1612_05468.multisetBisimSetoid`,
  `Papers.arxiv_1612_05468.multisetBisim_sup_iff`,
  `Papers.arxiv_1612_05468.pliftMultisetBisimSupEquiv`,
  `Papers.arxiv_1612_05468.quotientMultisetBisimEquivWTypeQuotient`.
* `Papers.arxiv_1612_05468.wtypeIterativeImage`, `Papers.arxiv_1612_05468.iterativeImage`,
  `Papers.arxiv_1612_05468.iterativeImage_sup`, `Papers.arxiv_1612_05468.iterativeImage_val`,
  `Papers.arxiv_1612_05468.multisetBisim_doubleEmpty_singletonEmpty`,
  `Papers.arxiv_1612_05468.doubleEmptyMultiset_ne_singletonEmpty`.
* `Papers.arxiv_1612_05468.multisetBisim_iterativeImage`,
  `Papers.arxiv_1612_05468.nonempty_multisetEq_of_bisim`,
  `Papers.arxiv_1612_05468.pliftMultisetBisimEquivMultisetEq`,
  `Papers.arxiv_1612_05468.iterSetEquivQuotientBisim`,
  `Papers.arxiv_1612_05468.iterSetEquivWTypeQuotientBisim`.
* `Papers.arxiv_1612_05468.iterSetTypeEquivZFSet`,
  `Papers.arxiv_1612_05468.mem_iterSetTypeEquivZFSet_iff`,
  `Papers.arxiv_1612_05468.iterSetTypeRelIsoZFSet`.
* `Papers.arxiv_1612_05468.instCountableIterSetFin`,
  `Papers.arxiv_1612_05468.finite_elemSub_iterSet_fin`,
  `Papers.arxiv_1612_05468.iterSetFinToType`, `Papers.arxiv_1612_05468.iterSetFinToZFSet`,
  `Papers.arxiv_1612_05468.mem_iterSetFinToZFSet_iff`.

## Source correspondence

* Section 1.1 (`iterative-sets/introduction.tex`, lines 39–99): `iterativeImage_val`,
  `singletonEmptyMultiset`, `multisetBisim_doubleEmpty_singletonEmpty`,
  `doubleEmptyMultiset_ne_singletonEmpty`, `iterativeImage_doubleEmpty_eq`.
* Section 8 (`iterative-sets/hit.tex`):
  * Definition 8:1 (`hit.tex`, lines 25–34): `MultisetBisim`, `multisetBisimSetoid`,
    `multisetBisim_sup_iff`, `pliftMultisetBisimSupEquiv`,
    `quotientMultisetBisimEquivWTypeQuotient`.
  * Definition 8:2 (`hit.tex`, lines 36–43): `wtypeIterativeImage`, `iterativeImage`,
    `iterativeImage_sup`, `iterativeImage_eq_of_multisetBisim`.
  * Lemma 8:3 (`hit.tex`, lines 45–54): `multisetBisim_iterativeImage`.
  * Lemma 8:4 (`hit.tex`, lines 56–73): `nonempty_multisetEq_of_bisim`,
    `eq_of_multisetBisim_of_isIterSet`, `pliftMultisetBisimEquivMultisetEq`,
    `multisetBisim_val_iff`.
  * Proposition 8:5 (`hit.tex`, lines 75–80): `iterSetEquivQuotientBisim`,
    `iterSetEquivWTypeQuotientBisim`, `iterSetTypeEquivZFSet`, `iterSetTypeRelIsoZFSet`,
    `instCountableIterSetFin`, `finite_elemSub_iterSet_fin`, `iterSetFinToType`,
    `iterSetFinToZFSet`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_1612_05468

/-! ### 1. Bisimulation `≈` on `IterMultiset U T` -/

/-- Relational bisimulation `x ≈ y` on iterative multisets `IterMultiset U T`. -/
def MultisetBisim {U : Type u} {T : U → Type v} (x y : IterMultiset U T) : Prop :=
  PaperLib.WType.Bisim (Quotient.out x) (Quotient.out y)

/-- Definitional unfolding of `MultisetBisim`. -/
theorem multisetBisim_def {U : Type u} {T : U → Type v} (x y : IterMultiset U T) :
    MultisetBisim x y = PaperLib.WType.Bisim (Quotient.out x) (Quotient.out y) :=
  rfl

/-- Logical characterization of `MultisetBisim`. -/
theorem multisetBisim_iff {U : Type u} {T : U → Type v} {x y : IterMultiset U T} :
    MultisetBisim x y ↔ PaperLib.WType.Bisim (Quotient.out x) (Quotient.out y) :=
  Iff.rfl

@[simp, grind =]
theorem multisetBisim_ofWType_iff {U : Type u} {T : U → Type v} (w₁ w₂ : WType T) :
    MultisetBisim (IterMultiset.ofWType w₁) (IterMultiset.ofWType w₂) ↔
      PaperLib.WType.Bisim w₁ w₂ := by
  rw [multisetBisim_iff]
  have hb₁ : PaperLib.WType.Bisim (Quotient.out (IterMultiset.ofWType w₁)) w₁ :=
    (IterMultiset.outIso w₁).bisim
  have hb₂ : PaperLib.WType.Bisim (Quotient.out (IterMultiset.ofWType w₂)) w₂ :=
    (IterMultiset.outIso w₂).bisim
  exact ⟨fun h ↦ hb₁.symm.trans (h.trans hb₂), fun h ↦ hb₁.trans (h.trans hb₂.symm)⟩

/-- Reflexivity of `MultisetBisim`. -/
@[refl]
protected theorem MultisetBisim.refl {U : Type u} {T : U → Type v} (x : IterMultiset U T) :
    MultisetBisim x x :=
  PaperLib.WType.Bisim.refl (Quotient.out x)

/-- Symmetry of `MultisetBisim`. -/
@[symm]
protected theorem MultisetBisim.symm {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (h : MultisetBisim x y) : MultisetBisim y x :=
  PaperLib.WType.Bisim.symm h

/-- Transitivity of `MultisetBisim`. -/
@[trans]
protected theorem MultisetBisim.trans {U : Type u} {T : U → Type v} {x y z : IterMultiset U T}
    (h₁ : MultisetBisim x y) (h₂ : MultisetBisim y z) : MultisetBisim x z :=
  PaperLib.WType.Bisim.trans h₁ h₂

/-- Every multiset equality witness `p : MultisetEq x y` induces `MultisetBisim x y`. -/
theorem MultisetEq.multisetBisim {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (p : MultisetEq x y) : MultisetBisim x y :=
  PaperLib.WType.Iso.bisim p

/-- Equivalence-relation setoid on `IterMultiset U T` induced by `MultisetBisim`. -/
def multisetBisimSetoid (U : Type u) (T : U → Type v) : Setoid (IterMultiset U T) where
  r := MultisetBisim
  iseqv := ⟨MultisetBisim.refl, MultisetBisim.symm, MultisetBisim.trans⟩

@[simp, grind =]
theorem multisetBisimSetoid_rel_iff {U : Type u} {T : U → Type v} {x y : IterMultiset U T} :
    (multisetBisimSetoid U T).r x y ↔ MultisetBisim x y :=
  Iff.rfl

/-- Recursive back-and-forth characterization of `MultisetBisim` on `IterMultiset.sup`. -/
theorem multisetBisim_sup_iff {U : Type u} {T : U → Type v}
    (a b : U) (f : T a → IterMultiset U T) (g : T b → IterMultiset U T) :
    MultisetBisim (IterMultiset.sup a f) (IterMultiset.sup b g) ↔
      (∀ i : T a, ∃ j : T b, MultisetBisim (f i) (g j)) ∧
        (∀ j : T b, ∃ i : T a, MultisetBisim (f i) (g j)) := by
  rw [IterMultiset.sup_def, IterMultiset.sup_def, multisetBisim_ofWType_iff,
    PaperLib.WType.bisim_mk_iff]
  rfl

/-- `Type`-valued mere-existential characterization of `MultisetBisim (sup a f) (sup b g)`. -/
noncomputable def pliftMultisetBisimSupEquiv {U : Type u} {T : U → Type v}
    (a b : U) (f : T a → IterMultiset U T) (g : T b → IterMultiset U T) :
    PLift (MultisetBisim (IterMultiset.sup a f) (IterMultiset.sup b g)) ≃
      (∀ i : T a, MereExists fun j : T b ↦ PLift (MultisetBisim (f i) (g j))) ×
        (∀ j : T b, MereExists fun i : T a ↦ PLift (MultisetBisim (f i) (g j))) where
  toFun h :=
    let ⟨h₁, h₂⟩ := (multisetBisim_sup_iff a b f g).mp h.down
    (fun i ↦ MereExists.ofExists (let ⟨j, hij⟩ := h₁ i; ⟨j, ⟨⟨hij⟩⟩⟩),
      fun j ↦ MereExists.ofExists (let ⟨i, hij⟩ := h₂ j; ⟨i, ⟨⟨hij⟩⟩⟩))
  invFun p :=
    ⟨(multisetBisim_sup_iff a b f g).mpr
      ⟨fun i ↦ let ⟨j, ⟨⟨hij⟩⟩⟩ := (p.1 i).exists; ⟨j, hij⟩,
        fun j ↦ let ⟨i, ⟨⟨hij⟩⟩⟩ := (p.2 j).exists; ⟨i, hij⟩⟩⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Canonical projection from `IterMultiset U T` to `Quotient (PaperLib.WType.bisimSetoid T)`
descending along tree isomorphisms. -/
def iterMultisetToWTypeBisimQuot {U : Type u} {T : U → Type v} :
    IterMultiset U T → Quotient (PaperLib.WType.bisimSetoid T) :=
  Quotient.lift (Quotient.mk (PaperLib.WType.bisimSetoid T)) fun _ _ h ↦
    let ⟨p⟩ := PaperLib.WType.isoSetoid_rel_iff.mp h
    Quotient.sound p.bisim

@[simp, grind =]
theorem iterMultisetToWTypeBisimQuot_ofWType {U : Type u} {T : U → Type v} (w : WType T) :
    iterMultisetToWTypeBisimQuot (IterMultiset.ofWType w) =
      Quotient.mk (PaperLib.WType.bisimSetoid T) w :=
  rfl

private lemma iterMultisetToWTypeBisimQuot_sound {U : Type u} {T : U → Type v}
    {x y : IterMultiset U T} (h : (multisetBisimSetoid U T).r x y) :
    iterMultisetToWTypeBisimQuot x = iterMultisetToWTypeBisimQuot y :=
  Quotient.inductionOn₂ x y
    (fun w₁ w₂ (hxy : MultisetBisim (IterMultiset.ofWType w₁) (IterMultiset.ofWType w₂)) ↦
      Quotient.sound ((multisetBisim_ofWType_iff w₁ w₂).mp hxy))
    h

/-- Canonical equivalence between the multiset bisimulation quotient
`Quotient (multisetBisimSetoid U T)` (`M / ≈`) and `Quotient (PaperLib.WType.bisimSetoid T)`. -/
def quotientMultisetBisimEquivWTypeQuotient (U : Type u) (T : U → Type v) :
    Quotient (multisetBisimSetoid U T) ≃ Quotient (PaperLib.WType.bisimSetoid T) where
  toFun := Quotient.lift iterMultisetToWTypeBisimQuot
    (fun _ _ h ↦ by exact iterMultisetToWTypeBisimQuot_sound h)
  invFun := Quotient.lift
    (fun w ↦ Quotient.mk (multisetBisimSetoid U T) (IterMultiset.ofWType w))
    (fun w₁ w₂ h ↦ Quotient.sound ((multisetBisim_ofWType_iff w₁ w₂).mpr h))
  left_inv := Quotient.ind (Quotient.ind fun _ ↦ rfl)
  right_inv := Quotient.ind fun _ ↦ rfl

@[simp, grind =]
theorem quotientMultisetBisimEquivWTypeQuotient_mk_ofWType {U : Type u} {T : U → Type v}
    (w : WType T) :
    quotientMultisetBisimEquivWTypeQuotient U T
        (Quotient.mk (multisetBisimSetoid U T) (IterMultiset.ofWType w)) =
      Quotient.mk (PaperLib.WType.bisimSetoid T) w :=
  rfl

@[simp, grind =]
theorem quotientMultisetBisimEquivWTypeQuotient_symm_mk {U : Type u} {T : U → Type v}
    (w : WType T) :
    (quotientMultisetBisimEquivWTypeQuotient U T).symm
        (Quotient.mk (PaperLib.WType.bisimSetoid T) w) =
      Quotient.mk (multisetBisimSetoid U T) (IterMultiset.ofWType w) :=
  rfl

/-! ### 2. Iterative image `iterativeImage : M → V` -/

/-- Recursive realization on `WType T` of the iterative-image map sending each tree to its
hereditarily deduplicated iterative set. -/
noncomputable def wtypeIterativeImage {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    WType T → IterSet U T
  | ⟨a, f⟩ => imageSet a (fun i ↦ wtypeIterativeImage (f i))

@[simp, grind =]
theorem wtypeIterativeImage_mk {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : U) (f : T a → WType T) :
    wtypeIterativeImage (WType.mk a f) = imageSet a (fun i ↦ wtypeIterativeImage (f i)) :=
  rfl

/-- Bisimilar `W`-trees have equal `wtypeIterativeImage` in `IterSet U T`. -/
theorem wtypeIterativeImage_eq_of_bisim {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {w₁ w₂ : WType T} (h : PaperLib.WType.Bisim w₁ w₂) :
    wtypeIterativeImage w₁ = wtypeIterativeImage w₂ := by
  induction w₁ generalizing w₂ with
  | mk a f ih =>
    rcases w₂ with ⟨b, g⟩
    obtain ⟨h₁, h₂⟩ := (PaperLib.WType.bisim_mk_iff a f b g).mp h
    ext z
    simp only [wtypeIterativeImage_mk, mem_imageSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hij⟩ := h₁ i
      exact ⟨j, (ih i hij).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hij⟩ := h₂ j
      exact ⟨i, ih i hij⟩

/-- The iterative-image map `iterativeImage : IterMultiset U T → IterSet U T` turning any iterative
multiset into an iterative set by hereditarily collapsing duplicate elements. -/
noncomputable def iterativeImage {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    IterMultiset U T → IterSet U T :=
  Quotient.lift wtypeIterativeImage fun _ _ h ↦
    let ⟨p⟩ := PaperLib.WType.isoSetoid_rel_iff.mp h
    wtypeIterativeImage_eq_of_bisim p.bisim

@[simp, grind =]
theorem iterativeImage_ofWType {U : Type u} {T : U → Type v} [IsTypeUniverse U T] (w : WType T) :
    iterativeImage (IterMultiset.ofWType w) = wtypeIterativeImage w :=
  rfl

/-- Recursive `IterMultiset.sup` formula
`iterativeImage (sup a f) = imageSet a (iterativeImage ∘ f)`. -/
@[simp, grind =]
theorem iterativeImage_sup {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : U) (f : T a → IterMultiset U T) :
    iterativeImage (IterMultiset.sup a f) = imageSet a (fun i ↦ iterativeImage (f i)) := by
  rw [IterMultiset.sup_def, iterativeImage_ofWType, wtypeIterativeImage_mk]
  congr
  funext i
  rw [← iterativeImage_ofWType, IterMultiset.ofWType_out]

/-- `iterativeImage` identifies bisimilar iterative multisets. -/
theorem iterativeImage_eq_of_multisetBisim {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {x y : IterMultiset U T} (h : MultisetBisim x y) :
    iterativeImage x = iterativeImage y :=
  Quotient.inductionOn₂ x y
    (fun w₁ w₂ (hxy : MultisetBisim (IterMultiset.ofWType w₁) (IterMultiset.ofWType w₂)) ↦
      wtypeIterativeImage_eq_of_bisim ((multisetBisim_ofWType_iff w₁ w₂).mp hxy))
    h

/-- When `f : T a ↪ IterSet U T` is already an embedding, `imageSet a f` agrees with
`IterSet.sup a f`. -/
@[simp, grind =]
theorem imageSet_coe_emb {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : U) (f : T a ↪ IterSet U T) :
    imageSet a f = IterSet.sup a f := by
  ext z
  simp

/-- `iterativeImage : IterMultiset U T → IterSet U T` retracts the subtype inclusion
`IterSet.val : IterSet U T → IterMultiset U T`. -/
@[simp, grind =]
theorem iterativeImage_val {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterSet U T) : iterativeImage x.val = x := by
  refine IterSet.wellFounded_mem.induction
    (C := fun z ↦ iterativeImage z.val = z) x fun z ih ↦ ?_
  conv_lhs => rw [← z.sup_indexCode_elemEmb]
  rw [IterSet.val_sup, iterativeImage_sup]
  have hch : (fun i : T z.indexCode ↦ iterativeImage (z.elemEmb i).val) = z.elemEmb := by
    funext i
    exact ih (z.elemEmb i) ((IterSet.mem_iff_exists_elemEmb _ z).mpr ⟨i, rfl⟩)
  rw [hch, imageSet_coe_emb, z.sup_indexCode_elemEmb]

/-- The singleton multiset `{∅} = sup (unitCode U T) (fun _ ↦ emptyMultiset U T)`. -/
noncomputable def singletonEmptyMultiset (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    IterMultiset U T :=
  IterMultiset.sup (unitCode U T) (Function.const _ (emptyMultiset U T))

/-- Definitional unfolding of `singletonEmptyMultiset`. -/
theorem singletonEmptyMultiset_def (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    singletonEmptyMultiset U T =
      IterMultiset.sup (unitCode U T) (Function.const _ (emptyMultiset U T)) :=
  rfl

/-- The duplicate multiset `{∅, ∅}` is bisimilar to `{∅}` in `IterMultiset U T`. -/
theorem multisetBisim_doubleEmpty_singletonEmpty {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] :
    MultisetBisim (doubleEmptyMultiset U T)
      (IterMultiset.sup (unitCode U T) fun _ ↦ emptyMultiset U T) := by
  rw [doubleEmptyMultiset_def, multisetBisim_sup_iff]
  exact ⟨fun _ ↦ ⟨default, MultisetBisim.refl _⟩,
    fun _ ↦ ⟨(twoEquiv U T).symm false, MultisetBisim.refl _⟩⟩

/-- `{∅, ∅}` and `{∅}` are distinct elements of `IterMultiset U T`. -/
theorem doubleEmptyMultiset_ne_singletonEmpty {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] :
    doubleEmptyMultiset U T ≠
      IterMultiset.sup (unitCode U T) fun _ ↦ emptyMultiset U T := by
  intro h
  rw [doubleEmptyMultiset_def, IterMultiset.sup_eq_iff] at h
  obtain ⟨α, _⟩ := h
  have hsub : Subsingleton Bool :=
    @Equiv.subsingleton _ _ ((twoEquiv U T).symm.trans α) inferInstance
  exact Bool.false_ne_true (@Subsingleton.elim Bool hsub false true)

/-- `iterativeImage` collapses `{∅, ∅}` and `{∅}` to the same iterative set in `IterSet U T`. -/
theorem iterativeImage_doubleEmpty_eq {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    iterativeImage (doubleEmptyMultiset U T) =
      iterativeImage (IterMultiset.sup (unitCode U T) fun _ ↦ emptyMultiset U T) :=
  iterativeImage_eq_of_multisetBisim multisetBisim_doubleEmpty_singletonEmpty

/-! ### 3. Equivalence with the bisimulation quotient (`V ≃ M / ≈`) -/

/-- Every iterative multiset `x` is bisimilar to the underlying multiset `(iterativeImage x).val`
of its iterative image. -/
theorem multisetBisim_iterativeImage {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterMultiset U T) :
    MultisetBisim x (iterativeImage x).val := by
  refine IterMultiset.inductionOn
    (P := fun x ↦ MultisetBisim x (iterativeImage x).val) (fun a f ih ↦ ?_) x
  set y : IterSet U T := iterativeImage (IterMultiset.sup a f) with hy_def
  have hy_img : y = imageSet a (fun i ↦ iterativeImage (f i)) :=
    hy_def.trans (iterativeImage_sup a f)
  have hy_val : y.val = IterMultiset.sup y.indexCode (fun j ↦ (y.elemEmb j).val) := by
    rw [← IterSet.val_sup, y.sup_indexCode_elemEmb]
  rw [hy_val, multisetBisim_sup_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hmem : iterativeImage (f i) ∈ y := by
      rw [hy_img]
      exact mem_imageSet_self a (fun k ↦ iterativeImage (f k)) i
    obtain ⟨j, hj⟩ := (IterSet.mem_iff_exists_elemEmb _ y).mp hmem
    exact ⟨j, hj ▸ ih i⟩
  · have hmem : y.elemEmb j ∈ imageSet a (fun k ↦ iterativeImage (f k)) := by
      rw [← hy_img]
      exact (IterSet.mem_iff_exists_elemEmb _ y).mpr ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := mem_imageSet_iff.mp hmem
    exact ⟨i, hi ▸ ih i⟩

/-- Between iterative sets, bisimulation implies the existence of a multiset equality
`MultisetEq x y`. -/
theorem nonempty_multisetEq_of_bisim {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (hx : IsIterSet x) (hy : IsIterSet y) (h : MultisetBisim x y) :
    Nonempty (MultisetEq x y) :=
  PaperLib.WType.IsExtensional.nonempty_iso_of_bisim hx hy h

/-- Bisimilar iterative sets are equal in `IterMultiset U T`. -/
theorem eq_of_multisetBisim_of_isIterSet {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (hx : IsIterSet x) (hy : IsIterSet y) (h : MultisetBisim x y) :
    x = y :=
  nonempty_multisetEq_iff_eq.mp (nonempty_multisetEq_of_bisim hx hy h)

/-- For iterative sets `x, y`, `PLift (MultisetBisim x y)` is canonically equivalent to the
multiset identity space `MultisetEq x y`. -/
noncomputable def pliftMultisetBisimEquivMultisetEq {U : Type u} {T : U → Type v}
    {x y : IterMultiset U T} (hx : IsIterSet x) (hy : IsIterSet y) :
    PLift (MultisetBisim x y) ≃ MultisetEq x y :=
  PaperLib.WType.IsExtensional.pliftBisimEquivIso hx hy

@[simp, grind =]
theorem pliftMultisetBisimEquivMultisetEq_symm_apply {U : Type u} {T : U → Type v}
    {x y : IterMultiset U T} (hx : IsIterSet x) (hy : IsIterSet y) (p : MultisetEq x y) :
    (pliftMultisetBisimEquivMultisetEq hx hy).symm p = PLift.up p.multisetBisim :=
  rfl

@[simp, grind =]
theorem multisetBisim_val_iff {U : Type u} {T : U → Type v} {x y : IterSet U T} :
    MultisetBisim x.val y.val ↔ x = y :=
  ⟨fun h ↦ IterSet.val_inj.mp (eq_of_multisetBisim_of_isIterSet x.isIterSet_val y.isIterSet_val h),
    fun h ↦ h ▸ MultisetBisim.refl x.val⟩

/-- The subtype `IterSet U T` (`V`) of iterative sets is canonically equivalent to the bisimulation
quotient `Quotient (multisetBisimSetoid U T)` (`M / ≈`). -/
noncomputable def iterSetEquivQuotientBisim (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    IterSet U T ≃ Quotient (multisetBisimSetoid U T) where
  toFun x := Quotient.mk (multisetBisimSetoid U T) x.val
  invFun := Quotient.lift iterativeImage fun _ _ h ↦ iterativeImage_eq_of_multisetBisim h
  left_inv := iterativeImage_val
  right_inv := Quotient.ind fun x ↦ Quotient.sound (multisetBisim_iterativeImage x).symm

@[simp, grind =]
theorem iterSetEquivQuotientBisim_apply {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterSet U T) :
    iterSetEquivQuotientBisim U T x = Quotient.mk (multisetBisimSetoid U T) x.val :=
  rfl

@[simp, grind =]
theorem iterSetEquivQuotientBisim_symm_mk {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterMultiset U T) :
    (iterSetEquivQuotientBisim U T).symm (Quotient.mk (multisetBisimSetoid U T) x) =
      iterativeImage x :=
  rfl

/-- Canonical equivalence between `IterSet U T` and the `W`-tree bisimulation quotient
`Quotient (PaperLib.WType.bisimSetoid T)`. -/
noncomputable def iterSetEquivWTypeQuotientBisim (U : Type u) (T : U → Type v)
    [IsTypeUniverse U T] :
    IterSet U T ≃ Quotient (PaperLib.WType.bisimSetoid T) :=
  (iterSetEquivQuotientBisim U T).trans (quotientMultisetBisimEquivWTypeQuotient U T)

@[simp, grind =]
theorem iterSetEquivWTypeQuotientBisim_symm_mk {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (w : WType T) :
    (iterSetEquivWTypeQuotientBisim U T).symm (Quotient.mk (PaperLib.WType.bisimSetoid T) w) =
      wtypeIterativeImage w :=
  rfl

/-- Forward evaluation of `iterSetEquivWTypeQuotientBisim` in terms of `Quotient.out x.val`. -/
theorem iterSetEquivWTypeQuotientBisim_apply {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterSet U T) :
    iterSetEquivWTypeQuotientBisim U T x =
      Quotient.mk (PaperLib.WType.bisimSetoid T) (Quotient.out x.val) := by
  change quotientMultisetBisimEquivWTypeQuotient U T
      (Quotient.mk (multisetBisimSetoid U T) x.val) =
    Quotient.mk (PaperLib.WType.bisimSetoid T) (Quotient.out x.val)
  conv_lhs => rw [← IterMultiset.ofWType_out x.val]
  rfl

/-! ### 4. Canonical `ZFSet.{u}` relational isomorphism and `(ℕ, Fin)` hereditarily finite sets -/

section ZFCRealization

/-- Canonical equivalence between `IterSet (Type u) id` and `ZFSet.{u}` obtained by composing
`iterSetEquivWTypeQuotientBisim` with `PaperLib.WType.quotientBisimEquivZFSet`. -/
noncomputable def iterSetTypeEquivZFSet :
    IterSet (Type u) (id : Type u → Type u) ≃ ZFSet.{u} :=
  (iterSetEquivWTypeQuotientBisim (Type u) (id : Type u → Type u)).trans
    PaperLib.WType.quotientBisimEquivZFSet

@[simp, grind =]
theorem iterSetTypeEquivZFSet_wtypeIterativeImage (w : WType (id : Type u → Type u)) :
    iterSetTypeEquivZFSet (wtypeIterativeImage w) = ZFSet.mk (PaperLib.WType.equivPSet w) := by
  change PaperLib.WType.quotientBisimEquivZFSet
    (iterSetEquivWTypeQuotientBisim (Type u) (id : Type u → Type u)
      ((iterSetEquivWTypeQuotientBisim (Type u) (id : Type u → Type u)).symm
        (Quotient.mk (PaperLib.WType.bisimSetoid (id : Type u → Type u)) w))) =
    ZFSet.mk (PaperLib.WType.equivPSet w)
  rw [(iterSetEquivWTypeQuotientBisim (Type u) (id : Type u → Type u)).apply_symm_apply]
  exact PaperLib.WType.quotientBisimEquivZFSet_mk w

@[simp, grind =]
theorem iterSetTypeEquivZFSet_symm_mk (p : PSet.{u}) :
    iterSetTypeEquivZFSet.symm (ZFSet.mk p) =
      wtypeIterativeImage (PaperLib.WType.equivPSet.symm p) :=
  rfl

private lemma wtypeIterativeImage_out_val {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterSet U T) : wtypeIterativeImage (Quotient.out x.val) = x := by
  rw [← iterativeImage_ofWType, IterMultiset.ofWType_out, iterativeImage_val]

/-- `iterSetTypeEquivZFSet` preserves and reflects set membership `(· ∈ ·)`. -/
@[simp, grind =]
theorem mem_iterSetTypeEquivZFSet_iff
    {x y : IterSet (Type u) (id : Type u → Type u)} :
    iterSetTypeEquivZFSet x ∈ iterSetTypeEquivZFSet y ↔ x ∈ y := by
  rw [← wtypeIterativeImage_out_val x, ← wtypeIterativeImage_out_val y]
  generalize Quotient.out x.val = wx
  generalize Quotient.out y.val = wy
  rcases wy with ⟨α, g⟩
  rw [iterSetTypeEquivZFSet_wtypeIterativeImage, iterSetTypeEquivZFSet_wtypeIterativeImage,
    ZFSet.mk_mem_iff, PaperLib.WType.equivPSet_mk, PSet.mem_def, wtypeIterativeImage_mk,
    mem_imageSet_iff]
  refine exists_congr fun i ↦ ?_
  rw [PSet.Equiv.comm, ← ZFSet.eq, ← iterSetTypeEquivZFSet_wtypeIterativeImage,
    ← iterSetTypeEquivZFSet_wtypeIterativeImage]
  exact iterSetTypeEquivZFSet.injective.eq_iff

/-- **Canonical Relational Isomorphism with `ZFSet.{u}`:** Gylterud's HIT-free cumulative hierarchy
`(IterSet (Type u) id, ∈)` over `(Type u, id)` is canonically isomorphic as an `∈`-structure to
`(ZFSet.{u}, ∈)`. -/
noncomputable def iterSetTypeRelIsoZFSet :
    ((· ∈ ·) : IterSet (Type u) (id : Type u → Type u) →
      IterSet (Type u) (id : Type u → Type u) → Prop) ≃r
    ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) where
  toEquiv := iterSetTypeEquivZFSet
  map_rel_iff' := mem_iterSetTypeEquivZFSet_iff

@[simp, grind =]
theorem iterSetTypeRelIsoZFSet_apply (x : IterSet (Type u) (id : Type u → Type u)) :
    iterSetTypeRelIsoZFSet x = iterSetTypeEquivZFSet x :=
  rfl

@[simp, grind =]
theorem iterSetTypeRelIsoZFSet_symm_apply (z : ZFSet.{u}) :
    iterSetTypeRelIsoZFSet.symm z = iterSetTypeEquivZFSet.symm z :=
  rfl

end ZFCRealization

section HereditarilyFiniteRealization

/-- `IterMultiset ℕ Fin` is countable because `WType Fin` is `Encodable`. -/
instance instCountableIterMultisetFin : Countable (IterMultiset ℕ Fin) :=
  IterMultiset.surjective_ofWType.countable

/-- `IterSet ℕ Fin` is countable as a subtype of `IterMultiset ℕ Fin`. -/
instance instCountableIterSetFin : Countable (IterSet ℕ Fin) :=
  IterSet.val_injective.countable

/-- Every element collection `ElemSub (IterSet ℕ Fin) x` over the hereditarily finite universe
`(ℕ, Fin)` is finite. -/
instance instFiniteElemSubIterSetFin (x : IterSet ℕ Fin) :
    Finite (ElemSub (IterSet ℕ Fin) x) :=
  Finite.of_equiv (Fin x.indexCode) x.elemSubEquivDecode

/-- Explicit theorem form of finiteness of `ElemSub (IterSet ℕ Fin) x` for every
`x : IterSet ℕ Fin`. -/
theorem finite_elemSub_iterSet_fin (x : IterSet ℕ Fin) :
    Finite (ElemSub (IterSet ℕ Fin) x) :=
  inferInstance

/-- Canonical signature inclusion `WType Fin → WType (id : Type 0 → Type 0)` viewing each arity
`n : ℕ` as the small type `Fin n : Type 0`. -/
def wtypeFinToType : WType Fin → WType (id : Type 0 → Type 0) :=
  PaperLib.WType.map (fun n : ℕ ↦ (Fin n : Type 0)) (fun _ ↦ id)

@[simp, grind =]
theorem wtypeFinToType_mk (n : ℕ) (f : Fin n → WType Fin) :
    wtypeFinToType (WType.mk n f) = WType.mk (Fin n) (fun i ↦ wtypeFinToType (f i)) :=
  rfl

/-- `wtypeFinToType` preserves and reflects `PaperLib.WType.Bisim` exactly. -/
@[simp, grind =]
theorem bisim_wtypeFinToType_iff {w₁ w₂ : WType Fin} :
    PaperLib.WType.Bisim (wtypeFinToType w₁) (wtypeFinToType w₂) ↔
      PaperLib.WType.Bisim w₁ w₂ := by
  induction w₁ generalizing w₂ with
  | mk m f ih =>
    rcases w₂ with ⟨n, g⟩
    simp only [wtypeFinToType_mk, PaperLib.WType.bisim_mk_iff]
    exact and_congr (forall_congr' fun i ↦ exists_congr fun j ↦ ih i)
      (forall_congr' fun j ↦ exists_congr fun i ↦ ih i)

/-- Embedding of `WType Fin / Bisim` into `WType (id : Type 0 → Type 0) / Bisim`. -/
def wtypeFinBisimQuotEmb :
    Quotient (PaperLib.WType.bisimSetoid Fin) ↪
      Quotient (PaperLib.WType.bisimSetoid (id : Type 0 → Type 0)) where
  toFun := Quotient.map wtypeFinToType fun _ _ h ↦ bisim_wtypeFinToType_iff.mpr h
  inj' := Quotient.ind₂ fun _ _ h ↦
    Quotient.sound (bisim_wtypeFinToType_iff.mp (Quotient.exact h))

/-- Canonical embedding of hereditarily finite iterative sets `IterSet ℕ Fin` into
`IterSet (Type 0) id`. -/
noncomputable def iterSetFinToType :
    IterSet ℕ Fin ↪ IterSet (Type 0) (id : Type 0 → Type 0) :=
  (iterSetEquivWTypeQuotientBisim ℕ Fin).toEmbedding.trans <|
    wtypeFinBisimQuotEmb.trans
      (iterSetEquivWTypeQuotientBisim (Type 0) (id : Type 0 → Type 0)).symm.toEmbedding

@[simp, grind =]
theorem iterSetFinToType_wtypeIterativeImage (w : WType Fin) :
    iterSetFinToType (wtypeIterativeImage w) = wtypeIterativeImage (wtypeFinToType w) := by
  change (iterSetEquivWTypeQuotientBisim (Type 0) (id : Type 0 → Type 0)).symm
    (wtypeFinBisimQuotEmb
      (iterSetEquivWTypeQuotientBisim ℕ Fin
        ((iterSetEquivWTypeQuotientBisim ℕ Fin).symm
          (Quotient.mk (PaperLib.WType.bisimSetoid Fin) w)))) =
    wtypeIterativeImage (wtypeFinToType w)
  rw [(iterSetEquivWTypeQuotientBisim ℕ Fin).apply_symm_apply]
  rfl

/-- `iterSetFinToType` preserves and reflects set membership `(· ∈ ·)`. -/
@[simp, grind =]
theorem mem_iterSetFinToType_iff {x y : IterSet ℕ Fin} :
    iterSetFinToType x ∈ iterSetFinToType y ↔ x ∈ y := by
  rw [← wtypeIterativeImage_out_val x, ← wtypeIterativeImage_out_val y]
  generalize Quotient.out x.val = wx
  generalize Quotient.out y.val = wy
  rcases wy with ⟨n, g⟩
  rw [iterSetFinToType_wtypeIterativeImage, iterSetFinToType_wtypeIterativeImage,
    wtypeFinToType_mk, wtypeIterativeImage_mk, wtypeIterativeImage_mk, mem_imageSet_iff,
    mem_imageSet_iff]
  refine exists_congr fun i ↦ ?_
  rw [← iterSetFinToType_wtypeIterativeImage, ← iterSetFinToType_wtypeIterativeImage]
  exact iterSetFinToType.injective.eq_iff

/-- Canonical embedding of hereditarily finite iterative sets `IterSet ℕ Fin` (`V_ω`) into
`ZFSet.{0}`. -/
noncomputable def iterSetFinToZFSet : IterSet ℕ Fin ↪ ZFSet.{0} :=
  iterSetFinToType.trans iterSetTypeEquivZFSet.toEmbedding

/-- Unfolding formula for `iterSetFinToZFSet` via `iterSetFinToType` and
`iterSetTypeEquivZFSet`. -/
theorem iterSetFinToZFSet_apply (x : IterSet ℕ Fin) :
    iterSetFinToZFSet x = iterSetTypeEquivZFSet (iterSetFinToType x) :=
  rfl

/-- `iterSetFinToZFSet` preserves and reflects set membership `(· ∈ ·)`. -/
@[simp, grind =]
theorem mem_iterSetFinToZFSet_iff {x y : IterSet ℕ Fin} :
    iterSetFinToZFSet x ∈ iterSetFinToZFSet y ↔ x ∈ y := by
  rw [iterSetFinToZFSet_apply, iterSetFinToZFSet_apply, mem_iterSetTypeEquivZFSet_iff,
    mem_iterSetFinToType_iff]

end HereditarilyFiniteRealization

end Papers.arxiv_1612_05468

end
