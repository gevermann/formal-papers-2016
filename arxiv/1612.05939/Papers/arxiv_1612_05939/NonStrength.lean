module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetsuya Sato, "The Giry Monad is not Strong
   for the Canonical Symmetric Monoidal Closed Structure on Meas", arXiv:1612.05939,
   https://arxiv.org/abs/1612.05939, DOI: https://doi.org/10.1016/j.jpaa.2017.11.004. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Papers.arxiv_1612_05939.StrengthUniqueness

/-!
# Non-Strength of the Giry Monad for the Canonical Closed Structure on `MeasCat`

This module formalizes Sections 4 and 5 of Tetsuya Sato's paper showing that neither the
probability Giry monad $\mathcal{G}$ nor its subprobability variant $\mathcal{G}_{\mathrm{sub}}$
admits a tensorial strength with respect to the canonical symmetric monoidal closed structure
$(\otimes, 1, \multimap)$ on `MeasCat`, under standard Lean axioms.

## Main Declarations

- `Papers.arxiv_1612_05939.giryProbStrengthCandidate`,
  `Papers.arxiv_1612_05939.giryProbStrengthCandidate_of_leftStrength`,
  `Papers.arxiv_1612_05939.measurable_giryProbStrengthCandidate_of_leftStrength`: derivation of
  the unique candidate closed strength $G_{X,Y}(f) = \mathcal{G}(f)$ from any left tensorial
  strength on `giryProbMonad` and its forced measurability.
- `Papers.arxiv_1612_05939.giryProbStrengthCandidate_preimage_cylinder`,
  `Papers.arxiv_1612_05939.homEvalCylinder_eq_preimage_giryProbStrengthCandidate`: inverse-image
  formulas along $G_{X,Y}$ on evaluation cylinders.
- `Papers.arxiv_1612_05939.countableEvalCylinder`,
  `Papers.arxiv_1612_05939.countableEvalMeasurableSpace`,
  `Papers.arxiv_1612_05939.homMeasurableSpace_le_countableEvalMeasurableSpace`: the
  $\sigma$-algebra $\Omega_{X,Y}$ of subsets determined by countable injective evaluation sequences
  and Lemma 3 showing $\Sigma_{X \multimap Y} \le \Omega_{X,Y}$ for infinite measurable spaces $X$.
- `Papers.arxiv_1612_05939.seqPointUpdate`,
  `Papers.arxiv_1612_05939.not_measurableSet_countableEval_giry_preimage_singleton_zero`,
  `Papers.arxiv_1612_05939.not_measurableSet_hom_giry_preimage_singleton_zero`,
  `Papers.arxiv_1612_05939.not_measurable_giryProbStrengthCandidate_real`,
  `Papers.arxiv_1612_05939.uniformUnitIntervalProb`,
  `Papers.arxiv_1612_05939.not_measurable_giryProbStrengthCandidate_real_witness`: Theorem 2
  counterexample on $\mathbb{R}$ showing that $G_{\mathbb{R},\mathbb{R}}$ is not measurable.
- `Papers.arxiv_1612_05939.giryProb_not_leftStrong`,
  `Papers.arxiv_1612_05939.giryProb_not_rightStrong`,
  `Papers.arxiv_1612_05939.giryProb_not_leftStrong_univ`,
  `Papers.arxiv_1612_05939.giryProb_not_rightStrong_univ`,
  `Papers.arxiv_1612_05939.girySubprob_not_leftStrong`,
  `Papers.arxiv_1612_05939.girySubprob_not_rightStrong`,
  `Papers.arxiv_1612_05939.girySubprob_not_leftStrong_univ`,
  `Papers.arxiv_1612_05939.girySubprob_not_rightStrong_univ`: Theorem 1 non-strength results for
  both `giryProbMonad` and `girySubprobMonad`.
- `Papers.arxiv_1612_05939.canonicalToCartesianProduct`,
  `Papers.arxiv_1612_05939.measurable_canonical_to_cartesian_giryStrength`,
  `Papers.arxiv_1612_05939.strict_intermediate_tensor_of_giry_strong`,
  `Papers.arxiv_1612_05939.strict_intermediate_tensor_sandwich_of_giry_strong`: Section 5 remarks
  contrasting the cartesian codomain $\mathcal{G}(X \times Y)$ with $\mathcal{G}(X \otimes Y)$ and
  establishing the strict $\sigma$-algebra sandwich for any hypothetical intermediate normal-form
  monoidal structure making $\mathcal{G}$ strong.
-/

@[expose] public section

namespace Papers.arxiv_1612_05939

open CategoryTheory MeasureTheory MonoidalCategory
open scoped MonoidalCategory BraidedCategory ENNReal NNReal
open scoped Papers.arxiv_1612_05939

universe u

noncomputable section

/-! ### Candidate Closed Strength and Cylinder Preimages (`all.tex:303-337`) -/

/-- Candidate closed strength map
$G_{X,Y} : (X \multimap Y) \to (\mathcal{G}X \multimap \mathcal{G}Y)$
sending a measurable morphism $f : X \to Y$ to its functorial pushforward $\mathcal{G}(f)$
(Section 4 of `arXiv:1612.05939`). -/
def giryProbStrengthCandidate (X Y : MeasCat.{u}) :
    measIHomObj X Y → measIHomObj (giryProbMonad.obj X) (giryProbMonad.obj Y) :=
  fun f ↦ giryProbMonad.map f

@[simp, grind =]
theorem giryProbStrengthCandidate_apply (X Y : MeasCat.{u}) (f : measIHomObj X Y) :
    giryProbStrengthCandidate X Y f = giryProbMonad.map f :=
  rfl

/-- Any left tensorial strength `st` on `giryProbMonad` for the canonical symmetric monoidal
closed structure on `MeasCat.{u}` induces the closed strength candidate
$G_{X,Y} = \lceil \mathcal{G}(\mathrm{ev}_{X,Y}) \circ
\mathrm{st}^{\mathcal{G}}_{X \multimap Y, X} \rceil$
mapping $f \mapsto \mathcal{G}(f)$ (`all.tex:305-319`). -/
theorem giryProbStrengthCandidate_of_leftStrength (st : giryProbMonad.{u}.LeftStrength)
    (X Y : MeasCat.{u}) :
    (MonoidalClosed.curry
      ((β_ (giryProbMonad.obj X) ((ihom X).obj Y)).hom ≫
        st.app ((ihom X).obj Y) X ≫
        giryProbMonad.map (measEvalSwap X Y))).1 =
      giryProbStrengthCandidate X Y := by
  funext f
  refine Subtype.ext <| funext fun μ : ProbabilityMeasure X ↦ ?_
  refine ProbabilityMeasure.toMeasure_injective ?_
  have hgraph : @Measurable X (measTensorObj ((ihom X).obj Y) X) _ _ (graphLeft f) :=
    measurable_graphLeft_separatelyMeasurableSpace (X := (ihom X).obj Y) (Y := X) f
  have hcurry :
      ((MonoidalClosed.curry
          ((β_ (giryProbMonad.obj X) ((ihom X).obj Y)).hom ≫
            st.app ((ihom X).obj Y) X ≫
            giryProbMonad.map (measEvalSwap X Y))).1 f).1 μ =
        (μ.map (Ω' := measTensorObj ((ihom X).obj Y) X) (graphLeft f)).map
          (measEvalSwap X Y).1 := by
    change (giryProbMonad.map (measEvalSwap X Y)).1
      ((st.app ((ihom X).obj Y) X).1
        ((β_ (giryProbMonad.obj X) ((ihom X).obj Y)).hom.1 (μ, f))) = _
    rw [meas_braiding_hom_apply, giryProb_leftStrength_apply st ((ihom X).obj Y) X f μ]
    rfl
  have hmap_graph :
      ((μ.map (Ω' := measTensorObj ((ihom X).obj Y) X) (graphLeft f) :
        ProbabilityMeasure (measTensorObj ((ihom X).obj Y) X)) :
        Measure (measTensorObj ((ihom X).obj Y) X)) =
      @Measure.map X (measTensorObj ((ihom X).obj Y) X) _ (measTensorObj ((ihom X).obj Y) X).str
        (graphLeft f) (μ : Measure X) :=
    ProbabilityMeasure.toMeasure_map μ
  rw [hcurry, giryProbStrengthCandidate_apply X Y f, ProbabilityMeasure.toMeasure_map, hmap_graph,
    Measure.map_map (measEvalSwap X Y).2 hgraph]
  have hcomp : ((measEvalSwap X Y).1 ∘ graphLeft f) = f.1 := by
    funext x
    exact measEvalSwap_apply X Y (f, x)
  rw [hcomp]
  rfl

/-- If `giryProbMonad.{u}` admits a left tensorial strength with respect to the canonical symmetric
monoidal closed structure on `MeasCat.{u}`, then `giryProbStrengthCandidate X Y` is measurable
for all `X Y : MeasCat.{u}`. -/
theorem measurable_giryProbStrengthCandidate_of_leftStrength (st : giryProbMonad.{u}.LeftStrength)
    (X Y : MeasCat.{u}) :
    Measurable (giryProbStrengthCandidate X Y) := by
  rw [← giryProbStrengthCandidate_of_leftStrength st X Y]
  exact (MonoidalClosed.curry
    ((β_ (giryProbMonad.obj X) ((ihom X).obj Y)).hom ≫
      st.app ((ihom X).obj Y) X ≫
      giryProbMonad.map (measEvalSwap X Y))).2

/-- Inverse image of an evaluation cylinder along `giryProbStrengthCandidate X Y`
(`all.tex:330-332`). -/
theorem giryProbStrengthCandidate_preimage_cylinder (X Y : MeasCat.{u})
    (μ : ProbabilityMeasure X) {U : Set Y} (hU : MeasurableSet U) (A : Set ℝ≥0∞) :
    giryProbStrengthCandidate X Y ⁻¹'
        @homEvalCylinder (giryProbMonad.obj X) (giryProbMonad.obj Y) μ
          { ν : ProbabilityMeasure Y | (ν : Measure Y) U ∈ A } =
      { f : measIHomObj X Y | (μ : Measure X) (f.1 ⁻¹' U) ∈ A } := by
  ext f
  change ((μ.map f.1 : ProbabilityMeasure Y) : Measure Y) U ∈ A ↔ _
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply f.2 hU]
  rfl

/-- Every evaluation cylinder `⟪x, U⟫` in `X ⊸ Y` is the inverse image of
`⟪δ_x, ev_U⁻¹({1})⟫` along `giryProbStrengthCandidate X Y` (`all.tex:334-337`). -/
theorem homEvalCylinder_eq_preimage_giryProbStrengthCandidate (X Y : MeasCat.{u})
    (x : X) {U : Set Y} (hU : MeasurableSet U) :
    homEvalCylinder x U =
      giryProbStrengthCandidate X Y ⁻¹'
        @homEvalCylinder (giryProbMonad.obj X) (giryProbMonad.obj Y) (ProbabilityMeasure.dirac x)
          { ν : ProbabilityMeasure Y | (ν : Measure Y) U ∈ ({1} : Set ℝ≥0∞) } := by
  rw [giryProbStrengthCandidate_preimage_cylinder X Y (ProbabilityMeasure.dirac x) hU {1}]
  ext f
  change f.1 x ∈ U ↔ (ProbabilityMeasure.dirac x : Measure X) (f.1 ⁻¹' U) ∈ ({1} : Set ℝ≥0∞)
  rw [ProbabilityMeasure.toMeasure_dirac, Measure.dirac_apply' x (f.2 hU)]
  by_cases hx : x ∈ f.1 ⁻¹' U
  · simp [Set.mem_preimage.mp hx, hx]
  · simp [Set.mem_preimage.not.mp hx, hx]

/-! ### The Countable-Evaluation $\sigma$-Algebra $\Omega_{X,Y}$ (`all.tex:338-366`) -/

/-- Cylinder subset
$\langle h, V \rangle =
\{ f \in \mathbf{Meas}(X, Y) \mid \langle f(h(n)) \rangle_{n \in \mathbb{N}} \in V \}$
determined by a sequence $h : \mathbb{N} \to X$ and a target set $V \subseteq Y^{\mathbb{N}}$
(Section 4.1.1 of `arXiv:1612.05939`). -/
def countableEvalCylinder {X Y : MeasCat.{u}} (h : ℕ → X) (V : Set (ℕ → Y)) :
    Set (measIHomObj X Y) :=
  { f : measIHomObj X Y | (fun n ↦ f.1 (h n)) ∈ V }

@[simp, grind =]
theorem mem_countableEvalCylinder_iff {X Y : MeasCat.{u}} (h : ℕ → X) (V : Set (ℕ → Y))
    (f : measIHomObj X Y) :
    f ∈ countableEvalCylinder h V ↔ (fun n ↦ f.1 (h n)) ∈ V :=
  Iff.rfl

/-- The $\sigma$-algebra $\Omega_{X,Y}$ on $X \multimap Y$ consisting of subsets determined by
an injective evaluation sequence $h : \mathbb{N} \to X$ and an arbitrary subset
$V \subseteq Y^{\mathbb{N}}$ (Lemma 3 of `arXiv:1612.05939`, `all.tex:338-360`). -/
@[implicit_reducible]
def countableEvalMeasurableSpace (X Y : MeasCat.{u}) [Infinite X] :
    MeasurableSpace (measIHomObj X Y) where
  MeasurableSet' W :=
    ∃ (h : ℕ → X) (V : Set (ℕ → Y)), Function.Injective h ∧ W = countableEvalCylinder h V
  measurableSet_empty :=
    ⟨Infinite.natEmbedding X, ∅, (Infinite.natEmbedding X).injective,
      Set.ext fun _ ↦ ⟨False.elim, False.elim⟩⟩
  measurableSet_compl _ := by
    rintro ⟨h, V, hinj, rfl⟩
    refine ⟨h, Vᶜ, hinj, Set.ext fun f ↦ ?_⟩
    simp
  measurableSet_iUnion W hf := by
    choose h V hinj hW using hf
    let I : Set X := ⋃ m : ℕ, Set.range (h m)
    have hI_count : Countable I :=
      (Set.countable_iUnion fun m ↦ Set.countable_range (h m)).to_subtype
    have hR0_inf : Infinite (Set.range (h 0)) :=
      (Set.infinite_range_of_injective (hinj 0)).to_subtype
    have hI_inf : Infinite I :=
      Infinite.of_injective (Set.inclusion (Set.subset_iUnion (fun m ↦ Set.range (h m)) 0))
        (Set.inclusion_injective _)
    have hEnc : Encodable I := Encodable.ofCountable I
    have hDen : Denumerable I := @Denumerable.ofEncodableOfInfinite I hEnc hI_inf
    let k : ℕ ≃ I := (@Denumerable.eqv I hDen).symm
    let h' : ℕ → X := fun n ↦ (k n).1
    have hinj' : Function.Injective h' := Subtype.val_injective.comp k.injective
    let km : ℕ → ℕ → ℕ := fun m n ↦ k.symm ⟨h m n, Set.mem_iUnion.mpr ⟨m, n, rfl⟩⟩
    have hcomp : ∀ m n, h' (km m n) = h m n := fun m n ↦ by
      simp [h', km]
    let Wm : ℕ → Set (ℕ → Y) := fun m ↦ { y : ℕ → Y | (fun n ↦ y (km m n)) ∈ V m }
    have hWm : ∀ m, W m = countableEvalCylinder h' (Wm m) := fun m ↦ by
      rw [hW m]
      ext f
      simp [Wm, hcomp]
    refine ⟨h', ⋃ m : ℕ, Wm m, hinj', Set.ext fun f ↦ ?_⟩
    simp [hWm]

@[simp]
theorem measurableSet_countableEvalMeasurableSpace_iff (X Y : MeasCat.{u}) [Infinite X]
    {W : Set (measIHomObj X Y)} :
    MeasurableSet[countableEvalMeasurableSpace X Y] W ↔
      ∃ (h : ℕ → X) (V : Set (ℕ → Y)), Function.Injective h ∧ W = countableEvalCylinder h V :=
  Iff.rfl

/-- Lemma 3 of `arXiv:1612.05939` (`all.tex:345-364`): for any measurable spaces $X$ and $Y$ with
$X$ infinite, the countable-evaluation $\sigma$-algebra $\Omega_{X,Y}$ is finer than the internal
Hom $\sigma$-algebra $\Sigma_{X \multimap Y}$. -/
theorem homMeasurableSpace_le_countableEvalMeasurableSpace (X Y : MeasCat.{u}) [Infinite X] :
    homMeasurableSpace X Y ≤ countableEvalMeasurableSpace X Y := by
  refine iSup_le fun x S hS ↦ ?_
  rcases hS with ⟨U, _, rfl⟩
  let e : ℕ ↪ X := Infinite.natEmbedding X
  have hex : ∃ h : ℕ → X, Function.Injective h ∧ h 0 = x := by
    by_cases hx : x ∈ Set.range e
    · obtain ⟨n₀, hn₀⟩ := hx
      refine ⟨e ∘ Equiv.swap 0 n₀, e.injective.comp (Equiv.injective _), ?_⟩
      simp [hn₀]
    · refine ⟨fun n ↦ match n with | 0 => x | n + 1 => e n, ?_, rfl⟩
      intro a b hab
      cases a with
      | zero =>
        cases b with
        | zero => rfl
        | succ b => exact False.elim (hx ⟨b, hab.symm⟩)
      | succ a =>
        cases b with
        | zero => exact False.elim (hx ⟨a, hab⟩)
        | succ b => exact congrArg Nat.succ (e.injective hab)
  obtain ⟨h, hinj, hh0⟩ := hex
  refine ⟨h, { y : ℕ → Y | y 0 ∈ U }, hinj, Set.ext fun f ↦ ?_⟩
  change f.1 x ∈ U ↔ f.1 (h 0) ∈ U
  rw [hh0]

/-! ### Counterexample on $\mathbb{R}$ (`all.tex:367-397`) -/

/-- Countable-point update replacing the value of $f : \mathbb{R} \to \mathbb{R}$ at each $h(n)$
with $s(n)$ for $n \in \mathbb{N}$ (`all.tex:383-387`). -/
def seqPointUpdate (f : ℝ → ℝ) (h : ℕ → ℝ) (s : ℕ → ℝ) : ℝ → ℝ :=
  fun x ↦ by
    classical
    exact if hx : ∃ n : ℕ, h n = x then s (Classical.choose hx) else f x

/-- Evaluating `seqPointUpdate f h s` at $h(n)$ yields $s(n)$ whenever $h$ is injective. -/
@[simp]
theorem seqPointUpdate_apply_inj (f : ℝ → ℝ) {h : ℕ → ℝ} (hinj : Function.Injective h)
    (s : ℕ → ℝ) (n : ℕ) :
    seqPointUpdate f h s (h n) = s n := by
  dsimp only [seqPointUpdate]
  split_ifs with hpos
  · exact congrArg s (hinj (Classical.choose_spec hpos))
  · exact False.elim (hpos ⟨n, rfl⟩)

/-- Series representation $f(x) + \sum_{n \in \mathbb{N}} (s_n - f(h(n))) \cdot \chi_{\{h(n)\}}(x)$
of `seqPointUpdate f h s` for an injective sequence $h$ (`all.tex:385-386`). -/
theorem seqPointUpdate_eq_tsum (f : ℝ → ℝ) {h : ℕ → ℝ} (hinj : Function.Injective h)
    (s : ℕ → ℝ) (x : ℝ) :
    seqPointUpdate f h s x =
      f x + ∑' n : ℕ, (s n - f (h n)) * Set.indicator {h n} (1 : ℝ → ℝ) x := by
  by_cases hx : ∃ n : ℕ, h n = x
  · obtain ⟨n₀, rfl⟩ := hx
    rw [seqPointUpdate_apply_inj f hinj s n₀, tsum_eq_single n₀]
    · simp
    · intro n hn
      have hne : h n₀ ∉ ({h n} : Set ℝ) := by
        simp only [Set.mem_singleton_iff]
        exact fun h_eq ↦ hn (hinj h_eq.symm)
      simp [hne]
  · have hnot : ∀ n : ℕ, x ∉ ({h n} : Set ℝ) := fun n hmem ↦
      hx ⟨n, (Set.mem_singleton_iff.mp hmem).symm⟩
    have hval : seqPointUpdate f h s x = f x := by
      dsimp only [seqPointUpdate]
      split_ifs
      rfl
    rw [hval]
    simp [hnot]

/-- Updating a Borel measurable function $f : \mathbb{R} \to \mathbb{R}$ along a sequence
$h : \mathbb{N} \to \mathbb{R}$ preserves Borel measurability (`all.tex:388-389`). -/
theorem measurable_seqPointUpdate {f : ℝ → ℝ} (hf : Measurable f)
    (h : ℕ → ℝ) (s : ℕ → ℝ) :
    Measurable (seqPointUpdate f h s) := by
  intro B hB
  let R : Set ℝ := Set.range h
  have hR_count : R.Countable := Set.countable_range h
  have hsub_count : (R ∩ (seqPointUpdate f h s ⁻¹' B)).Countable :=
    hR_count.mono Set.inter_subset_left
  have h_eq : seqPointUpdate f h s ⁻¹' B =
      (R ∩ (seqPointUpdate f h s ⁻¹' B)) ∪ (Rᶜ ∩ (f ⁻¹' B)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases hx : x ∈ R
    · simp [hx]
    · have hnot : ¬ ∃ n : ℕ, h n = x := hx
      have hval : seqPointUpdate f h s x = f x := by
        dsimp only [seqPointUpdate]
        split_ifs
        rfl
      simp [hx, hval]
  rw [h_eq]
  exact hsub_count.measurableSet.union (hR_count.measurableSet.compl.inter (hf hB))

/-- `seqPointUpdate f h s` agrees $\mu$-almost everywhere with $f$ for any probability measure $\mu$
on $\mathbb{R}$ absolutely continuous with respect to Lebesgue measure (`all.tex:391`). -/
theorem seqPointUpdate_ae_eq (f : ℝ → ℝ) (h : ℕ → ℝ) (s : ℕ → ℝ)
    (μ : ProbabilityMeasure ℝ) (hμ : (μ : Measure ℝ) ≪ volume) :
    seqPointUpdate f h s =ᵐ[(μ : Measure ℝ)] f := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : { x : ℝ | seqPointUpdate f h s x ≠ f x } ⊆ Set.range h := by
    intro x hx
    by_contra hnot
    have hnot' : ¬ ∃ n : ℕ, h n = x := hnot
    have hval : seqPointUpdate f h s x = f x := by
      dsimp only [seqPointUpdate]
      split_ifs
      rfl
    exact hx hval
  have hvol : volume { x : ℝ | seqPointUpdate f h s x ≠ f x } = 0 :=
    measure_mono_null hsub (volume_countable_real (Set.countable_range h))
  exact hμ hvol

/-- Theorem 2 (`all.tex:368-371`): for any $\mu \in \mathcal{G}(\mathbb{R})$ absolutely continuous
with respect to Lebesgue measure `volume`, the inverse image
$G_{\mathbb{R},\mathbb{R}}^{-1}\langle \mu, \mathrm{ev}_{\{0\}}^{-1}(\{1\}) \rangle$ does not lie
in $\Omega_{\mathbb{R},\mathbb{R}}$. -/
theorem not_measurableSet_countableEval_giry_preimage_singleton_zero
    (μ : ProbabilityMeasure ℝ) (hμ : (μ : Measure ℝ) ≪ volume) :
    ¬ MeasurableSet[countableEvalMeasurableSpace (MeasCat.of ℝ) (MeasCat.of ℝ)]
      (giryProbStrengthCandidate (MeasCat.of ℝ) (MeasCat.of ℝ) ⁻¹'
        @homEvalCylinder (giryProbMonad.obj (MeasCat.of ℝ)) (giryProbMonad.obj (MeasCat.of ℝ)) μ
          { ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ({0} : Set ℝ) = 1 }) := by
  intro hK
  obtain ⟨h, U, hinj, hKU⟩ := hK
  let RMeas : MeasCat.{0} := MeasCat.of ℝ
  let f₀ : RMeas ⟶ RMeas := ⟨fun _ ↦ 0, measurable_const⟩
  let f₁ : RMeas ⟶ RMeas := ⟨fun _ ↦ 1, measurable_const⟩
  have hf₀ : f₀ ∈ countableEvalCylinder h U := by
    rw [← hKU]
    change ((μ.map f₀.1 : ProbabilityMeasure ℝ) : Measure ℝ) ({0} : Set ℝ) = 1
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply f₀.2 (measurableSet_singleton (0 : ℝ))]
    have hpre : f₀.1 ⁻¹' ({0} : Set ℝ) = Set.univ := by
      ext x
      simp [f₀]
    rw [hpre, measure_univ]
  have hf₁ : f₁ ∉ countableEvalCylinder h U := by
    rw [← hKU]
    change ((μ.map f₁.1 : ProbabilityMeasure ℝ) : Measure ℝ) ({0} : Set ℝ) ≠ 1
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply f₁.2 (measurableSet_singleton (0 : ℝ))]
    have hpre : f₁.1 ⁻¹' ({0} : Set ℝ) = ∅ := by
      ext x
      simp [f₁]
    rw [hpre, measure_empty]
    exact zero_ne_one
  let s : ℕ → ℝ := fun _ ↦ 0
  let t : ℕ → ℝ := fun _ ↦ 1
  have hsU : s ∈ U := hf₀
  have htU : t ∉ U := hf₁
  let g₁ : RMeas ⟶ RMeas :=
    ⟨seqPointUpdate f₀.1 h s, measurable_seqPointUpdate f₀.2 h s⟩
  let g₂ : RMeas ⟶ RMeas :=
    ⟨seqPointUpdate f₀.1 h t, measurable_seqPointUpdate f₀.2 h t⟩
  have hg₁_mem : g₁ ∈ countableEvalCylinder h U := by
    change (fun n ↦ seqPointUpdate f₀.1 h s (h n)) ∈ U
    have heq : (fun n ↦ seqPointUpdate f₀.1 h s (h n)) = s :=
      funext (seqPointUpdate_apply_inj f₀.1 hinj s)
    rw [heq]
    exact hsU
  have hg₂_not_mem : g₂ ∉ countableEvalCylinder h U := by
    change (fun n ↦ seqPointUpdate f₀.1 h t (h n)) ∉ U
    have heq : (fun n ↦ seqPointUpdate f₀.1 h t (h n)) = t :=
      funext (seqPointUpdate_apply_inj f₀.1 hinj t)
    rw [heq]
    exact htU
  have hae₁ : g₁.1 =ᵐ[(μ : Measure ℝ)] f₀.1 := seqPointUpdate_ae_eq f₀.1 h s μ hμ
  have hae₂ : g₂.1 =ᵐ[(μ : Measure ℝ)] f₀.1 := seqPointUpdate_ae_eq f₀.1 h t μ hμ
  have hmeas_eq : (μ : Measure ℝ) (g₁.1 ⁻¹' ({0} : Set ℝ)) =
      (μ : Measure ℝ) (g₂.1 ⁻¹' ({0} : Set ℝ)) := by
    have hset₁ : g₁.1 ⁻¹' ({0} : Set ℝ) =ᵐ[(μ : Measure ℝ)] f₀.1 ⁻¹' ({0} : Set ℝ) :=
      hae₁.mono fun x hx ↦ by simp [hx]
    have hset₂ : g₂.1 ⁻¹' ({0} : Set ℝ) =ᵐ[(μ : Measure ℝ)] f₀.1 ⁻¹' ({0} : Set ℝ) :=
      hae₂.mono fun x hx ↦ by simp [hx]
    rw [measure_congr hset₁, measure_congr hset₂]
  have hg₁_K : g₁ ∈ giryProbStrengthCandidate RMeas RMeas ⁻¹'
      @homEvalCylinder (giryProbMonad.obj RMeas) (giryProbMonad.obj RMeas) μ
        { ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ({0} : Set ℝ) = 1 } := by
    rwa [hKU]
  have hg₂_K : g₂ ∈ giryProbStrengthCandidate RMeas RMeas ⁻¹'
      @homEvalCylinder (giryProbMonad.obj RMeas) (giryProbMonad.obj RMeas) μ
        { ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ({0} : Set ℝ) = 1 } := by
    change ((μ.map g₂.1 : ProbabilityMeasure ℝ) : Measure ℝ) ({0} : Set ℝ) = 1
    have hg₁_val : ((μ.map g₁.1 : ProbabilityMeasure ℝ) : Measure ℝ) ({0} : Set ℝ) = 1 := hg₁_K
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply g₁.2 (measurableSet_singleton (0 : ℝ)),
      hmeas_eq] at hg₁_val
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply g₂.2 (measurableSet_singleton (0 : ℝ))]
    exact hg₁_val
  rw [hKU] at hg₂_K
  exact hg₂_not_mem hg₂_K

/-- Corollary: the inverse image
$G_{\mathbb{R},\mathbb{R}}^{-1}\langle \mu, \mathrm{ev}_{\{0\}}^{-1}(\{1\}) \rangle$
is not measurable in $\Sigma_{\mathbb{R} \multimap \mathbb{R}}$ (`all.tex:370, 395`). -/
theorem not_measurableSet_hom_giry_preimage_singleton_zero
    (μ : ProbabilityMeasure ℝ) (hμ : (μ : Measure ℝ) ≪ volume) :
    ¬ MeasurableSet[homMeasurableSpace (MeasCat.of ℝ) (MeasCat.of ℝ)]
      (giryProbStrengthCandidate (MeasCat.of ℝ) (MeasCat.of ℝ) ⁻¹'
        @homEvalCylinder (giryProbMonad.obj (MeasCat.of ℝ)) (giryProbMonad.obj (MeasCat.of ℝ)) μ
          { ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ({0} : Set ℝ) = 1 }) :=
  fun hmem ↦ not_measurableSet_countableEval_giry_preimage_singleton_zero μ hμ
    (homMeasurableSpace_le_countableEvalMeasurableSpace (MeasCat.of ℝ) (MeasCat.of ℝ) _ hmem)

/-- The candidate closed strength
$G_{\mathbb{R},\mathbb{R}} : (\mathbb{R} \multimap \mathbb{R}) \to
(\mathcal{G}\mathbb{R} \multimap \mathcal{G}\mathbb{R})$
is not measurable (`all.tex:322, 368-396`). -/
theorem not_measurable_giryProbStrengthCandidate_real
    (μ : ProbabilityMeasure ℝ) (hμ : (μ : Measure ℝ) ≪ volume) :
    ¬ Measurable (giryProbStrengthCandidate (MeasCat.of ℝ) (MeasCat.of ℝ)) := by
  intro hf
  let RMeas : MeasCat.{0} := MeasCat.of ℝ
  let E : Set (measIHomObj (giryProbMonad.obj RMeas) (giryProbMonad.obj RMeas)) :=
    @homEvalCylinder (giryProbMonad.obj RMeas) (giryProbMonad.obj RMeas) μ
      { ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ({0} : Set ℝ) = 1 }
  have hE :
      MeasurableSet[homMeasurableSpace (giryProbMonad.obj RMeas) (giryProbMonad.obj RMeas)] E := by
    have heval_μ :
        @Measurable (giryProbMonad.obj RMeas ⟶ giryProbMonad.obj RMeas)
          (giryProbMonad.obj RMeas)
          (homMeasurableSpace (giryProbMonad.obj RMeas) (giryProbMonad.obj RMeas)) _
          (fun Φ ↦ Φ.1 μ) :=
      measurable_homEval (X := giryProbMonad.obj RMeas) (Y := giryProbMonad.obj RMeas) μ
    have heval_0 :
        Measurable (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) ({0} : Set ℝ)) :=
      (Measure.measurable_coe (measurableSet_singleton (0 : ℝ))).comp
        measurable_probabilityMeasure_toMeasure
    exact (heval_0.comp heval_μ) (measurableSet_singleton (1 : ℝ≥0∞))
  exact not_measurableSet_hom_giry_preimage_singleton_zero μ hμ (hf hE)

/-- The uniform probability measure on `[0, 1)` obtained by restricting Lebesgue measure `volume`
to `Set.Ico (0 : ℝ) 1`. -/
def uniformUnitIntervalProb : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Set.Ico (0 : ℝ) 1),
    ⟨by
      rw [Measure.restrict_apply_univ, volume_Ico_real_eq 0 1]
      simp⟩⟩

/-- `uniformUnitIntervalProb` is absolutely continuous with respect to `volume`. -/
theorem uniformUnitIntervalProb_absolutelyContinuous :
    (uniformUnitIntervalProb : Measure ℝ) ≪ volume :=
  Measure.restrict_le_self.absolutelyContinuous

/-- Explicit witness that $G_{\mathbb{R},\mathbb{R}}$ is not measurable using
`uniformUnitIntervalProb`. -/
theorem not_measurable_giryProbStrengthCandidate_real_witness :
    ¬ Measurable (giryProbStrengthCandidate (MeasCat.of ℝ) (MeasCat.of ℝ)) :=
  not_measurable_giryProbStrengthCandidate_real uniformUnitIntervalProb
    uniformUnitIntervalProb_absolutelyContinuous

/-! ### Main Non-Strength Theorems for $\mathcal{G}$ and $\mathcal{G}_{\mathrm{sub}}$
(`all.tex:296-302`) -/

/-- Theorem 1 (`all.tex:299-302`): the probability Giry monad `giryProbMonad.{0}` admits no
left tensorial strength with respect to the canonical symmetric monoidal closed structure on
`MeasCat.{0}`. -/
theorem giryProb_not_leftStrong : IsEmpty (giryProbMonad.{0}.LeftStrength) :=
  ⟨fun st ↦ not_measurable_giryProbStrengthCandidate_real_witness
    (measurable_giryProbStrengthCandidate_of_leftStrength st (MeasCat.of ℝ) (MeasCat.of ℝ))⟩

/-- Theorem 1 (`all.tex:299-302`): the probability Giry monad `giryProbMonad.{0}` admits no
right tensorial strength with respect to the canonical symmetric monoidal closed structure on
`MeasCat.{0}`. -/
theorem giryProb_not_rightStrong : IsEmpty (giryProbMonad.{0}.RightStrength) :=
  ⟨fun τ ↦ giryProb_not_leftStrong.false τ.toLeftStrength⟩

private def uliftRealEquiv : ULift.{u} ℝ ≃ᵐ ℝ where
  toEquiv := Equiv.ulift
  measurable_toFun := measurable_down
  measurable_invFun := measurable_up

/-- Universe-polymorphic Theorem 1 (`all.tex:299-302`): for every universe `u`, the probability
Giry monad `giryProbMonad.{u}` admits no left tensorial strength with respect to the canonical
symmetric monoidal closed structure on `MeasCat.{u}`. -/
theorem giryProb_not_leftStrong_univ : IsEmpty (giryProbMonad.{u}.LeftStrength) := by
  refine ⟨fun st ↦ ?_⟩
  let R0 : MeasCat.{0} := MeasCat.of ℝ
  let Ru : MeasCat.{u} := MeasCat.of (ULift.{u} ℝ)
  let e : ULift.{u} ℝ ≃ᵐ ℝ := uliftRealEquiv.{u}
  have hGu : Measurable (giryProbStrengthCandidate Ru Ru) :=
    measurable_giryProbStrengthCandidate_of_leftStrength st Ru Ru
  let φ : (R0 ⟶ R0) → (Ru ⟶ Ru) := fun f ↦
    ⟨fun x ↦ e.symm (f.1 (e x)), e.symm.measurable.comp (f.2.comp e.measurable)⟩
  have hφ :
      @Measurable (R0 ⟶ R0) (Ru ⟶ Ru)
        (homMeasurableSpace R0 R0) (homMeasurableSpace Ru Ru) φ := by
    refine (measurable_to_homMeasurableSpace_iff (homMeasurableSpace R0 R0)).mpr fun x ↦ ?_
    exact e.symm.measurable.comp (measurable_homEval (X := R0) (Y := R0) (e x))
  let ψ : (giryProbMonad.{u}.obj Ru ⟶ giryProbMonad.{u}.obj Ru) →
      (giryProbMonad.{0}.obj R0 ⟶ giryProbMonad.{0}.obj R0) := fun Φ ↦
    ⟨fun μ : ProbabilityMeasure ℝ ↦ ((Φ.1 (μ.map e.symm)).map e),
      (measurable_probabilityMeasure_map e.measurable).comp
        (Φ.2.comp (measurable_probabilityMeasure_map e.symm.measurable))⟩
  have hψ :
      @Measurable (giryProbMonad.{u}.obj Ru ⟶ giryProbMonad.{u}.obj Ru)
        (giryProbMonad.{0}.obj R0 ⟶ giryProbMonad.{0}.obj R0)
        (homMeasurableSpace (giryProbMonad.{u}.obj Ru) (giryProbMonad.{u}.obj Ru))
        (homMeasurableSpace (giryProbMonad.{0}.obj R0) (giryProbMonad.{0}.obj R0)) ψ := by
    refine (measurable_to_homMeasurableSpace_iff
      (homMeasurableSpace (giryProbMonad.{u}.obj Ru) (giryProbMonad.{u}.obj Ru))).mpr fun μ ↦ ?_
    exact (measurable_probabilityMeasure_map e.measurable).comp
      (measurable_homEval (X := giryProbMonad.{u}.obj Ru) (Y := giryProbMonad.{u}.obj Ru)
        (μ.map e.symm))
  have hcomp : ψ ∘ giryProbStrengthCandidate Ru Ru ∘ φ = giryProbStrengthCandidate R0 R0 := by
    funext (f : R0 ⟶ R0)
    refine Subtype.ext <| funext fun μ : ProbabilityMeasure ℝ ↦ ?_
    refine ProbabilityMeasure.toMeasure_injective ?_
    have h1 : Measurable (fun x : ULift.{u} ℝ ↦ e.symm (f.1 (e x))) :=
      e.symm.measurable.comp (f.2.comp e.measurable)
    change ((((μ.map e.symm).map (fun x ↦ e.symm (f.1 (e x)))).map e : ProbabilityMeasure ℝ) :
      Measure ℝ) = ((μ.map f.1 : ProbabilityMeasure ℝ) : Measure ℝ)
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map e.measurable h1,
      Measure.map_map (e.measurable.comp h1) e.symm.measurable]
    congr 1
  have hG0 : Measurable (giryProbStrengthCandidate R0 R0) := by
    rw [← hcomp]
    exact hψ.comp (hGu.comp hφ)
  exact not_measurable_giryProbStrengthCandidate_real_witness hG0

/-- Universe-polymorphic Theorem 1 (`all.tex:299-302`): for every universe `u`, the probability
Giry monad `giryProbMonad.{u}` admits no right tensorial strength with respect to the canonical
symmetric monoidal closed structure on `MeasCat.{u}`. -/
theorem giryProb_not_rightStrong_univ : IsEmpty (giryProbMonad.{u}.RightStrength) :=
  ⟨fun τ ↦ giryProb_not_leftStrong_univ.false τ.toLeftStrength⟩

/-- Candidate closed strength map
$G^{\mathrm{sub}}_{X,Y} : (X \multimap Y) \to
(\mathcal{G}_{\mathrm{sub}}X \multimap \mathcal{G}_{\mathrm{sub}}Y)$
sending $f : X \to Y$ to $\mathcal{G}_{\mathrm{sub}}(f)$ (`all.tex:298`). -/
def girySubprobStrengthCandidate (X Y : MeasCat.{u}) :
    measIHomObj X Y → measIHomObj (girySubprobMonad.obj X) (girySubprobMonad.obj Y) :=
  fun f ↦ girySubprobMonad.map f

@[simp, grind =]
theorem girySubprobStrengthCandidate_apply (X Y : MeasCat.{u}) (f : measIHomObj X Y) :
    girySubprobStrengthCandidate X Y f = girySubprobMonad.map f :=
  rfl

/-- Any left tensorial strength `st` on `girySubprobMonad` for the canonical symmetric monoidal
closed structure on `MeasCat.{u}` induces `girySubprobStrengthCandidate X Y`. -/
theorem girySubprobStrengthCandidate_of_leftStrength (st : girySubprobMonad.{u}.LeftStrength)
    (X Y : MeasCat.{u}) :
    (MonoidalClosed.curry
      ((β_ (girySubprobMonad.obj X) ((ihom X).obj Y)).hom ≫
        st.app ((ihom X).obj Y) X ≫
        girySubprobMonad.map (measEvalSwap X Y))).1 =
      girySubprobStrengthCandidate X Y := by
  funext f
  refine Subtype.ext <| funext fun μ : SubprobabilityMeasure X ↦ ?_
  refine SubprobabilityMeasure.toMeasure_injective ?_
  have hgraph : @Measurable X (measTensorObj ((ihom X).obj Y) X) _ _ (graphLeft f) :=
    measurable_graphLeft_separatelyMeasurableSpace (X := (ihom X).obj Y) (Y := X) f
  have hcurry :
      ((MonoidalClosed.curry
          ((β_ (girySubprobMonad.obj X) ((ihom X).obj Y)).hom ≫
            st.app ((ihom X).obj Y) X ≫
            girySubprobMonad.map (measEvalSwap X Y))).1 f).1 μ =
        (μ.map (Ω' := measTensorObj ((ihom X).obj Y) X) (graphLeft f) hgraph).map
          (measEvalSwap X Y).1 (measEvalSwap X Y).2 := by
    change (girySubprobMonad.map (measEvalSwap X Y)).1
      ((st.app ((ihom X).obj Y) X).1
        ((β_ (girySubprobMonad.obj X) ((ihom X).obj Y)).hom.1 (μ, f))) = _
    rw [meas_braiding_hom_apply, girySubprob_leftStrength_apply st ((ihom X).obj Y) X f μ]
    rfl
  rw [hcurry, girySubprobStrengthCandidate_apply X Y f, SubprobabilityMeasure.toMeasure_map,
    SubprobabilityMeasure.toMeasure_map (hf := hgraph),
    Measure.map_map (measEvalSwap X Y).2 hgraph]
  have hcomp : ((measEvalSwap X Y).1 ∘ graphLeft f) = f.1 := by
    funext x
    exact measEvalSwap_apply X Y (f, x)
  rw [hcomp]
  rfl

/-- If `girySubprobMonad.{u}` admits a left tensorial strength with respect to the canonical
symmetric monoidal closed structure on `MeasCat.{u}`, then `girySubprobStrengthCandidate X Y`
is measurable. -/
theorem measurable_girySubprobStrengthCandidate_of_leftStrength
    (st : girySubprobMonad.{u}.LeftStrength) (X Y : MeasCat.{u}) :
    Measurable (girySubprobStrengthCandidate X Y) := by
  rw [← girySubprobStrengthCandidate_of_leftStrength st X Y]
  exact (MonoidalClosed.curry
    ((β_ (girySubprobMonad.obj X) ((ihom X).obj Y)).hom ≫
      st.app ((ihom X).obj Y) X ≫
      girySubprobMonad.map (measEvalSwap X Y))).2

/-- `girySubprobStrengthCandidate (MeasCat.of ℝ) (MeasCat.of ℝ)` is not measurable
(`all.tex:298`). -/
theorem not_measurable_girySubprobStrengthCandidate_real_witness :
    ¬ Measurable (girySubprobStrengthCandidate (MeasCat.of ℝ) (MeasCat.of ℝ)) := by
  intro hf
  let RMeas : MeasCat.{0} := MeasCat.of ℝ
  let μsub : SubprobabilityMeasure ℝ := ⟨(uniformUnitIntervalProb : Measure ℝ), by simp⟩
  let E : Set (measIHomObj (girySubprobMonad.obj RMeas) (girySubprobMonad.obj RMeas)) :=
    @homEvalCylinder (girySubprobMonad.obj RMeas) (girySubprobMonad.obj RMeas) μsub
      { ν : SubprobabilityMeasure ℝ | (ν : Measure ℝ) ({0} : Set ℝ) = 1 }
  have hE : MeasurableSet[homMeasurableSpace (girySubprobMonad.obj RMeas)
      (girySubprobMonad.obj RMeas)] E := by
    have heval_μ :
        @Measurable (girySubprobMonad.obj RMeas ⟶ girySubprobMonad.obj RMeas)
          (girySubprobMonad.obj RMeas)
          (homMeasurableSpace (girySubprobMonad.obj RMeas) (girySubprobMonad.obj RMeas)) _
          (fun Φ ↦ Φ.1 μsub) :=
      measurable_homEval (X := girySubprobMonad.obj RMeas) (Y := girySubprobMonad.obj RMeas) μsub
    have heval_0 : Measurable (fun ν : SubprobabilityMeasure ℝ ↦ (ν : Measure ℝ) ({0} : Set ℝ)) :=
      SubprobabilityMeasure.measurable_eval (measurableSet_singleton (0 : ℝ))
    exact (heval_0.comp heval_μ) (measurableSet_singleton (1 : ℝ≥0∞))
  let K : Set (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)) :=
    giryProbStrengthCandidate (MeasCat.of ℝ) (MeasCat.of ℝ) ⁻¹'
      @homEvalCylinder (giryProbMonad.obj (MeasCat.of ℝ)) (giryProbMonad.obj (MeasCat.of ℝ))
        uniformUnitIntervalProb
        { ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ({0} : Set ℝ) = 1 }
  have hpre : girySubprobStrengthCandidate (MeasCat.of ℝ) (MeasCat.of ℝ) ⁻¹' E = K := by
    ext f
    change ((μsub.map f.1 f.2 : SubprobabilityMeasure ℝ) : Measure ℝ) ({0} : Set ℝ) = 1 ↔
      ((uniformUnitIntervalProb.map f.1 : ProbabilityMeasure ℝ) : Measure ℝ) ({0} : Set ℝ) = 1
    rw [SubprobabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    rfl
  exact not_measurableSet_hom_giry_preimage_singleton_zero uniformUnitIntervalProb
    uniformUnitIntervalProb_absolutelyContinuous (hpre ▸ hf hE)

/-- Theorem 1 (subprobability variant, `all.tex:298`): the subprobability Giry monad
`girySubprobMonad.{0}` admits no left tensorial strength with respect to the canonical symmetric
monoidal closed structure on `MeasCat.{0}`. -/
theorem girySubprob_not_leftStrong : IsEmpty (girySubprobMonad.{0}.LeftStrength) :=
  ⟨fun st ↦ not_measurable_girySubprobStrengthCandidate_real_witness
    (measurable_girySubprobStrengthCandidate_of_leftStrength st (MeasCat.of ℝ) (MeasCat.of ℝ))⟩

/-- Theorem 1 (subprobability variant, `all.tex:298`): the subprobability Giry monad
`girySubprobMonad.{0}` admits no right tensorial strength with respect to the canonical symmetric
monoidal closed structure on `MeasCat.{0}`. -/
theorem girySubprob_not_rightStrong : IsEmpty (girySubprobMonad.{0}.RightStrength) :=
  ⟨fun τ ↦ girySubprob_not_leftStrong.false τ.toLeftStrength⟩

/-- Universe-polymorphic Theorem 1 (subprobability variant, `all.tex:298`): for every universe `u`,
the subprobability Giry monad `girySubprobMonad.{u}` admits no left tensorial strength with respect
to the canonical symmetric monoidal closed structure on `MeasCat.{u}`. -/
theorem girySubprob_not_leftStrong_univ : IsEmpty (girySubprobMonad.{u}.LeftStrength) := by
  refine ⟨fun st ↦ ?_⟩
  let R0 : MeasCat.{0} := MeasCat.of ℝ
  let Ru : MeasCat.{u} := MeasCat.of (ULift.{u} ℝ)
  let e : ULift.{u} ℝ ≃ᵐ ℝ := uliftRealEquiv.{u}
  have hGu : Measurable (girySubprobStrengthCandidate Ru Ru) :=
    measurable_girySubprobStrengthCandidate_of_leftStrength st Ru Ru
  let φ : (R0 ⟶ R0) → (Ru ⟶ Ru) := fun f ↦
    ⟨fun x ↦ e.symm (f.1 (e x)), e.symm.measurable.comp (f.2.comp e.measurable)⟩
  have hφ :
      @Measurable (R0 ⟶ R0) (Ru ⟶ Ru)
        (homMeasurableSpace R0 R0) (homMeasurableSpace Ru Ru) φ := by
    refine (measurable_to_homMeasurableSpace_iff (homMeasurableSpace R0 R0)).mpr fun x ↦ ?_
    exact e.symm.measurable.comp (measurable_homEval (X := R0) (Y := R0) (e x))
  let ψ : (girySubprobMonad.{u}.obj Ru ⟶ girySubprobMonad.{u}.obj Ru) →
      (girySubprobMonad.{0}.obj R0 ⟶ girySubprobMonad.{0}.obj R0) := fun Φ ↦
    ⟨fun μ : SubprobabilityMeasure ℝ ↦
      ((Φ.1 (μ.map e.symm e.symm.measurable)).map e e.measurable),
      (SubprobabilityMeasure.measurable_map e.measurable).comp
        (Φ.2.comp (SubprobabilityMeasure.measurable_map e.symm.measurable))⟩
  have hψ :
      @Measurable (girySubprobMonad.{u}.obj Ru ⟶ girySubprobMonad.{u}.obj Ru)
        (girySubprobMonad.{0}.obj R0 ⟶ girySubprobMonad.{0}.obj R0)
        (homMeasurableSpace (girySubprobMonad.{u}.obj Ru) (girySubprobMonad.{u}.obj Ru))
        (homMeasurableSpace (girySubprobMonad.{0}.obj R0) (girySubprobMonad.{0}.obj R0)) ψ := by
    refine (measurable_to_homMeasurableSpace_iff
      (homMeasurableSpace (girySubprobMonad.{u}.obj Ru)
        (girySubprobMonad.{u}.obj Ru))).mpr fun μ ↦ ?_
    exact (SubprobabilityMeasure.measurable_map e.measurable).comp
      (measurable_homEval (X := girySubprobMonad.{u}.obj Ru) (Y := girySubprobMonad.{u}.obj Ru)
        (μ.map e.symm e.symm.measurable))
  have hcomp :
      ψ ∘ girySubprobStrengthCandidate Ru Ru ∘ φ = girySubprobStrengthCandidate R0 R0 := by
    funext (f : R0 ⟶ R0)
    refine Subtype.ext <| funext fun μ : SubprobabilityMeasure ℝ ↦ ?_
    refine SubprobabilityMeasure.toMeasure_injective ?_
    have h1 : Measurable (fun x : ULift.{u} ℝ ↦ e.symm (f.1 (e x))) :=
      e.symm.measurable.comp (f.2.comp e.measurable)
    change ((((μ.map e.symm e.symm.measurable).map (fun x ↦ e.symm (f.1 (e x))) h1).map e
      e.measurable : SubprobabilityMeasure ℝ) : Measure ℝ) =
      ((μ.map f.1 f.2 : SubprobabilityMeasure ℝ) : Measure ℝ)
    rw [SubprobabilityMeasure.toMeasure_map, SubprobabilityMeasure.toMeasure_map,
      SubprobabilityMeasure.toMeasure_map, SubprobabilityMeasure.toMeasure_map,
      Measure.map_map e.measurable h1,
      Measure.map_map (e.measurable.comp h1) e.symm.measurable]
    congr 1
  have hG0 : Measurable (girySubprobStrengthCandidate R0 R0) := by
    rw [← hcomp]
    exact hψ.comp (hGu.comp hφ)
  exact not_measurable_girySubprobStrengthCandidate_real_witness hG0

/-- Universe-polymorphic Theorem 1 (subprobability variant, `all.tex:298`): for every universe `u`,
the subprobability Giry monad `girySubprobMonad.{u}` admits no right tensorial strength with respect
to the canonical symmetric monoidal closed structure on `MeasCat.{u}`. -/
theorem girySubprob_not_rightStrong_univ : IsEmpty (girySubprobMonad.{u}.RightStrength) :=
  ⟨fun τ ↦ girySubprob_not_leftStrong_univ.false τ.toLeftStrength⟩

/-! ### Section 5 Concluding Remarks (`all.tex:398-405`) -/

/-- The canonical identity comparison morphism `X ⊗ Y ⟶ X × Y` from the separately measurable
tensor product `measTensorObj X Y` to `@MeasCat.of (X × Y) Prod.instMeasurableSpace`
(`all.tex:400`). -/
def canonicalToCartesianProduct (X Y : MeasCat.{u}) :
    measTensorObj X Y ⟶ @MeasCat.of (X × Y) Prod.instMeasurableSpace where
  val := id
  property := fun _ hS ↦ prod_le_separatelyMeasurableSpace _ hS

/-- The composite morphism `X ⊗ GY ⟶ G(X × Y)` obtained by precomposing the cartesian left
strength $\mathrm{st}^{\mathcal{G}{\times}}_{X,Y}$ with `canonicalToCartesianProduct`
(`all.tex:400`). -/
def canonicalToCartesianGiryStrength (X Y : MeasCat.{u}) :
    X ⊗ giryProbMonad.obj Y ⟶ giryProbMonad.obj (@MeasCat.of (X × Y) Prod.instMeasurableSpace) where
  val p :=
    let μ : ProbabilityMeasure Y := p.2
    ((Measure.dirac p.1).prod (μ : Measure Y)).toProbabilityMeasure
  property := by
    have hprod_left :
        Measurable (fun q : X × ProbabilityMeasure Y ↦
          ((Measure.dirac q.1).prod (q.2 : Measure Y)).toProbabilityMeasure) := by
      have hswap :
          (fun q : X × ProbabilityMeasure Y ↦
            ((Measure.dirac q.1).prod (q.2 : Measure Y)).toProbabilityMeasure) =
          (fun r : ProbabilityMeasure Y × X ↦
            ((r.1 : Measure Y).prod (Measure.dirac r.2)).toProbabilityMeasure.map Prod.swap) ∘
            Prod.swap := by
        funext ⟨x, μ⟩
        refine ProbabilityMeasure.toMeasure_injective ?_
        simp only [Function.comp_apply, Prod.swap_prod_mk, ProbabilityMeasure.toMeasure_map,
          Measure.coe_toProbabilityMeasure, Measure.prod_swap]
      rw [hswap]
      exact ((measurable_probabilityMeasure_map measurable_swap).comp
        measurable_prod_dirac_right).comp measurable_swap
    exact hprod_left.comp (canonicalToCartesianProduct X (giryProbMonad.obj Y)).2

/-- Section 5 remark (`all.tex:400`): unlike the non-measurable map into `G(X ⊗ Y)`, the map
`X ⊗ GY ⟶ G(X × Y)` sending `(x, μ) ↦ ((Measure.dirac x).prod μ).toProbabilityMeasure` IS
measurable. -/
theorem measurable_canonical_to_cartesian_giryStrength (X Y : MeasCat.{u}) :
    Measurable (fun p : (X ⊗ giryProbMonad.obj Y : MeasCat.{u}) ↦
      let μ : ProbabilityMeasure Y := p.2
      ((Measure.dirac p.1).prod (μ : Measure Y)).toProbabilityMeasure) :=
  (canonicalToCartesianGiryStrength X Y).2

/-- Section 5 remark (`all.tex:403-405`): if `M : MonoidalCategory MeasCat.{0}` is in normal form
(so `forget MeasCat.{0}` is strictly monoidal on `M`) with
`M.tensorObj (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)) (MeasCat.of ℝ) = @MeasCat.of _ m`, and
`giryProbMonad.{0}` admits a left tensorial strength `st` with respect to `M` acting on `(f, μ)`
by pushforward `μ.map (graphLeft f)`, then `m` is strictly coarser than
`separatelyMeasurableSpace (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier ℝ`. -/
theorem strict_intermediate_tensor_of_giry_strong (M : MonoidalCategory MeasCat.{0})
    (hUnit : M.tensorUnit = MeasCat.of PUnit)
    (hCarrier : ∀ A B : MeasCat.{0}, (M.tensorObj A B).carrier = (A.carrier × B.carrier))
    {m : MeasurableSpace ((measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier × ℝ)}
    (hTensor :
      M.tensorObj (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)) (MeasCat.of ℝ) =
        @MeasCat.of ((measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier × ℝ) m)
    (hTensorHom : ∀ {A B C D : MeasCat.{0}} (f : A ⟶ B) (g : C ⟶ D) (p : A.carrier × C.carrier),
      (M.tensorHom f g).1 (cast (hCarrier A C).symm p) =
        cast (hCarrier B D).symm (f.1 p.1, g.1 p.2))
    (hLeftUnitorInv : ∀ (Z : MeasCat.{0}) (z : Z.carrier),
      (M.leftUnitor Z).inv.1 z =
        cast (hCarrier M.tensorUnit Z).symm
          (cast (congrArg MeasCat.carrier hUnit).symm PUnit.unit, z))
    (hRightUnitorInv : ∀ (Z : MeasCat.{0}) (z : Z.carrier),
      (M.rightUnitor Z).inv.1 z =
        cast (hCarrier Z M.tensorUnit).symm
          (z, cast (congrArg MeasCat.carrier hUnit).symm PUnit.unit))
    (hLeftUnitorHom : ∀ (Z : MeasCat.{0}) (p : PUnit × Z.carrier),
      (M.leftUnitor Z).hom.1
        (cast (hCarrier M.tensorUnit Z).symm
          (cast (congrArg MeasCat.carrier hUnit).symm p.1, p.2)) = p.2)
    (hRightUnitorHom : ∀ (Z : MeasCat.{0}) (p : Z.carrier × PUnit),
      (M.rightUnitor Z).hom.1
        (cast (hCarrier Z M.tensorUnit).symm
          (p.1, cast (congrArg MeasCat.carrier hUnit).symm p.2)) = p.1)
    (st : @CategoryTheory.Monad.LeftStrength MeasCat.{0} _ M giryProbMonad.{0})
    {mDom :
      MeasurableSpace
        ((measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier × ProbabilityMeasure ℝ)}
    (hTensorDom :
      M.tensorObj (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ))
          (giryProbMonad.obj (MeasCat.of ℝ)) =
        @MeasCat.of
          ((measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier × ProbabilityMeasure ℝ) mDom)
    (hst : ∀ (f : (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier) (μ : ProbabilityMeasure ℝ),
      (giryProbMonad.map (eqToHom hTensor)).1
        ((st.app (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)) (MeasCat.of ℝ)).1
          ((eqToHom hTensorDom.symm).1 (f, μ))) =
        μ.map (Ω' := @MeasCat.of
          ((measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier × ℝ) m) (graphLeft f)) :
    m < separatelyMeasurableSpace (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier ℝ := by
  have hsand :
      Prod.instMeasurableSpace ≤ m ∧
        m ≤ separatelyMeasurableSpace (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier ℝ :=
    normalForm_monoidal_sandwich M hUnit hCarrier hTensor hTensorHom
      hLeftUnitorInv hRightUnitorInv hLeftUnitorHom hRightUnitorHom
  refine lt_of_le_of_ne hsand.2 fun hm_eq ↦ ?_
  have hsandDom :
      Prod.instMeasurableSpace ≤ mDom ∧
        mDom ≤
          separatelyMeasurableSpace
            (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier (ProbabilityMeasure ℝ) :=
    normalForm_monoidal_sandwich M hUnit hCarrier hTensorDom hTensorHom
      hLeftUnitorInv hRightUnitorInv hLeftUnitorHom hRightUnitorHom
  let R0 : MeasCat.{0} := MeasCat.of ℝ
  let H : MeasCat.{0} := measIHomObj R0 R0
  let mToTensor :
      @MeasCat.of ((measIHomObj R0 R0).carrier × ℝ) m ⟶ measTensorObj H R0 :=
    { val := (id : (measIHomObj R0 R0).carrier × ℝ → (measIHomObj R0 R0).carrier × ℝ)
      property := fun _ hS ↦ by rwa [hm_eq] }
  let iDom : measTensorObj H (giryProbMonad.obj R0) ⟶
      M.tensorObj H (giryProbMonad.obj R0) :=
    (⟨id, fun _ hS ↦ hsandDom.2 _ hS⟩ :
      measTensorObj H (giryProbMonad.obj R0) ⟶
        @MeasCat.of ((measIHomObj R0 R0).carrier × ProbabilityMeasure ℝ) mDom) ≫
      eqToHom hTensorDom.symm
  let iCod : giryProbMonad.obj (M.tensorObj H R0) ⟶
      giryProbMonad.obj (measTensorObj H R0) :=
    giryProbMonad.map (eqToHom hTensor ≫ mToTensor)
  let stCand : measTensorObj H (giryProbMonad.obj R0) ⟶
      giryProbMonad.obj (measTensorObj H R0) :=
    iDom ≫ st.app H R0 ≫ iCod
  have hstCand : ∀ (f : (measIHomObj R0 R0).carrier) (μ : ProbabilityMeasure ℝ),
      stCand.1 (f, μ) = μ.map (Ω' := measTensorObj H R0) (graphLeft f) := by
    intro f μ
    refine ProbabilityMeasure.toMeasure_injective ?_
    have h1 :
        stCand.1 (f, μ) =
          (giryProbMonad.map mToTensor).1
            ((giryProbMonad.map (eqToHom hTensor)).1
              ((st.app H R0).1 ((eqToHom hTensorDom.symm).1 (f, μ)))) := by
      change (giryProbMonad.map (eqToHom hTensor ≫ mToTensor)).1
        ((st.app H R0).1 ((eqToHom hTensorDom.symm).1 (f, μ))) = _
      rw [giryProbMonad.map_comp]
      rfl
    rw [h1, hst f μ]
    have hmap_outer :
        (((μ.map (Ω' := @MeasCat.of ((measIHomObj R0 R0).carrier × ℝ) m) (graphLeft f)).map
          (Ω' := measTensorObj H R0) mToTensor.1 :
            ProbabilityMeasure (measTensorObj H R0)) :
          Measure (measTensorObj H R0)) =
        @Measure.map ((measIHomObj R0 R0).carrier × ℝ) (measTensorObj H R0) m
          (measTensorObj H R0).str mToTensor.1
          (μ.map (Ω' := @MeasCat.of ((measIHomObj R0 R0).carrier × ℝ) m) (graphLeft f) :
            Measure ((measIHomObj R0 R0).carrier × ℝ)) :=
      ProbabilityMeasure.toMeasure_map
        (μ.map (Ω' := @MeasCat.of ((measIHomObj R0 R0).carrier × ℝ) m) (graphLeft f))
    have hmap_inner :
        ((μ.map (Ω' := @MeasCat.of ((measIHomObj R0 R0).carrier × ℝ) m) (graphLeft f) :
          ProbabilityMeasure (@MeasCat.of ((measIHomObj R0 R0).carrier × ℝ) m)) :
          Measure (@MeasCat.of ((measIHomObj R0 R0).carrier × ℝ) m)) =
        @Measure.map ℝ (@MeasCat.of ((measIHomObj R0 R0).carrier × ℝ) m) _ m
          (graphLeft f) (μ : Measure ℝ) :=
      ProbabilityMeasure.toMeasure_map μ
    have hmap_rhs :
        ((μ.map (Ω' := measTensorObj H R0) (graphLeft f) :
          ProbabilityMeasure (measTensorObj H R0)) :
          Measure (measTensorObj H R0)) =
        @Measure.map ℝ (measTensorObj H R0) _ (measTensorObj H R0).str
          (graphLeft f) (μ : Measure ℝ) :=
      ProbabilityMeasure.toMeasure_map μ
    change (((μ.map (Ω' := @MeasCat.of ((measIHomObj R0 R0).carrier × ℝ) m) (graphLeft f)).map
      (Ω' := measTensorObj H R0) mToTensor.1 :
        ProbabilityMeasure (measTensorObj H R0)) :
      Measure (measTensorObj H R0)) =
      ((μ.map (Ω' := measTensorObj H R0) (graphLeft f) :
        ProbabilityMeasure (measTensorObj H R0)) :
      Measure (measTensorObj H R0))
    rw [hmap_outer, hmap_inner, hmap_rhs,
      Measure.map_map mToTensor.2
        ((measurable_graphLeft_separatelyMeasurableSpace (X := H) (Y := R0) f).mono
          le_rfl hsand.2)]
    rfl
  let G_cand : H ⟶ measIHomObj (giryProbMonad.obj R0) (giryProbMonad.obj R0) :=
    measLeftCurryEquiv (giryProbMonad.obj R0) H (giryProbMonad.obj R0)
      ((measBraiding (giryProbMonad.obj R0) H).hom ≫
        stCand ≫
        giryProbMonad.map (measEvalSwap R0 R0))
  have hG_eq : G_cand.1 = giryProbStrengthCandidate R0 R0 := by
    funext f
    refine Subtype.ext <| funext fun μ : ProbabilityMeasure ℝ ↦ ?_
    refine ProbabilityMeasure.toMeasure_injective ?_
    have hgraph : @Measurable R0 (measTensorObj H R0) _ _ (graphLeft f) :=
      measurable_graphLeft_separatelyMeasurableSpace (X := H) (Y := R0) f
    have hcurry :
        (G_cand.1 f).1 μ =
          (μ.map (Ω' := measTensorObj H R0) (graphLeft f)).map (measEvalSwap R0 R0).1 := by
      change (giryProbMonad.map (measEvalSwap R0 R0)).1 (stCand.1 (f, μ)) = _
      rw [hstCand f μ]
      rfl
    have hmap_graph :
        ((μ.map (Ω' := measTensorObj H R0) (graphLeft f) :
          ProbabilityMeasure (measTensorObj H R0)) :
          Measure (measTensorObj H R0)) =
        @Measure.map R0 (measTensorObj H R0) _ (measTensorObj H R0).str
          (graphLeft f) (μ : Measure R0) :=
      ProbabilityMeasure.toMeasure_map μ
    have hmap_eval :
        (((μ.map (Ω' := measTensorObj H R0) (graphLeft f)).map (measEvalSwap R0 R0).1 :
          ProbabilityMeasure R0) : Measure R0) =
        @Measure.map (measTensorObj H R0) R0 (measTensorObj H R0).str _
          (measEvalSwap R0 R0).1
          (μ.map (Ω' := measTensorObj H R0) (graphLeft f) : Measure (measTensorObj H R0)) :=
      ProbabilityMeasure.toMeasure_map (μ.map (Ω' := measTensorObj H R0) (graphLeft f))
    have heval_m :
        @Measurable (measTensorObj H R0) R0 (measTensorObj H R0).str _ (measEvalSwap R0 R0).1 :=
      (measEvalSwap R0 R0).2
    rw [hcurry, giryProbStrengthCandidate_apply R0 R0 f, hmap_eval,
      hmap_graph, Measure.map_map heval_m hgraph]
    have hcomp : ((measEvalSwap R0 R0).1 ∘ graphLeft f) = f.1 := by
      funext x
      exact measEvalSwap_apply R0 R0 (f, x)
    congr 1
  have hmeas_G : Measurable (giryProbStrengthCandidate R0 R0) := by
    rw [← hG_eq]
    exact G_cand.2
  exact not_measurable_giryProbStrengthCandidate_real_witness hmeas_G

/-- Strict two-sided $\sigma$-algebra sandwich (`all.tex:404`): under the hypotheses of
`strict_intermediate_tensor_of_giry_strong`, if `m ≠ Prod.instMeasurableSpace`, then
`Prod.instMeasurableSpace < m` and
`m < separatelyMeasurableSpace (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier ℝ`. -/
theorem strict_intermediate_tensor_sandwich_of_giry_strong (M : MonoidalCategory MeasCat.{0})
    (hUnit : M.tensorUnit = MeasCat.of PUnit)
    (hCarrier : ∀ A B : MeasCat.{0}, (M.tensorObj A B).carrier = (A.carrier × B.carrier))
    {m : MeasurableSpace ((measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier × ℝ)}
    (hTensor :
      M.tensorObj (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)) (MeasCat.of ℝ) =
        @MeasCat.of ((measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier × ℝ) m)
    (hTensorHom : ∀ {A B C D : MeasCat.{0}} (f : A ⟶ B) (g : C ⟶ D) (p : A.carrier × C.carrier),
      (M.tensorHom f g).1 (cast (hCarrier A C).symm p) =
        cast (hCarrier B D).symm (f.1 p.1, g.1 p.2))
    (hLeftUnitorInv : ∀ (Z : MeasCat.{0}) (z : Z.carrier),
      (M.leftUnitor Z).inv.1 z =
        cast (hCarrier M.tensorUnit Z).symm
          (cast (congrArg MeasCat.carrier hUnit).symm PUnit.unit, z))
    (hRightUnitorInv : ∀ (Z : MeasCat.{0}) (z : Z.carrier),
      (M.rightUnitor Z).inv.1 z =
        cast (hCarrier Z M.tensorUnit).symm
          (z, cast (congrArg MeasCat.carrier hUnit).symm PUnit.unit))
    (hLeftUnitorHom : ∀ (Z : MeasCat.{0}) (p : PUnit × Z.carrier),
      (M.leftUnitor Z).hom.1
        (cast (hCarrier M.tensorUnit Z).symm
          (cast (congrArg MeasCat.carrier hUnit).symm p.1, p.2)) = p.2)
    (hRightUnitorHom : ∀ (Z : MeasCat.{0}) (p : Z.carrier × PUnit),
      (M.rightUnitor Z).hom.1
        (cast (hCarrier Z M.tensorUnit).symm
          (p.1, cast (congrArg MeasCat.carrier hUnit).symm p.2)) = p.1)
    (st : @CategoryTheory.Monad.LeftStrength MeasCat.{0} _ M giryProbMonad.{0})
    {mDom :
      MeasurableSpace
        ((measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier × ProbabilityMeasure ℝ)}
    (hTensorDom :
      M.tensorObj (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ))
          (giryProbMonad.obj (MeasCat.of ℝ)) =
        @MeasCat.of
          ((measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier × ProbabilityMeasure ℝ) mDom)
    (hst : ∀ (f : (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier) (μ : ProbabilityMeasure ℝ),
      (giryProbMonad.map (eqToHom hTensor)).1
        ((st.app (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)) (MeasCat.of ℝ)).1
          ((eqToHom hTensorDom.symm).1 (f, μ))) =
        μ.map (Ω' := @MeasCat.of
          ((measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier × ℝ) m) (graphLeft f))
    (hne : Prod.instMeasurableSpace ≠ m) :
    Prod.instMeasurableSpace < m ∧
      m < separatelyMeasurableSpace (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier ℝ := by
  have hsand :
      Prod.instMeasurableSpace ≤ m ∧
        m ≤ separatelyMeasurableSpace (measIHomObj (MeasCat.of ℝ) (MeasCat.of ℝ)).carrier ℝ :=
    normalForm_monoidal_sandwich M hUnit hCarrier hTensor hTensorHom
      hLeftUnitorInv hRightUnitorInv hLeftUnitorHom hRightUnitorHom
  exact ⟨lt_of_le_of_ne hsand.1 hne,
    strict_intermediate_tensor_of_giry_strong M hUnit hCarrier hTensor hTensorHom
      hLeftUnitorInv hRightUnitorInv hLeftUnitorHom hRightUnitorHom st hTensorDom hst⟩

end

end Papers.arxiv_1612_05939
