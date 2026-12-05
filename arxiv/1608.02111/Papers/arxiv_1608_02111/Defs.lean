module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr neighborhoods in
   three-fold difference sets", arXiv:1608.02111 (v1), https://arxiv.org/abs/1608.02111. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LatticeDensity.IntervalBanachDensity
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.Sequence

/-!
# Foundations of Følner Banach Density and Bohr Neighborhoods

Foundational definitions, torus-norm estimates, Følner upper Banach density theory on countable
abelian groups, Bohr-$(k, \eta)$ sets and neighborhoods in discrete and topological abelian groups,
and trigonometric polynomial Bohr neighborhood lemmas in Lean with standard axioms for Griesmer's
*Bohr neighborhoods in three-fold difference sets* (`arXiv:1608.02111v1`, §§1–3.1).

## Main declarations

- **Distance to nearest integer & torus norm**:
  `intDist`, `intDist_def`, `intDist_nonneg`, `intDist_le_half`, `intDist_le_abs_sub_int`,
  `intDist_intCast`, `intDist_neg`, `intDist_add_le`, `norm_coe_unitAddCircle`,
  `norm_unitAddCircle_le_half`, `norm_toCircle_sub_one_le`,
  `four_mul_norm_le_norm_toCircle_sub_one`, `unitAddCircleToCircleHom`,
  `unitAddCircleEquivAdditiveCircle`.
- **Følner sequences & upper Banach density**:
  `IsFolnerSeq`, `exists_isFolnerSeq`, `folnerUpperDensity`, `isCoboundedUnder_folnerRatio`,
  `HasFolnerDensity`,
  `exists_strictMono_hasFolnerDensity_folnerUpperDensity`, `upperBanachDensity`,
  `upperBanachDensity_eq_sSup_folnerUpperDensity`,
  `exists_hasFolnerDensity_upperBanachDensity`, `upperBanachDensity_nonneg`,
  `upperBanachDensity_le_one`, `upperBanachDensity_univ`, `upperBanachDensity_empty`,
  `upperBanachDensity_mono`, `upperBanachDensity_vadd`, `upperBanachDensity_union_le`,
  `upperBanachDensity_le_diff_add`, `upperBanachDensity_int_eq`.
- **Bohr sets & Bohr neighborhoods**:
  `IsIntBohrSet`, `bohrSetOf`, `IsBohrSet`, `IsBohrNhds`, `isBohrSet_iff_fin_tuple`,
  `isBohrSet_int_iff_isIntBohrSet`, `IsExactCardBohrSet`, `not_exists_isExactCardBohrSet_zmod_two`,
  `topBohrSetOf`, `IsTopBohrSet`, `IsTopBohrNhds`, `isTopBohrSet_iff_fin_tuple`,
  `IsBohrSet.mono_params`, `IsTopBohrSet.mono_params`.
- **Discrete and topological Bohr neighborhood lemmas**:
  `bohrSet_subset_circle_hom_sub_one_lt`, `topBohrSet_subset_character_sub_one_lt`,
  `exists_isBohrSet_subset_preimage`, `exists_isTopBohrNhds_re_trigPoly_pos`,
  `exists_nhds_forall_isTopBohrNhds_half`, `exists_isOpen_forall_contains_isTopBohrNhds_half`,
  `lemBohrIsOpen_literal_counterexample`.

## Source correspondence

Corresponds to `ThreefoldDifferences.tex` (`arXiv:1608.02111v1`):
- Section 1: `intDist`, `IsIntBohrSet`.
- Section 2: `IsFolnerSeq`, `exists_isFolnerSeq`, `folnerUpperDensity`, `HasFolnerDensity`,
  `upperBanachDensity`, `exists_hasFolnerDensity_upperBanachDensity`, `upperBanachDensity_int_eq`,
  `bohrSetOf`, `IsBohrSet`, `IsBohrNhds`, `isBohrSet_int_iff_isIntBohrSet`.
- Observation 2.1: `bohrSet_subset_circle_hom_sub_one_lt`.
- Definition 3.1 & Observation 3.2: `topBohrSetOf`, `IsTopBohrSet`, `IsTopBohrNhds`,
  `topBohrSet_subset_character_sub_one_lt`.
- Lemma 3.3: `exists_isBohrSet_subset_preimage`.
- Lemma 3.4: `exists_isTopBohrNhds_re_trigPoly_pos`.
- Lemma 3.5: `exists_nhds_forall_isTopBohrNhds_half`,
  `exists_isOpen_forall_contains_isTopBohrNhds_half`, `lemBohrIsOpen_literal_counterexample`.

## Formalization notes

- **Bohr-$(k, \eta)$ dimension convention (`|S| ≤ k` vs. `|S| = k`)**: Section 1 defines integer
  Bohr-$(k, \eta)$ sets via $k$-tuples $s_1, \dots, s_k \in \mathbb{R}$ (allowing repeated
  frequencies, hence at most $k$ distinct characters), whereas Sections 2.2 and 3.1 write $|S| = k$.
  Requiring $k$ pairwise distinct homomorphisms fails on finite groups with $|\widehat{\Gamma}| < k$
  (`not_exists_isExactCardBohrSet_zmod_two`) and under pullback along non-surjective $\rho$ in
  Lemma 3.3. Modeling Bohr-$(k, \eta)$ sets via `S.card ≤ k` reconciles all sections uniformly.
- **Omitted positivity hypothesis in Lemma 3.4** (Section 3.1, line 126):
  `exists_isTopBohrNhds_re_trigPoly_pos` includes `hc : 0 < c`, required for
  $\eta = c / (2\pi |S|) > 0$ and non-vacuity at $c = 0$.
- **Containment vs. exact equality in Lemma 3.5** (Section 3.1, line 143): literal symmetry of Bohr
  neighborhoods rules out $U$ equaling a Bohr neighborhood of nearby shifts
  (`lemBohrIsOpen_literal_counterexample`); `exists_nhds_forall_isTopBohrNhds_half` and
  `exists_isOpen_forall_contains_isTopBohrNhds_half` prove containment of a Bohr-$(k, \eta / 2)$
  neighborhood as used in Section 4.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped BigOperators Pointwise symmDiff

namespace Papers.arxiv_1608_02111

/-! ### 1. Distance to Nearest Integer and Torus Norm -/

section TorusNorm

/-- Distance from a real number $t$ to the nearest integer: $\|t\| = |t - \mathrm{round}(t)|$. -/
def intDist (t : ℝ) : ℝ := |t - round t|

/-- Definitional unfolding of `intDist`. -/
theorem intDist_def (t : ℝ) : intDist t = |t - round t| := rfl

@[simp]
theorem intDist_nonneg (t : ℝ) : 0 ≤ intDist t := abs_nonneg _

/-- For every $t \in \mathbb{R}$ and $n \in \mathbb{Z}$, $\|t\| \le |t - n|$. -/
theorem intDist_le_abs_sub_int (t : ℝ) (n : ℤ) : intDist t ≤ |t - n| :=
  round_le t n

/-- Every real number lies within $1/2$ of an integer: $\|t\| \le 1/2$. -/
theorem intDist_le_half (t : ℝ) : intDist t ≤ 1 / 2 := by
  simpa only [intDist_def, one_div] using abs_sub_round t

@[simp, grind =]
theorem intDist_intCast (n : ℤ) : intDist (n : ℝ) = 0 := by
  refine le_antisymm ?_ (intDist_nonneg _)
  simpa using intDist_le_abs_sub_int (n : ℝ) n

@[simp]
theorem intDist_zero : intDist 0 = 0 := by
  simpa using intDist_intCast 0

/-- Exact bridge between `UnitAddCircle` norm and `intDist`:
$\|(t : \mathbb{R}/\mathbb{Z})\| = \|t\|$. -/
@[simp, grind =]
theorem norm_coe_unitAddCircle (t : ℝ) : ‖(t : UnitAddCircle)‖ = intDist t :=
  UnitAddCircle.norm_eq

@[simp, grind =]
theorem intDist_neg (t : ℝ) : intDist (-t) = intDist t := by
  rw [← norm_coe_unitAddCircle, ← norm_coe_unitAddCircle, QuotientAddGroup.mk_neg, norm_neg]

/-- Subadditivity of distance to the nearest integer: $\|s + t\| \le \|s\| + \|t\|$. -/
theorem intDist_add_le (s t : ℝ) : intDist (s + t) ≤ intDist s + intDist t := by
  rw [← norm_coe_unitAddCircle, ← norm_coe_unitAddCircle, ← norm_coe_unitAddCircle,
    QuotientAddGroup.mk_add]
  exact norm_add_le _ _

@[simp]
theorem intDist_add_intCast (t : ℝ) (n : ℤ) : intDist (t + n) = intDist t := by
  rw [← norm_coe_unitAddCircle, ← norm_coe_unitAddCircle]
  have hcoe : ((t + n : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
    rw [QuotientAddGroup.eq]
    simp [AddSubgroup.mem_zmultiples_iff]
  rw [hcoe]

/-- Norm upper bound on `UnitAddCircle`: $\|u\| \le 1/2$ for all $u \in \mathbb{R}/\mathbb{Z}$. -/
theorem norm_unitAddCircle_le_half (u : UnitAddCircle) : ‖u‖ ≤ 1 / 2 := by
  simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := u) one_ne_zero

/-- Upper chord-arc inequality on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$:
$|e^{2\pi i u} - 1| \le 2\pi \|u\|$. -/
theorem norm_toCircle_sub_one_le (u : UnitAddCircle) :
    ‖(AddCircle.toCircle u : ℂ) - 1‖ ≤ 2 * Real.pi * ‖u‖ := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    let y : ℝ := x - round x
    have hy_coe : (y : UnitAddCircle) = (x : UnitAddCircle) := by
      rw [QuotientAddGroup.eq]
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨round x, ?_⟩
      simp [y]
    rw [← hy_coe, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
      mul_comm (↑(2 * Real.pi * y)) Complex.I]
    have hle := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * y)
    have hnorm : ‖2 * Real.pi * y‖ = 2 * Real.pi * |y| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have hy_norm : ‖(y : UnitAddCircle)‖ = |y| := by
      rw [hy_coe, norm_coe_unitAddCircle, intDist_def]
    rw [hy_norm]
    exact hle.trans_eq hnorm

/-- Lower chord-arc inequality on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$:
$4 \|u\| \le |e^{2\pi i u} - 1|$. -/
theorem four_mul_norm_le_norm_toCircle_sub_one (u : UnitAddCircle) :
    4 * ‖u‖ ≤ ‖(AddCircle.toCircle u : ℂ) - 1‖ := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    let y : ℝ := x - round x
    have hy_coe : (y : UnitAddCircle) = (x : UnitAddCircle) := by
      rw [QuotientAddGroup.eq]
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨round x, ?_⟩
      simp [y]
    have hy_abs : |y| ≤ 1 / 2 := by
      simpa [y, one_div] using abs_sub_round x
    have hy_norm : ‖(y : UnitAddCircle)‖ = |y| := by
      rw [hy_coe, norm_coe_unitAddCircle, intDist_def]
    rw [← hy_coe, hy_norm, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
      mul_comm (↑(2 * Real.pi * y)) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
      Real.norm_ofNat, Real.norm_eq_abs]
    have harg : 2 * Real.pi * y / 2 = Real.pi * y := by ring
    rw [harg]
    have hpi_y : |Real.pi * y| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hsin := Real.mul_abs_le_abs_sin hpi_y
    have hcalc : 2 * (2 / Real.pi * |Real.pi * y|) = 4 * |y| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_ne_zero]
      ring
    linarith

/-- The exponential homomorphism $e_1 : \mathbb{R}/\mathbb{Z} \to \mathrm{Additive}(\mathcal{S}^1)$
given by $t \mapsto \exp(2\pi i t)$. -/
def unitAddCircleToCircleHom : UnitAddCircle →+ Additive Circle where
  toFun u := Additive.ofMul (AddCircle.toCircle u)
  map_zero' := by
    change Additive.ofMul (AddCircle.toCircle (0 : UnitAddCircle)) = 0
    rw [AddCircle.toCircle_zero, ofMul_one]
  map_add' x y := by
    change Additive.ofMul (AddCircle.toCircle (x + y)) =
      Additive.ofMul (AddCircle.toCircle x * AddCircle.toCircle y)
    rw [AddCircle.toCircle_add]

@[simp, grind =]
theorem unitAddCircleToCircleHom_apply (u : UnitAddCircle) :
    Additive.toMul (unitAddCircleToCircleHom u) = AddCircle.toCircle u := rfl

/-- Topological additive group isomorphism $\mathbb{R}/\mathbb{Z} \simeqₜ+
\mathrm{Additive}(\mathcal{S}^1)$ induced by $t \mapsto \exp(2\pi i t)$. -/
def unitAddCircleEquivAdditiveCircle : UnitAddCircle ≃ₜ+ Additive Circle where
  toFun u := Additive.ofMul (AddCircle.homeomorphCircle one_ne_zero u)
  invFun z := (AddCircle.homeomorphCircle one_ne_zero).symm (Additive.toMul z)
  left_inv u := (AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply u
  right_inv z := (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply (Additive.toMul z)
  map_add' x y := by
    change Additive.ofMul (AddCircle.homeomorphCircle one_ne_zero (x + y)) =
      Additive.ofMul (AddCircle.homeomorphCircle one_ne_zero x *
        AddCircle.homeomorphCircle one_ne_zero y)
    simp only [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
  continuous_toFun := (AddCircle.homeomorphCircle one_ne_zero).continuous
  continuous_invFun := (AddCircle.homeomorphCircle one_ne_zero).symm.continuous

@[simp, grind =]
theorem unitAddCircleEquivAdditiveCircle_apply (u : UnitAddCircle) :
    Additive.toMul (unitAddCircleEquivAdditiveCircle u) = AddCircle.toCircle u :=
  AddCircle.homeomorphCircle_apply one_ne_zero u

@[simp, grind =]
theorem toCircle_unitAddCircleEquivAdditiveCircle_symm (z : Additive Circle) :
    AddCircle.toCircle (unitAddCircleEquivAdditiveCircle.symm z) = Additive.toMul z := by
  rw [← unitAddCircleEquivAdditiveCircle_apply, unitAddCircleEquivAdditiveCircle.apply_symm_apply]

end TorusNorm

/-! ### 2. Følner Sequences and Upper Banach Density on Countable Abelian Groups -/

section FolnerBanachDensity

section UpperDensityOnType

variable {Γ : Type*}

/-- The **upper density** $\overline{d}_{\mathbf{\Phi}}(A) = \limsup_{n \to \infty}
|A \cap \Phi_n| / |\Phi_n|$ of $A \subseteq \Gamma$ with respect to $\mathbf{\Phi}$. -/
def folnerUpperDensity (Φ : ℕ → Finset Γ) (A : Set Γ) : ℝ :=
  Filter.limsup (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)) atTop

/-- Definitional unfolding of `folnerUpperDensity`. -/
theorem folnerUpperDensity_def (Φ : ℕ → Finset Γ) (A : Set Γ) :
    folnerUpperDensity Φ A =
      Filter.limsup (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)) atTop :=
  rfl

private lemma folnerRatio_nonneg (Φ : ℕ → Finset Γ) (A : Set Γ) (n : ℕ) :
    0 ≤ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ) := by positivity

private lemma folnerRatio_le_one (Φ : ℕ → Finset Γ) (A : Set Γ) (n : ℕ) :
    (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ) ≤ 1 := by
  rcases (Φ n).eq_empty_or_nonempty with he | hne
  · simp [he]
  · rw [div_le_one (Nat.cast_pos.mpr hne.card_pos)]
    have hle : (A ∩ (Φ n : Set Γ)).ncard ≤ (Φ n).card :=
      (Set.ncard_le_ncard Set.inter_subset_right (Φ n).finite_toSet).trans_eq
        (Set.ncard_coe_finset (Φ n))
    exact_mod_cast hle

/-- The sequence of Følner intersection ratios is bounded above by $1$ along `atTop`. -/
theorem isBoundedUnder_folnerRatio (Φ : ℕ → Finset Γ) (A : Set Γ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)) :=
  ⟨1, Filter.eventually_map.mpr (Eventually.of_forall (folnerRatio_le_one Φ A))⟩

private lemma isBoundedUnder_ge_folnerRatio (Φ : ℕ → Finset Γ) (A : Set Γ) :
    Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)) :=
  ⟨0, Filter.eventually_map.mpr (Eventually.of_forall (folnerRatio_nonneg Φ A))⟩

/-- The sequence of Følner intersection ratios is cobounded below by $0$ along `atTop`. -/
theorem isCoboundedUnder_folnerRatio (Φ : ℕ → Finset Γ) (A : Set Γ) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le atTop (folnerRatio_nonneg Φ A)

/-- `folnerUpperDensity Φ A` is nonnegative. -/
theorem folnerUpperDensity_nonneg (Φ : ℕ → Finset Γ) (A : Set Γ) :
    0 ≤ folnerUpperDensity Φ A :=
  Filter.le_limsup_of_frequently_le (Eventually.of_forall (folnerRatio_nonneg Φ A)).frequently
    (isBoundedUnder_folnerRatio Φ A)

/-- `folnerUpperDensity Φ A` is at most $1$. -/
theorem folnerUpperDensity_le_one (Φ : ℕ → Finset Γ) (A : Set Γ) :
    folnerUpperDensity Φ A ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_folnerRatio Φ A)
    (Eventually.of_forall (folnerRatio_le_one Φ A))

/-- Monotonicity of `folnerUpperDensity` in the subset $A$. -/
theorem folnerUpperDensity_mono (Φ : ℕ → Finset Γ) {A B : Set Γ} (hAB : A ⊆ B) :
    folnerUpperDensity Φ A ≤ folnerUpperDensity Φ B := by
  refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    (isCoboundedUnder_folnerRatio Φ A) (isBoundedUnder_folnerRatio Φ B)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ hAB)
    ((Φ n).finite_toSet.subset Set.inter_subset_right)

/-- Finite subadditivity of `folnerUpperDensity`:
$\overline{d}_{\mathbf{\Phi}}(A \cup B) \le \overline{d}_{\mathbf{\Phi}}(A) +
\overline{d}_{\mathbf{\Phi}}(B)$. -/
theorem folnerUpperDensity_union_le (Φ : ℕ → Finset Γ) (A B : Set Γ) :
    folnerUpperDensity Φ (A ∪ B) ≤ folnerUpperDensity Φ A + folnerUpperDensity Φ B := by
  let uA : ℕ → ℝ := fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)
  let uB : ℕ → ℝ := fun n ↦ (((B ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)
  have hpt : ∀ n, ((((A ∪ B) ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ) ≤
      (uA + uB) n := fun n ↦ by
    dsimp only [Pi.add_apply, uA, uB]
    rw [← add_div, Set.union_inter_distrib_right]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_union_le (A ∩ (Φ n : Set Γ)) (B ∩ (Φ n : Set Γ))
  have hsum_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (uA + uB) :=
    ⟨2, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ by
      dsimp only [Pi.add_apply]
      linarith [folnerRatio_le_one Φ A n, folnerRatio_le_one Φ B n])⟩
  calc folnerUpperDensity Φ (A ∪ B)
      ≤ Filter.limsup (uA + uB) atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hpt)
          (isCoboundedUnder_folnerRatio Φ (A ∪ B)) hsum_bdd
    _ ≤ folnerUpperDensity Φ A + folnerUpperDensity Φ B :=
        limsup_add_le (isBoundedUnder_ge_folnerRatio Φ A) (isBoundedUnder_folnerRatio Φ A)
          (isCoboundedUnder_folnerRatio Φ B) (isBoundedUnder_folnerRatio Φ B)

end UpperDensityOnType

section ArbitraryGroup

variable {Γ : Type*} [AddCommGroup Γ]

/-- A **Følner sequence** on an additive abelian group $\Gamma$ is a sequence $(\Phi_n)_{n \in
\mathbb{N}}$ of nonempty finite subsets of $\Gamma$ such that
$\lim_{n \to \infty} |\Phi_n \triangle (\Phi_n + \gamma)| / |\Phi_n| = 0$ for every $\gamma \in
\Gamma$. -/
def IsFolnerSeq (Φ : ℕ → Finset Γ) : Prop :=
  (∀ n, (Φ n).Nonempty) ∧
    ∀ γ : Γ, Tendsto
      (fun n ↦ ((((Φ n : Set Γ) ∆ ((· + γ) '' (Φ n : Set Γ))).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ))
      atTop (𝓝 0)

/-- Definitional unfolding of `IsFolnerSeq`. -/
theorem isFolnerSeq_def (Φ : ℕ → Finset Γ) :
    IsFolnerSeq Φ = ((∀ n, (Φ n).Nonempty) ∧
      ∀ γ : Γ, Tendsto
        (fun n ↦ ((((Φ n : Set Γ) ∆ ((· + γ) '' (Φ n : Set Γ))).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ))
        atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isFolnerSeq_iff (Φ : ℕ → Finset Γ) :
    IsFolnerSeq Φ ↔ (∀ n, (Φ n).Nonempty) ∧
      ∀ γ : Γ, Tendsto
        (fun n ↦ ((((Φ n : Set Γ) ∆ ((· + γ) '' (Φ n : Set Γ))).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ))
        atTop (𝓝 0) := Iff.rfl

/-- Under `[DecidableEq Γ]`, `IsFolnerSeq Φ` coincides with the `Finset` symmetric-difference
characterization $\lim_{n \to \infty} |\Phi_n \triangle (\Phi_n.\mathrm{image}(\cdot + \gamma))| /
|\Phi_n| = 0$. -/
theorem isFolnerSeq_iff_finset [DecidableEq Γ] (Φ : ℕ → Finset Γ) :
    IsFolnerSeq Φ ↔ (∀ n, (Φ n).Nonempty) ∧
      ∀ γ : Γ, Tendsto
        (fun n ↦ (((symmDiff (Φ n) ((Φ n).image (· + γ))).card : ℕ) : ℝ) / ((Φ n).card : ℝ))
        atTop (𝓝 0) := by
  refine and_congr_right fun _ ↦ forall_congr' fun γ ↦ ?_
  have heq : (fun n ↦ ((((Φ n : Set Γ) ∆ ((· + γ) '' (Φ n : Set Γ))).ncard : ℕ) : ℝ) /
      ((Φ n).card : ℝ)) =
      fun n ↦ (((symmDiff (Φ n) ((Φ n).image (· + γ))).card : ℕ) : ℝ) / ((Φ n).card : ℝ) := by
    ext n
    rw [← Finset.coe_image, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
  rw [heq]

/-- Every strictly increasing subsequence of a Følner sequence is a Følner sequence. -/
theorem IsFolnerSeq.comp_strictMono {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) : IsFolnerSeq (Φ ∘ σ) :=
  ⟨fun k ↦ hΦ.1 (σ k), fun γ ↦ (hΦ.2 γ).comp hσ.tendsto_atTop⟩

private lemma abs_ncard_preimage_add_sub_le (F : Finset Γ) (A : Set Γ) (γ : Γ) :
    |((((fun x ↦ x + γ) ⁻¹' A ∩ (F : Set Γ)).ncard : ℕ) : ℝ) -
        (((A ∩ (F : Set Γ)).ncard : ℕ) : ℝ)| ≤
      ((((F : Set Γ) ∆ ((· + γ) '' (F : Set Γ))).ncard : ℕ) : ℝ) := by
  classical
  have hinj : Function.Injective (· + γ : Γ → Γ) := add_left_injective γ
  have himg : (· + γ) '' ((fun x ↦ x + γ) ⁻¹' A ∩ (F : Set Γ)) =
      A ∩ ((· + γ) '' (F : Set Γ)) := by
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨x, ⟨hxA, hxF⟩, rfl⟩; exact ⟨hxA, x, hxF, rfl⟩
    · rintro ⟨hyA, x, hxF, rfl⟩; exact ⟨x, ⟨hyA, hxF⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ hinj, himg]
  let S₁ : Set Γ := A ∩ ((· + γ) '' (F : Set Γ))
  let S₂ : Set Γ := A ∩ (F : Set Γ)
  let D : Set Γ := (F : Set Γ) ∆ ((· + γ) '' (F : Set Γ))
  have hfinF : (F : Set Γ).Finite := F.finite_toSet
  have hfinFγ : ((· + γ) '' (F : Set Γ)).Finite := hfinF.image _
  have hfinD : D.Finite := hfinF.sdiff.union hfinFγ.sdiff
  have hsub₁ : S₁ ⊆ S₂ ∪ D := fun x ⟨hxA, hxFγ⟩ ↦
    if hxF : x ∈ (F : Set Γ) then Or.inl ⟨hxA, hxF⟩ else Or.inr (Or.inr ⟨hxFγ, hxF⟩)
  have hsub₂ : S₂ ⊆ S₁ ∪ D := fun x ⟨hxA, hxF⟩ ↦
    if hxFγ : x ∈ (· + γ) '' (F : Set Γ) then Or.inl ⟨hxA, hxFγ⟩ else Or.inr (Or.inl ⟨hxF, hxFγ⟩)
  have hle₁ : S₁.ncard ≤ S₂.ncard + D.ncard :=
    (Set.ncard_le_ncard hsub₁ ((hfinF.subset Set.inter_subset_right).union hfinD)).trans
      (Set.ncard_union_le S₂ D)
  have hle₂ : S₂.ncard ≤ S₁.ncard + D.ncard :=
    (Set.ncard_le_ncard hsub₂ ((hfinFγ.subset Set.inter_subset_right).union hfinD)).trans
      (Set.ncard_union_le S₁ D)
  have hcast₁ : ((S₁.ncard : ℕ) : ℝ) ≤ ((S₂.ncard : ℕ) : ℝ) + ((D.ncard : ℕ) : ℝ) := by
    exact_mod_cast hle₁
  have hcast₂ : ((S₂.ncard : ℕ) : ℝ) ≤ ((S₁.ncard : ℕ) : ℝ) + ((D.ncard : ℕ) : ℝ) := by
    exact_mod_cast hle₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Along a Følner sequence $\mathbf{\Phi}$, shifting $A$ by $(x \mapsto x + \gamma)^{-1}(A)$
changes the Følner intersection ratios by $o(1)$ as $n \to \infty$. -/
theorem tendsto_folnerRatio_preimage_add_sub {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ)
    (A : Set Γ) (γ : Γ) :
    Tendsto (fun n ↦
      ((((fun x ↦ x + γ) ⁻¹' A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ) -
        (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n ↦ ?_) (hΦ.2 γ)
  have hdenom : |((Φ n).card : ℝ)| = ((Φ n).card : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, ← sub_div, abs_div, hdenom]
  exact div_le_div_of_nonneg_right (abs_ncard_preimage_add_sub_le (Φ n) A γ) (Nat.cast_nonneg _)

/-- Translation invariance of `folnerUpperDensity` under preimage shifts along a Følner sequence. -/
theorem folnerUpperDensity_preimage_add {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ)
    (A : Set Γ) (γ : Γ) :
    folnerUpperDensity Φ ((fun x ↦ x + γ) ⁻¹' A) = folnerUpperDensity Φ A := by
  let u : ℕ → ℝ := fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)
  let v : ℕ → ℝ := fun n ↦
    ((((fun x ↦ x + γ) ⁻¹' A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)
  let d : ℕ → ℝ := fun n ↦ v n - u n
  have hd : Tendsto d atTop (𝓝 0) := tendsto_folnerRatio_preimage_add_sub hΦ A γ
  have hnd : Tendsto (-d) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ -d n) atTop (𝓝 0) := by simpa using hd.neg
    exact h0
  refine le_antisymm ?_ ?_
  · have heq : v = u + d := funext fun n ↦ by dsimp [d]; ring
    calc folnerUpperDensity Φ ((fun x ↦ x + γ) ⁻¹' A)
        = Filter.limsup (u + d) atTop := by rw [folnerUpperDensity_def, ← heq]
      _ ≤ Filter.limsup u atTop + Filter.limsup d atTop :=
          limsup_add_le (isBoundedUnder_ge_folnerRatio Φ A) (isBoundedUnder_folnerRatio Φ A)
            hd.isCoboundedUnder_le hd.isBoundedUnder_le
      _ = folnerUpperDensity Φ A := by rw [hd.limsup_eq, add_zero, folnerUpperDensity_def]
  · have heq : u = v + -d := funext fun n ↦ by dsimp [d]; ring
    calc folnerUpperDensity Φ A
        = Filter.limsup (v + -d) atTop := by rw [folnerUpperDensity_def, ← heq]
      _ ≤ Filter.limsup v atTop + Filter.limsup (-d) atTop :=
          limsup_add_le (isBoundedUnder_ge_folnerRatio Φ _) (isBoundedUnder_folnerRatio Φ _)
            hnd.isCoboundedUnder_le hnd.isBoundedUnder_le
      _ = folnerUpperDensity Φ ((fun x ↦ x + γ) ⁻¹' A) := by
          rw [hnd.limsup_eq, add_zero, folnerUpperDensity_def]

/-- Translation invariance of `folnerUpperDensity` under `γ +ᵥ A` along a Følner sequence. -/
theorem folnerUpperDensity_vadd {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ) (A : Set Γ) (γ : Γ) :
    folnerUpperDensity Φ (γ +ᵥ A) = folnerUpperDensity Φ A := by
  have heq : γ +ᵥ A = (fun x ↦ x + -γ) ⁻¹' A := by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_preimage, vadd_eq_add]
    exact ⟨by rintro ⟨a, ha, rfl⟩; simpa [add_comm] using ha,
      fun hx ↦ ⟨x + -γ, hx, by abel⟩⟩
  rw [heq, folnerUpperDensity_preimage_add hΦ A (-γ)]

/-- Predicate stating that $\mathbf{\Phi}$ is a Følner sequence along which $A$ has convergent
density $d_{\mathbf{\Phi}}(A) = d$:
$\lim_{n \to \infty} |A \cap \Phi_n| / |\Phi_n| = d$. -/
def HasFolnerDensity (Φ : ℕ → Finset Γ) (A : Set Γ) (d : ℝ) : Prop :=
  IsFolnerSeq Φ ∧
    Tendsto (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)) atTop (𝓝 d)

/-- Definitional unfolding of `HasFolnerDensity`. -/
theorem hasFolnerDensity_def (Φ : ℕ → Finset Γ) (A : Set Γ) (d : ℝ) :
    HasFolnerDensity Φ A d = (IsFolnerSeq Φ ∧
      Tendsto (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)) atTop (𝓝 d)) :=
  rfl

@[simp, grind =]
theorem hasFolnerDensity_iff (Φ : ℕ → Finset Γ) (A : Set Γ) (d : ℝ) :
    HasFolnerDensity Φ A d ↔ IsFolnerSeq Φ ∧
      Tendsto (fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)) atTop (𝓝 d) :=
  Iff.rfl

/-- If `HasFolnerDensity Φ A d`, then $d = \overline{d}_{\mathbf{\Phi}}(A)$. -/
theorem HasFolnerDensity.eq_folnerUpperDensity {Φ : ℕ → Finset Γ} {A : Set Γ} {d : ℝ}
    (h : HasFolnerDensity Φ A d) : d = folnerUpperDensity Φ A :=
  h.2.limsup_eq.symm

/-- If `HasFolnerDensity Φ A d`, then $0 \le d \le 1$. -/
theorem HasFolnerDensity.bounds {Φ : ℕ → Finset Γ} {A : Set Γ} {d : ℝ}
    (h : HasFolnerDensity Φ A d) : 0 ≤ d ∧ d ≤ 1 := by
  rw [h.eq_folnerUpperDensity]
  exact ⟨folnerUpperDensity_nonneg Φ A, folnerUpperDensity_le_one Φ A⟩

/-- Every Følner sequence $\mathbf{\Phi}$ admits a strictly increasing subsequence
$\mathbf{\Phi} \circ \sigma$ along which the density of $A$ converges to
$\overline{d}_{\mathbf{\Phi}}(A)$. -/
theorem exists_strictMono_hasFolnerDensity_folnerUpperDensity {Φ : ℕ → Finset Γ}
    (hΦ : IsFolnerSeq Φ) (A : Set Γ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ HasFolnerDensity (Φ ∘ σ) A (folnerUpperDensity Φ A) := by
  let u : ℕ → ℝ := fun n ↦ (((A ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)
  let d : ℝ := folnerUpperDensity Φ A
  have hfreq : ∀ k : ℕ, ∃ᶠ n : ℕ in atTop, |u n - d| < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hf1 : ∃ᶠ n : ℕ in atTop, d - 1 / ((k : ℝ) + 1) < u n :=
      Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_folnerRatio Φ A) (sub_lt_self d hpos)
    have he1 : ∀ᶠ n : ℕ in atTop, u n < d + 1 / ((k : ℝ) + 1) :=
      Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right d hpos)
        (isBoundedUnder_folnerRatio Φ A)
    exact (hf1.and_eventually he1).mono fun n ⟨h1, h2⟩ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨σ, hmono, hspec⟩ := Filter.extraction_forall_of_frequently hfreq
  refine ⟨σ, hmono, hΦ.comp_strictMono hmono, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hev := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
  refine hev.mono fun k hk ↦ ?_
  rw [Real.dist_eq]
  exact (hspec k).trans hk

/-- The **upper Banach density** of $A \subseteq \Gamma$ (§2.1):
$d^*(A) = \sup \{ d_{\mathbf{\Phi}}(A) : \mathbf{\Phi} \text{ is a Følner sequence where }
d_{\mathbf{\Phi}}(A) \text{ exists} \}$. -/
def upperBanachDensity (A : Set Γ) : ℝ :=
  sSup {d : ℝ | ∃ Φ : ℕ → Finset Γ, HasFolnerDensity Φ A d}

/-- Definitional unfolding of `upperBanachDensity`. -/
theorem upperBanachDensity_def (A : Set Γ) :
    upperBanachDensity A = sSup {d : ℝ | ∃ Φ : ℕ → Finset Γ, HasFolnerDensity Φ A d} := rfl

private lemma bddAbove_folnerDensitySet (A : Set Γ) :
    BddAbove {d : ℝ | ∃ Φ : ℕ → Finset Γ, HasFolnerDensity Φ A d} :=
  ⟨1, fun _ ⟨_, h⟩ ↦ h.bounds.2⟩

private lemma bddAbove_folnerUpperDensitySet (A : Set Γ) :
    BddAbove {d : ℝ | ∃ Φ : ℕ → Finset Γ, IsFolnerSeq Φ ∧ folnerUpperDensity Φ A = d} :=
  ⟨1, fun _ ⟨Φ, _, hd⟩ ↦ hd ▸ folnerUpperDensity_le_one Φ A⟩

/-- For every Følner sequence $\mathbf{\Phi}$, $\overline{d}_{\mathbf{\Phi}}(A) \le d^*(A)$. -/
theorem folnerUpperDensity_le_upperBanachDensity {Φ : ℕ → Finset Γ} (hΦ : IsFolnerSeq Φ)
    (A : Set Γ) : folnerUpperDensity Φ A ≤ upperBanachDensity A := by
  obtain ⟨σ, _, hdens⟩ := exists_strictMono_hasFolnerDensity_folnerUpperDensity hΦ A
  exact le_csSup (bddAbove_folnerDensitySet A) ⟨Φ ∘ σ, hdens⟩

/-- If `HasFolnerDensity Φ A d`, then $d \le d^*(A)$. -/
theorem HasFolnerDensity.le_upperBanachDensity {Φ : ℕ → Finset Γ} {A : Set Γ} {d : ℝ}
    (h : HasFolnerDensity Φ A d) : d ≤ upperBanachDensity A :=
  le_csSup (bddAbove_folnerDensitySet A) ⟨Φ, h⟩

end ArbitraryGroup

section CountableGroup

variable {Γ : Type*} [AddCommGroup Γ] [Countable Γ]

variable (Γ) in
/-- Every countable additive abelian group admits a Følner sequence. -/
theorem exists_isFolnerSeq :
    ∃ Φ : ℕ → Finset Γ, IsFolnerSeq Φ := by
  classical
  let G := Multiplicative Γ
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := discreteTopology_bot G
  have _ : IsTopologicalGroup G := {}
  have _ : Countable G := Countable.of_equiv Γ Multiplicative.ofAdd
  have hamen : TauCeti.Amenable G := TauCeti.Amenable.of_commGroup
  have hfoelner : TauCeti.HasFoelnerSets G := TauCeti.Amenable.hasFoelnerSets
  obtain ⟨F, hne, hlim⟩ := (TauCeti.hasFoelnerSets_iff_exists_seq (G := G)).mp hfoelner
  let emb : G ↪ Γ := ⟨Multiplicative.toAdd, Multiplicative.toAdd.injective⟩
  let Φ : ℕ → Finset Γ := fun n ↦ (F n).map emb
  refine ⟨Φ, ?_⟩
  rw [isFolnerSeq_iff_finset]
  refine ⟨fun n ↦ Finset.map_nonempty.mpr (hne n), fun γ ↦ ?_⟩
  have hγ := hlim (Multiplicative.ofAdd γ)
  refine hγ.congr fun n ↦ ?_
  have hcard : (Φ n).card = (F n).card := Finset.card_map emb
  have himg : (Φ n).image (· + γ) = (Multiplicative.ofAdd γ • F n).map emb := by
    ext x
    simp only [Φ, emb, Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_smul_finset, smul_eq_mul]
    exact ⟨fun ⟨_, ⟨g, hg, hy⟩, hx⟩ ↦ hx ▸ hy ▸
        ⟨Multiplicative.ofAdd γ * g, ⟨g, hg, rfl⟩, by rw [toAdd_mul, toAdd_ofAdd, add_comm]⟩,
      fun ⟨_, ⟨g, hg, hmul⟩, hx⟩ ↦ hx ▸ hmul ▸
        ⟨Multiplicative.toAdd g, ⟨g, hg, rfl⟩, by rw [toAdd_mul, toAdd_ofAdd, add_comm]⟩⟩
  have hsymm : symmDiff (Φ n) ((Φ n).image (· + γ)) =
      (symmDiff (Multiplicative.ofAdd γ • F n) (F n)).map emb := by
    rw [himg, symmDiff_comm]
    ext x
    simp only [Φ, emb, Finset.mem_symmDiff, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨⟨g, hg, rfl⟩, hnot⟩ | ⟨⟨g, hg, rfl⟩, hnot⟩)
      · exact ⟨g, Or.inl ⟨hg, fun hg' ↦ hnot ⟨g, hg', rfl⟩⟩, rfl⟩
      · exact ⟨g, Or.inr ⟨hg, fun hg' ↦ hnot ⟨g, hg', rfl⟩⟩, rfl⟩
    · rintro ⟨g, hg | hg, rfl⟩
      · exact Or.inl ⟨⟨g, hg.1, rfl⟩, fun ⟨g', hg', heq⟩ ↦
          hg.2 (Multiplicative.toAdd.injective heq ▸ hg')⟩
      · exact Or.inr ⟨⟨g, hg.1, rfl⟩, fun ⟨g', hg', heq⟩ ↦
          hg.2 (Multiplicative.toAdd.injective heq ▸ hg')⟩
  rw [hcard, hsymm, Finset.card_map]

private lemma nonempty_folnerDensitySet (A : Set Γ) :
    {d : ℝ | ∃ Φ : ℕ → Finset Γ, HasFolnerDensity Φ A d}.Nonempty := by
  obtain ⟨Φ, hΦ⟩ := exists_isFolnerSeq Γ
  obtain ⟨σ, _, hdens⟩ := exists_strictMono_hasFolnerDensity_folnerUpperDensity hΦ A
  exact ⟨folnerUpperDensity Φ A, Φ ∘ σ, hdens⟩

/-- On a countable abelian group, `upperBanachDensity A` equals the supremum of
`folnerUpperDensity Φ A` over all Følner sequences $\mathbf{\Phi}$. -/
theorem upperBanachDensity_eq_sSup_folnerUpperDensity (A : Set Γ) :
    upperBanachDensity A =
      sSup {d : ℝ | ∃ Φ : ℕ → Finset Γ, IsFolnerSeq Φ ∧ folnerUpperDensity Φ A = d} := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isFolnerSeq Γ
  have hne₂ : {d : ℝ | ∃ Φ : ℕ → Finset Γ, IsFolnerSeq Φ ∧ folnerUpperDensity Φ A = d}.Nonempty :=
    ⟨folnerUpperDensity Φ₀ A, Φ₀, hΦ₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_folnerDensitySet A) fun d ⟨Φ, hΦ⟩ ↦ ?_
    exact le_csSup (bddAbove_folnerUpperDensitySet A) ⟨Φ, hΦ.1, hΦ.eq_folnerUpperDensity.symm⟩
  · refine csSup_le hne₂ fun d ⟨Φ, hΦ, hd⟩ ↦ ?_
    rw [← hd]
    exact folnerUpperDensity_le_upperBanachDensity hΦ A

/-- **Attainment of upper Banach density**: for every subset $A$ of a countable abelian group
$\Gamma$, there exists a Følner sequence $\mathbf{\Phi}$ such that
$d_{\mathbf{\Phi}}(A) = d^*(A)$. -/
theorem exists_hasFolnerDensity_upperBanachDensity (A : Set Γ) :
    ∃ Φ : ℕ → Finset Γ, HasFolnerDensity Φ A (upperBanachDensity A) := by
  obtain ⟨enum, henum⟩ := exists_surjective_nat Γ
  have hstep : ∀ m : ℕ, ∃ F : Finset Γ, F.Nonempty ∧
      (∀ j ≤ m, ((((F : Set Γ) ∆ ((· + enum j) '' (F : Set Γ))).ncard : ℕ) : ℝ) /
        (F.card : ℝ) < 1 / ((m : ℝ) + 1)) ∧
      |(((A ∩ (F : Set Γ)).ncard : ℕ) : ℝ) / (F.card : ℝ) - upperBanachDensity A| <
        1 / ((m : ℝ) + 1) := by
    intro m
    let ε : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨d, ⟨Ψ, hΨ, hΨlim⟩, hd_gt⟩ := exists_lt_of_lt_csSup (nonempty_folnerDensitySet A)
      (sub_lt_self (upperBanachDensity A) hε)
    have hd_le : d ≤ upperBanachDensity A :=
      HasFolnerDensity.le_upperBanachDensity ⟨hΨ, hΨlim⟩
    have hev_fol : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (m + 1),
        ((((Ψ n : Set Γ) ∆ ((· + enum j) '' (Ψ n : Set Γ))).ncard : ℕ) : ℝ) /
          ((Ψ n).card : ℝ) < 1 / ((m : ℝ) + 1) :=
      (Filter.eventually_all_finset (Finset.range (m + 1))).mpr fun j _ ↦
        (hΨ.2 (enum j)).eventually (gt_mem_nhds (by positivity))
    have hev_den : ∀ᶠ n in atTop,
        |(((A ∩ (Ψ n : Set Γ)).ncard : ℕ) : ℝ) / ((Ψ n).card : ℝ) - d| < ε := by
      have hdist := Metric.tendsto_nhds.mp hΨlim ε hε
      simpa only [Real.dist_eq] using hdist
    obtain ⟨n, hn_fol, hn_den⟩ := (hev_fol.and hev_den).exists
    refine ⟨Ψ n, hΨ.1 n, fun j hj ↦ hn_fol j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), ?_⟩
    have h2ε : 2 * ε = 1 / ((m : ℝ) + 1) := by
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      dsimp [ε]; field_simp [hm1]
    rw [abs_lt] at hn_den ⊢
    constructor <;> linarith
  choose Φ hne hfol hden using hstep
  refine ⟨Φ, ⟨hne, fun γ ↦ ?_⟩, ?_⟩
  · obtain ⟨j, rfl⟩ := henum γ
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hev₁ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
    filter_upwards [eventually_ge_atTop j, hev₁] with m hmj hmε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (hfol m j hmj).trans hmε
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hev := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
    filter_upwards [hev] with m hmε
    rw [Real.dist_eq]
    exact (hden m).trans hmε

/-- `upperBanachDensity A` is nonnegative on every countable abelian group. -/
theorem upperBanachDensity_nonneg (A : Set Γ) : 0 ≤ upperBanachDensity A :=
  (exists_hasFolnerDensity_upperBanachDensity A).choose_spec.bounds.1

/-- `upperBanachDensity A` is at most $1$ on every countable abelian group. -/
theorem upperBanachDensity_le_one (A : Set Γ) : upperBanachDensity A ≤ 1 :=
  (exists_hasFolnerDensity_upperBanachDensity A).choose_spec.bounds.2

@[simp, grind =]
theorem upperBanachDensity_empty : upperBanachDensity (∅ : Set Γ) = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_hasFolnerDensity_upperBanachDensity (∅ : Set Γ)
  have hlim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (upperBanachDensity (∅ : Set Γ))) := by
    simpa using hΦ.2
  exact tendsto_nhds_unique hlim tendsto_const_nhds

@[simp, grind =]
theorem upperBanachDensity_univ : upperBanachDensity (Set.univ : Set Γ) = 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_hasFolnerDensity_upperBanachDensity (Set.univ : Set Γ)
  have heq : (fun n ↦ (((Set.univ ∩ (Φ n : Set Γ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ)) =
      fun _ ↦ (1 : ℝ) := by
    ext n
    have hpos : (0 : ℝ) < ((Φ n).card : ℝ) := Nat.cast_pos.mpr (hΦ.1.1 n).card_pos
    rw [Set.univ_inter, Set.ncard_coe_finset, div_self hpos.ne']
  exact tendsto_nhds_unique (heq ▸ hΦ.2) tendsto_const_nhds

/-- Monotonicity of `upperBanachDensity` under set inclusion $A \subseteq B$. -/
theorem upperBanachDensity_mono {A B : Set Γ} (hAB : A ⊆ B) :
    upperBanachDensity A ≤ upperBanachDensity B := by
  obtain ⟨Φ, hΦ⟩ := exists_hasFolnerDensity_upperBanachDensity A
  exact hΦ.eq_folnerUpperDensity.trans_le
    ((folnerUpperDensity_mono Φ hAB).trans (folnerUpperDensity_le_upperBanachDensity hΦ.1 B))

/-- Translation invariance of `upperBanachDensity` under preimage shifts. -/
@[simp]
theorem upperBanachDensity_preimage_add (A : Set Γ) (γ : Γ) :
    upperBanachDensity ((fun x ↦ x + γ) ⁻¹' A) = upperBanachDensity A := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Φ, hΦ⟩ := exists_hasFolnerDensity_upperBanachDensity ((fun x ↦ x + γ) ⁻¹' A)
    exact hΦ.eq_folnerUpperDensity.trans_le
      ((folnerUpperDensity_preimage_add hΦ.1 A γ).le.trans
        (folnerUpperDensity_le_upperBanachDensity hΦ.1 A))
  · obtain ⟨Φ, hΦ⟩ := exists_hasFolnerDensity_upperBanachDensity A
    exact hΦ.eq_folnerUpperDensity.trans_le
      ((folnerUpperDensity_preimage_add hΦ.1 A γ).symm.le.trans
        (folnerUpperDensity_le_upperBanachDensity hΦ.1 _))

/-- Translation invariance of `upperBanachDensity` under `γ +ᵥ A`. -/
@[simp]
theorem upperBanachDensity_vadd (A : Set Γ) (γ : Γ) :
    upperBanachDensity (γ +ᵥ A) = upperBanachDensity A := by
  have heq : γ +ᵥ A = (fun x ↦ x + -γ) ⁻¹' A := by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_preimage, vadd_eq_add]
    exact ⟨by rintro ⟨a, ha, rfl⟩; simpa [add_comm] using ha,
      fun hx ↦ ⟨x + -γ, hx, by abel⟩⟩
  rw [heq, upperBanachDensity_preimage_add]

/-- Translation invariance of `upperBanachDensity` under `(· + γ) '' A`. -/
theorem upperBanachDensity_image_add_right (A : Set Γ) (γ : Γ) :
    upperBanachDensity ((· + γ) '' A) = upperBanachDensity A := by
  have heq : (· + γ) '' A = γ +ᵥ A := by
    ext x
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, add_comm]
  rw [heq, upperBanachDensity_vadd]

/-- Finite subadditivity of `upperBanachDensity`:
$d^*(A \cup B) \le d^*(A) + d^*(B)$. -/
theorem upperBanachDensity_union_le (A B : Set Γ) :
    upperBanachDensity (A ∪ B) ≤ upperBanachDensity A + upperBanachDensity B := by
  obtain ⟨Φ, hΦ⟩ := exists_hasFolnerDensity_upperBanachDensity (A ∪ B)
  exact hΦ.eq_folnerUpperDensity.trans_le
    ((folnerUpperDensity_union_le Φ A B).trans
      (add_le_add (folnerUpperDensity_le_upperBanachDensity hΦ.1 A)
        (folnerUpperDensity_le_upperBanachDensity hΦ.1 B)))

/-- Difference inequality for `upperBanachDensity`:
$d^*(A) \le d^*(A \setminus A') + d^*(A')$. -/
theorem upperBanachDensity_le_diff_add (A A' : Set Γ) :
    upperBanachDensity A ≤ upperBanachDensity (A \ A') + upperBanachDensity A' :=
  (upperBanachDensity_mono (Set.subset_sdiff_union A A')).trans
    (upperBanachDensity_union_le (A \ A') A')

end CountableGroup

section IntBridge

private lemma isFolnerSeq_int_Ico (a : ℕ → ℤ) :
    IsFolnerSeq (fun n : ℕ ↦ Finset.Ico (a (n + 1)) (a (n + 1) + ((n + 1 : ℕ) : ℤ))) := by
  rw [isFolnerSeq_iff_finset]
  refine ⟨fun n ↦ Finset.nonempty_Ico.mpr (by omega), fun γ ↦ ?_⟩
  let Φ : ℕ → Finset ℤ := fun n ↦ Finset.Ico (a (n + 1)) (a (n + 1) + ((n + 1 : ℕ) : ℤ))
  have hcard : ∀ n, (Φ n).card = n + 1 := fun n ↦ by dsimp [Φ]; rw [Int.card_Ico]; omega
  have hbound : ∀ n, (symmDiff (Φ n) ((Φ n).image (· + γ))).card ≤ 2 * γ.natAbs := fun n ↦ by
    have himg : (Φ n).image (· + γ) =
        Finset.Ico (a (n + 1) + γ) (a (n + 1) + ((n + 1 : ℕ) : ℤ) + γ) := by
      ext z
      simp only [Φ, Finset.mem_image, Finset.mem_Ico]
      exact ⟨by rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; omega,
        fun ⟨hz1, hz2⟩ ↦ ⟨z - γ, ⟨by omega, by omega⟩, by omega⟩⟩
    rw [himg, symmDiff_def]
    dsimp only [Φ]
    refine (Finset.card_union_le _ _).trans ?_
    rcases le_or_gt 0 γ with hγ | hγ
    · have hc1 : (Finset.Ico (a (n + 1)) (a (n + 1) + ((n + 1 : ℕ) : ℤ)) \
          Finset.Ico (a (n + 1) + γ) (a (n + 1) + ((n + 1 : ℕ) : ℤ) + γ)).card ≤ γ.natAbs :=
        (Finset.card_le_card (t := Finset.Ico (a (n + 1)) (a (n + 1) + γ)) fun z hz ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_Ico] at hz ⊢; omega).trans
          (by rw [Int.card_Ico]; omega)
      have hc2 : (Finset.Ico (a (n + 1) + γ) (a (n + 1) + ((n + 1 : ℕ) : ℤ) + γ) \
          Finset.Ico (a (n + 1)) (a (n + 1) + ((n + 1 : ℕ) : ℤ))).card ≤ γ.natAbs :=
        (Finset.card_le_card (t := Finset.Ico (a (n + 1) + ((n + 1 : ℕ) : ℤ))
          (a (n + 1) + ((n + 1 : ℕ) : ℤ) + γ)) fun z hz ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_Ico] at hz ⊢; omega).trans
          (by rw [Int.card_Ico]; omega)
      omega
    · have hc1 : (Finset.Ico (a (n + 1)) (a (n + 1) + ((n + 1 : ℕ) : ℤ)) \
          Finset.Ico (a (n + 1) + γ) (a (n + 1) + ((n + 1 : ℕ) : ℤ) + γ)).card ≤ γ.natAbs :=
        (Finset.card_le_card (t := Finset.Ico (a (n + 1) + ((n + 1 : ℕ) : ℤ) + γ)
          (a (n + 1) + ((n + 1 : ℕ) : ℤ))) fun z hz ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_Ico] at hz ⊢; omega).trans
          (by rw [Int.card_Ico]; omega)
      have hc2 : (Finset.Ico (a (n + 1) + γ) (a (n + 1) + ((n + 1 : ℕ) : ℤ) + γ) \
          Finset.Ico (a (n + 1)) (a (n + 1) + ((n + 1 : ℕ) : ℤ))).card ≤ γ.natAbs :=
        (Finset.card_le_card (t := Finset.Ico (a (n + 1) + γ) (a (n + 1))) fun z hz ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_Ico] at hz ⊢; omega).trans
          (by rw [Int.card_Ico]; omega)
      omega
  have hlim0 : Tendsto (fun n : ℕ ↦ ((2 * γ.natAbs : ℕ) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hc :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((2 * γ.natAbs : ℕ) : ℝ)
    simpa only [mul_one_div, mul_zero] using hc
  refine squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n ↦ ?_) hlim0
  change (((symmDiff (Φ n) ((Φ n).image (· + γ))).card : ℕ) : ℝ) / ((Φ n).card : ℝ) ≤
    ((2 * γ.natAbs : ℕ) : ℝ) / ((n : ℝ) + 1)
  have hden_pos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [hcard n, Nat.cast_add, Nat.cast_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hbound n)) hden_pos

private lemma tendsto_finset_sum_folnerRatio {Φ : ℕ → Finset ℤ} {A : Set ℤ} {d : ℝ}
    (s : Finset ℕ)
    (hs : ∀ j ∈ s, Tendsto (fun n ↦
      ((((fun x : ℤ ↦ x + (j : ℤ)) ⁻¹' A ∩ (Φ n : Set ℤ)).ncard : ℕ) : ℝ) /
        ((Φ n).card : ℝ)) atTop (𝓝 d)) :
    Tendsto (fun n ↦ ∑ j ∈ s,
      ((((fun x : ℤ ↦ x + (j : ℤ)) ⁻¹' A ∩ (Φ n : Set ℤ)).ncard : ℕ) : ℝ) /
        ((Φ n).card : ℝ)) atTop (𝓝 (∑ _j ∈ s, d)) := by
  classical
  refine Finset.induction_on s (fun _ ↦ by simp) (fun a s ha ih h ↦ ?_) hs
  simp_rw [Finset.sum_insert ha]
  exact (h a (Finset.mem_insert_self a s)).add
    (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- On $\mathbb{Z}$, the Følner upper Banach density `upperBanachDensity` coincides identically with
the standard interval upper Banach density `Dynamics.upperBanachDensityInt`. -/
theorem upperBanachDensity_int_eq (A : Set ℤ) :
    upperBanachDensity A = Dynamics.upperBanachDensityInt A := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Φ, hΦ, hΦlim⟩ := exists_hasFolnerDensity_upperBanachDensity A
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm1, hm_lt⟩ := ((eventually_ge_atTop 1).and
      ((Dynamics.tendsto_maxIntIntervalCount_div A).eventually
        (gt_mem_nhds
          (lt_add_of_pos_right (Dynamics.upperBanachDensityInt A) (half_pos hε))))).exists
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hfol_sum : Tendsto (fun n ↦ ∑ j ∈ Finset.range m,
        ((((fun x : ℤ ↦ x + (j : ℤ)) ⁻¹' A ∩ (Φ n : Set ℤ)).ncard : ℕ) : ℝ) /
          ((Φ n).card : ℝ)) atTop (𝓝 ((m : ℝ) * upperBanachDensity A)) := by
      have hsum := tendsto_finset_sum_folnerRatio (Finset.range m) fun j _ ↦ by
        simpa using (tendsto_folnerRatio_preimage_add_sub hΦ A (j : ℤ)).add hΦlim
      simpa [Finset.sum_const, nsmul_eq_mul] using hsum
    have havg_lim : Tendsto (fun n ↦ (1 / (m : ℝ)) * ∑ j ∈ Finset.range m,
        ((((fun x : ℤ ↦ x + (j : ℤ)) ⁻¹' A ∩ (Φ n : Set ℤ)).ncard : ℕ) : ℝ) /
          ((Φ n).card : ℝ)) atTop (𝓝 (upperBanachDensity A)) := by
      have hc := hfol_sum.const_mul (1 / (m : ℝ))
      rwa [← mul_assoc, one_div_mul_cancel hm_pos.ne', one_mul] at hc
    have hpt_le : ∀ n, (1 / (m : ℝ)) * ∑ j ∈ Finset.range m,
        ((((fun x : ℤ ↦ x + (j : ℤ)) ⁻¹' A ∩ (Φ n : Set ℤ)).ncard : ℕ) : ℝ) /
          ((Φ n).card : ℝ) ≤ (Dynamics.maxIntIntervalCount A m : ℝ) / (m : ℝ) := by
      intro n
      classical
      have hsum_eq : ∑ j ∈ Finset.range m,
          ((((fun x : ℤ ↦ x + (j : ℤ)) ⁻¹' A ∩ (Φ n : Set ℤ)).ncard : ℕ) : ℝ) =
          ∑ x ∈ Φ n, (Dynamics.intIntervalCount A x m : ℝ) := by
        have h1 : ∀ j : ℕ,
            ((((fun x : ℤ ↦ x + (j : ℤ)) ⁻¹' A ∩ (Φ n : Set ℤ)).ncard : ℕ) : ℝ) =
            ∑ x ∈ Φ n, (if x + (j : ℤ) ∈ A then (1 : ℝ) else 0) := fun j ↦ by
          have hset : (fun x : ℤ ↦ x + (j : ℤ)) ⁻¹' A ∩ (Φ n : Set ℤ) =
              (((Φ n).filter (fun x ↦ x + (j : ℤ) ∈ A) : Finset ℤ) : Set ℤ) := by
            ext x; simp [and_comm]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]; push_cast; rfl
        have h2 : ∀ x : ℤ, (Dynamics.intIntervalCount A x m : ℝ) =
            ∑ j ∈ Finset.range m, (if x + (j : ℤ) ∈ A then (1 : ℝ) else 0) := fun x ↦ by
          have hset1 : A ∩ Set.Ico x (x + (m : ℤ)) = (fun j : ℕ ↦ x + (j : ℤ)) ''
              (((Finset.range m).filter (fun j : ℕ ↦ x + (j : ℤ) ∈ A) : Finset ℕ) : Set ℕ) := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_image, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨hzA, hxz, hzm⟩
              exact ⟨(z - x).toNat, ⟨by omega, by rwa [show x + (((z - x).toNat : ℕ) : ℤ) = z by
                omega]⟩, by omega⟩
            · rintro ⟨j, ⟨hj, hjA⟩, rfl⟩; exact ⟨hjA, by omega, by omega⟩
          have hinj : Function.Injective (fun j : ℕ ↦ x + (j : ℤ)) :=
            fun _ _ h ↦ Int.ofNat.inj (add_left_cancel h)
          rw [Dynamics.intIntervalCount_eq_ncard, hset1, Set.ncard_image_of_injective _ hinj,
            Set.ncard_coe_finset, Finset.card_filter]; push_cast; rfl
        simp_rw [h1, h2]; exact Finset.sum_comm
      have hcard_pos : (0 : ℝ) < ((Φ n).card : ℝ) := Nat.cast_pos.mpr (hΦ.1 n).card_pos
      rw [← Finset.sum_div, hsum_eq]
      have hsum_le : ∑ x ∈ Φ n, (Dynamics.intIntervalCount A x m : ℝ) ≤
          ((Φ n).card : ℝ) * (Dynamics.maxIntIntervalCount A m : ℝ) :=
        (Finset.sum_le_sum fun x _ ↦
          Nat.cast_le.mpr (Dynamics.intIntervalCount_le_maxIntIntervalCount A x m)).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])
      calc (1 / (m : ℝ)) * ((∑ x ∈ Φ n, (Dynamics.intIntervalCount A x m : ℝ)) / ((Φ n).card : ℝ))
          ≤ (1 / (m : ℝ)) * (((Φ n).card : ℝ) * (Dynamics.maxIntIntervalCount A m : ℝ) /
              ((Φ n).card : ℝ)) := by gcongr
        _ = (Dynamics.maxIntIntervalCount A m : ℝ) / (m : ℝ) := by
            rw [mul_div_cancel_left₀ _ hcard_pos.ne', one_div_mul_eq_div]
    linarith [le_of_tendsto havg_lim (Eventually.of_forall hpt_le)]
  · choose a ha using fun n : ℕ ↦ Dynamics.exists_intIntervalCount_eq_maxIntIntervalCount A n
    let Φ : ℕ → Finset ℤ := fun n ↦ Finset.Ico (a (n + 1)) (a (n + 1) + ((n + 1 : ℕ) : ℤ))
    have hΦ : IsFolnerSeq Φ := isFolnerSeq_int_Ico a
    have hlim : Tendsto (fun n ↦ (((A ∩ (Φ n : Set ℤ)).ncard : ℕ) : ℝ) / ((Φ n).card : ℝ))
        atTop (𝓝 (Dynamics.upperBanachDensityInt A)) := by
      have hsub := (Dynamics.tendsto_maxIntIntervalCount_div A).comp (tendsto_add_atTop_nat 1)
      refine hsub.congr fun n ↦ ?_
      dsimp only [Function.comp_def, Φ]
      rw [Finset.coe_Ico, ← Dynamics.intIntervalCount_eq_ncard A (a (n + 1)) (n + 1), ha (n + 1),
        Int.card_Ico]
      congr 2; omega
    exact HasFolnerDensity.le_upperBanachDensity ⟨hΦ, hlim⟩

end IntBridge

end FolnerBanachDensity

/-! ### 3. Bohr-$(k, \eta)$ Sets and Neighborhoods in Discrete and Topological Abelian Groups -/

section BohrSets

/-- Integer Bohr-$(k, \eta)$ set (§1): a subset of $\mathbb{Z}$ of the form
$\{n \in \mathbb{Z} : \forall i \in \{1, \dots, k\}, \|s_i n\| < \eta\}$ for $\eta > 0$ and
$s_1, \dots, s_k \in \mathbb{R}$. -/
def IsIntBohrSet (k : ℕ) (η : ℝ) (U : Set ℤ) : Prop :=
  0 < η ∧ ∃ s : Fin k → ℝ, U = {n : ℤ | ∀ i : Fin k, intDist (s i * (n : ℝ)) < η}

/-- Definitional unfolding of `IsIntBohrSet`. -/
theorem isIntBohrSet_def (k : ℕ) (η : ℝ) (U : Set ℤ) :
    IsIntBohrSet k η U =
      (0 < η ∧ ∃ s : Fin k → ℝ, U = {n : ℤ | ∀ i : Fin k, intDist (s i * (n : ℝ)) < η}) := rfl

@[simp, grind =]
theorem isIntBohrSet_iff (k : ℕ) (η : ℝ) (U : Set ℤ) :
    IsIntBohrSet k η U ↔
      0 < η ∧ ∃ s : Fin k → ℝ, U = {n : ℤ | ∀ i : Fin k, intDist (s i * (n : ℝ)) < η} :=
  Iff.rfl

section DiscreteBohr

variable {Γ : Type*} [AddCommGroup Γ]

/-- The Bohr set $\{\gamma \in \Gamma : \forall \rho \in S, \|\rho(\gamma)\| < \eta\}$ determined by
a finite set $S$ of homomorphisms $\Gamma \to \mathbb{T}$ and radius $\eta$. -/
def bohrSetOf (S : Finset (Γ →+ UnitAddCircle)) (η : ℝ) : Set Γ :=
  {γ : Γ | ∀ ρ ∈ S, ‖ρ γ‖ < η}

/-- Definitional unfolding of `bohrSetOf`. -/
theorem bohrSetOf_def (S : Finset (Γ →+ UnitAddCircle)) (η : ℝ) :
    bohrSetOf S η = {γ : Γ | ∀ ρ ∈ S, ‖ρ γ‖ < η} := rfl

@[simp, grind =]
theorem mem_bohrSetOf {S : Finset (Γ →+ UnitAddCircle)} {η : ℝ} {γ : Γ} :
    γ ∈ bohrSetOf S η ↔ ∀ ρ ∈ S, ‖ρ γ‖ < η := Iff.rfl

variable (Γ) in
/-- A subset $U \subseteq \Gamma$ is a **Bohr-$(k, \eta)$ set** if $\eta > 0$ and
$U = \{\gamma \in \Gamma : \forall \rho \in S, \|\rho(\gamma)\| < \eta\}$ for a finite set $S$ of
homomorphisms $\Gamma \to \mathbb{T}$ with $|S| \le k$. -/
def IsBohrSet (k : ℕ) (η : ℝ) (U : Set Γ) : Prop :=
  0 < η ∧ ∃ S : Finset (Γ →+ UnitAddCircle), S.card ≤ k ∧ U = bohrSetOf S η

/-- Definitional unfolding of `IsBohrSet`. -/
theorem isBohrSet_def (k : ℕ) (η : ℝ) (U : Set Γ) :
    IsBohrSet Γ k η U =
      (0 < η ∧ ∃ S : Finset (Γ →+ UnitAddCircle), S.card ≤ k ∧ U = bohrSetOf S η) := rfl

@[simp, grind =]
theorem isBohrSet_iff (k : ℕ) (η : ℝ) (U : Set Γ) :
    IsBohrSet Γ k η U ↔
      0 < η ∧ ∃ S : Finset (Γ →+ UnitAddCircle), S.card ≤ k ∧ U = bohrSetOf S η := Iff.rfl

/-- Every Bohr-$(k, \eta)$ set contains $0 \in \Gamma$. -/
theorem IsBohrSet.zero_mem {k : ℕ} {η : ℝ} {U : Set Γ} (hU : IsBohrSet Γ k η U) :
    (0 : Γ) ∈ U := by
  obtain ⟨hη, S, _, rfl⟩ := hU
  simp [hη]

variable (Γ) in
/-- A subset $V \subseteq \Gamma$ is a **Bohr-$(k, \eta)$ neighborhood** of $a \in \Gamma$ if
$V = a + U$ for some Bohr-$(k, \eta)$ set $U \subseteq \Gamma$. -/
def IsBohrNhds (k : ℕ) (η : ℝ) (a : Γ) (V : Set Γ) : Prop :=
  ∃ U : Set Γ, IsBohrSet Γ k η U ∧ V = (a + ·) '' U

/-- Definitional unfolding of `IsBohrNhds`. -/
theorem isBohrNhds_def (k : ℕ) (η : ℝ) (a : Γ) (V : Set Γ) :
    IsBohrNhds Γ k η a V = (∃ U : Set Γ, IsBohrSet Γ k η U ∧ V = (a + ·) '' U) := rfl

@[simp, grind =]
theorem isBohrNhds_iff (k : ℕ) (η : ℝ) (a : Γ) (V : Set Γ) :
    IsBohrNhds Γ k η a V ↔ ∃ U : Set Γ, IsBohrSet Γ k η U ∧ V = (a + ·) '' U := Iff.rfl

/-- A set $W \subseteq \Gamma$ contains a Bohr-$(k, \eta)$ neighborhood of $a$ if and only if
$W - \{a\}$ contains a Bohr-$(k, \eta)$ set. -/
theorem exists_isBohrNhds_subset_iff (k : ℕ) (η : ℝ) (a : Γ) (W : Set Γ) :
    (∃ V : Set Γ, IsBohrNhds Γ k η a V ∧ V ⊆ W) ↔
      ∃ U : Set Γ, IsBohrSet Γ k η U ∧ U ⊆ W - ({a} : Set Γ) := by
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, hsub⟩
    exact ⟨U, hU, fun u hu ↦ ⟨a + u, hsub ⟨u, hu, rfl⟩, a, rfl, add_sub_cancel_left a u⟩⟩
  · rintro ⟨U, hU, hsub⟩
    refine ⟨(a + ·) '' U, ⟨U, hU, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hwW, b, hb, hwu⟩ := hsub hu
    have hba : b = a := Set.mem_singleton_iff.mp hb
    have heq : a + u = w := by dsimp only at hwu; rw [← hwu, hba, add_sub_cancel]
    dsimp only
    rwa [heq]

/-- Equivalence between `IsBohrSet` (`S.card ≤ k`) and `Fin k`-indexed tuples of homomorphisms
$\Gamma \to \mathbb{T}$. -/
theorem isBohrSet_iff_fin_tuple (k : ℕ) (η : ℝ) (U : Set Γ) :
    IsBohrSet Γ k η U ↔
      0 < η ∧ ∃ ρ : Fin k → (Γ →+ UnitAddCircle), U = {γ : Γ | ∀ i : Fin k, ‖ρ i γ‖ < η} := by
  classical
  constructor
  · rintro ⟨hη, S, hcard, rfl⟩
    let e := S.equivFin
    let ρ : Fin k → (Γ →+ UnitAddCircle) := fun i ↦
      if hi : i.1 < S.card then (e.symm ⟨i.1, hi⟩).1 else 0
    refine ⟨hη, ρ, ?_⟩
    ext γ
    simp only [mem_bohrSetOf, Set.mem_ofPred_eq]
    constructor
    · intro hS i
      dsimp only [ρ]
      split_ifs with hi
      · exact hS _ (e.symm ⟨i.1, hi⟩).2
      · simpa using hη
    · intro hρ ψ hψ
      have hlt : (e ⟨ψ, hψ⟩).1 < k := (e ⟨ψ, hψ⟩).2.trans_le hcard
      have hi := hρ ⟨(e ⟨ψ, hψ⟩).1, hlt⟩
      dsimp only [ρ] at hi
      rw [dite_eq_left (e ⟨ψ, hψ⟩).2] at hi
      have he : e.symm ⟨(e ⟨ψ, hψ⟩).1, (e ⟨ψ, hψ⟩).2⟩ = ⟨ψ, hψ⟩ := e.symm_apply_apply ⟨ψ, hψ⟩
      rwa [he] at hi
  · rintro ⟨hη, ρ, rfl⟩
    exact ⟨hη, Finset.univ.image ρ, Finset.card_image_le.trans (by simp), by ext γ; simp⟩

/-- Monotonicity of Bohr-$(k, \eta)$ set containment in dimension and radius: if $U$ contains a
Bohr-$(k_1, \eta_1)$ set, $k_1 \le k_2$, and $0 < \eta_2 \le \eta_1$, then $U$ contains a
Bohr-$(k_2, \eta_2)$ set. -/
theorem IsBohrSet.mono_params {k₁ k₂ : ℕ} {η₁ η₂ : ℝ} {U₁ : Set Γ}
    (hU₁ : IsBohrSet Γ k₁ η₁ U₁) (hk : k₁ ≤ k₂) (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) :
    ∃ U₂ : Set Γ, IsBohrSet Γ k₂ η₂ U₂ ∧ U₂ ⊆ U₁ := by
  obtain ⟨_, S, hS, rfl⟩ := hU₁
  exact ⟨bohrSetOf S η₂, ⟨hη₂, S, hS.trans hk, rfl⟩,
    fun γ hγ ρ hρ ↦ (hγ ρ hρ).trans_le hη⟩

variable (Γ) in
/-- Strict-cardinality variant requiring $|S| = k$ pairwise distinct homomorphisms $\Gamma \to
\mathbb{T}$, used to document why `S.card ≤ k` (equivalently `Fin k`-tuples) is needed on finite
groups. -/
def IsExactCardBohrSet (k : ℕ) (η : ℝ) (U : Set Γ) : Prop :=
  0 < η ∧ ∃ S : Finset (Γ →+ UnitAddCircle), S.card = k ∧ U = bohrSetOf S η

end DiscreteBohr

/-- On $\Gamma = \mathbb{Z}/2\mathbb{Z}$, there is no `IsExactCardBohrSet` of dimension $k = 3$
(for instance with $\eta = 1/4$), because $|\mathrm{Hom}(\mathbb{Z}/2\mathbb{Z}, \mathbb{T})| = 2
< 3$. -/
theorem not_exists_isExactCardBohrSet_zmod_two :
    ¬ ∃ U : Set (ZMod 2), IsExactCardBohrSet (ZMod 2) 3 (1 / 4) U := by
  rintro ⟨_, _, S, hScard, _⟩
  classical
  let half : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  have htwo_eq : ∀ u : UnitAddCircle, u + u = 0 → u = 0 ∨ u = half := fun u hu ↦ by
    induction u using QuotientAddGroup.induction_on with
    | H x =>
      rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples_iff] at hu
      obtain ⟨m, hm⟩ := hu; rw [zsmul_eq_mul, mul_one] at hm
      rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · left; rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
        exact ⟨r, by rw [zsmul_eq_mul, mul_one]; push_cast at hm; linarith⟩
      · right; rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        exact ⟨-r, by rw [zsmul_eq_mul, mul_one]; push_cast at hm ⊢; linarith⟩
  have hhom : ∀ ρ : ZMod 2 →+ UnitAddCircle, ρ 1 = 0 ∨ ρ 1 = half := fun ρ ↦
    htwo_eq (ρ 1) (by rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero])
  have hinj : Function.Injective (fun ρ : ZMod 2 →+ UnitAddCircle ↦ ρ 1) := fun ρ₁ ρ₂ h ↦ by
    ext x; fin_cases x
    · exact (map_zero ρ₁).trans (map_zero ρ₂).symm
    · exact h
  have hsub : S.image (fun ρ : ZMod 2 →+ UnitAddCircle ↦ ρ 1) ⊆
      ({0, half} : Finset UnitAddCircle) := fun u hu ↦ by
    obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hu
    rcases hhom ρ with h0 | h0 <;> simp [h0]
  have hle : S.card ≤ 2 :=
    (Finset.card_image_of_injective S hinj).symm.trans_le
      ((Finset.card_le_card hsub).trans (Finset.card_insert_le 0 {half}))
  omega

/-- On $\mathbb{Z}$, `IsBohrSet ℤ k η U` (§2.2) agrees identically with `IsIntBohrSet k η U`
(§1). -/
theorem isBohrSet_int_iff_isIntBohrSet (k : ℕ) (η : ℝ) (U : Set ℤ) :
    IsBohrSet ℤ k η U ↔ IsIntBohrSet k η U := by
  rw [isBohrSet_iff_fin_tuple, isIntBohrSet_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨ρ, rfl⟩
    choose s hs using fun i : Fin k ↦ QuotientAddGroup.mk_surjective (ρ i 1)
    refine ⟨s, ?_⟩
    ext n
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    have hn1 : n • (1 : ℤ) = n := by simp
    have hρn : ρ i n = ((s i * (n : ℝ) : ℝ) : UnitAddCircle) := by
      calc ρ i n = ρ i (n • (1 : ℤ)) := by rw [hn1]
        _ = n • ρ i 1 := map_zsmul (ρ i) n 1
        _ = n • (s i : UnitAddCircle) := by rw [← hs i]
        _ = ((n • s i : ℝ) : UnitAddCircle) :=
            (QuotientAddGroup.mk_zsmul (AddSubgroup.zmultiples (1 : ℝ)) (s i) n).symm
        _ = ((s i * (n : ℝ) : ℝ) : UnitAddCircle) := by rw [zsmul_eq_mul, mul_comm]
    rw [hρn, norm_coe_unitAddCircle]
  · rintro ⟨s, rfl⟩
    let ρ : Fin k → (ℤ →+ UnitAddCircle) := fun i ↦
      { toFun := fun n ↦ ((s i * (n : ℝ) : ℝ) : UnitAddCircle)
        map_zero' := by simp
        map_add' := fun m n ↦ by push_cast; rw [mul_add, QuotientAddGroup.mk_add] }
    exact ⟨ρ, by ext n; simp [ρ]⟩

section TopologicalBohr

variable {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z]

/-- The topological Bohr set $\{z \in Z : \forall \rho \in S, \|\rho(z)\| < \eta\}$ determined by a
finite set $S$ of continuous homomorphisms $Z \to \mathbb{T}$ and radius $\eta$. -/
def topBohrSetOf (S : Finset (Z →ₜ+ UnitAddCircle)) (η : ℝ) : Set Z :=
  {z : Z | ∀ ρ ∈ S, ‖ρ z‖ < η}

/-- Definitional unfolding of `topBohrSetOf`. -/
theorem topBohrSetOf_def (S : Finset (Z →ₜ+ UnitAddCircle)) (η : ℝ) :
    topBohrSetOf S η = {z : Z | ∀ ρ ∈ S, ‖ρ z‖ < η} := rfl

@[simp, grind =]
theorem mem_topBohrSetOf {S : Finset (Z →ₜ+ UnitAddCircle)} {η : ℝ} {z : Z} :
    z ∈ topBohrSetOf S η ↔ ∀ ρ ∈ S, ‖ρ z‖ < η := Iff.rfl

/-- `topBohrSetOf S η` is open in $Z$. -/
theorem isOpen_topBohrSetOf (S : Finset (Z →ₜ+ UnitAddCircle)) (η : ℝ) :
    IsOpen (topBohrSetOf S η) := by
  have heq : topBohrSetOf S η = ⋂ ρ ∈ S, {z : Z | ‖ρ z‖ < η} := by ext z; simp
  rw [heq]
  exact S.finite_toSet.isOpen_biInter fun ρ _ ↦
    isOpen_lt (continuous_norm.comp ρ.continuous) continuous_const

variable (Z) in
/-- A subset $U \subseteq Z$ of a topological abelian group is a **Bohr-$(k, \eta)$ set** if
$\eta > 0$ and $U = \{z \in Z : \forall \rho \in S, \|\rho(z)\| < \eta\}$ for a finite set $S$ of
continuous homomorphisms $Z \to \mathbb{T}$ with $|S| \le k$. -/
def IsTopBohrSet (k : ℕ) (η : ℝ) (U : Set Z) : Prop :=
  0 < η ∧ ∃ S : Finset (Z →ₜ+ UnitAddCircle), S.card ≤ k ∧ U = topBohrSetOf S η

/-- Definitional unfolding of `IsTopBohrSet`. -/
theorem isTopBohrSet_def (k : ℕ) (η : ℝ) (U : Set Z) :
    IsTopBohrSet Z k η U =
      (0 < η ∧ ∃ S : Finset (Z →ₜ+ UnitAddCircle), S.card ≤ k ∧ U = topBohrSetOf S η) := rfl

@[simp, grind =]
theorem isTopBohrSet_iff (k : ℕ) (η : ℝ) (U : Set Z) :
    IsTopBohrSet Z k η U ↔
      0 < η ∧ ∃ S : Finset (Z →ₜ+ UnitAddCircle), S.card ≤ k ∧ U = topBohrSetOf S η := Iff.rfl

/-- Every topological Bohr-$(k, \eta)$ set is open and contains $0$. -/
theorem IsTopBohrSet.isOpen_and_zero_mem {k : ℕ} {η : ℝ} {U : Set Z}
    (hU : IsTopBohrSet Z k η U) : IsOpen U ∧ (0 : Z) ∈ U := by
  obtain ⟨hη, S, _, rfl⟩ := hU
  exact ⟨isOpen_topBohrSetOf S η, by simp [hη]⟩

/-- Equivalence between `IsTopBohrSet` (`S.card ≤ k`) and `Fin k`-indexed tuples of continuous
homomorphisms $Z \to \mathbb{T}$. -/
theorem isTopBohrSet_iff_fin_tuple (k : ℕ) (η : ℝ) (U : Set Z) :
    IsTopBohrSet Z k η U ↔
      0 < η ∧ ∃ ρ : Fin k → (Z →ₜ+ UnitAddCircle), U = {z : Z | ∀ i : Fin k, ‖ρ i z‖ < η} := by
  classical
  constructor
  · rintro ⟨hη, S, hcard, rfl⟩
    let e := S.equivFin
    let ρ : Fin k → (Z →ₜ+ UnitAddCircle) := fun i ↦
      if hi : i.1 < S.card then (e.symm ⟨i.1, hi⟩).1 else 0
    refine ⟨hη, ρ, ?_⟩
    ext z
    simp only [mem_topBohrSetOf, Set.mem_ofPred_eq]
    constructor
    · intro hS i
      dsimp only [ρ]
      split_ifs with hi
      · exact hS _ (e.symm ⟨i.1, hi⟩).2
      · simpa using hη
    · intro hρ ψ hψ
      have hlt : (e ⟨ψ, hψ⟩).1 < k := (e ⟨ψ, hψ⟩).2.trans_le hcard
      have hi := hρ ⟨(e ⟨ψ, hψ⟩).1, hlt⟩
      dsimp only [ρ] at hi
      rw [dite_eq_left (e ⟨ψ, hψ⟩).2] at hi
      have he : e.symm ⟨(e ⟨ψ, hψ⟩).1, (e ⟨ψ, hψ⟩).2⟩ = ⟨ψ, hψ⟩ := e.symm_apply_apply ⟨ψ, hψ⟩
      rwa [he] at hi
  · rintro ⟨hη, ρ, rfl⟩
    exact ⟨hη, Finset.univ.image ρ, Finset.card_image_le.trans (by simp), by ext z; simp⟩

/-- Monotonicity of topological Bohr-$(k, \eta)$ set containment in dimension and radius. -/
theorem IsTopBohrSet.mono_params {k₁ k₂ : ℕ} {η₁ η₂ : ℝ} {U₁ : Set Z}
    (hU₁ : IsTopBohrSet Z k₁ η₁ U₁) (hk : k₁ ≤ k₂) (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) :
    ∃ U₂ : Set Z, IsTopBohrSet Z k₂ η₂ U₂ ∧ U₂ ⊆ U₁ := by
  obtain ⟨_, S, hS, rfl⟩ := hU₁
  exact ⟨topBohrSetOf S η₂, ⟨hη₂, S, hS.trans hk, rfl⟩,
    fun z hz ρ hρ ↦ (hz ρ hρ).trans_le hη⟩

variable (Z) in
/-- A subset $V \subseteq Z$ is a **Bohr-$(k, \eta)$ neighborhood** of $a \in Z$ if $V = a + U$ for
some topological Bohr-$(k, \eta)$ set $U \subseteq Z$. -/
def IsTopBohrNhds (k : ℕ) (η : ℝ) (a : Z) (V : Set Z) : Prop :=
  ∃ U : Set Z, IsTopBohrSet Z k η U ∧ V = (a + ·) '' U

/-- Definitional unfolding of `IsTopBohrNhds`. -/
theorem isTopBohrNhds_def (k : ℕ) (η : ℝ) (a : Z) (V : Set Z) :
    IsTopBohrNhds Z k η a V = (∃ U : Set Z, IsTopBohrSet Z k η U ∧ V = (a + ·) '' U) := rfl

@[simp, grind =]
theorem isTopBohrNhds_iff (k : ℕ) (η : ℝ) (a : Z) (V : Set Z) :
    IsTopBohrNhds Z k η a V ↔ ∃ U : Set Z, IsTopBohrSet Z k η U ∧ V = (a + ·) '' U := Iff.rfl

/-- A set $W \subseteq Z$ contains a topological Bohr-$(k, \eta)$ neighborhood of $a$ if and only
if $W - \{a\}$ contains a topological Bohr-$(k, \eta)$ set. -/
theorem exists_isTopBohrNhds_subset_iff (k : ℕ) (η : ℝ) (a : Z) (W : Set Z) :
    (∃ V : Set Z, IsTopBohrNhds Z k η a V ∧ V ⊆ W) ↔
      ∃ U : Set Z, IsTopBohrSet Z k η U ∧ U ⊆ W - ({a} : Set Z) := by
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, hsub⟩
    exact ⟨U, hU, fun u hu ↦ ⟨a + u, hsub ⟨u, hu, rfl⟩, a, rfl, add_sub_cancel_left a u⟩⟩
  · rintro ⟨U, hU, hsub⟩
    refine ⟨(a + ·) '' U, ⟨U, hU, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hwW, b, hb, hwu⟩ := hsub hu
    have hba : b = a := Set.mem_singleton_iff.mp hb
    have heq : a + u = w := by dsimp only at hwu; rw [← hwu, hba, add_sub_cancel]
    dsimp only
    rwa [heq]

end TopologicalBohr

end BohrSets

/-! ### 4. Observations and Lemmas on Bohr Neighborhoods (§2.2 and §3.1) -/

section BohrLemmas

/-- **Discrete circle-character Bohr containment** (Observation 2.1): if $S$ is a finite set
of homomorphisms $\rho : \mathrm{Multiplicative}(\Gamma) \to \mathcal{S}^1$ with $|S| \le k$ and
$\eta > 0$, then $\{\gamma \in \Gamma : \forall \rho \in S, |\rho(\gamma) - 1| < \eta\}$ contains a
Bohr-$(k, \eta / (2\pi))$ set in $\Gamma$. -/
theorem bohrSet_subset_circle_hom_sub_one_lt {Γ : Type*} [AddCommGroup Γ]
    {S : Finset (Multiplicative Γ →* Circle)} {k : ℕ} (hS : S.card ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ U : Set Γ, IsBohrSet Γ k (η / (2 * Real.pi)) U ∧
      U ⊆ {γ : Γ | ∀ ρ ∈ S, ‖(ρ (Multiplicative.ofAdd γ) : ℂ) - 1‖ < η} := by
  classical
  let liftHom : (Multiplicative Γ →* Circle) → (Γ →+ UnitAddCircle) := fun ρ ↦
    unitAddCircleEquivAdditiveCircle.symm.toAddMonoidHom.comp
      { toFun := fun γ ↦ Additive.ofMul (ρ (Multiplicative.ofAdd γ))
        map_zero' := by change Additive.ofMul (ρ 1) = 0; rw [map_one, ofMul_one]
        map_add' := fun x y ↦ by
          change Additive.ofMul (ρ (Multiplicative.ofAdd (x + y))) = _
          rw [ofAdd_add, map_mul, ofMul_mul] }
  refine ⟨bohrSetOf (S.image liftHom) (η / (2 * Real.pi)),
    ⟨div_pos hη (by positivity), S.image liftHom, Finset.card_image_le.trans hS, rfl⟩, ?_⟩
  intro γ hγ ρ hρ
  have hlt := hγ (liftHom ρ) (Finset.mem_image_of_mem liftHom hρ)
  have hto : AddCircle.toCircle (liftHom ρ γ) = ρ (Multiplicative.ofAdd γ) :=
    toCircle_unitAddCircleEquivAdditiveCircle_symm (Additive.ofMul (ρ (Multiplicative.ofAdd γ)))
  calc ‖(ρ (Multiplicative.ofAdd γ) : ℂ) - 1‖
      = ‖(AddCircle.toCircle (liftHom ρ γ) : ℂ) - 1‖ := by rw [← hto]
    _ ≤ 2 * Real.pi * ‖liftHom ρ γ‖ := norm_toCircle_sub_one_le _
    _ < 2 * Real.pi * (η / (2 * Real.pi)) := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = η := mul_div_cancel₀ η (by positivity)

private def pontryaginToTopCircleHom {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z]
    (χ : PontryaginDual (Multiplicative Z)) : Z →ₜ+ UnitAddCircle where
  toFun z := unitAddCircleEquivAdditiveCircle.symm (Additive.ofMul (χ (Multiplicative.ofAdd z)))
  map_zero' := by
    change unitAddCircleEquivAdditiveCircle.symm (Additive.ofMul (χ 1)) = 0
    rw [map_one]
    exact map_zero unitAddCircleEquivAdditiveCircle.symm
  map_add' x y := by
    change unitAddCircleEquivAdditiveCircle.symm
      (Additive.ofMul (χ (Multiplicative.ofAdd (x + y)))) = _
    rw [ofAdd_add, map_mul]
    exact map_add unitAddCircleEquivAdditiveCircle.symm _ _
  continuous_toFun :=
    unitAddCircleEquivAdditiveCircle.symm.continuous.comp
      (continuous_ofMul.comp (χ.continuous.comp continuous_ofAdd))

private lemma toCircle_pontryaginToTopCircleHom {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z]
    (χ : PontryaginDual (Multiplicative Z)) (z : Z) :
    AddCircle.toCircle (pontryaginToTopCircleHom χ z) = χ (Multiplicative.ofAdd z) :=
  toCircle_unitAddCircleEquivAdditiveCircle_symm (Additive.ofMul (χ (Multiplicative.ofAdd z)))

/-- **Topological character Bohr containment** (Observation 3.2): if $Z$ is a topological
abelian group, $S \subseteq \widehat{Z}$ is finite with $|S| \le k$, and $\eta > 0$, then
$\{z \in Z : \forall \chi \in S, |\chi(z) - 1| < \eta\}$ contains a topological
Bohr-$(k, \eta / (2\pi))$ set in $Z$. -/
theorem topBohrSet_subset_character_sub_one_lt {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z]
    {S : Finset (PontryaginDual (Multiplicative Z))} {k : ℕ} (hS : S.card ≤ k)
    {η : ℝ} (hη : 0 < η) :
    ∃ U : Set Z, IsTopBohrSet Z k (η / (2 * Real.pi)) U ∧
      U ⊆ {z : Z | ∀ χ ∈ S, ‖(χ (Multiplicative.ofAdd z) : ℂ) - 1‖ < η} := by
  classical
  let S' : Finset (Z →ₜ+ UnitAddCircle) := S.image pontryaginToTopCircleHom
  refine ⟨topBohrSetOf S' (η / (2 * Real.pi)),
    ⟨div_pos hη (by positivity), S', Finset.card_image_le.trans hS, rfl⟩, ?_⟩
  intro z hz χ hχ
  have hlt := hz (pontryaginToTopCircleHom χ) (Finset.mem_image_of_mem _ hχ)
  calc ‖(χ (Multiplicative.ofAdd z) : ℂ) - 1‖
      = ‖(AddCircle.toCircle (pontryaginToTopCircleHom χ z) : ℂ) - 1‖ := by
        rw [toCircle_pontryaginToTopCircleHom]
    _ ≤ 2 * Real.pi * ‖pontryaginToTopCircleHom χ z‖ := norm_toCircle_sub_one_le _
    _ < 2 * Real.pi * (η / (2 * Real.pi)) := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = η := mul_div_cancel₀ η (by positivity)

/-- **Pullback of Bohr sets along homomorphisms** (Lemma 3.3): if $\Gamma$ is
an abelian group, $Z$ is a topological abelian group, $\rho : \Gamma \to Z$ is a homomorphism, and
$U \subseteq Z$ contains a topological Bohr-$(k, \eta)$ set, then $\rho^{-1}(U)$ contains a
Bohr-$(k, \eta)$ set in $\Gamma$. -/
theorem exists_isBohrSet_subset_preimage {Γ Z : Type*} [AddCommGroup Γ] [AddCommGroup Z]
    [TopologicalSpace Z] (ρ : Γ →+ Z) {U : Set Z} {k : ℕ} {η : ℝ}
    (hU : ∃ B : Set Z, IsTopBohrSet Z k η B ∧ B ⊆ U) :
    ∃ B₀ : Set Γ, IsBohrSet Γ k η B₀ ∧ B₀ ⊆ ρ ⁻¹' U := by
  classical
  obtain ⟨_, ⟨hη, S, hScard, rfl⟩, hBU⟩ := hU
  let S₀ : Finset (Γ →+ UnitAddCircle) := S.image fun ψ : Z →ₜ+ UnitAddCircle ↦
    ψ.toAddMonoidHom.comp ρ
  refine ⟨bohrSetOf S₀ η, ⟨hη, S₀, Finset.card_image_le.trans hScard, rfl⟩, ?_⟩
  intro γ hγ
  apply hBU
  rw [mem_topBohrSetOf]
  intro ψ hψ
  exact hγ (ψ.toAddMonoidHom.comp ρ) (Finset.mem_image_of_mem _ hψ)

/-- **Bohr neighborhoods inside positivity sets of trigonometric polynomials**
(Lemma 3.4): let $Z$ be a topological abelian group, $S \subseteq \widehat{Z}$ a finite
set, $p(z) = \sum_{\chi \in S} c_\chi \chi(z)$ with $|c_\chi| \le 1$ for all $\chi \in S$, and
$a \in Z$ with $\mathrm{Re}\, p(a) \ge c > 0$. Then $\{x \in Z : \mathrm{Re}\, p(x) > 0\}$ contains
a topological Bohr-$(|S|, c / (2\pi |S|))$ neighborhood of $a$. -/
theorem exists_isTopBohrNhds_re_trigPoly_pos {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z]
    (S : Finset (PontryaginDual (Multiplicative Z)))
    (coef : PontryaginDual (Multiplicative Z) → ℂ)
    (hcoef : ∀ χ ∈ S, ‖coef χ‖ ≤ 1) {a : Z} {c : ℝ} (hc : 0 < c)
    (ha : c ≤ (∑ χ ∈ S, coef χ * (χ (Multiplicative.ofAdd a) : ℂ)).re) :
    ∃ V : Set Z, IsTopBohrNhds Z S.card (c / (2 * Real.pi * (S.card : ℝ))) a V ∧
      V ⊆ {x : Z | 0 < (∑ χ ∈ S, coef χ * (χ (Multiplicative.ofAdd x) : ℂ)).re} := by
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hS ↦ by
    rw [hS] at ha; simp at ha; linarith
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  obtain ⟨U, hU, hU_sub⟩ := topBohrSet_subset_character_sub_one_lt (Z := Z) (S := S)
    le_rfl (div_pos hc hScard_pos)
  rw [show (c / (S.card : ℝ)) / (2 * Real.pi) = c / (2 * Real.pi * (S.card : ℝ)) by
    rw [div_div, mul_comm (S.card : ℝ) (2 * Real.pi)]] at hU
  refine ⟨(a + ·) '' U, ⟨U, hU, rfl⟩, ?_⟩
  rintro _ ⟨x, hxU, rfl⟩
  rw [Set.mem_ofPred_eq]
  have hx_lt := hU_sub hxU
  let p : Z → ℂ := fun z ↦ ∑ χ ∈ S, coef χ * (χ (Multiplicative.ofAdd z) : ℂ)
  have hdiff_lt : ‖p (a + x) - p a‖ < c := by
    have hsub : p (a + x) - p a =
        ∑ χ ∈ S, coef χ * (χ (Multiplicative.ofAdd a) : ℂ) *
          ((χ (Multiplicative.ofAdd x) : ℂ) - 1) := by
      dsimp only [p]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [ofAdd_add, map_mul, Circle.coe_mul]; ring
    rw [hsub]
    calc ‖∑ χ ∈ S, coef χ * (χ (Multiplicative.ofAdd a) : ℂ) *
            ((χ (Multiplicative.ofAdd x) : ℂ) - 1)‖
        ≤ ∑ χ ∈ S, ‖coef χ * (χ (Multiplicative.ofAdd a) : ℂ) *
            ((χ (Multiplicative.ofAdd x) : ℂ) - 1)‖ := norm_sum_le S _
      _ ≤ ∑ χ ∈ S, ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖ := by
          refine Finset.sum_le_sum fun χ hχ ↦ ?_
          rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
          exact mul_le_of_le_one_left (norm_nonneg _) (hcoef χ hχ)
      _ < ∑ _χ ∈ S, c / (S.card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hSne fun χ hχ ↦ hx_lt χ hχ
      _ = c := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ c hScard_pos.ne']
  have hre_sub : (p (a + x) - p a).re = (p (a + x)).re - (p a).re := Complex.sub_re _ _
  have hgt : -c < (p (a + x)).re - (p a).re := by
    linarith [(abs_le.mp (Complex.abs_re_le_norm (p (a + x) - p a))).1, hdiff_lt]
  change 0 < (p (a + x)).re; linarith

/-- **Openness of the locus of Bohr neighborhood centers** (Lemma 3.5,
exact-neighborhood hypothesis): if $U$ is a topological Bohr-$(k, \eta)$ neighborhood of $a \in Z$,
then there exists an open neighborhood $V$ of $a$ in $Z$ such that $U$ contains a topological
Bohr-$(k, \eta / 2)$ neighborhood of $z$ for every $z \in V$. -/
theorem exists_nhds_forall_isTopBohrNhds_half {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] {k : ℕ} {η : ℝ} {a : Z} {U : Set Z}
    (hU : IsTopBohrNhds Z k η a U) :
    ∃ V ∈ 𝓝 a, ∀ z ∈ V, ∃ W : Set Z, IsTopBohrNhds Z k (η / 2) z W ∧ W ⊆ U := by
  obtain ⟨_, ⟨hη, S, hScard, rfl⟩, rfl⟩ := hU
  let V : Set Z := {z : Z | ∀ ψ ∈ S, ‖ψ (z - a)‖ < η / 2}
  have hV_open : IsOpen V := by
    rw [show V = ⋂ ψ ∈ S, {z : Z | ‖ψ (z - a)‖ < η / 2} by ext z; simp [V]]
    exact S.finite_toSet.isOpen_biInter fun ψ _ ↦ isOpen_lt
      (continuous_norm.comp (ψ.continuous.comp (continuous_id.sub continuous_const)))
      continuous_const
  refine ⟨V, hV_open.mem_nhds (by simp [V, half_pos hη]), fun z hz ↦ ?_⟩
  refine ⟨(z + ·) '' topBohrSetOf S (η / 2),
    ⟨topBohrSetOf S (η / 2), ⟨half_pos hη, S, hScard, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(z - a) + x, fun ψ hψ ↦ ?_, by dsimp only; rw [← add_assoc, add_sub_cancel]⟩
  calc ‖ψ ((z - a) + x)‖
      = ‖ψ (z - a) + ψ x‖ := by rw [map_add]
    _ ≤ ‖ψ (z - a)‖ + ‖ψ x‖ := norm_add_le _ _
    _ < η / 2 + η / 2 := add_lt_add (hz ψ hψ) (hx ψ hψ)
    _ = η := add_halves η

/-- **Openness of the locus of Bohr neighborhood centers** (Lemma 3.5, containment
version): if $U \subseteq Z$ contains a topological Bohr-$(k, \eta)$ neighborhood of $a \in Z$,
then there exists an open set $V \subseteq Z$ with $a \in V$ such that $U$ contains a topological
Bohr-$(k, \eta / 2)$ neighborhood of $z$ for every $z \in V$. -/
theorem exists_isOpen_forall_contains_isTopBohrNhds_half {Z : Type*} [AddCommGroup Z]
    [TopologicalSpace Z] [IsTopologicalAddGroup Z] {k : ℕ} {η : ℝ} {a : Z} {U : Set Z}
    (hU : ∃ B : Set Z, IsTopBohrNhds Z k η a B ∧ B ⊆ U) :
    ∃ V : Set Z, IsOpen V ∧ a ∈ V ∧
      ∀ z ∈ V, ∃ W : Set Z, IsTopBohrNhds Z k (η / 2) z W ∧ W ⊆ U := by
  obtain ⟨B, hB, hBU⟩ := hU
  obtain ⟨V₀, hV₀_nhds, hV₀⟩ := exists_nhds_forall_isTopBohrNhds_half hB
  obtain ⟨V, hVV₀, hV_open, haV⟩ := mem_nhds_iff.mp hV₀_nhds
  exact ⟨V, hV_open, haV, fun z hz ↦
    let ⟨W, hW, hWB⟩ := hV₀ z (hVV₀ hz); ⟨W, hW, hWB.trans hBU⟩⟩

/-- Counterexample on `UnitAddCircle` showing that the literal conclusion of
Lemma 3.5 fails: for $U = \{x \in \mathbb{T} : \|x\| < 1/4\}$ (a Bohr-$(1, 1/4)$
neighborhood of $0$), every neighborhood $V$ of $0$ contains a point $z$ such that $U$ is not a
Bohr-$(k', \eta')$ neighborhood of $z$ for any $k', \eta'$. -/
theorem lemBohrIsOpen_literal_counterexample :
    ∃ (U : Set UnitAddCircle), IsTopBohrNhds UnitAddCircle 1 (1 / 4) 0 U ∧
      ∀ V ∈ 𝓝 (0 : UnitAddCircle), ∃ z ∈ V,
        ∀ (k' : ℕ) (η' : ℝ), ¬ IsTopBohrNhds UnitAddCircle k' η' z U := by
  let ι : UnitAddCircle →ₜ+ UnitAddCircle := ContinuousAddMonoidHom.id UnitAddCircle
  let U : Set UnitAddCircle := topBohrSetOf {ι} (1 / 4)
  refine ⟨U, ⟨U, ⟨by norm_num, {ι}, by simp, rfl⟩, by simp⟩, fun V hV ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    ((QuotientAddGroup.continuous_mk :
      Continuous (QuotientAddGroup.mk : ℝ → UnitAddCircle)).continuousAt.preimage_mem_nhds hV)
  let t : ℝ := min (r / 2) (1 / 16)
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by norm_num)
  have ht_le : t ≤ 1 / 16 := min_le_right _ _
  have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  refine ⟨(t : UnitAddCircle), hr_sub ht_ball, fun _ _ ⟨_, ⟨_, S, _, rfl⟩, hU_eq⟩ ↦ ?_⟩
  let x : UnitAddCircle := ((-(1 / 4 : ℝ) + t / 2 : ℝ) : UnitAddCircle)
  have hx_mem : x ∈ U := fun ρ hρ ↦ by
    rw [Finset.mem_singleton.mp hρ]; change ‖x‖ < 1 / 4; rw [norm_coe_unitAddCircle]
    refine (intDist_le_abs_sub_int _ 0).trans_lt ?_
    rw [Int.cast_zero, sub_zero, abs_lt]; constructor <;> linarith
  obtain ⟨b, hbB, hbx⟩ := hU_eq ▸ hx_mem
  have hsym : ((t : UnitAddCircle) + (-b)) ∈ U :=
    hU_eq ▸ ⟨-b, fun ρ hρ ↦ by simpa only [map_neg, norm_neg] using hbB ρ hρ, rfl⟩
  have hpt : (t : UnitAddCircle) + (-b) = ((1 / 4 + 3 * t / 2 : ℝ) : UnitAddCircle) := by
    rw [eq_sub_of_add_eq' hbx]; dsimp only [x]
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add]
    congr 1; ring
  have hlt : intDist (1 / 4 + 3 * t / 2) < 1 / 4 := by
    have hmem := hsym ι (Finset.mem_singleton_self ι)
    change ‖(t : UnitAddCircle) + (-b)‖ < 1 / 4 at hmem
    rw [hpt, norm_coe_unitAddCircle] at hmem
    exact hmem
  rw [intDist_def] at hlt
  rcases (by omega : round (1 / 4 + 3 * t / 2) ≤ 0 ∨ 1 ≤ round (1 / 4 + 3 * t / 2)) with
    hn0 | hn1
  · have : (round (1 / 4 + 3 * t / 2) : ℝ) ≤ 0 := by exact_mod_cast hn0
    rw [abs_of_nonneg (by linarith)] at hlt; linarith
  · have : (1 : ℝ) ≤ round (1 / 4 + 3 * t / 2) := by exact_mod_cast hn1
    rw [abs_of_nonpos (by linarith)] at hlt; linarith

end BohrLemmas

end Papers.arxiv_1608_02111
