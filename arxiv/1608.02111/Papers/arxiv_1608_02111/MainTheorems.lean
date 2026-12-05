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

public import Papers.arxiv_1608_02111.CompactConvolution
public import Papers.arxiv_1608_02111.Defs
public import Papers.arxiv_1608_02111.KroneckerReduction

/-!
# Main Theorems on Bohr Neighborhoods in Three-Fold Difference Sets

Main theorems and concrete non-vacuity witnesses for John T. Griesmer's *Bohr neighborhoods in
three-fold difference sets* (`arXiv:1608.02111v1`, §§1, 2.2, 4):
- Asymmetric three-fold sumset Bohr containment (`thmMain_asymmetric`), deriving `A + B - B - a`
  Bohr containment from `propComplete`, `exists_isTopBohrNhds_threefold_conv_pos`,
  `exists_isOpen_forall_contains_isTopBohrNhds_half`, density of $\rho(A)$ in $Z$, and
  `exists_isBohrSet_subset_preimage`.
- Theorem 2.2 (`thmMain`, `thmMain_part1`, `thmMain_part2`, `thmMain_nhds`) for arbitrary
  countable abelian groups $\Gamma$, with constants $(k, \eta)$ and $(k', \eta')$ independent of
  $\Gamma$.
- Theorem 1.1 (`thmMainSpecial`, `thmMainSpecial_part1`, `thmMainSpecial_part2`,
  `thmMainSpecial_effective`) on $\mathbb{Z}$ via `Dynamics.upperBanachDensityInt` and
  `IsIntBohrSet`.
- Concrete non-vacuity and joint-hypothesis witnesses on disjoint non-subgroup subsets of
  $\mathbb{Z}$ (`evenNatInInt`, `oddNatInInt`).

## Source correspondence

Corresponds to `ThreefoldDifferences.tex` (`arXiv:1608.02111v1`):
- Theorem 1.1: `thmMainSpecial_part1`, `thmMainSpecial_part2`,
  `thmMainSpecial`, `thmMainSpecial_effective`.
- Theorem 2.2: `thmMain_part1`, `thmMain_part2`, `thmMain`, `thmMain_nhds`.
- Section 4 proof of Theorem 2.2 for $A + B - B$: `thmMain_asymmetric`.

## Formalization notes

- `lemWeakLimits_constShift_counterexample` provides a concrete counterexample on $\Gamma =
  \mathbb{Z}$ and $Z = \mathbb{Z}/2\mathbb{Z}$ demonstrating why the typographical constant
  shift $R_\rho^{-1}$ in Lemma 5.4 (line 412 of `ThreefoldDifferences.tex`) cannot replace
  $R_\rho^{-a}$ (see `README.md`, Formalization Notes).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators Pointwise

namespace Papers.arxiv_1608_02111

/-! ### 1. Asymmetric Sumset Reduction and Theorem 2.2 -/

section CountableAbelianMain

universe u

/-- **Asymmetric three-fold Bohr containment** (Section 4 proof of Theorem 2.2): for any $\delta >
0$, there exist $k \in \mathbb{N}$ and $\eta > 0$ depending only on $\delta$ (and independent of
$\Gamma$) such that whenever $\Gamma$ is a countable abelian group and $A, B \subseteq \Gamma$
satisfy $d^*(A) \ge \delta$ and $d^*(B) \ge \delta$, there exists $a \in A$ such that
$A + B - B - \{a\}$ contains a Bohr-$(k, \eta)$ set. -/
theorem thmMain_asymmetric {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {Γ : Type u} [AddCommGroup Γ] [Countable Γ] (A B : Set Γ),
        δ ≤ upperBanachDensity A → δ ≤ upperBanachDensity B →
        ∃ a ∈ A, ∃ U : Set Γ, IsBohrSet Γ k η U ∧ U ⊆ A + B - B - ({a} : Set Γ) := by
  refine ⟨convBohrDim δ, convBohrRadius δ / 2, half_pos (convBohrRadius_pos hδ), ?_⟩
  intro Γ _ _ A B hA hB
  obtain ⟨Z, _, _, _, _, _, _, _, _, m, _, _, ρ, f, g, _, hf_meas, hg_meas,
      hf_Icc, hg_Icc, hf_int, hg_int, hf_supp, hconv_sub⟩ := propComplete A B
  have hf_int_ge : δ ≤ ∫ z : Z, f z ∂m := hf_int.symm ▸ hA
  have hg_int_ge : δ ≤ ∫ z : Z, g z ∂m := hg_int.symm ▸ hB
  obtain ⟨a₀, ha₀_pos, B₀, hB₀_nhds, hB₀_sub⟩ := exists_isTopBohrNhds_threefold_conv_pos
    hδ m hf_meas hg_meas hf_Icc hg_Icc hf_int_ge hg_int_ge
  let U : Set Z := {z : Z | 0 < MeasureTheory.convolution
    (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) m)
    (negReflect g) (ContinuousLinearMap.mul ℝ ℝ) m z}
  obtain ⟨V, hV_open, ha₀_V, hV_forall⟩ :=
    exists_isOpen_forall_contains_isTopBohrNhds_half (Z := Z) ⟨B₀, hB₀_nhds, hB₀_sub⟩
  have ha₀_cl : a₀ ∈ closure (ρ '' A) := hf_supp ha₀_pos
  obtain ⟨y, hy_V, a, haA, rfl⟩ := mem_closure_iff.mp ha₀_cl V hV_open ha₀_V
  obtain ⟨W, ⟨B₁, hB₁_set, rfl⟩, hW_sub⟩ := hV_forall (ρ a) hy_V
  have hB₁_sub : B₁ ⊆ {z : Z | ρ a + z ∈ U} := fun b hb ↦ hW_sub ⟨b, hb, rfl⟩
  obtain ⟨U₀, hU₀_bohr, hU₀_sub⟩ := exists_isBohrSet_subset_preimage ρ ⟨B₁, hB₁_set, hB₁_sub⟩
  refine ⟨a, haA, U₀, hU₀_bohr, fun u hu ↦ ?_⟩
  have hρau : ρ (a + u) ∈ U := by
    have hmem := hU₀_sub hu
    rw [Set.mem_preimage, Set.mem_ofPred_eq, ← map_add] at hmem
    exact hmem
  exact ⟨a + u, hconv_sub hρau, a, rfl, add_sub_cancel_left a u⟩

/-- **Theorem 2.2, Part 1**: for every $\delta > 0$, there exist constants
$k \in \mathbb{N}$ and $\eta > 0$, depending only on $\delta$ (independent of $\Gamma$), such that
for any countable abelian group $\Gamma$ and any subset $A \subseteq \Gamma$ with
$d^*(A) \ge \delta$, there exists $a \in A$ such that $A + A - A - \{a\}$ contains a
Bohr-$(k, \eta)$ set. -/
theorem thmMain_part1 {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {Γ : Type u} [AddCommGroup Γ] [Countable Γ] (A : Set Γ),
        δ ≤ upperBanachDensity A →
        ∃ a ∈ A, ∃ U : Set Γ, IsBohrSet Γ k η U ∧ U ⊆ A + A - A - ({a} : Set Γ) := by
  obtain ⟨k, η, hη, h⟩ := thmMain_asymmetric.{u} hδ
  exact ⟨k, η, hη, fun A hA ↦ h A A hA hA⟩

/-- **Theorem 2.2, Part 2**: for every $\delta, \varepsilon > 0$, there exist
constants $k' \in \mathbb{N}$ and $\eta' > 0$, depending only on $\delta$ and $\varepsilon$
(independent of $\Gamma$), such that for any countable abelian group $\Gamma$ and any subset
$A \subseteq \Gamma$ with $d^*(A) \ge \delta$, there exists $A' \subseteq A$ satisfying
$d^*(A \setminus A') < \varepsilon$ such that $A + A - A - \{a'\}$ contains a Bohr-$(k', \eta')$
set for every $a' \in A'$. -/
theorem thmMain_part2 {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (k' : ℕ) (η' : ℝ), 0 < η' ∧
      ∀ {Γ : Type u} [AddCommGroup Γ] [Countable Γ] (A : Set Γ),
        δ ≤ upperBanachDensity A →
        ∃ A' ⊆ A, upperBanachDensity (A \ A') < ε ∧
          ∀ a' ∈ A', ∃ U : Set Γ, IsBohrSet Γ k' η' U ∧ U ⊆ A + A - A - ({a'} : Set Γ) := by
  obtain ⟨k', η', hη', hpart1⟩ := thmMain_part1.{u} (lt_min hδ hε)
  refine ⟨k', η', hη', fun {Γ} _ _ A _ ↦ ?_⟩
  let A' : Set Γ :=
    {a ∈ A | ∃ U : Set Γ, IsBohrSet Γ k' η' U ∧ U ⊆ A + A - A - ({a} : Set Γ)}
  refine ⟨A', fun _ ha ↦ ha.1, ?_, fun a' ha' ↦ ha'.2⟩
  by_contra! hle
  have hmin : min δ ε ≤ upperBanachDensity (A \ A') := (min_le_right δ ε).trans hle
  obtain ⟨e, he_diff, U, hU_bohr, hU_sub⟩ := hpart1 (A \ A') hmin
  have hsub : A \ A' ⊆ A := Set.sdiff_subset
  have hU_sub_A : U ⊆ A + A - A - ({e} : Set Γ) := by
    refine hU_sub.trans ?_
    intro x hx
    obtain ⟨w, ⟨w₁, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, a₃, ha₃, rfl⟩, e', he', rfl⟩ := hx
    exact ⟨a₁ + a₂ - a₃, ⟨a₁ + a₂, ⟨a₁, hsub ha₁, a₂, hsub ha₂, rfl⟩, a₃, hsub ha₃, rfl⟩,
      e', he', rfl⟩
  exact he_diff.2 ⟨he_diff.1, U, hU_bohr, hU_sub_A⟩

/-- **Theorem 2.2**: combined statement of Parts 1 and 2 for arbitrary
countable abelian groups $\Gamma$, with constants $k, \eta$ (depending only on $\delta$) and
$k', \eta'$ (depending only on $\delta, \varepsilon$) independent of $\Gamma$. -/
theorem thmMain {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    (∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {Γ : Type u} [AddCommGroup Γ] [Countable Γ] (A : Set Γ),
        δ ≤ upperBanachDensity A →
        ∃ a ∈ A, ∃ U : Set Γ, IsBohrSet Γ k η U ∧ U ⊆ A + A - A - ({a} : Set Γ)) ∧
    (∃ (k' : ℕ) (η' : ℝ), 0 < η' ∧
      ∀ {Γ : Type u} [AddCommGroup Γ] [Countable Γ] (A : Set Γ),
        δ ≤ upperBanachDensity A →
        ∃ A' ⊆ A, upperBanachDensity (A \ A') < ε ∧
          ∀ a' ∈ A', ∃ U : Set Γ, IsBohrSet Γ k' η' U ∧ U ⊆ A + A - A - ({a'} : Set Γ)) :=
  ⟨thmMain_part1 hδ, thmMain_part2 hδ hε⟩

/-- Bohr-neighborhood formulation of Theorem 2.2: $A + A - A$ contains a
Bohr-$(k, \eta)$ neighborhood of some $a \in A$, and for every $\varepsilon > 0$ a Bohr-$(k',
\eta')$ neighborhood of every $a' \in A'$ with $d^*(A \setminus A') < \varepsilon$. -/
theorem thmMain_nhds {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    (∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {Γ : Type u} [AddCommGroup Γ] [Countable Γ] (A : Set Γ),
        δ ≤ upperBanachDensity A →
        ∃ a ∈ A, ∃ V : Set Γ, IsBohrNhds Γ k η a V ∧ V ⊆ A + A - A) ∧
    (∃ (k' : ℕ) (η' : ℝ), 0 < η' ∧
      ∀ {Γ : Type u} [AddCommGroup Γ] [Countable Γ] (A : Set Γ),
        δ ≤ upperBanachDensity A →
        ∃ A' ⊆ A, upperBanachDensity (A \ A') < ε ∧
          ∀ a' ∈ A', ∃ V : Set Γ, IsBohrNhds Γ k' η' a' V ∧ V ⊆ A + A - A) := by
  obtain ⟨⟨k, η, hη, h1⟩, ⟨k', η', hη', h2⟩⟩ := thmMain.{u} hδ hε
  refine ⟨⟨k, η, hη, fun A hA ↦ ?_⟩, ⟨k', η', hη', fun A hA ↦ ?_⟩⟩
  · obtain ⟨a, ha, U, hU⟩ := h1 A hA
    exact ⟨a, ha, (exists_isBohrNhds_subset_iff k η a (A + A - A)).mpr ⟨U, hU⟩⟩
  · obtain ⟨A', hA', hdiff, hall⟩ := h2 A hA
    exact ⟨A', hA', hdiff, fun a' ha' ↦
      (exists_isBohrNhds_subset_iff k' η' a' (A + A - A)).mpr (hall a' ha')⟩

end CountableAbelianMain

/-! ### 2. Integer Specialization: Theorem 1.1 -/

section IntegerMain

/-- **Theorem 1.1, Part 1**: for every $\delta > 0$, there exist
constants $k \in \mathbb{N}$ and $\eta > 0$, depending only on $\delta$, such that whenever
$A \subseteq \mathbb{Z}$ satisfies $d^*(A) \ge \delta$, there exists $a \in A$ such that
$A + A - A - \{a\}$ contains an integer Bohr-$(k, \eta)$ set. -/
theorem thmMainSpecial_part1 {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ A : Set ℤ, δ ≤ Dynamics.upperBanachDensityInt A →
        ∃ a ∈ A, ∃ U : Set ℤ, IsIntBohrSet k η U ∧ U ⊆ A + A - A - ({a} : Set ℤ) := by
  obtain ⟨k, η, hη, h⟩ := thmMain_part1.{0} hδ
  refine ⟨k, η, hη, fun A hA ↦ ?_⟩
  rw [← upperBanachDensity_int_eq] at hA
  obtain ⟨a, ha, U, hU, hsub⟩ := h A hA
  exact ⟨a, ha, U, (isBohrSet_int_iff_isIntBohrSet k η U).mp hU, hsub⟩

/-- **Theorem 1.1, Part 2**: for all $\delta, \varepsilon > 0$, there
exist constants $k' \in \mathbb{N}$ and $\eta' > 0$, depending only on $\delta$ and $\varepsilon$,
such that whenever $A \subseteq \mathbb{Z}$ satisfies $d^*(A) \ge \delta$, there exists
$A' \subseteq A$ with $d^*(A \setminus A') < \varepsilon$ such that $A + A - A - \{a'\}$ contains
an integer Bohr-$(k', \eta')$ set for all $a' \in A'$. -/
theorem thmMainSpecial_part2 {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (k' : ℕ) (η' : ℝ), 0 < η' ∧
      ∀ A : Set ℤ, δ ≤ Dynamics.upperBanachDensityInt A →
        ∃ A' ⊆ A, Dynamics.upperBanachDensityInt (A \ A') < ε ∧
          ∀ a' ∈ A', ∃ U : Set ℤ, IsIntBohrSet k' η' U ∧ U ⊆ A + A - A - ({a'} : Set ℤ) := by
  obtain ⟨k', η', hη', h⟩ := thmMain_part2.{0} hδ hε
  refine ⟨k', η', hη', fun A hA ↦ ?_⟩
  rw [← upperBanachDensity_int_eq] at hA
  obtain ⟨A', hA', hdiff, hall⟩ := h A hA
  rw [upperBanachDensity_int_eq] at hdiff
  refine ⟨A', hA', hdiff, fun a' ha' ↦ ?_⟩
  obtain ⟨U, hU, hsub⟩ := hall a' ha'
  exact ⟨U, (isBohrSet_int_iff_isIntBohrSet k' η' U).mp hU, hsub⟩

/-- **Theorem 1.1**: combined statement of Parts 1 and 2 on $\mathbb{Z}$
via `Dynamics.upperBanachDensityInt` and `IsIntBohrSet`. -/
theorem thmMainSpecial {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    (∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ A : Set ℤ, δ ≤ Dynamics.upperBanachDensityInt A →
        ∃ a ∈ A, ∃ U : Set ℤ, IsIntBohrSet k η U ∧ U ⊆ A + A - A - ({a} : Set ℤ)) ∧
    (∃ (k' : ℕ) (η' : ℝ), 0 < η' ∧
      ∀ A : Set ℤ, δ ≤ Dynamics.upperBanachDensityInt A →
        ∃ A' ⊆ A, Dynamics.upperBanachDensityInt (A \ A') < ε ∧
          ∀ a' ∈ A', ∃ U : Set ℤ, IsIntBohrSet k' η' U ∧ U ⊆ A + A - A - ({a'} : Set ℤ)) :=
  ⟨thmMainSpecial_part1 hδ, thmMainSpecial_part2 hδ hε⟩

/-- Explicit parameter-function formulation of **Theorem 1.1**: there
exist functions $k : \mathbb{R} \to \mathbb{N}$, $\eta : \mathbb{R} \to \mathbb{R}$,
$k' : \mathbb{R} \to \mathbb{R} \to \mathbb{N}$, and $\eta' : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ depending solely on $d^*(A)$ (and $\varepsilon$) satisfying Parts 1 and 2 for every
$A \subseteq \mathbb{Z}$ with $d^*(A) > 0$. -/
theorem thmMainSpecial_effective :
    ∃ (k : ℝ → ℕ) (η : ℝ → ℝ) (k' : ℝ → ℝ → ℕ) (η' : ℝ → ℝ → ℝ),
      (∀ d : ℝ, 0 < d → 0 < η d) ∧
      (∀ d ε : ℝ, 0 < d → 0 < ε → 0 < η' d ε) ∧
      ∀ A : Set ℤ, 0 < Dynamics.upperBanachDensityInt A →
        (∃ a ∈ A, ∃ U : Set ℤ,
          IsIntBohrSet (k (Dynamics.upperBanachDensityInt A))
            (η (Dynamics.upperBanachDensityInt A)) U ∧
          U ⊆ A + A - A - ({a} : Set ℤ)) ∧
        (∀ ε : ℝ, 0 < ε →
          ∃ A' ⊆ A, Dynamics.upperBanachDensityInt (A \ A') < ε ∧
            ∀ a' ∈ A', ∃ U : Set ℤ,
              IsIntBohrSet (k' (Dynamics.upperBanachDensityInt A) ε)
                (η' (Dynamics.upperBanachDensityInt A) ε) U ∧
              U ⊆ A + A - A - ({a'} : Set ℤ)) := by
  let k : ℝ → ℕ := convBohrDim
  let η : ℝ → ℝ := fun d ↦ convBohrRadius d / 2
  let k' : ℝ → ℝ → ℕ := fun d ε ↦ convBohrDim (min d ε)
  let η' : ℝ → ℝ → ℝ := fun d ε ↦ convBohrRadius (min d ε) / 2
  have hη : ∀ d : ℝ, 0 < d → 0 < η d := fun d hd ↦ half_pos (convBohrRadius_pos hd)
  have hη' : ∀ d ε : ℝ, 0 < d → 0 < ε → 0 < η' d ε :=
    fun d ε hd hε ↦ half_pos (convBohrRadius_pos (lt_min hd hε))
  have hspec1 : ∀ (d : ℝ) (hd : 0 < d) (A : Set ℤ),
      d ≤ Dynamics.upperBanachDensityInt A →
      ∃ a ∈ A, ∃ U : Set ℤ, IsIntBohrSet (k d) (η d) U ∧ U ⊆ A + A - A - ({a} : Set ℤ) := by
    intro d hd A hA
    rw [← upperBanachDensity_int_eq] at hA
    obtain ⟨Z, _, _, _, _, _, _, _, _, m, _, _, ρ, f, g, _, hf_meas, hg_meas,
        hf_Icc, hg_Icc, hf_int, hg_int, hf_supp, hconv_sub⟩ := propComplete A A
    have hf_int_ge : d ≤ ∫ z : Z, f z ∂m := hf_int.symm ▸ hA
    have hg_int_ge : d ≤ ∫ z : Z, g z ∂m := hg_int.symm ▸ hA
    obtain ⟨a₀, ha₀_pos, B₀, hB₀_nhds, hB₀_sub⟩ := exists_isTopBohrNhds_threefold_conv_pos
      hd m hf_meas hg_meas hf_Icc hg_Icc hf_int_ge hg_int_ge
    let U : Set Z := {z : Z | 0 < MeasureTheory.convolution
      (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) m)
      (negReflect g) (ContinuousLinearMap.mul ℝ ℝ) m z}
    obtain ⟨V, hV_open, ha₀_V, hV_forall⟩ :=
      exists_isOpen_forall_contains_isTopBohrNhds_half (Z := Z) ⟨B₀, hB₀_nhds, hB₀_sub⟩
    obtain ⟨y, hy_V, a, haA, rfl⟩ := mem_closure_iff.mp (hf_supp ha₀_pos) V hV_open ha₀_V
    obtain ⟨W, ⟨B₁, hB₁_set, rfl⟩, hW_sub⟩ := hV_forall (ρ a) hy_V
    obtain ⟨U₀, hU₀_bohr, hU₀_sub⟩ := exists_isBohrSet_subset_preimage ρ
      (U := {z : Z | ρ a + z ∈ U}) ⟨B₁, hB₁_set, fun b hb ↦ hW_sub ⟨b, hb, rfl⟩⟩
    refine ⟨a, haA, U₀, (isBohrSet_int_iff_isIntBohrSet (k d) (η d) U₀).mp hU₀_bohr, ?_⟩
    intro u hu
    have hρau : ρ (a + u) ∈ U := by
      have hmem := hU₀_sub hu
      rw [Set.mem_preimage, Set.mem_ofPred_eq, ← map_add] at hmem
      exact hmem
    exact ⟨a + u, hconv_sub hρau, a, rfl, add_sub_cancel_left a u⟩
  refine ⟨k, η, k', η', hη, hη', fun A hA ↦ ⟨hspec1 _ hA A le_rfl, fun ε hε ↦ ?_⟩⟩
  let d := Dynamics.upperBanachDensityInt A
  let A' : Set ℤ := {a ∈ A | ∃ U : Set ℤ,
    IsIntBohrSet (k' d ε) (η' d ε) U ∧ U ⊆ A + A - A - ({a} : Set ℤ)}
  refine ⟨A', fun _ ha ↦ ha.1, ?_, fun a' ha' ↦ ha'.2⟩
  by_contra! hle
  have hmin : min d ε ≤ Dynamics.upperBanachDensityInt (A \ A') := (min_le_right d ε).trans hle
  obtain ⟨e, he_diff, U, hU_bohr, hU_sub⟩ := hspec1 (min d ε) (lt_min hA hε) (A \ A') hmin
  have hsub : A \ A' ⊆ A := Set.sdiff_subset
  have hU_sub_A : U ⊆ A + A - A - ({e} : Set ℤ) := by
    refine hU_sub.trans ?_
    intro x hx
    obtain ⟨w, ⟨w₁, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, a₃, ha₃, rfl⟩, e', he', rfl⟩ := hx
    exact ⟨a₁ + a₂ - a₃, ⟨a₁ + a₂, ⟨a₁, hsub ha₁, a₂, hsub ha₂, rfl⟩, a₃, hsub ha₃, rfl⟩,
      e', he', rfl⟩
  exact he_diff.2 ⟨he_diff.1, U, hU_bohr, hU_sub_A⟩

end IntegerMain

/-! ### 3. Concrete Non-Vacuity and Joint-Hypothesis Witnesses on `ℤ` -/

section NonVacuityWitnesses

/-- The nonnegative even integers embedded into $\mathbb{Z}$ (an infinite proper subset of
$\mathbb{Z}$ that is not a subgroup). -/
def evenNatInInt : Set ℤ := (Nat.cast : ℕ → ℤ) '' {n : ℕ | Even n}

/-- The nonnegative odd integers embedded into $\mathbb{Z}$, disjoint from `evenNatInInt`. -/
def oddNatInInt : Set ℤ := (Nat.cast : ℕ → ℤ) '' {n : ℕ | Odd n}

/-- `evenNatInInt` is infinite, proper, and neither a subgroup nor closed under negation. -/
theorem evenNatInInt_properties :
    (0 : ℤ) ∈ evenNatInInt ∧ (1 : ℤ) ∉ evenNatInInt ∧ (-2 : ℤ) ∉ evenNatInInt := by
  refine ⟨⟨0, Even.zero, rfl⟩, ?_, ?_⟩
  · rintro ⟨n, ⟨k, rfl⟩, hk⟩; omega
  · rintro ⟨n, _, hn⟩; omega

/-- `oddNatInInt` is the translate `1 +ᵥ evenNatInInt` and is disjoint from `evenNatInInt`. -/
theorem oddNatInInt_eq_vadd : oddNatInInt = (1 : ℤ) +ᵥ evenNatInInt := by
  ext z
  simp only [oddNatInInt, evenNatInInt, Set.mem_vadd_set, Set.mem_image, Set.mem_ofPred_eq,
    vadd_eq_add]
  constructor
  · rintro ⟨n, ⟨k, rfl⟩, rfl⟩
    refine ⟨((2 * k : ℕ) : ℤ), ⟨2 * k, ⟨k, by omega⟩, rfl⟩, ?_⟩
    push_cast; ring
  · rintro ⟨_, ⟨m, ⟨k, rfl⟩, rfl⟩, rfl⟩
    refine ⟨2 * k + 1, ⟨k, by omega⟩, ?_⟩
    push_cast; ring

/-- `evenNatInInt` and `oddNatInInt` are disjoint. -/
theorem disjoint_evenNatInInt_oddNatInInt : Disjoint evenNatInInt oddNatInInt := by
  rw [Set.disjoint_left]
  rintro z ⟨n, ⟨k, rfl⟩, rfl⟩ ⟨m, ⟨j, rfl⟩, hm⟩
  omega

/-- Exact interval upper Banach density of `evenNatInInt` on $\mathbb{Z}$: $d^*(2\mathbb{N}) =
1/2$. -/
theorem upperBanachDensityInt_evenNatInInt :
    Dynamics.upperBanachDensityInt evenNatInInt = 1 / 2 := by
  rw [evenNatInInt, Dynamics.upperBanachDensityInt_natCast_image,
    Dynamics.upperBanachDensityNat_even]

/-- Exact Følner upper Banach density of `evenNatInInt` on $\mathbb{Z}$: $d^*(2\mathbb{N}) =
1/2$. -/
theorem upperBanachDensity_evenNatInInt :
    upperBanachDensity evenNatInInt = 1 / 2 := by
  rw [upperBanachDensity_int_eq, upperBanachDensityInt_evenNatInInt]

/-- Exact interval upper Banach density of `oddNatInInt` on $\mathbb{Z}$: $d^*(2\mathbb{N} + 1) =
1/2$. -/
theorem upperBanachDensityInt_oddNatInInt :
    Dynamics.upperBanachDensityInt oddNatInInt = 1 / 2 := by
  rw [oddNatInInt_eq_vadd, Dynamics.upperBanachDensityInt_vadd,
    upperBanachDensityInt_evenNatInInt]

/-- Exact Følner upper Banach density of `oddNatInInt` on $\mathbb{Z}$. -/
theorem upperBanachDensity_oddNatInInt :
    upperBanachDensity oddNatInInt = 1 / 2 := by
  rw [upperBanachDensity_int_eq, upperBanachDensityInt_oddNatInInt]

/-- Joint non-vacuity witness for `propComplete` and `thmMain_asymmetric` on the disjoint
asymmetric pair `(evenNatInInt, oddNatInInt)` in $\mathbb{Z}$. -/
theorem nonvacuity_evenNat_oddNat_asymmetric :
    Disjoint evenNatInInt oddNatInInt ∧
    upperBanachDensity evenNatInInt = 1 / 2 ∧
    upperBanachDensity oddNatInInt = 1 / 2 ∧
    ∃ (Z : Type) (_ : AddCommGroup Z) (_ : TopologicalSpace Z)
      (_ : IsTopologicalAddGroup Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z) (_ : SecondCountableTopology Z)
      (m : Measure Z) (_ : m.IsAddHaarMeasure) (_ : IsProbabilityMeasure m)
      (ρ : ℤ →+ Z) (f g : Z → ℝ),
      DenseRange ρ ∧ Measurable f ∧ Measurable g ∧
      (∀ z : Z, f z ∈ Set.Icc 0 1) ∧ (∀ z : Z, g z ∈ Set.Icc 0 1) ∧
      ∫ z : Z, f z ∂m = 1 / 2 ∧ ∫ z : Z, g z ∂m = 1 / 2 ∧
      {z : Z | 0 < f z} ⊆ closure (ρ '' evenNatInInt) ∧
      {γ : ℤ | 0 < MeasureTheory.convolution
        (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) m)
        (negReflect g) (ContinuousLinearMap.mul ℝ ℝ) m (ρ γ)} ⊆
        evenNatInInt + oddNatInInt - oddNatInInt := by
  refine ⟨disjoint_evenNatInInt_oddNatInInt, upperBanachDensity_evenNatInInt,
    upperBanachDensity_oddNatInInt, ?_⟩
  obtain ⟨Z, h1, h2, h3, h4, h5, h6, h7, h8, m, h9, h10, ρ, f, g, hd, hfm, hgm, hfI, hgI,
    hf_int, hg_int, hsupp, hsub⟩ := propComplete evenNatInInt oddNatInInt
  rw [upperBanachDensity_evenNatInInt] at hf_int
  rw [upperBanachDensity_oddNatInInt] at hg_int
  exact ⟨Z, h1, h2, h3, h4, h5, h6, h7, h8, m, h9, h10, ρ, f, g, hd, hfm, hgm, hfI, hgI,
    hf_int, hg_int, hsupp, hsub⟩

/-- Explicit non-vacuity and concrete Bohr witness for `thmMainSpecial` on `evenNatInInt`:
jointly satisfies `0 < d*(A) = 1/2` and exhibits an explicit integer Bohr-$(1, 1/4)$ set
contained in `evenNatInInt + evenNatInInt - evenNatInInt - {0}`. -/
theorem nonvacuity_evenNat_thmMainSpecial :
    Dynamics.upperBanachDensityInt evenNatInInt = 1 / 2 ∧
    (0 : ℤ) ∈ evenNatInInt ∧
    ∃ U : Set ℤ, IsIntBohrSet 1 (1 / 4) U ∧
      U ⊆ evenNatInInt + evenNatInInt - evenNatInInt - ({0} : Set ℤ) := by
  refine ⟨upperBanachDensityInt_evenNatInInt, ⟨0, Even.zero, rfl⟩, ?_⟩
  let s : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let U : Set ℤ := {n : ℤ | ∀ i : Fin 1, intDist (s i * (n : ℝ)) < 1 / 4}
  refine ⟨U, ⟨by norm_num, s, rfl⟩, fun n hn ↦ ?_⟩
  have hdist : intDist ((1 / 2 : ℝ) * (n : ℝ)) < 1 / 4 := hn 0
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have ha₁ : (2 * (k + max (-k) 0) : ℤ) ∈ evenNatInInt := by
      refine ⟨2 * (k + max (-k) 0).toNat, ⟨(k + max (-k) 0).toNat, by omega⟩, ?_⟩
      omega
    have ha₃ : (2 * max (-k) 0 : ℤ) ∈ evenNatInInt := by
      refine ⟨2 * (max (-k) 0).toNat, ⟨(max (-k) 0).toNat, by omega⟩, ?_⟩
      omega
    have ha₀ : (0 : ℤ) ∈ evenNatInInt := ⟨0, Even.zero, rfl⟩
    refine ⟨k + k, ⟨(2 * (k + max (-k) 0) : ℤ) + 0,
      ⟨2 * (k + max (-k) 0), ha₁, 0, ha₀, rfl⟩,
      2 * max (-k) 0, ha₃, by ring⟩, 0, rfl, by ring⟩
  · exfalso
    have hmul : (1 / 2 : ℝ) * ((2 * k + 1 : ℤ) : ℝ) = ((k : ℝ) + 1 / 2) := by
      push_cast; ring
    rw [hmul, intDist_def] at hdist
    have hne : (round ((k : ℝ) + 1 / 2) : ℝ) - k ≠ 1 / 2 := by
      intro heq
      have h2 : (2 * (round ((k : ℝ) + 1 / 2) - k) : ℝ) = 1 := by linarith
      have h2z : (2 * (round ((k : ℝ) + 1 / 2) - k) : ℤ) = 1 := by exact_mod_cast h2
      omega
    have hge_half : (1 / 2 : ℝ) ≤ |((k : ℝ) + 1 / 2) - round ((k : ℝ) + 1 / 2)| := by
      have hz_diff : (round ((k : ℝ) + 1 / 2) - k : ℤ) ≤ 0 ∨
          1 ≤ (round ((k : ℝ) + 1 / 2) - k : ℤ) := by omega
      rcases hz_diff with hle0 | hge1
      · have hle0' : (round ((k : ℝ) + 1 / 2) : ℝ) - k ≤ 0 := by exact_mod_cast hle0
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hge1' : (1 : ℝ) ≤ (round ((k : ℝ) + 1 / 2) : ℝ) - k := by exact_mod_cast hge1
        rw [abs_of_nonpos (by linarith)]
        linarith
    linarith

/-- Counterexample on $\Gamma = \mathbb{Z}$ and $Z = \mathbb{Z}/2\mathbb{Z}$ demonstrating why the
typographical exponent $R_\rho^{-1}$ in Lemma 5.4 (line 412) cannot
replace the intended $a$-indexed shift $R_\rho^{-a}$: with $A = 2\mathbb{Z}$, $\rho(n) = n \bmod
2$, and $f = g = 1_{\{0\}}$, the averaged constant-shift limit $(1/2)\,g(z - \rho(1))$ vanishes
at $z = 0$ whereas $(f * g)(0) = 1/2 \ne 0$. -/
theorem lemWeakLimits_constShift_counterexample :
    ∃ (Z : Type) (_ : AddCommGroup Z) (_ : TopologicalSpace Z)
      (_ : IsTopologicalAddGroup Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z)
      (ρ : ℤ →+ Z) (f g : Z → ℝ),
      DenseRange ρ ∧ Measurable f ∧ Measurable g ∧
      (∀ z : Z, f z ∈ Set.Icc 0 1) ∧ (∀ z : Z, g z ∈ Set.Icc 0 1) ∧
      ∫ z : Z, f z ∂haarAddProb Z = 1 / 2 ∧
      {z : Z | 0 < f z} ⊆ closure (ρ '' {n : ℤ | Even n}) ∧
      (1 / 2 : ℝ) * g (0 - ρ 1) ≠ compactRealConv f g 0 := by
  classical
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := discreteTopology_bot _
  have _ : IsTopologicalAddGroup (ZMod 2) := {}
  let _ : MeasurableSpace (ZMod 2) := borel (ZMod 2)
  have _ : BorelSpace (ZMod 2) := ⟨rfl⟩
  let ρ : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)
  let f : ZMod 2 → ℝ := fun z ↦ if z = 0 then 1 else 0
  have hf_meas : Measurable f := continuous_of_discreteTopology.measurable
  have hf_Icc : ∀ z : ZMod 2, f z ∈ Set.Icc 0 1 := fun z ↦ by
    by_cases hz : z = 0 <;> simp [f, hz]
  let m : Measure (ZMod 2) := haarAddProb (ZMod 2)
  have hint_fintype : ∀ u : ZMod 2 → ℝ,
      ∫ z : ZMod 2, u z ∂m = m.real {0} * u 0 + m.real {1} * u 1 := fun u ↦ by
    have hu_int : Integrable u m :=
      continuous_of_discreteTopology.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_fintype hu_int,
      Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) fun x hx ↦ by
        fin_cases x
        · exact absurd rfl hx.1
        · exact absurd rfl hx.2]
    simp [smul_eq_mul]
  have hf0 : f 0 = 1 := rfl
  have hf1 : f 1 = 0 := by simp [f]
  have hm_eq : m.real {1} = m.real {0} := by
    have hshift := integral_add_left_eq_self (μ := m) f 1
    rw [hint_fintype, hint_fintype] at hshift
    have h10 : f (1 + 0) = 0 := by simp [f]
    have h11 : f (1 + 1) = 1 := by
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      simp [f, h2]
    rw [hf0, hf1, h10, h11] at hshift
    linarith
  have hm_sum : m.real {0} + m.real {1} = 1 := by
    have h1 := hint_fintype (fun _ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, smul_eq_mul] at h1
    have huniv : m.real Set.univ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [huniv] at h1
    exact h1.symm
  have hm0 : m.real {0} = 1 / 2 := by linarith
  have hm1 : m.real {1} = 1 / 2 := by linarith
  have hint_eval : ∀ u : ZMod 2 → ℝ,
      ∫ z : ZMod 2, u z ∂m = (1 / 2 : ℝ) * u 0 + (1 / 2 : ℝ) * u 1 := fun u ↦ by
    rw [hint_fintype u, hm0, hm1]
  refine ⟨ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ρ, f, f, ?_, hf_meas, hf_meas, hf_Icc, hf_Icc, ?_, ?_, ?_⟩
  · intro z
    refine subset_closure ?_
    fin_cases z
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rw [show haarAddProb (ZMod 2) = m from rfl, hint_eval f, hf0, hf1]
    ring
  · intro z hz
    have hz0 : z = 0 := by
      by_contra hne
      have h0 : f z = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
      exact lt_irrefl (0 : ℝ) (h0 ▸ hz)
    subst hz0
    exact subset_closure ⟨0, Even.zero, rfl⟩
  · have h01 : (0 : ZMod 2) - ρ 1 = 1 := by decide
    have hg1 : f (0 - ρ 1) = 0 := by rw [h01, hf1]
    have hconv0 : compactRealConv f f 0 = 1 / 2 := by
      rw [compactRealConv_apply, show haarAddProb (ZMod 2) = m from rfl, hint_eval]
      have hsub0 : (0 : ZMod 2) - 0 = 0 := by decide
      have hsub1 : (0 : ZMod 2) - 1 = 1 := by decide
      rw [hsub0, hsub1, hf0, hf1]; ring
    rw [hg1, hconv0]
    norm_num

end NonVacuityWitnesses

end Papers.arxiv_1608_02111
