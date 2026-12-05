module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiwei Zou, Qingguo Li, Weng Kin Ho, "Domains via approximation operators", arXiv:1607.01164
(LMCS version operators-lmcs.tex; Logical Methods in Computer Science, Vol. 14, Issue 2, 2018,
DOI: 10.23638/LMCS-14(2:6)2018), https://arxiv.org/abs/1607.01164. Original paper copyright (c)
2016-2018 Z. Zou, Q. Li, and W. K. Ho, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties per Section 5
(https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Domain.AuxiliaryRelation

/-!
# Preliminaries and Approximation Operators for Auxiliary Relations

Formalization of Sections 2 and 3.1 of Zhiwei Zou, Qingguo Li, and Weng Kin Ho,
*Domains via approximation operators* (`arXiv:1607.01164`, LMCS 14(2:6), 2018).

This module establishes the domain-theoretic preliminaries (basis lemma, minimality of the
way-below relation among approximating relations, interpolation of `WayBelow`, and Scott-open
basis and interior of principal upper sets in continuous posets) and all Section 3.1 results on
the lower and upper approximation operators $A^{\downarrow \prec}$ and $A^{\uparrow \prec}$
induced by an auxiliary relation $\prec \in \mathrm{Aux}(P)$: basic identities, fundamental
capture $A^{\downarrow \prec} \subseteq A \subseteq A^{\uparrow \prec}$, emptiness equivalence,
intersection/union preservation, adjoint characterization, partition property, the five-way
characterization of the interpolation property (INT), and monotonicity/lattice homomorphism laws
with respect to the complete lattice `Order.AuxRel P`.

## Main declarations

- `Papers.arxiv_1607_01164.basis_lemma`: if each $x \in P$ admits a directed
  $D_x \subseteq \twoheaddownarrow x$ with $\bigvee D_x = x$, then $\twoheaddownarrow x$ is
  directed with $\bigvee \twoheaddownarrow x = x$ and $P$ is continuous.
- `Papers.arxiv_1607_01164.wayBelow_smallest_approx`: $\ll \subseteq \bigcap \mathrm{App}(P)$,
  equality for continuous $P$, and equivalence of continuity with $\ll$ being the smallest
  approximating relation.
- `Papers.arxiv_1607_01164.wayBelow_interpolates`: $\ll$ satisfies (INT) on every continuous poset.
- `Papers.arxiv_1607_01164.scott_wayAbove_properties`: in a continuous poset, $\twoheaduparrow x$
  is Scott open, $\{\twoheaduparrow x \mid x \in P\}$ is a base for $\sigma(P)$, and
  $\mathrm{int}_\sigma(\uparrow x) = \twoheaduparrow x$.
- `Papers.arxiv_1607_01164.basic_approx_properties`: all six identities of Proposition 3.2
  (including the clarified item (4) for upper sets $A$, see `README.md` `## Formalization Notes`,
  and the explicit counterexample
  `Papers.arxiv_1607_01164.errata_prop_basic_uap_lap_item4_counterexample` for non-upper $A$).
- `Papers.arxiv_1607_01164.fundamental_approx_condition`: $A^{\downarrow \prec} \subseteq A
  \subseteq A^{\uparrow \prec}$.
- `Papers.arxiv_1607_01164.nonempty_lowerSection_tfae`: equivalence of $\forall x, s_\prec(x) \neq
  \emptyset$, $\emptyset^{\uparrow \prec} = \emptyset$, and $P^{\downarrow \prec} = P$.
- `Papers.arxiv_1607_01164.approx_preserves_iInter_iUnion`: preservation of arbitrary intersections
  of lower sets by $(-)^{\uparrow \prec}$ and arbitrary unions of upper sets by
  $(-)^{\downarrow \prec}$.
- `Papers.arxiv_1607_01164.adjoint_characterization_completeLattice`: adjunction characterization
  for maps from complete lattices.
- `Papers.arxiv_1607_01164.approx_adjoints`: existence of lower adjoint for $(-)^{\uparrow \prec}$
  on $\mathcal{L}(P)$ and upper adjoint for $(-)^{\downarrow \prec}$ on $\mathcal{U}(P)$.
- `Papers.arxiv_1607_01164.approx_partition_property`: $A^{\downarrow \prec} \cup
  (P \setminus A)^{\uparrow \prec} = P$ and disjointness when $A$ is upper.
- `Papers.arxiv_1607_01164.interpolation_tfae`: five-way equivalence characterizing (INT).
- `Papers.arxiv_1607_01164.approx_order_in_aux`, `Papers.arxiv_1607_01164.approx_aux_lattice_laws`:
  monotonicity and lattice-homomorphism properties in `Order.AuxRel P`.

## Source correspondence

From `operators-lmcs.tex` (`arXiv:1607.01164`, LMCS 14(2:6), 2018):

- Section 2 (Preliminaries):
  - Proposition 2.1: `Papers.arxiv_1607_01164.basis_lemma`
  - Proposition 2.2: `Papers.arxiv_1607_01164.wayBelow_smallest_approx`
  - Proposition 2.3: `Papers.arxiv_1607_01164.wayBelow_interpolates`
  - Proposition 2.4: `Papers.arxiv_1607_01164.scott_wayAbove_properties`
- Section 3.1 (Auxiliary relation):
  - Definition 3.1: `Order.lowerApprox`, `Order.upperApprox`
  - Proposition 3.2: `Papers.arxiv_1607_01164.basic_approx_properties`
    (with counterexample `Papers.arxiv_1607_01164.errata_prop_basic_uap_lap_item4_counterexample`)
  - Proposition 3.3: `Papers.arxiv_1607_01164.fundamental_approx_condition`
  - Proposition 3.4: `Papers.arxiv_1607_01164.nonempty_lowerSection_tfae`
  - Proposition 3.5: `Papers.arxiv_1607_01164.approx_preserves_iInter_iUnion`
  - Lemma 3.6: `Papers.arxiv_1607_01164.adjoint_characterization_completeLattice`
  - Corollary 3.7: `Papers.arxiv_1607_01164.approx_adjoints`
  - Theorem 3.8: `Papers.arxiv_1607_01164.approx_partition_property`
  - Theorem 3.9: `Papers.arxiv_1607_01164.interpolation_tfae`
  - Proposition 3.10: `Papers.arxiv_1607_01164.approx_order_in_aux`
  - Proposition 3.12: `Papers.arxiv_1607_01164.approx_aux_lattice_laws`

## Formalization notes

In Proposition 3.2(4), the compiled statement claims for an arbitrary subset $A \subseteq P$ that
$x \in A^{\downarrow \prec} \iff \exists y \in A,\ y \prec x$. For non-upper $A$, the reverse
implication fails when $y \in A$, $y \prec x$, and $x \notin A$, as verified on the two-element
chain `Bool` in `Papers.arxiv_1607_01164.errata_prop_basic_uap_lap_item4_counterexample`. The exact
equivalence holds for every upper set $A$ (and in general $x \in A^{\downarrow \prec} \iff x \in A
\land \exists y \in A,\ y \prec x$). See `README.md` (`## Formalization Notes`).
-/

public section

open Set Order Topology TopologicalSpace

namespace Papers.arxiv_1607_01164

section Preliminaries

variable {P : Type*} [PartialOrder P]

/-- Basis lemma for continuous posets: if each element $x \in P$ admits a nonempty directed subset
$D_x \subseteq \{y \mid y \ll x\}$ with least upper bound $x$, then for every $x \in P$ the set
$\{y \mid y \ll x\}$ is nonempty and directed with least upper bound $x$, and in particular $P$ is
continuous. -/
theorem basis_lemma
    (h : ∀ x : P, ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
      D ⊆ {y : P | WayBelow y x} ∧ IsLUB D x) :
    (∀ x : P, {y : P | WayBelow y x}.Nonempty ∧ DirectedOn (· ≤ ·) {y : P | WayBelow y x} ∧
      IsLUB {y : P | WayBelow y x} x) ∧ IsContinuousPreorder P := by
  have hcont : IsContinuousPreorder P := isContinuousPreorder_of_exists_directed_subset_wayBelow h
  exact ⟨fun x ↦ ⟨hcont.nonempty_wayBelow x, hcont.directedOn_wayBelow x,
    hcont.isLUB_wayBelow x⟩, hcont⟩

/-- Minimality of the way-below relation among approximating auxiliary relations: $\ll \subseteq
\bigcap \mathrm{App}(P)$ in any poset, equality holds when $P$ is continuous, and $P$ is continuous
if and only if $\ll$ is the smallest approximating relation on $P$. -/
theorem wayBelow_smallest_approx :
    (AuxRel.wayBelow P ≤ sInf {r : AuxRel P | IsApproxRel r}) ∧
    (IsContinuousPreorder P → AuxRel.wayBelow P = sInf {r : AuxRel P | IsApproxRel r}) ∧
    (IsContinuousPreorder P ↔
      IsApproxRel (WayBelow : P → P → Prop) ∧
        ∀ r : P → P → Prop, IsApproxRel r → ∀ x y : P, WayBelow x y → r x y) :=
  ⟨wayBelow_le_sInf_isApproxRel,
    fun h ↦ @wayBelow_eq_sInf_isApproxRel P _ h,
    isContinuousPreorder_iff_wayBelow_smallest_approx⟩

/-- In a continuous poset, the way-below relation satisfies the interpolation property (INT). -/
theorem wayBelow_interpolates [IsContinuousPreorder P] :
    IsInterpolatingRel (WayBelow : P → P → Prop) :=
  isInterpolatingRel_wayBelow

/-- On a continuous poset equipped with the Scott topology, every way-above cone $\twoheaduparrow x$
is Scott open, $\{\twoheaduparrow x \mid x \in P\}$ is a base for the Scott topology, and
$\mathrm{int}_\sigma(\uparrow x) = \twoheaduparrow x$. -/
theorem scott_wayAbove_properties [IsContinuousPreorder P] [TopologicalSpace P] [IsScott P univ] :
    (∀ x : P, IsOpen (wayBelowIoi x)) ∧
    IsTopologicalBasis (range (wayBelowIoi : P → Set P)) ∧
    (∀ x : P, interior (Ici x) = wayBelowIoi x) := by
  refine ⟨IsScott.isOpen_wayBelowIoi, IsScott.isTopologicalBasis_wayBelowIoi, fun x ↦ ?_⟩
  refine Subset.antisymm ?_
    (interior_maximal (wayBelowIoi_subset_Ici x) (IsScott.isOpen_wayBelowIoi x))
  intro y hy
  have hopen : IsOpen (interior (Ici x)) := isOpen_interior
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ] at hopen
  intro D u hDne hDdir hDlub hyu
  have hu_mem : u ∈ interior (Ici x) := hopen.1 hyu hy
  obtain ⟨d, hdD, hd_int⟩ := hopen.2 hDne hDdir hDlub hu_mem
  exact ⟨d, hdD, interior_subset hd_int⟩

end Preliminaries

section AuxiliaryApproxOperators

variable {P : Type*} [PartialOrder P]

/-- Counterexample showing that for non-upper subsets $A$, the existence of $y \in A$ with
$y \prec x$ does not imply $x \in A^{\downarrow \prec}$: on the two-element chain `Bool` with the
auxiliary relation `(· ≤ ·)` and $A = \{\mathrm{false}\}$, we have $\mathrm{false} \in A$ and
$\mathrm{false} \le \mathrm{true}$, yet $\mathrm{true} \notin A^{\downarrow \le} = A$. -/
theorem errata_prop_basic_uap_lap_item4_counterexample :
    ∃ (r : Bool → Bool → Prop) (A : Set Bool) (x : Bool),
      IsAuxiliaryRel r ∧ (∃ y ∈ A, r y x) ∧ x ∉ lowerApprox r A :=
  ⟨(· ≤ ·), {false}, true, isAuxiliaryRel_le, ⟨false, rfl, Bool.false_le true⟩,
    fun h ↦ by simp at h⟩

/-- Basic algebraic and order-preservation identities for the lower and upper approximation
operators of an auxiliary relation $\prec \in \mathrm{Aux}(P)$, including both the upper-set
reduction $x \in A^{\downarrow \prec} \iff \exists y \in A,\ y \prec x$ and the general membership
formula $x \in A^{\downarrow \prec} \iff x \in A \land \exists y \in A,\ y \prec x$. -/
theorem basic_approx_properties {r : P → P → Prop} (hr : IsAuxiliaryRel r) (A : Set P) (a : P) :
    upperApprox r A = upperApprox r (lowerClosure A : Set P) ∧
    (upperApprox (· ≤ ·) A = (lowerClosure A : Set P) ∧ lowerApprox (· ≤ ·) A = A) ∧
    lowerApprox r (Ici a) = auxUpperSection r a ∧
    ((IsUpperSet A → ∀ x : P, x ∈ lowerApprox r A ↔ ∃ y ∈ A, r y x) ∧
      (∀ x : P, x ∈ lowerApprox r A ↔ x ∈ A ∧ ∃ y ∈ A, r y x)) ∧
    IsLowerSet (upperApprox r A) ∧
    (IsUpperSet A → IsUpperSet (lowerApprox r A)) :=
  ⟨(upperApprox_lowerClosure r A).symm,
    ⟨upperApprox_le_eq A, lowerApprox_le_eq A⟩,
    lowerApprox_Ici hr a,
    ⟨fun hA _ ↦ mem_lowerApprox_iff_of_isUpperSet hr hA, fun _ ↦ mem_lowerApprox_iff⟩,
    isLowerSet_upperApprox hr A,
    fun hA ↦ isUpperSet_lowerApprox hr hA⟩

/-- Fundamental approximation sandwich: $A^{\downarrow \prec} \subseteq A \subseteq
A^{\uparrow \prec}$ for every subset $A \subseteq P$ and auxiliary relation $\prec$. -/
theorem fundamental_approx_condition {r : P → P → Prop} (hr : IsAuxiliaryRel r) (A : Set P) :
    lowerApprox r A ⊆ A ∧ A ⊆ upperApprox r A :=
  ⟨lowerApprox_subset r A, subset_upperApprox hr A⟩

/-- Three-way equivalence characterizing everywhere-nonempty lower sections $s_\prec(x)$:
(1) $\forall x \in P,\ s_\prec(x) \neq \emptyset$;
(2) $\emptyset^{\uparrow \prec} = \emptyset$;
(3) $P^{\downarrow \prec} = P$. -/
theorem nonempty_lowerSection_tfae (r : P → P → Prop) :
    List.TFAE [
      ∀ x : P, (auxLowerSection r x).Nonempty,
      upperApprox r ∅ = ∅,
      lowerApprox r univ = univ
    ] := by
  tfae_have 1 ↔ 2 := nonempty_auxLowerSection_iff_upperApprox_empty r
  tfae_have 1 ↔ 3 := nonempty_auxLowerSection_iff_lowerApprox_univ r
  tfae_finish

/-- Preservation of arbitrary intersections of lower sets by $(-)^{\uparrow \prec}$ and arbitrary
unions of upper sets by $(-)^{\downarrow \prec}$. -/
theorem approx_preserves_iInter_iUnion {r : P → P → Prop} (hr : IsAuxiliaryRel r) :
    (∀ {ι : Sort*} (A : ι → Set P), (∀ i, IsLowerSet (A i)) →
      upperApprox r (⋂ i, A i) = ⋂ i, upperApprox r (A i)) ∧
    (∀ {ι : Sort*} (B : ι → Set P), (∀ i, IsUpperSet (B i)) →
      lowerApprox r (⋃ i, B i) = ⋃ i, lowerApprox r (B i)) :=
  ⟨fun A hA ↦ upperApprox_iInter_of_isLowerSet r A hA,
    fun B hB ↦ lowerApprox_iUnion_of_isUpperSet hr B hB⟩

/-- Adjoint functor characterization for complete lattices: a function $f : S \to T$ from a complete
lattice $S$ into a poset $T$ preserves all infima iff $f$ is monotone and has a lower adjoint, and
preserves all suprema iff $f$ is monotone and has an upper adjoint. -/
theorem adjoint_characterization_completeLattice {S T : Type*} [CompleteLattice S] [PartialOrder T]
    (f : S → T) :
    ((∀ A : Set S, IsGLB (f '' A) (f (sInf A))) ↔
      Monotone f ∧ ∃ l : T → S, GaloisConnection l f) ∧
    ((∀ A : Set S, IsLUB (f '' A) (f (sSup A))) ↔
      Monotone f ∧ ∃ u : T → S, GaloisConnection f u) := by
  constructor
  · rw [← exists_lowerAdjoint_iff_preserves_sInf]
    exact ⟨fun ⟨l, hgc⟩ ↦ ⟨hgc.monotone_u, l, hgc⟩, fun ⟨_, h⟩ ↦ h⟩
  · rw [← exists_upperAdjoint_iff_preserves_sSup]
    exact ⟨fun ⟨u, hgc⟩ ↦ ⟨hgc.monotone_l, u, hgc⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Adjunction existence for the approximation operators: $(-)^{\uparrow \prec} : \mathcal{L}(P)
\to \mathcal{L}(P)$ has a lower adjoint, and $(-)^{\downarrow \prec} : \mathcal{U}(P) \to
\mathcal{U}(P)$ (ordered by inclusion) has an upper adjoint. -/
theorem approx_adjoints {r : P → P → Prop} (hr : IsAuxiliaryRel r) :
    (∃ g : LowerSet P → LowerSet P, GaloisConnection g (upperApproxLowerSet hr)) ∧
    (∃ f : (UpperSet P)ᵒᵈ → (UpperSet P)ᵒᵈ,
      GaloisConnection
        (fun A : (UpperSet P)ᵒᵈ ↦ OrderDual.toDual (lowerApproxUpperSet hr (OrderDual.ofDual A)))
        f) :=
  ⟨exists_lowerAdjoint_upperApprox hr, exists_upperAdjoint_lowerApprox hr⟩

/-- Partition property: for any auxiliary relation $\prec$ and subset $A \subseteq P$,
$A^{\downarrow \prec} \cup (P \setminus A)^{\uparrow \prec} = P$, and if $A$ is an upper set then
$A^{\downarrow \prec} \cap (P \setminus A)^{\uparrow \prec} = \emptyset$. -/
theorem approx_partition_property {r : P → P → Prop} (hr : IsAuxiliaryRel r) (A : Set P) :
    lowerApprox r A ∪ upperApprox r Aᶜ = univ ∧
    (IsUpperSet A → lowerApprox r A ∩ upperApprox r Aᶜ = ∅) :=
  ⟨lowerApprox_union_upperApprox_compl hr A,
    fun hA ↦ (disjoint_lowerApprox_upperApprox_compl hr hA).inter_eq⟩

/-- Five-way characterization of the interpolation property (INT) for an auxiliary relation $\prec$:
(1) $\prec$ satisfies (INT);
(2) $(A^{\downarrow \prec})^{\downarrow \prec} = A^{\downarrow \prec}$ for every upper set $A$;
(3) $(-)^{\downarrow \prec}$ is a kernel operator on $(\mathcal{U}(P), \subseteq)$;
(4) $(B^{\uparrow \prec})^{\uparrow \prec} = B^{\uparrow \prec}$ for every lower set $B$;
(5) $(-)^{\uparrow \prec}$ is a closure operator on $(\mathcal{L}(P), \subseteq)$. -/
theorem interpolation_tfae {r : P → P → Prop} (hr : IsAuxiliaryRel r) :
    List.TFAE [
      IsInterpolatingRel r,
      ∀ A : Set P, IsUpperSet A → lowerApprox r (lowerApprox r A) = lowerApprox r A,
      (∀ A B : UpperSet P, (A : Set P) ⊆ B →
        (lowerApproxUpperSet hr A : Set P) ⊆ lowerApproxUpperSet hr B) ∧
        (∀ A : UpperSet P, (lowerApproxUpperSet hr A : Set P) ⊆ A) ∧
        (∀ A : UpperSet P, lowerApproxUpperSet hr (lowerApproxUpperSet hr A) =
          lowerApproxUpperSet hr A),
      ∀ B : Set P, IsLowerSet B → upperApprox r (upperApprox r B) = upperApprox r B,
      Monotone (upperApproxLowerSet hr) ∧
        (∀ B : LowerSet P, B ≤ upperApproxLowerSet hr B) ∧
        (∀ B : LowerSet P, upperApproxLowerSet hr (upperApproxLowerSet hr B) =
          upperApproxLowerSet hr B)
    ] := by
  tfae_have 1 ↔ 2 := isInterpolatingRel_iff_lowerApprox_idempotent hr
  tfae_have 1 ↔ 3 := isInterpolatingRel_iff_isKernelOperator_lowerApprox hr
  tfae_have 1 ↔ 4 := isInterpolatingRel_iff_upperApprox_idempotent hr
  tfae_have 1 ↔ 5 := isInterpolatingRel_iff_isClosureOperator_upperApprox hr
  tfae_finish

/-- Effect of the order in $\mathrm{Aux}(P)$ on approximation operators: $\prec_1 \subseteq \prec_2$
implies $A^{\downarrow \prec_1} \subseteq A^{\downarrow \prec_2}$ and
$A^{\uparrow \prec_2} \subseteq A^{\uparrow \prec_1}$. -/
theorem approx_order_in_aux {r₁ r₂ : AuxRel P} (h : r₁ ≤ r₂) (A : Set P) :
    lowerApprox r₁ A ⊆ lowerApprox r₂ A ∧ upperApprox r₂ A ⊆ upperApprox r₁ A :=
  ⟨lowerApprox_mono_rel h A, upperApprox_anti_rel h A⟩

/-- Lattice-homomorphism laws for approximation operators with respect to binary joins and meets in
$\mathrm{Aux}(P)$. -/
theorem approx_aux_lattice_laws (r₁ r₂ : AuxRel P) (A : Set P) :
    upperApprox r₁ A ∩ upperApprox r₂ A = upperApprox (r₁ ⊔ r₂) A ∧
    lowerApprox r₁ A ∪ lowerApprox r₂ A = lowerApprox (r₁ ⊔ r₂) A ∧
    (DirectedOn (· ≥ ·) A → lowerApprox r₁ A ∩ lowerApprox r₂ A = lowerApprox (r₁ ⊓ r₂) A) :=
  ⟨upperApprox_sup_rel r₁ r₂ A,
    lowerApprox_sup_rel r₁ r₂ A,
    fun hfilt ↦ lowerApprox_inf_rel_of_directedOn r₁ r₂ hfilt⟩

end AuxiliaryApproxOperators

end Papers.arxiv_1607_01164
