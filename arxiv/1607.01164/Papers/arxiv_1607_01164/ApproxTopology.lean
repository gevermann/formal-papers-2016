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

public import PaperLib.Order.Domain.LowerApprox

/-!
# Approximating Relations, the $\mu^\prec$-Topology, and Characterization of Continuity

Formalization of Section 3.2 of Zhiwei Zou, Qingguo Li, and Weng Kin Ho,
*Domains via approximation operators* (`arXiv:1607.01164`, LMCS 14(2:6), 2018).

This module formalizes the lower approximation topology $\mu^\prec(P)$ (`Topology.lowerApprox`)
induced by a pre-approximating auxiliary relation, its inaccessibility characterization and
comparison with the Scott topology (`lowerApprox_le_scott`, `specializes_lowerApprox_iff`,
`lowerApprox_wayBelow_eq_scott`), the seven-term interior/approximation/closure chain
(`chain_of_containments`), the auxiliary lemmas relating $A^{\downarrow \ll} =
\mathrm{int}_\sigma(A)$ to continuity, the five-way operator-theoretic characterization of
continuous posets (`continuous_poset_tfae`), and the characterization of Scott closures in
continuous posets (`mem_closure_scott_iff_wayBelow_subset`).

## Main declarations

- `Papers.arxiv_1607_01164.scott_open_of_wayBelow_fixed`: upper sets fixed by
  $(-)^{\downarrow \ll}$ are Scott open.
- `Papers.arxiv_1607_01164.lowerApprox_topology_exists`: the $\prec$-open sets form a topology
  (`Topology.lowerApprox`) for any $\prec \in \mathrm{PApp}(P)$.
- `Papers.arxiv_1607_01164.inacc_auxLowerSection_characterization`: $\prec$-openness implies
  inaccessibility by existing suprema of $s_\prec(x)$, with equivalence for
  $\prec \in \mathrm{App}(P)$.
- `Papers.arxiv_1607_01164.lowerApprox_finer_than_scott`,
  `Papers.arxiv_1607_01164.lowerApprox_order_compatible`,
  `Papers.arxiv_1607_01164.lowerApprox_wayBelow_eq_scott_of_continuous`: comparison of
  $\mu^\prec(P)$ with $\sigma(P)$ and order compatibility.
- `Papers.arxiv_1607_01164.interior_compl_eq_compl_closure`,
  `Papers.arxiv_1607_01164.chain_of_containments`: the chain
  $\mathrm{int}_\sigma(A) \subseteq \mathrm{int}_{\mu^\prec}(A) \subseteq A^{\downarrow \prec}
  \subseteq A \subseteq A^{\uparrow \prec} \subseteq \mathrm{cl}_{\mu^\prec}(A) \subseteq
  \mathrm{cl}_\sigma(A)$.
- `Papers.arxiv_1607_01164.lowerApprox_wayBelow_eq_interior_scott_of_continuous`,
  `Papers.arxiv_1607_01164.isContinuousPreorder_of_lowerApprox_wayBelow_eq_interior_scott`,
  `Papers.arxiv_1607_01164.eq_scott_and_wayBelow_of_lowerApprox_eq_interior_scott`: the three
  structural lemmas linking continuity to coincidence of $(-)^{\downarrow \prec}$ with
  $\mathrm{int}_\sigma$.
- `Papers.arxiv_1607_01164.continuous_poset_tfae`: five-way characterization of continuous posets
  via lower/upper approximation operators and Scott interior/closure.
- `Papers.arxiv_1607_01164.mem_closure_scott_iff_wayBelow_subset`: in a continuous poset,
  $x \in \mathrm{cl}_\sigma(A) \iff \twoheaddownarrow x \subseteq \downarrow A$.

## Source correspondence

From `operators-lmcs.tex` (`arXiv:1607.01164`, LMCS 14(2:6), 2018), Section 3.2:

- Proposition 3.13: `Papers.arxiv_1607_01164.scott_open_of_wayBelow_fixed`
- Definition 3.14, Theorem 3.15, Definition 3.16:
  `Topology.lowerApprox`, `Papers.arxiv_1607_01164.lowerApprox_topology_exists`
- Proposition 3.17: `Papers.arxiv_1607_01164.inacc_auxLowerSection_characterization`
- Corollary 3.18: `Papers.arxiv_1607_01164.lowerApprox_finer_than_scott`
- Proposition 3.19: `Papers.arxiv_1607_01164.lowerApprox_order_compatible`
- Remark 3.20: `Papers.arxiv_1607_01164.lowerApprox_wayBelow_eq_scott_of_continuous`
- Lemma 3.21: `Topology.interior_lowerApprox_subset_lowerApprox`
- Lemma 3.22: `Topology.upperApprox_subset_closure_lowerApprox`
- Lemma 3.23: `Papers.arxiv_1607_01164.interior_compl_eq_compl_closure`
- Theorem 3.24: `Papers.arxiv_1607_01164.chain_of_containments`
- Lemma 3.25: `Papers.arxiv_1607_01164.lowerApprox_wayBelow_eq_interior_scott_of_continuous`
- Lemma 3.26:
  `Papers.arxiv_1607_01164.isContinuousPreorder_of_lowerApprox_wayBelow_eq_interior_scott`
- Lemma 3.27: `Papers.arxiv_1607_01164.eq_scott_and_wayBelow_of_lowerApprox_eq_interior_scott`
- Theorem 3.28: `Papers.arxiv_1607_01164.continuous_poset_tfae`
- Corollary 3.29: `Papers.arxiv_1607_01164.mem_closure_scott_iff_wayBelow_subset`

## Formalization notes

In Lemma 3.26 (lines 619–638), the proof verifies binary upper bounds in $\twoheaddownarrow x$
without explicitly showing that $\twoheaddownarrow x$ is nonempty; nonemptiness follows immediately
by applying the hypothesis to $A = P$ (which is Scott open, so
$x \in \mathrm{int}_\sigma(P) = P^{\downarrow \ll}$ yields $y \in P$ with $y \ll x$). Because the
lemma statement itself holds without extra hypotheses, this is filled directly in the proof.
-/

public section

open Set Order
open Topology hiding lowerApprox

namespace Papers.arxiv_1607_01164

section ApproximatingTopology

variable {P : Type*} [PartialOrder P]

/-- Every upper set $U \subseteq P$ satisfying $U = U^{\downarrow \ll}$ is Scott open. -/
theorem scott_open_of_wayBelow_fixed {U : Set P} (hU : IsUpperSet U)
    (hfix : lowerApprox WayBelow U = U) : IsOpen[scott P univ] U :=
  isOpen_scott_of_isLowerApproxOpen_wayBelow ⟨hU, hfix⟩

/-- For any pre-approximating auxiliary relation $\prec \in \mathrm{PApp}(P)$, the collection of
$\prec$-open subsets forms the topology `Topology.lowerApprox hr`. -/
theorem lowerApprox_topology_exists {r : P → P → Prop} (hr : IsPreApproxRel r) :
    ∃ t : TopologicalSpace P, ∀ U : Set P, IsOpen[t] U ↔ IsLowerApproxOpen r U :=
  ⟨Topology.lowerApprox hr, fun _ ↦ isOpen_lowerApprox_iff hr⟩

/-- A $\prec$-open set is upper and inaccessible by existing suprema of $s_\prec(x)$, with
converse holding when $\prec \in \mathrm{App}(P)$. -/
theorem inacc_auxLowerSection_characterization {r : P → P → Prop} (hr : IsPreApproxRel r)
    (U : Set P) :
    (IsLowerApproxOpen r U →
      IsUpperSet U ∧
        ∀ x u : P, IsLUB (auxLowerSection r x) u → u ∈ U →
          ∃ y ∈ auxLowerSection r x, y ∈ U) ∧
    (IsApproxRel r →
      (IsUpperSet U ∧
        ∀ x u : P, IsLUB (auxLowerSection r x) u → u ∈ U →
          ∃ y ∈ auxLowerSection r x, y ∈ U) →
      IsLowerApproxOpen r U) :=
  ⟨fun hU ↦ ⟨hU.1, fun _ _ hlub hu ↦ inacc_auxLowerSection_of_isLowerApproxOpen hr hU hlub hu⟩,
    fun happrox h ↦ (isLowerApproxOpen_iff_inacc_auxLowerSection happrox).mpr h⟩

/-- For $\prec \in \mathrm{App}(P)$, the $\mu^\prec$-topology is finer than the Scott topology
(every Scott-open set is $\prec$-open). -/
theorem lowerApprox_finer_than_scott {r : P → P → Prop} (hr : IsApproxRel r) :
    Topology.lowerApprox hr.toIsPreApproxRel ≤ scott P univ :=
  lowerApprox_le_scott hr

/-- For $\prec \in \mathrm{App}(P)$, the $\mu^\prec$-topology is order-compatible: its
specialization order coincides with the underlying order on $P$. -/
theorem lowerApprox_order_compatible {r : P → P → Prop} (hr : IsApproxRel r) (x y : P) :
    @Specializes P (Topology.lowerApprox hr.toIsPreApproxRel) y x ↔ x ≤ y :=
  specializes_lowerApprox_iff hr

/-- On a continuous poset $P$, the $\mu^\ll$-topology coincides with the Scott topology. -/
theorem lowerApprox_wayBelow_eq_scott_of_continuous [IsContinuousPreorder P] :
    Topology.lowerApprox (isApproxRel_wayBelow_iff_isContinuousPreorder.mpr ‹_›).toIsPreApproxRel =
      scott P univ :=
  lowerApprox_wayBelow_eq_scott

/-- Standard topological complementation identity: in any topological space $X$,
$X \setminus \mathrm{cl}(A) = \mathrm{int}(X \setminus A)$, so $\mathrm{cl}(A)$ and
$\mathrm{int}(X \setminus A)$ partition $X$. -/
theorem interior_compl_eq_compl_closure {X : Type*} [TopologicalSpace X] (A : Set X) :
    (closure A)ᶜ = interior Aᶜ ∧
    closure A ∪ interior Aᶜ = univ ∧
    closure A ∩ interior Aᶜ = ∅ := by
  have heq : (closure A)ᶜ = interior Aᶜ := by
    rw [interior_compl]
  refine ⟨heq, ?_, ?_⟩
  · rw [← heq, union_compl_self]
  · rw [← heq, inter_compl_self]

/-- Chain of seven inclusions comparing Scott interior/closure, $\mu^\prec$ interior/closure, and
lower/upper approximation operators for any $\prec \in \mathrm{App}(P)$ and $A \subseteq P$. -/
theorem chain_of_containments {r : P → P → Prop} (hr : IsApproxRel r) (A : Set P) :
    @interior P (scott P univ) A ⊆ @interior P (Topology.lowerApprox hr.toIsPreApproxRel) A ∧
    @interior P (Topology.lowerApprox hr.toIsPreApproxRel) A ⊆ lowerApprox r A ∧
    lowerApprox r A ⊆ A ∧
    A ⊆ upperApprox r A ∧
    upperApprox r A ⊆ @closure P (Topology.lowerApprox hr.toIsPreApproxRel) A ∧
    @closure P (Topology.lowerApprox hr.toIsPreApproxRel) A ⊆ @closure P (scott P univ) A :=
  scott_lowerApprox_chain hr A

end ApproximatingTopology

section ContinuityCharacterization

variable {P : Type*} [PartialOrder P]

/-- In a continuous poset, $\mathrm{int}_\sigma(A) = A^{\downarrow \ll}$ for every upper set
$A \subseteq P$. -/
theorem lowerApprox_wayBelow_eq_interior_scott_of_continuous [IsContinuousPreorder P]
    {A : Set P} (hA : IsUpperSet A) :
    @interior P (scott P univ) A = lowerApprox WayBelow A := by
  have happrox : IsApproxRel (WayBelow : P → P → Prop) :=
    isApproxRel_wayBelow_iff_isContinuousPreorder.mpr ‹_›
  have hchain := scott_lowerApprox_chain happrox A
  have hid : lowerApprox WayBelow (lowerApprox WayBelow A) = lowerApprox WayBelow A :=
    (isInterpolatingRel_iff_lowerApprox_idempotent isAuxiliaryRel_wayBelow).mp
      isInterpolatingRel_wayBelow A hA
  have hopen : IsOpen[scott P univ] (lowerApprox WayBelow A) :=
    scott_open_of_wayBelow_fixed (isUpperSet_lowerApprox isAuxiliaryRel_wayBelow hA) hid
  let : TopologicalSpace P := scott P univ
  exact Subset.antisymm (hchain.1.trans hchain.2.1)
    (interior_maximal (lowerApprox_subset WayBelow A) hopen)

/-- Conversely, if $A^{\downarrow \ll} = \mathrm{int}_\sigma(A)$ for every upper set $A$, then
$P$ is a continuous poset. -/
theorem isContinuousPreorder_of_lowerApprox_wayBelow_eq_interior_scott
    (h : ∀ A : Set P, IsUpperSet A → lowerApprox WayBelow A = @interior P (scott P univ) A) :
    IsContinuousPreorder P := by
  let : TopologicalSpace P := scott P univ
  have : IsScott P univ := ⟨rfl⟩
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have huniv : lowerApprox WayBelow (univ : Set P) = interior univ := h univ isUpperSet_univ
    rw [interior_univ] at huniv
    exact (nonempty_auxLowerSection_iff_lowerApprox_univ WayBelow).mpr huniv x
  · intro a ha b hb
    have hxa : x ∈ interior (Ici a) := by
      rw [← h (Ici a) (IsUpperSet.Ici a), lowerApprox_Ici isAuxiliaryRel_wayBelow]
      exact ha
    have hxb : x ∈ interior (Ici b) := by
      rw [← h (Ici b) (IsUpperSet.Ici b), lowerApprox_Ici isAuxiliaryRel_wayBelow]
      exact hb
    have hxab : x ∈ interior (Ici a ∩ Ici b) := by
      rw [interior_inter]
      exact ⟨hxa, hxb⟩
    rw [← h (Ici a ∩ Ici b) ((IsUpperSet.Ici a).inter (IsUpperSet.Ici b)),
      mem_lowerApprox_iff_of_isUpperSet isAuxiliaryRel_wayBelow
        ((IsUpperSet.Ici a).inter (IsUpperSet.Ici b))] at hxab
    obtain ⟨c, ⟨hac, hbc⟩, hcx⟩ := hxab
    exact ⟨c, hcx, hac, hbc⟩
  · refine ⟨fun _ hy ↦ hy.le_of_preorder, fun y hy ↦ ?_⟩
    by_contra hxy
    have hopen : IsOpen (Iic y)ᶜ := isClosed_Iic.isOpen_compl
    have hxint : x ∈ interior (Iic y)ᶜ := by
      rw [hopen.interior_eq]
      exact hxy
    have hup : IsUpperSet (Iic y)ᶜ := IsScott.isUpperSet_of_isOpen (D := univ) hopen
    rw [← h (Iic y)ᶜ hup, mem_lowerApprox_iff_of_isUpperSet isAuxiliaryRel_wayBelow hup] at hxint
    obtain ⟨w, hwy, hwx⟩ := hxint
    exact hwy (hy hwx)

/-- If an approximating auxiliary relation $\prec$ satisfies $A^{\downarrow \prec} =
\mathrm{int}_\sigma(A)$ for every upper set $A$, then $\mu^\prec(P) = \sigma(P)$, $\prec = \ll$,
and $P$ is continuous. -/
theorem eq_scott_and_wayBelow_of_lowerApprox_eq_interior_scott {r : P → P → Prop}
    (hr : IsApproxRel r)
    (h : ∀ A : Set P, IsUpperSet A → lowerApprox r A = @interior P (scott P univ) A) :
    Topology.lowerApprox hr.toIsPreApproxRel = scott P univ ∧
    r = WayBelow ∧
    IsContinuousPreorder P := by
  let : TopologicalSpace P := scott P univ
  have : IsScott P univ := ⟨rfl⟩
  have htop : Topology.lowerApprox hr.toIsPreApproxRel = scott P univ := by
    refine le_antisymm (lowerApprox_le_scott hr) fun U hU ↦ ?_
    have hU' : IsLowerApproxOpen r U := (isOpen_lowerApprox_iff hr.toIsPreApproxRel).mp hU
    have heq : U = interior U := hU'.2.symm.trans (h U hU'.1)
    rw [heq]
    exact isOpen_interior
  have hrel : r = WayBelow := by
    funext x y
    apply propext
    refine ⟨fun hxy D u hDne hDdir hDlub hyu ↦ ?_, fun hxy ↦ wayBelow_le_of_isApproxRel hr hxy⟩
    have hopen : IsOpen (auxUpperSection r x) := by
      rw [← lowerApprox_Ici hr.toIsAuxiliaryRel x, h (Ici x) (IsUpperSet.Ici x)]
      exact isOpen_interior
    have hup : IsUpperSet (auxUpperSection r x) := hr.isUpperSet_auxUpperSection x
    have hu_mem : u ∈ auxUpperSection r x := hup hyu hxy
    have hinacc := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hopen
    obtain ⟨d, hdD, hxd⟩ := (dirSupInaccOn_univ.mp hinacc.2) hDne hDdir hDlub hu_mem
    exact ⟨d, hdD, hr.le_of_rel hxd⟩
  have hcont : IsContinuousPreorder P := by
    rw [← isApproxRel_wayBelow_iff_isContinuousPreorder, ← hrel]
    exact hr
  exact ⟨htop, hrel, hcont⟩

/-- **A characterization of continuous posets**: the following five conditions are equivalent for
any poset $P$:
(1) $P$ is continuous;
(2) $A^{\downarrow \ll} = \mathrm{int}_\sigma(A)$ for every upper set $A$;
(3) $\exists {\prec} \in \mathrm{App}(P)$ with $A^{\downarrow \prec} = \mathrm{int}_\sigma(A)$ for
    every upper set $A$;
(4) $A^{\uparrow \ll} = \mathrm{cl}_\sigma(A)$ for every lower set $A$;
(5) $\exists {\prec} \in \mathrm{App}(P)$ with $A^{\uparrow \prec} = \mathrm{cl}_\sigma(A)$ for
    every lower set $A$. -/
theorem continuous_poset_tfae :
    List.TFAE [
      IsContinuousPreorder P,
      ∀ A : Set P, IsUpperSet A → lowerApprox WayBelow A = @interior P (scott P univ) A,
      ∃ r : P → P → Prop, IsApproxRel r ∧
        ∀ A : Set P, IsUpperSet A → lowerApprox r A = @interior P (scott P univ) A,
      ∀ A : Set P, IsLowerSet A → upperApprox WayBelow A = @closure P (scott P univ) A,
      ∃ r : P → P → Prop, IsApproxRel r ∧
        ∀ A : Set P, IsLowerSet A → upperApprox r A = @closure P (scott P univ) A
    ] := by
  have hdual : ∀ (r : P → P → Prop), IsAuxiliaryRel r →
      ((∀ A : Set P, IsUpperSet A → lowerApprox r A = @interior P (scott P univ) A) ↔
        (∀ B : Set P, IsLowerSet B → upperApprox r B = @closure P (scott P univ) B)) := by
    intro r hr
    let : TopologicalSpace P := scott P univ
    constructor
    · intro h B hB
      have h1 := h Bᶜ hB.compl
      have h2 := congrArg compl h1
      rw [compl_lowerApprox_of_isUpperSet hr hB.compl, compl_compl,
        ← (interior_compl_eq_compl_closure B).1, compl_compl] at h2
      exact h2
    · intro h A hA
      have h1 := h Aᶜ hA.compl
      have h2 := congrArg compl h1
      rw [compl_upperApprox_of_isLowerSet hr hA.compl, compl_compl,
        (interior_compl_eq_compl_closure Aᶜ).1, compl_compl] at h2
      exact h2
  tfae_have 1 → 2 := fun h A hA ↦
    (@lowerApprox_wayBelow_eq_interior_scott_of_continuous P _ h A hA).symm
  tfae_have 2 → 1 := isContinuousPreorder_of_lowerApprox_wayBelow_eq_interior_scott
  tfae_have 1 → 3 := fun h ↦
    ⟨WayBelow, isApproxRel_wayBelow_iff_isContinuousPreorder.mpr h,
      fun A hA ↦ (@lowerApprox_wayBelow_eq_interior_scott_of_continuous P _ h A hA).symm⟩
  tfae_have 3 → 1 := fun ⟨_, hr, h⟩ ↦
    (eq_scott_and_wayBelow_of_lowerApprox_eq_interior_scott hr h).2.2
  tfae_have 2 ↔ 4 := hdual WayBelow isAuxiliaryRel_wayBelow
  tfae_have 3 ↔ 5 :=
    ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr, (hdual r hr.toIsAuxiliaryRel).mp h⟩,
      fun ⟨r, hr, h⟩ ↦ ⟨r, hr, (hdual r hr.toIsAuxiliaryRel).mpr h⟩⟩
  tfae_finish

/-- **Characterization of Scott closure in continuous posets**: for any continuous poset $P$,
subset $A \subseteq P$, and $x \in P$, we have
$x \in \mathrm{cl}_\sigma(A) \iff \twoheaddownarrow x \subseteq \downarrow A$. -/
theorem mem_closure_scott_iff_wayBelow_subset [IsContinuousPreorder P] [TopologicalSpace P]
    [IsScott P univ] (A : Set P) (x : P) :
    x ∈ closure A ↔ {y : P | WayBelow y x} ⊆ (lowerClosure A : Set P) := by
  have hcl_eq : closure A = closure (lowerClosure A : Set P) := by
    refine Subset.antisymm (closure_mono subset_lowerClosure) ?_
    exact closure_minimal IsScott.lowerClosure_subset_closure isClosed_closure
  have h4 := (continuous_poset_tfae (P := P)).out 1 4
  have hupper := h4.mp ‹_› (lowerClosure A : Set P) (lowerClosure A).lower
  have htop : (‹TopologicalSpace P› : TopologicalSpace P) = scott P univ :=
    IsScott.topology_eq P univ
  rw [hcl_eq, htop, ← hupper, upperApprox_lowerClosure]
  rfl

end ContinuityCharacterization

end Papers.arxiv_1607_01164
