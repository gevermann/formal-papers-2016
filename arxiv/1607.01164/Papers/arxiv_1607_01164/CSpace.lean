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

public import PaperLib.Topology.DomainTopology.CSpace
public import Papers.arxiv_1607_01164.ApproxTopology

/-!
# Further Properties of the $\mu^\prec$-Topology: $c$-Spaces and Complete Distributivity

Formalization of Section 4 of Zhiwei Zou, Qingguo Li, and Weng Kin Ho,
*Domains via approximation operators* (`arXiv:1607.01164`, LMCS 14(2:6), 2018).

This module formalizes the $c$-space analysis of the lower approximation topology $\mu^\prec(P)$
and the Scott topology $\sigma(P)$. It proves the two structural lemmas on $c$-spaces and
interpolating bases (`isApproxRel_of_isCSpace_lowerApprox_of_orderCompatible`,
`isTopologicalBasis_auxUpperSection_of_interpolating`), the main $c$-space theorem
(`cspace_of_interpolating`), Hoffmann's complete-distributivity corollary, and the classical
characterization that a poset $P$ is continuous if and only if its Scott space $P_\sigma$ is a
$c$-space (`isContinuousPreorder_iff_isCSpace_scott`).

This module also documents and certifies with concrete compiling counterexamples a subtle statement
discrepancy in Section 4 of `arXiv:1607.01164`:
- `Papers.arxiv_1607_01164.errata_lemma1_cspace_counterexample`: for a merely *pre-approximating*
  (non-approximating) auxiliary relation $\prec \in \mathrm{PApp}(P)$, the $\mu^\prec$-topology
  need not be order-compatible (nor even $T_0$). Taking $P = \mathrm{Bool}$ with the
  constant-bottom auxiliary relation `r x y := (x = false)` (which is pre-approximating and
  interpolating, with $\mu^\prec(\mathrm{Bool}) = \{\emptyset, \mathrm{Bool}\}$ the indiscrete
  topology), $P_{\mu^\prec}$ is a $c$-space whose open-set lattice `Opens` is a two-element chain
  (hence completely distributive), yet $r$ is **not** approximating because
  $s_r(\mathrm{true}) = \{\mathrm{false}\}$ has supremum $\mathrm{false} \neq \mathrm{true}$.
- This counterexample refutes the unguarded Lemma 4.2, Theorem 4.4(1), and the backward implication
  of Corollary 4.6 (and $T_0$ alone is strictly weaker than order-compatibility and does not
  restore these claims). Under the exact hypothesis requiring $\mu^\prec(P)$ to be order-compatible
  (as invoked in the proof of Lemma 4.2 via Proposition 3.19), all three results hold cleanly and
  are proved here (`isApproxRel_of_isCSpace_lowerApprox_of_orderCompatible`,
  `isApproxRel_iff_orderCompatible_and_completelyDistrib_of_interpolating`).

## Main declarations

- `Papers.arxiv_1607_01164.errata_lemma1_cspace_counterexample`: counterexample on `Bool` refuting
  Lemma 4.2, Theorem 4.4(1), and the reverse implication of Corollary 4.6 without
  order-compatibility (note that $T_0$ alone is strictly weaker than order-compatibility).
- `Papers.arxiv_1607_01164.isApproxRel_of_isCSpace_lowerApprox_of_orderCompatible`: repaired
  Lemma 4.2 — if $\prec \in \mathrm{PApp}(P)$, $P_{\mu^\prec}$ is a $c$-space, and $\mu^\prec(P)$
  is order-compatible, then $\prec \in \mathrm{App}(P)$.
- `Papers.arxiv_1607_01164.isTopologicalBasis_auxUpperSection_of_interpolating`: for any
  $\prec \in \mathrm{PApp}(P)$ satisfying (INT), every $s_\succ(x)$ is $\prec$-open and
  $\{s_\succ(x) \mid x \in P\}$ is a base for $\mu^\prec(P)$.
- `Papers.arxiv_1607_01164.cspace_of_interpolating`: for any $\prec \in \mathrm{PApp}(P)$
  satisfying (INT), $P_{\mu^\prec}$ is a $c$-space (Theorem 4.4(2), unconditional).
- `Papers.arxiv_1607_01164.isApproxRel_iff_orderCompatible_and_completelyDistrib_of_interpolating`:
  repaired Corollary 4.6 — for $\prec \in \mathrm{PApp}(P)$ satisfying (INT),
  $\prec \in \mathrm{App}(P)$ if and only if $\mu^\prec(P)$ is order-compatible and completely
  distributive.
- `Papers.arxiv_1607_01164.isContinuousPreorder_iff_isCSpace_scott`: Corollary 4.7 — a poset $P$ is
  continuous if and only if its Scott space $P_\sigma$ is a $c$-space.

## Source correspondence

From `operators-lmcs.tex` (`arXiv:1607.01164`, LMCS 14(2:6), 2018), Section 4:

- Definition 4.1 (c-space): `TopologicalSpace.IsCSpace`
- Lemma 4.2:
  `Papers.arxiv_1607_01164.errata_lemma1_cspace_counterexample`,
  `Papers.arxiv_1607_01164.isApproxRel_of_isCSpace_lowerApprox_of_orderCompatible`
- Lemma 4.3:
  `Papers.arxiv_1607_01164.isTopologicalBasis_auxUpperSection_of_interpolating`
- Theorem 4.4:
  `Papers.arxiv_1607_01164.isApproxRel_of_isCSpace_lowerApprox_of_orderCompatible`,
  `Papers.arxiv_1607_01164.cspace_of_interpolating`
- Definition 4.5 (completely distributive lattice): `CompletelyDistribLattice`
- Corollary 4.6: `Papers.arxiv_1607_01164.errata_lemma1_cspace_counterexample`,
  `Papers.arxiv_1607_01164.isApproxRel_iff_orderCompatible_and_completelyDistrib_of_interpolating`
- Corollary 4.7: `Papers.arxiv_1607_01164.isContinuousPreorder_iff_isCSpace_scott`

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details on Lemma 4.2, Theorem 4.4(1), and
Corollary 4.6.
-/

public section

open Set Order TopologicalSpace
open Topology hiding lowerApprox

namespace Papers.arxiv_1607_01164

section CSpaceCounterexample

/-- Constant-bottom auxiliary relation `r x y := (x = false)` on the two-element chain `Bool`. -/
@[expose]
def boolBotRel (x : Bool) : Bool → Prop :=
  fun _ ↦ x = false

/-- Unfolding equation for `Papers.arxiv_1607_01164.boolBotRel`. -/
theorem boolBotRel_def (x y : Bool) : boolBotRel x y = (x = false) := rfl

/-- Simplification rule for `Papers.arxiv_1607_01164.boolBotRel`. -/
@[simp, grind =]
theorem boolBotRel_apply (x y : Bool) : boolBotRel x y ↔ x = false := Iff.rfl

/-- `boolBotRel` is a pre-approximating auxiliary relation on `Bool` that satisfies (INT), yet is
not approximating; its $\mu^r$-topology is indiscrete, hence a $c$-space whose open-set lattice is
completely distributive, showing that $c$-space structure or complete distributivity of
$\mu^\prec(P)$ alone does not force $\prec \in \mathrm{App}(P)$ without order-compatibility. -/
theorem errata_lemma1_cspace_counterexample :
    ∃ (r : Bool → Bool → Prop) (hr : IsPreApproxRel r),
      IsInterpolatingRel r ∧
      @IsCSpace Bool (Topology.lowerApprox hr) ∧
      (∃ inst : CompletelyDistribLattice (@Opens Bool (Topology.lowerApprox hr)),
        inst.toCompleteLattice =
          @Opens.instCompleteLattice Bool (Topology.lowerApprox hr)) ∧
      ¬ IsApproxRel r := by
  have hr : IsPreApproxRel boolBotRel :=
    { le_of_rel := fun _ _ h ↦ by subst h; exact Bool.false_le _
      mono := fun u _ _ _ hux hxy _ ↦ by
        change _ = false at hxy ⊢
        subst hxy
        cases u
        · rfl
        · exact absurd hux (by decide)
      isBot_rel := fun b hb _ ↦ by
        have hbf := hb false
        cases b
        · rfl
        · exact absurd hbf (by decide)
      nonempty_section := fun _ ↦ ⟨false, rfl⟩
      directedOn_section := fun _ a ha b hb ↦ by
        change a = false at ha; change b = false at hb
        subst ha; subst hb
        exact ⟨false, rfl, le_rfl, le_rfl⟩ }
  have hint : IsInterpolatingRel boolBotRel := fun _ _ hxz ↦ ⟨false, hxz, rfl⟩
  have hindisc : ∀ U : Set Bool, IsOpen[Topology.lowerApprox hr] U ↔ U = ∅ ∨ U = univ := by
    intro U
    rw [isOpen_lowerApprox_iff, isLowerApproxOpen_iff]
    constructor
    · rintro ⟨hUp, hfix⟩
      by_cases hf : false ∈ U
      · right
        ext b
        simp only [mem_univ, iff_true]
        exact hUp (Bool.false_le b) hf
      · left
        ext b
        simp only [mem_empty_iff_false, iff_false]
        intro hb
        have hbL : b ∈ lowerApprox boolBotRel U := by rw [hfix]; exact hb
        rw [mem_lowerApprox_iff] at hbL
        obtain ⟨_, y, hyU, hyb⟩ := hbL
        change y = false at hyb
        subst hyb
        exact hf hyU
    · rintro (rfl | rfl)
      · exact ⟨isUpperSet_empty, lowerApprox_empty boolBotRel⟩
      · exact ⟨isUpperSet_univ,
          (nonempty_auxLowerSection_iff_lowerApprox_univ boolBotRel).mp hr.nonempty_section⟩
  have hcspace : @IsCSpace Bool (Topology.lowerApprox hr) := by
    let : TopologicalSpace Bool := Topology.lowerApprox hr
    refine isCSpace_iff.mpr fun x U hU hxU ↦ ?_
    rcases (hindisc U).mp hU with rfl | rfl
    · exact absurd hxU (by simp)
    · refine ⟨x, trivial, ?_⟩
      have hspec : {z : Bool | z ⤳ x} = univ := by
        ext z
        simp only [mem_ofPred_eq, mem_univ, iff_true, specializes_iff_forall_open]
        intro V hV hxV
        rcases (hindisc V).mp hV with rfl | rfl
        · exact absurd hxV (by simp)
        · trivial
      rw [hspec, interior_univ]
      trivial
  have hcdl : ∃ inst : CompletelyDistribLattice (@Opens Bool (Topology.lowerApprox hr)),
      inst.toCompleteLattice = @Opens.instCompleteLattice Bool (Topology.lowerApprox hr) :=
    (@isCSpace_iff_nonempty_completelyDistribLatticeOpens Bool (Topology.lowerApprox hr)).mp hcspace
  have hnotapprox : ¬ IsApproxRel boolBotRel := by
    intro happrox
    have hlub := happrox.isLUB_section true
    have hle : true ≤ false := hlub.2 fun y hy ↦ by
      change y = false at hy
      exact hy.le
    exact absurd hle (by decide)
  exact ⟨boolBotRel, hr, hint, hcspace, hcdl, hnotapprox⟩

end CSpaceCounterexample

section CSpaceAndBases

variable {P : Type*} [PartialOrder P]

/-- Let $\prec \in \mathrm{PApp}(P)$. If $P_{\mu^\prec}$ is a $c$-space and $\mu^\prec(P)$ is
order-compatible (its specialization order agrees with `≤`), then $\prec$ is approximating. -/
theorem isApproxRel_of_isCSpace_lowerApprox_of_orderCompatible {r : P → P → Prop}
    (hr : IsPreApproxRel r)
    (hcspace : @IsCSpace P (Topology.lowerApprox hr))
    (hcompat : ∀ x y : P, @Specializes P (Topology.lowerApprox hr) y x ↔ x ≤ y) :
    IsApproxRel r := by
  let : TopologicalSpace P := Topology.lowerApprox hr
  refine ⟨hr, fun x ↦ ?_⟩
  let D : Set P := {y : P | x ∈ interior (Ici y)}
  have hDsub : D ⊆ auxLowerSection r x := by
    intro y hy
    have hopen : IsLowerApproxOpen r (interior (Ici y)) :=
      (isOpen_lowerApprox_iff hr).mp isOpen_interior
    have hxL : x ∈ lowerApprox r (Ici y) := by
      have hx1 : x ∈ lowerApprox r (interior (Ici y)) := by rw [hopen.2]; exact hy
      exact lowerApprox_mono r interior_subset hx1
    rw [lowerApprox_Ici hr.toIsAuxiliaryRel] at hxL
    exact hxL
  have hDlub : IsLUB D x := by
    refine ⟨fun y hy ↦ hr.le_of_rel (hDsub hy), fun z hz ↦ ?_⟩
    rw [← hcompat x z, specializes_iff_forall_open]
    intro U hU hxU
    obtain ⟨y, hyU, hxy⟩ := hcspace.exists_mem_interior hU hxU
    have hspec_eq : {w : P | w ⤳ y} = Ici y := by
      ext w
      exact hcompat y w
    rw [hspec_eq] at hxy
    have hyD : y ∈ D := hxy
    exact ((isOpen_lowerApprox_iff hr).mp hU).1 (hz hyD) hyU
  exact ⟨fun y hy ↦ hr.le_of_rel hy, fun z hz ↦ hDlub.2 fun y hy ↦ hz (hDsub hy)⟩

/-- If $\prec \in \mathrm{PApp}(P)$ satisfies (INT), then each upper section
$s_\succ(x) = \{y \in P \mid x \prec y\}$ is $\prec$-open and $\{s_\succ(x) \mid x \in P\}$ forms
a topological base for $\mu^\prec(P)$. -/
theorem isTopologicalBasis_auxUpperSection_of_interpolating {r : P → P → Prop}
    (hr : IsPreApproxRel r) (hint : IsInterpolatingRel r) :
    (∀ x : P, IsOpen[Topology.lowerApprox hr] (auxUpperSection r x)) ∧
    @IsTopologicalBasis P (Topology.lowerApprox hr) (range (auxUpperSection r)) := by
  let : TopologicalSpace P := Topology.lowerApprox hr
  have hopen_sec : ∀ x : P, IsOpen (auxUpperSection r x) := by
    intro x
    rw [isOpen_lowerApprox_iff, isLowerApproxOpen_iff]
    refine ⟨hr.isUpperSet_auxUpperSection x, ?_⟩
    rw [← lowerApprox_Ici hr.toIsAuxiliaryRel x]
    exact (isInterpolatingRel_iff_lowerApprox_idempotent hr.toIsAuxiliaryRel).mp hint
      (Ici x) (IsUpperSet.Ici x)
  refine ⟨hopen_sec, isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hxU hU ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hopen_sec y
  · have hU' : IsLowerApproxOpen r U := (isOpen_lowerApprox_iff hr).mp hU
    have hxL : x ∈ lowerApprox r U := by rw [hU'.2]; exact hxU
    rw [mem_lowerApprox_iff_of_isUpperSet hr.toIsAuxiliaryRel hU'.1] at hxL
    obtain ⟨y, hyU, hyx⟩ := hxL
    exact ⟨auxUpperSection r y, ⟨y, rfl⟩, hyx,
      (hr.auxUpperSection_subset_Ici y).trans (hU'.1.Ici_subset hyU)⟩

/-- If $\prec \in \mathrm{PApp}(P)$ satisfies (INT), then $P_{\mu^\prec}$ is a $c$-space. -/
theorem cspace_of_interpolating {r : P → P → Prop} (hr : IsPreApproxRel r)
    (hint : IsInterpolatingRel r) :
    @IsCSpace P (Topology.lowerApprox hr) := by
  let : TopologicalSpace P := Topology.lowerApprox hr
  have hbase := isTopologicalBasis_auxUpperSection_of_interpolating hr hint
  refine isCSpace_iff.mpr fun x U hU hxU ↦ ?_
  have hU' : IsLowerApproxOpen r U := (isOpen_lowerApprox_iff hr).mp hU
  have hxL : x ∈ lowerApprox r U := by rw [hU'.2]; exact hxU
  rw [mem_lowerApprox_iff_of_isUpperSet hr.toIsAuxiliaryRel hU'.1] at hxL
  obtain ⟨y, hyU, hyx⟩ := hxL
  refine ⟨y, hyU, interior_maximal ?_ (hbase.1 y) hyx⟩
  intro z hzy
  rw [mem_ofPred_eq, specializes_iff_forall_open]
  intro V hV hyV
  exact ((isOpen_lowerApprox_iff hr).mp hV).1 (hr.le_of_rel hzy) hyV

/-- For $\prec \in \mathrm{PApp}(P)$ satisfying (INT), $\prec \in \mathrm{App}(P)$ if and only if
$\mu^\prec(P)$ is order-compatible and its open-set lattice is completely distributive. -/
theorem isApproxRel_iff_orderCompatible_and_completelyDistrib_of_interpolating
    {r : P → P → Prop} (hr : IsPreApproxRel r) (hint : IsInterpolatingRel r) :
    IsApproxRel r ↔
      (∀ x y : P, @Specializes P (Topology.lowerApprox hr) y x ↔ x ≤ y) ∧
      ∃ inst : CompletelyDistribLattice (@Opens P (Topology.lowerApprox hr)),
        inst.toCompleteLattice = @Opens.instCompleteLattice P (Topology.lowerApprox hr) := by
  constructor
  · intro happrox
    have hcspace : @IsCSpace P (Topology.lowerApprox hr) := cspace_of_interpolating hr hint
    exact ⟨fun _ _ ↦ specializes_lowerApprox_iff happrox,
      (@isCSpace_iff_nonempty_completelyDistribLatticeOpens P (Topology.lowerApprox hr)).mp
        hcspace⟩
  · rintro ⟨hcompat, hcdl⟩
    have hcspace : @IsCSpace P (Topology.lowerApprox hr) :=
      (@isCSpace_iff_nonempty_completelyDistribLatticeOpens P (Topology.lowerApprox hr)).mpr hcdl
    exact isApproxRel_of_isCSpace_lowerApprox_of_orderCompatible hr hcspace hcompat

/-- Classical $c$-space characterization of continuous posets: a poset $P$ is continuous if and
only if its Scott space $P_\sigma$ is a $c$-space. -/
theorem isContinuousPreorder_iff_isCSpace_scott :
    IsContinuousPreorder P ↔ @IsCSpace P (scott P univ) := by
  constructor
  · intro hcont
    have happrox : IsApproxRel (WayBelow : P → P → Prop) :=
      isApproxRel_wayBelow_iff_isContinuousPreorder.mpr hcont
    have htop := @lowerApprox_wayBelow_eq_scott P _ hcont
    rw [← htop]
    exact cspace_of_interpolating happrox.toIsPreApproxRel (@isInterpolatingRel_wayBelow P _ hcont)
  · intro hcspace
    let : TopologicalSpace P := scott P univ
    have : IsScott P univ := ⟨rfl⟩
    have hspec : ∀ x y : P, y ⤳ x ↔ x ≤ y := by
      intro x y
      rw [specializes_iff_closure_subset, IsScott.closure_singleton, IsScott.closure_singleton,
        Iic_subset_Iic]
    refine isContinuousPreorder_of_exists_directed_subset_wayBelow fun x ↦ ?_
    let D : Set P := {y : P | x ∈ interior (Ici y)}
    have hDne : D.Nonempty := by
      obtain ⟨y, _, hxy⟩ := hcspace.exists_mem_interior isOpen_univ (mem_univ x)
      have hspec_y : {z : P | z ⤳ y} = Ici y := by
        ext z; exact hspec y z
      rw [hspec_y] at hxy
      exact ⟨y, hxy⟩
    have hDsub : D ⊆ {y : P | WayBelow y x} := by
      intro y hy E u hEne hEdir hElub hxu
      have hopen_int : IsOpen (interior (Ici y)) := isOpen_interior
      have hboth := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hopen_int
      have hu_mem : u ∈ interior (Ici y) := hboth.1 hxu hy
      obtain ⟨e, heE, he_int⟩ := (dirSupInaccOn_univ.mp hboth.2) hEne hEdir hElub hu_mem
      exact ⟨e, heE, interior_subset he_int⟩
    have hDdir : DirectedOn (· ≤ ·) D := by
      intro a ha b hb
      have hxab : x ∈ interior (Ici a ∩ Ici b) := by
        rw [interior_inter]; exact ⟨ha, hb⟩
      obtain ⟨c, ⟨hac, hbc⟩, hcx⟩ := hcspace.exists_mem_interior isOpen_interior hxab
      have hspec_c : {z : P | z ⤳ c} = Ici c := by
        ext z; exact hspec c z
      rw [hspec_c] at hcx
      have hcab : c ∈ Ici a ∩ Ici b := interior_subset ⟨hac, hbc⟩
      exact ⟨c, hcx, hcab.1, hcab.2⟩
    have hDlub : IsLUB D x := by
      refine ⟨fun y hy ↦ (hDsub hy).le_of_preorder, fun z hz ↦ ?_⟩
      rw [← hspec x z, specializes_iff_forall_open]
      intro U hU hxU
      obtain ⟨y, hyU, hxy⟩ := hcspace.exists_mem_interior hU hxU
      have hspec_y : {w : P | w ⤳ y} = Ici y := by
        ext w; exact hspec y w
      rw [hspec_y] at hxy
      exact IsScott.isUpperSet_of_isOpen (D := univ) hU (hz hxy) hyU
    exact ⟨D, hDne, hDdir, hDsub, hDlub⟩

end CSpaceAndBases

end Papers.arxiv_1607_01164
