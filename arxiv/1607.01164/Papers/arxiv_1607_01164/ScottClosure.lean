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

public import Papers.arxiv_1607_01164.ApproxTopology

/-!
# Scott Closure in a Continuous Poset, One-Step Closure, and Meet-Continuity

Formalization of Section 5 of Zhiwei Zou, Qingguo Li, and Weng Kin Ho,
*Domains via approximation operators* (`arXiv:1607.01164`, LMCS 14(2:6), 2018).

This module defines the one-step directed-supremum closure operator $A'$ (`dirSupStep`), the
one-step closure property (`HasOneStepClosure`), and Kou–Liu–Luo meet-continuity for posets
(`IsMeetContinuous`), establishes the basic inclusions and Scott-closedness characterization of
$A'$ (`dirSupStep_properties`), constructs an explicit non-one-step-closure counterexample poset
`TwoStepPoset` illustrating Example 5.1 (where $A' \subsetneq \mathrm{cl}_\sigma(A)$), and proves
the three main theorems of Section 5:
1. every continuous poset has one-step closure (`hasOneStepClosure_of_isContinuousPreorder`,
   `instHasOneStepClosureOfIsContinuousPreorder`, also known from Zhao 1992);
2. every poset having one-step closure is meet-continuous (`isMeetContinuous_of_hasOneStepClosure`,
   `instIsMeetContinuousOfHasOneStepClosure`);
3. in every poset having one-step closure, $\mathrm{int}_\sigma(\uparrow x) = \twoheaduparrow x$
   for every $x \in P$ (`interior_scott_Ici_eq_wayBelowIoi_of_hasOneStepClosure`).

Finally, `setNat_domain_witness` instantiates the full hierarchy on Scott's infinite power-set
domain $\mathcal{P}(\mathbb{N})$ (`Set ℕ`), where `WayBelow` strictly refines `⊆`.

## Main declarations

- `Papers.arxiv_1607_01164.dirSupStep`: $A' = \{x \in P \mid \exists D \subseteq \downarrow A\text{
  nonempty directed},\ \mathrm{IsLUB}\ D\ x\}$.
- `Papers.arxiv_1607_01164.TwoStepPoset`: concrete countable poset (with grid elements $a_{i,j}$,
  limit elements $b_i = \bigvee_j a_{i,j}$, and top element $1 = \bigvee_i b_i$) verifying
  Example 5.1: $1 \in \mathrm{cl}_\sigma(A) = P$ yet $1 \notin A'$.
- `Papers.arxiv_1607_01164.dirSupStep_properties`: $A \subseteq \downarrow A \subseteq A' \subseteq
  \mathrm{cl}_\sigma(A)$, $A' \subseteq A^{\uparrow \ll}$, and $A' = A \iff A$ is Scott closed.
- `Papers.arxiv_1607_01164.HasOneStepClosure`,
  `Papers.arxiv_1607_01164.hasOneStepClosure_iff_isClosed_dirSupStep`: one-step closure and its
  equivalence with Scott-closedness of every $A'$.
- `Papers.arxiv_1607_01164.hasOneStepClosure_of_isContinuousPreorder`,
  `Papers.arxiv_1607_01164.instHasOneStepClosureOfIsContinuousPreorder`: every continuous poset has
  one-step closure.
- `Papers.arxiv_1607_01164.IsMeetContinuous`: Kou–Liu–Luo meet-continuity of a poset.
- `Papers.arxiv_1607_01164.isMeetContinuous_of_hasOneStepClosure`,
  `Papers.arxiv_1607_01164.instIsMeetContinuousOfHasOneStepClosure`: every poset with one-step
  closure is meet-continuous.
- `Papers.arxiv_1607_01164.interior_scott_Ici_eq_wayBelowIoi_of_hasOneStepClosure`: in any poset
  with one-step closure, $\mathrm{int}_\sigma(\uparrow x) = \twoheaduparrow x$ for all $x \in P$.
- `Papers.arxiv_1607_01164.setNat_domain_witness`: non-degenerate infinite-domain witness on
  `Set ℕ`.

## Source correspondence

From `operators-lmcs.tex` (`arXiv:1607.01164`, LMCS 14(2:6), 2018), Section 5:

- Example 5.1: `Papers.arxiv_1607_01164.TwoStepPoset`,
  `Papers.arxiv_1607_01164.TwoStepPoset.twoStepPoset_counterexample`
- Definition of $A'$ (lines 793–796): `Papers.arxiv_1607_01164.dirSupStep`,
  `Papers.arxiv_1607_01164.dirSupStep_def`, `Papers.arxiv_1607_01164.mem_dirSupStep_iff`
- Proposition 5.2: `Papers.arxiv_1607_01164.dirSupStep_properties`
- Definition 5.3: `Papers.arxiv_1607_01164.HasOneStepClosure`,
  `Papers.arxiv_1607_01164.hasOneStepClosure_iff`
- Remark 5.4: `Papers.arxiv_1607_01164.hasOneStepClosure_iff_isClosed_dirSupStep`
- Theorem 5.5:
  `Papers.arxiv_1607_01164.hasOneStepClosure_of_isContinuousPreorder`,
  `Papers.arxiv_1607_01164.instHasOneStepClosureOfIsContinuousPreorder`
- Definition 5.7: `Papers.arxiv_1607_01164.IsMeetContinuous`,
  `Papers.arxiv_1607_01164.isMeetContinuous_iff`
- Theorem 5.8:
  `Papers.arxiv_1607_01164.isMeetContinuous_of_hasOneStepClosure`,
  `Papers.arxiv_1607_01164.instIsMeetContinuousOfHasOneStepClosure`
- Theorem 5.9: `Papers.arxiv_1607_01164.interior_scott_Ici_eq_wayBelowIoi_of_hasOneStepClosure`
-/

public section

open Set Order
open Topology hiding lowerApprox

namespace Papers.arxiv_1607_01164

section DirSupStepDefs

variable {P : Type*} [PartialOrder P]

/-- The one-step directed-supremum closure $A'$ of a subset $A \subseteq P$: the set of all
elements $x \in P$ that arise as the least upper bound of some nonempty upward-directed subset
$D \subseteq \downarrow A$. -/
@[expose]
def dirSupStep (A : Set P) : Set P :=
  {x : P | ∃ D : Set P, D ⊆ (lowerClosure A : Set P) ∧ D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
    IsLUB D x}

/-- Unfolding equation for `Papers.arxiv_1607_01164.dirSupStep`. -/
theorem dirSupStep_def (A : Set P) :
    dirSupStep A =
      {x : P | ∃ D : Set P, D ⊆ (lowerClosure A : Set P) ∧ D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
        IsLUB D x} := rfl

/-- Membership characterization for `Papers.arxiv_1607_01164.dirSupStep`. -/
@[simp, grind =]
theorem mem_dirSupStep_iff {A : Set P} {x : P} :
    x ∈ dirSupStep A ↔
      ∃ D : Set P, D ⊆ (lowerClosure A : Set P) ∧ D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
        IsLUB D x := Iff.rfl

/-- Basic properties of the one-step directed-supremum operator $A'$ on any poset $P$:
(1) $A \subseteq \downarrow A \subseteq A' \subseteq \mathrm{cl}_\sigma(A)$;
(2) $A' \subseteq A^{\uparrow \ll}$;
(3) $A' = A \iff A$ is Scott closed. -/
theorem dirSupStep_properties (A : Set P) :
    (A ⊆ (lowerClosure A : Set P) ∧
      (lowerClosure A : Set P) ⊆ dirSupStep A ∧
      dirSupStep A ⊆ @closure P (scott P univ) A) ∧
    dirSupStep A ⊆ upperApprox WayBelow A ∧
    (dirSupStep A = A ↔ IsClosed[scott P univ] A) := by
  let : TopologicalSpace P := scott P univ
  have : IsScott P univ := ⟨rfl⟩
  have h1a : A ⊆ (lowerClosure A : Set P) := subset_lowerClosure
  have h1b : (lowerClosure A : Set P) ⊆ dirSupStep A := fun x hx ↦
    ⟨{x}, singleton_subset_iff.mpr hx, singleton_nonempty x, directedOn_singleton x,
      isLUB_singleton⟩
  have h1c : dirSupStep A ⊆ closure A := by
    rintro x ⟨D, hDsub, hDne, hDdir, hDlub⟩
    have hcl_dir : DirSupClosed (closure A) := IsScott.dirSupClosed_of_isClosed isClosed_closure
    exact hcl_dir (hDsub.trans IsScott.lowerClosure_subset_closure) hDne hDdir hDlub
  have h2 : dirSupStep A ⊆ upperApprox WayBelow A := by
    rintro x ⟨D, hDsub, hDne, hDdir, hDlub⟩ y hyx
    obtain ⟨d, hdD, hyd⟩ := (wayBelow_iff.mp hyx) x hDne hDdir hDlub le_rfl
    exact (lowerClosure A).lower hyd (hDsub hdD)
  have h3 : dirSupStep A = A ↔ IsClosed A := by
    constructor
    · intro heq
      rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
      refine ⟨fun a b hba ha ↦ ?_, fun D hDA hDne hDdir x hDlub ↦ ?_⟩
      · rw [← heq]
        exact h1b ⟨a, ha, hba⟩
      · rw [← heq]
        exact ⟨D, hDA.trans h1a, hDne, hDdir, hDlub⟩
    · intro hcl
      refine Subset.antisymm ?_ (h1a.trans h1b)
      exact h1c.trans hcl.closure_eq.subset
  exact ⟨⟨h1a, h1b, h1c⟩, h2, h3⟩

end DirSupStepDefs

/-- A poset $P$ has *one-step closure* if $A' = \mathrm{cl}_\sigma(A)$ for every subset
$A \subseteq P$. -/
class HasOneStepClosure (P : Type*) [PartialOrder P] : Prop where
  /-- The one-step directed-supremum closure coincides with the Scott closure on every subset. -/
  dirSupStep_eq_closure : ∀ A : Set P, dirSupStep A = @closure P (scott P univ) A

/-- A poset $P$ is *meet-continuous* (in the sense of Kou–Liu–Luo) if for every $x \in P$ and every
nonempty directed subset $D \subseteq P$ admitting a least upper bound $u$ with $x \le u$, one has
$x \in \mathrm{cl}_\sigma(\downarrow D \cap \downarrow x)$. -/
class IsMeetContinuous (P : Type*) [PartialOrder P] : Prop where
  /-- Every element below an existing directed supremum lies in the Scott closure of
  $\downarrow D \cap \downarrow x$. -/
  mem_closure_inter :
    ∀ ⦃x : P⦄ ⦃D : Set P⦄ ⦃u : P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → x ≤ u →
      x ∈ @closure P (scott P univ) ((lowerClosure D : Set P) ∩ Iic x)

section OneStepClosureTheorems

variable {P : Type*} [PartialOrder P]

/-- Unfolding characterization of `Papers.arxiv_1607_01164.HasOneStepClosure`. -/
@[simp, grind =]
theorem hasOneStepClosure_iff :
    HasOneStepClosure P ↔ ∀ A : Set P, dirSupStep A = @closure P (scott P univ) A :=
  ⟨fun h ↦ h.dirSupStep_eq_closure, fun h ↦ ⟨h⟩⟩

/-- A poset $P$ has one-step closure if and only if $A'$ is Scott closed for every subset
$A \subseteq P$. -/
theorem hasOneStepClosure_iff_isClosed_dirSupStep :
    HasOneStepClosure P ↔ ∀ A : Set P, IsClosed[scott P univ] (dirSupStep A) := by
  let : TopologicalSpace P := scott P univ
  rw [hasOneStepClosure_iff]
  constructor
  · intro h A
    rw [h A]
    exact isClosed_closure
  · intro h A
    have hp := dirSupStep_properties A
    refine Subset.antisymm hp.1.2.2 ?_
    exact closure_minimal (hp.1.1.trans hp.1.2.1) (h A)

/-- Every continuous poset has one-step closure. -/
theorem hasOneStepClosure_of_isContinuousPreorder [IsContinuousPreorder P] :
    HasOneStepClosure P := by
  let : TopologicalSpace P := scott P univ
  have : IsScott P univ := ⟨rfl⟩
  rw [hasOneStepClosure_iff]
  intro A
  refine Subset.antisymm (dirSupStep_properties A).1.2.2 fun x hx ↦ ?_
  have hsub : {y : P | WayBelow y x} ⊆ (lowerClosure A : Set P) :=
    (mem_closure_scott_iff_wayBelow_subset A x).mp hx
  exact ⟨{y : P | WayBelow y x}, hsub, IsContinuousPreorder.nonempty_wayBelow x,
    IsContinuousPreorder.directedOn_wayBelow x, IsContinuousPreorder.isLUB_wayBelow x⟩

/-- Typeclass instance synthesizing `HasOneStepClosure P` from `IsContinuousPreorder P`. -/
instance instHasOneStepClosureOfIsContinuousPreorder [IsContinuousPreorder P] :
    HasOneStepClosure P :=
  hasOneStepClosure_of_isContinuousPreorder

/-- Unfolding characterization of `Papers.arxiv_1607_01164.IsMeetContinuous`. -/
@[simp, grind =]
theorem isMeetContinuous_iff :
    IsMeetContinuous P ↔
      ∀ ⦃x : P⦄ ⦃D : Set P⦄ ⦃u : P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → x ≤ u →
        x ∈ @closure P (scott P univ) ((lowerClosure D : Set P) ∩ Iic x) :=
  ⟨fun h ↦ h.mem_closure_inter, fun h ↦ ⟨h⟩⟩

/-- Every poset having one-step closure is meet-continuous. -/
theorem isMeetContinuous_of_hasOneStepClosure [HasOneStepClosure P] :
    IsMeetContinuous P := by
  let : TopologicalSpace P := scott P univ
  have : IsScott P univ := ⟨rfl⟩
  refine isMeetContinuous_iff.mpr fun x D u hDne hDdir hDlub hxu ↦ ?_
  have hu_mem : u ∈ dirSupStep D :=
    ⟨D, subset_lowerClosure, hDne, hDdir, hDlub⟩
  have hD'_closed : IsClosed (dirSupStep D) :=
    hasOneStepClosure_iff_isClosed_dirSupStep.mp ‹_› D
  have hx_mem : x ∈ dirSupStep D :=
    (IsScott.isLowerSet_of_isClosed hD'_closed) hxu hu_mem
  obtain ⟨D₁, hD₁sub, hD₁ne, hD₁dir, hD₁lub⟩ := hx_mem
  have hD₁inter : D₁ ⊆ (lowerClosure D : Set P) ∩ Iic x :=
    fun d hd ↦ ⟨hD₁sub hd, hD₁lub.1 hd⟩
  have hx_step : x ∈ dirSupStep ((lowerClosure D : Set P) ∩ Iic x) :=
    ⟨D₁, hD₁inter.trans subset_lowerClosure, hD₁ne, hD₁dir, hD₁lub⟩
  rw [HasOneStepClosure.dirSupStep_eq_closure] at hx_step
  exact hx_step

/-- Typeclass instance synthesizing `IsMeetContinuous P` from `HasOneStepClosure P`. -/
instance instIsMeetContinuousOfHasOneStepClosure [HasOneStepClosure P] :
    IsMeetContinuous P :=
  isMeetContinuous_of_hasOneStepClosure

/-- In any poset $P$ having one-step closure, $\mathrm{int}_\sigma(\uparrow x) = \twoheaduparrow x$
for every $x \in P$. -/
theorem interior_scott_Ici_eq_wayBelowIoi_of_hasOneStepClosure [HasOneStepClosure P] (x : P) :
    @interior P (scott P univ) (Ici x) = wayBelowIoi x := by
  let : TopologicalSpace P := scott P univ
  have : IsScott P univ := ⟨rfl⟩
  refine Subset.antisymm ?_ ?_
  · intro y hy D u hDne hDdir hDlub hyu
    have hopen : IsOpen (interior (Ici x)) := isOpen_interior
    have hboth := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hopen
    have hu_mem : u ∈ interior (Ici x) := hboth.1 hyu hy
    obtain ⟨d, hdD, hd_int⟩ := (dirSupInaccOn_univ.mp hboth.2) hDne hDdir hDlub hu_mem
    exact ⟨d, hdD, interior_subset hd_int⟩
  · intro y hyx
    by_contra hy_not
    have hy_cl : y ∈ closure (Ici x)ᶜ := by
      have heq := (interior_compl_eq_compl_closure (Ici x)ᶜ).1
      rw [compl_compl] at heq
      by_contra hnc
      exact hy_not (heq ▸ hnc)
    rw [← HasOneStepClosure.dirSupStep_eq_closure] at hy_cl
    obtain ⟨D, hDsub, hDne, hDdir, hDlub⟩ := hy_cl
    have hlow_compl : (lowerClosure (Ici x)ᶜ : Set P) = (Ici x)ᶜ :=
      Subset.antisymm (fun _ ⟨_, ha, hba⟩ ↦ (IsUpperSet.Ici x).compl hba ha) subset_lowerClosure
    rw [hlow_compl] at hDsub
    obtain ⟨d, hdD, hxd⟩ := (wayBelow_iff.mp hyx) y hDne hDdir hDlub le_rfl
    exact hDsub hdD hxd

end OneStepClosureTheorems

section Example51

/-- Concrete countable poset with grid points `pt i j` ($a_{i,j}$ for $i, j \in \mathbb{N}$), row
suprema `row i` ($b_i = \bigvee_j a_{i,j}$), and top element `top` ($1 = \bigvee_i b_i$), where:
- within row $i$, `pt i j ≤ pt i j'` iff $j \le j'$, and `pt i j ≤ row i`;
- across rows, `pt i j ≤ row i'` whenever $i \le i'$;
- `row i ≤ row i'` iff $i \le i'$;
- every element lies below `top`.
No two elements `pt i₁ j₁` and `pt i₂ j₂` with $i₁ \neq i₂$ have a common upper bound inside
$A = \{a_{i,j}\}$, so every directed subset of $\downarrow A = A$ lies in a single row and has
supremum at most `row i < top`, whereas `top` belongs to the Scott closure of $A$. -/
inductive TwoStepPoset : Type
  | pt (i j : ℕ) : TwoStepPoset
  | row (i : ℕ) : TwoStepPoset
  | top : TwoStepPoset
  deriving DecidableEq

namespace TwoStepPoset

/-- Partial order relation on `TwoStepPoset`. -/
@[expose]
def le : TwoStepPoset → TwoStepPoset → Prop
  | pt i₁ j₁, pt i₂ j₂ => i₁ = i₂ ∧ j₁ ≤ j₂
  | pt i₁ _, row i₂ => i₁ ≤ i₂
  | pt _ _, top => True
  | row _, pt _ _ => False
  | row i₁, row i₂ => i₁ ≤ i₂
  | row _, top => True
  | top, pt _ _ => False
  | top, row _ => False
  | top, top => True

instance instPartialOrder : PartialOrder TwoStepPoset where
  le := le
  le_refl
    | pt _ _ => ⟨rfl, le_rfl⟩
    | row _ => le_rfl
    | top => trivial
  le_trans
    | pt _ _, pt _ _, pt _ _, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩ => ⟨h₁.trans h₃, h₂.trans h₄⟩
    | pt _ _, pt _ _, row _, ⟨h₁, _⟩, h₃ => h₁ ▸ h₃
    | pt _ _, pt _ _, top, _, _ => trivial
    | pt _ _, row _, row _, h₁, h₂ => h₁.trans h₂
    | pt _ _, row _, top, _, _ => trivial
    | pt _ _, top, top, _, _ => trivial
    | row _, row _, row _, h₁, h₂ => h₁.trans h₂
    | row _, row _, top, _, _ => trivial
    | row _, top, top, _, _ => trivial
    | top, top, top, _, _ => trivial
  le_antisymm
    | pt _ _, pt _ _, ⟨h₁, h₂⟩, ⟨_, h₄⟩ => by subst h₁; exact congrArg _ (le_antisymm h₂ h₄)
    | row _, row _, h₁, h₂ => congrArg row (le_antisymm h₁ h₂)
    | top, top, _, _ => rfl

/-- The grid subset $A = \{a_{i, j} \mid i, j \in \mathbb{N}\}$ in `TwoStepPoset`. -/
@[expose]
def gridSet : Set TwoStepPoset :=
  {x : TwoStepPoset | ∃ i j : ℕ, x = pt i j}

/-- Unfolding equation for `TwoStepPoset.gridSet`. -/
theorem gridSet_def : gridSet = {x : TwoStepPoset | ∃ i j : ℕ, x = pt i j} := rfl

/-- Membership characterization for `TwoStepPoset.gridSet`. -/
@[simp, grind =]
theorem mem_gridSet_iff {x : TwoStepPoset} :
    x ∈ gridSet ↔ ∃ i j : ℕ, x = pt i j := Iff.rfl

/-- `gridSet` is already a lower set in `TwoStepPoset`. -/
theorem isLowerSet_gridSet : IsLowerSet gridSet := by
  rintro x y hyx ⟨i, j, rfl⟩
  cases y with
  | pt i' j' => exact ⟨i', j', rfl⟩
  | row _ => exact False.elim hyx
  | top => exact False.elim hyx

/-- For each row $i$, the chain $\{a_{i, j} \mid j \in \mathbb{N}\}$ is nonempty, directed, and
has least upper bound `row i`. -/
theorem isLUB_rowChain (i : ℕ) :
    IsLUB {x : TwoStepPoset | ∃ j : ℕ, x = pt i j} (row i) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact Nat.le_refl i
  · cases b with
    | pt i' j' =>
      have h0 : pt i (j' + 1) ≤ pt i' j' := hb ⟨j' + 1, rfl⟩
      exact absurd h0.2 (Nat.not_succ_le_self j')
    | row i' =>
      have h0 : pt i 0 ≤ row i' := hb ⟨0, rfl⟩
      exact h0
    | top => exact trivial

/-- The chain of row suprema $\{\mathrm{row}\ i \mid i \in \mathbb{N}\}$ is nonempty, directed,
and has least upper bound `top`. -/
theorem isLUB_allRows :
    IsLUB {x : TwoStepPoset | ∃ i : ℕ, x = row i} top := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨_, rfl⟩
    exact trivial
  · cases b with
    | pt _ _ => exact False.elim (hb ⟨0, rfl⟩)
    | row i' =>
      have h1 : row (i' + 1) ≤ row i' := hb ⟨i' + 1, rfl⟩
      exact absurd h1 (Nat.not_succ_le_self i')
    | top => exact trivial

/-- In `TwoStepPoset`, the Scott closure of `gridSet` is the whole space (so `top` belongs to the
Scott closure of `gridSet`), yet `top ∉ dirSupStep gridSet`; hence `TwoStepPoset` does not have
one-step closure. -/
theorem twoStepPoset_counterexample :
    @closure TwoStepPoset (scott TwoStepPoset univ) gridSet = univ ∧
    top ∉ dirSupStep gridSet ∧
    ¬ HasOneStepClosure TwoStepPoset := by
  let : TopologicalSpace TwoStepPoset := scott TwoStepPoset univ
  have : IsScott TwoStepPoset univ := ⟨rfl⟩
  have hcl_dir : DirSupClosed (closure gridSet) := IsScott.dirSupClosed_of_isClosed isClosed_closure
  have hrow_in_cl : ∀ i : ℕ, row i ∈ closure gridSet := by
    intro i
    let C : Set TwoStepPoset := {x | ∃ j : ℕ, x = pt i j}
    have hCsub : C ⊆ closure gridSet := by
      rintro _ ⟨j, rfl⟩
      exact subset_closure ⟨i, j, rfl⟩
    have hCne : C.Nonempty := ⟨pt i 0, 0, rfl⟩
    have hCdir : DirectedOn (· ≤ ·) C := by
      rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
      exact ⟨pt i (max j₁ j₂), ⟨max j₁ j₂, rfl⟩, ⟨rfl, le_max_left _ _⟩, ⟨rfl, le_max_right _ _⟩⟩
    exact hcl_dir hCsub hCne hCdir (isLUB_rowChain i)
  have htop_in_cl : top ∈ closure gridSet := by
    let R : Set TwoStepPoset := {x | ∃ i : ℕ, x = row i}
    have hRsub : R ⊆ closure gridSet := by
      rintro _ ⟨i, rfl⟩
      exact hrow_in_cl i
    have hRne : R.Nonempty := ⟨row 0, 0, rfl⟩
    have hRdir : DirectedOn (· ≤ ·) R := by
      rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
      exact ⟨row (max i₁ i₂), ⟨max i₁ i₂, rfl⟩,
        (le_max_left i₁ i₂ : i₁ ≤ max i₁ i₂), (le_max_right i₁ i₂ : i₂ ≤ max i₁ i₂)⟩
    exact hcl_dir hRsub hRne hRdir isLUB_allRows
  have hcl_univ : closure gridSet = univ := by
    ext x
    simp only [mem_univ, iff_true]
    have hxtop : x ≤ top := by cases x <;> trivial
    exact (IsScott.isLowerSet_of_isClosed isClosed_closure) hxtop htop_in_cl
  have htop_not_step : top ∉ dirSupStep gridSet := by
    rintro ⟨D, hDsub, ⟨d₀, hd₀⟩, hDdir, hDlub⟩
    have hlow : (lowerClosure gridSet : Set TwoStepPoset) = gridSet :=
      Subset.antisymm (fun _ ⟨_, ha, hba⟩ ↦ isLowerSet_gridSet hba ha) subset_lowerClosure
    rw [hlow] at hDsub
    obtain ⟨i₀, j₀, hd₀eq⟩ := hDsub hd₀
    have hle_row : ∀ d ∈ D, d ≤ row i₀ := by
      intro d hd
      obtain ⟨c, hcD, hd₀c, hdc⟩ := hDdir d₀ hd₀ d hd
      obtain ⟨ic, jc, hceq⟩ := hDsub hcD
      obtain ⟨id, jd, hdeq⟩ := hDsub hd
      subst hd₀eq; subst hceq; subst hdeq
      have hi1 : i₀ = ic := hd₀c.1
      have hi2 : id = ic := hdc.1
      subst hi1; subst hi2
      exact Nat.le_refl id
    have htop_le : top ≤ row i₀ := hDlub.2 hle_row
    exact False.elim htop_le
  have hnot_osc : ¬ HasOneStepClosure TwoStepPoset := by
    intro hosc
    have heq := hosc.dirSupStep_eq_closure gridSet
    rw [hcl_univ] at heq
    have hmem : top ∈ dirSupStep gridSet := by rw [heq]; trivial
    exact htop_not_step hmem
  exact ⟨hcl_univ, htop_not_step, hnot_osc⟩

end TwoStepPoset

end Example51

section IntendedDomainWitness

/-- Every finite subset of `A : Set ℕ` is way-below `A` in the power-set lattice `Set ℕ`. -/
private theorem finset_wayBelow_set {s : Finset ℕ} {A : Set ℕ} (hsA : (s : Set ℕ) ⊆ A) :
    WayBelow (s : Set ℕ) A := by
  intro D U hDne hDdir hDlub hAU
  have hUs : U ⊆ ⋃₀ D := hDlub.2 fun d hd ↦ subset_sUnion_of_mem hd
  have hsU : (s : Set ℕ) ⊆ ⋃₀ D := (hsA.trans hAU).trans hUs
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨d₀, hd₀⟩ := hDne
    exact ⟨d₀, hd₀, by simp⟩
  | @insert a t _ ih =>
    have ha : a ∈ ⋃₀ D := hsU (by simp)
    obtain ⟨d₁, hd₁, had₁⟩ := mem_sUnion.mp ha
    have ht : (t : Set ℕ) ⊆ ⋃₀ D := fun x hx ↦ hsU (by simp [hx])
    obtain ⟨d₂, hd₂, htd₂⟩ := ih (fun x hx ↦ hsA (by simp [hx])) ht
    obtain ⟨d, hd, hd₁d, hd₂d⟩ := hDdir d₁ hd₁ d₂ hd₂
    refine ⟨d, hd, fun x hx ↦ ?_⟩
    rw [Finset.coe_insert, mem_insert_iff] at hx
    rcases hx with rfl | hxt
    · exact hd₁d had₁
    · exact hd₂d (htd₂ hxt)

/-- Scott's infinite power-set domain $\mathcal{P}(\mathbb{N})$ (`Set ℕ`) is a continuous poset. -/
scoped instance instIsContinuousPreorderSetNat : IsContinuousPreorder (Set ℕ) := by
  refine isContinuousPreorder_of_exists_directed_subset_wayBelow fun A ↦ ?_
  let D : Set (Set ℕ) := {B | ∃ s : Finset ℕ, B = (s : Set ℕ) ∧ (s : Set ℕ) ⊆ A}
  refine ⟨D, ⟨∅, ∅, by simp, by simp⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨s₁, rfl, hs₁⟩ _ ⟨s₂, rfl, hs₂⟩
    refine ⟨((s₁ ∪ s₂ : Finset ℕ) : Set ℕ), ⟨s₁ ∪ s₂, rfl, ?_⟩, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact union_subset hs₁ hs₂
    · rw [Finset.coe_union]
      exact subset_union_left
    · rw [Finset.coe_union]
      exact subset_union_right
  · rintro _ ⟨s, rfl, hsA⟩
    exact finset_wayBelow_set hsA
  · refine ⟨?_, fun B hB x hxA ↦ ?_⟩
    · rintro _ ⟨s, rfl, hsA⟩
      exact hsA
    · have hmem : ({x} : Set ℕ) ∈ D := ⟨{x}, by simp, by simpa using hxA⟩
      exact hB hmem rfl

/-- Non-degenerate intended-domain witness on Scott's infinite power-set domain `Set ℕ`: `Set ℕ`
simultaneously inhabits `IsContinuousPreorder`, `HasOneStepClosure`, and `IsMeetContinuous`, while
`WayBelow` strictly refines `(· ≤ ·)` (`¬ WayBelow univ univ`). -/
theorem setNat_domain_witness :
    IsContinuousPreorder (Set ℕ) ∧
    HasOneStepClosure (Set ℕ) ∧
    IsMeetContinuous (Set ℕ) ∧
    ¬ WayBelow (univ : Set ℕ) univ := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun hw ↦ ?_⟩
  let D : Set (Set ℕ) := range fun n : ℕ ↦ {k : ℕ | k < n}
  have hDne : D.Nonempty := ⟨_, 0, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨_, ⟨max m n, rfl⟩,
      fun k hk ↦ lt_of_lt_of_le hk (le_max_left m n),
      fun k hk ↦ lt_of_lt_of_le hk (le_max_right m n)⟩
  have hDlub : IsLUB D (univ : Set ℕ) :=
    ⟨fun _ _ ↦ subset_univ _, fun B hB k _ ↦ hB ⟨k + 1, rfl⟩ (Nat.lt_succ_self k)⟩
  obtain ⟨_, ⟨n, rfl⟩, hsub⟩ := (wayBelow_iff.mp hw) univ hDne hDdir hDlub le_rfl
  exact Nat.lt_irrefl n (hsub (mem_univ n))

end IntendedDomainWitness

end Papers.arxiv_1607_01164
