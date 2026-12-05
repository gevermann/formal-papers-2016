/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David I. Spivak, Magdalen R. C. Dobson,
   Sapna Kumari, Lawrence Wu, "Pixel Arrays: A fast and elementary method for solving nonlinear
   systems", arXiv:1609.00061v2, https://arxiv.org/abs/1609.00061. Original paper copyright (c)
   2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_1609_00061.ArrayMul

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clustering Wiring Diagrams, Operadic Factorization, and Naive Cost Speedup

Formalizes the first half of Section 3.5 (`\label{sec:clustering}`) and the uniqueness remark
after Definition `\label{def:wd}` of Spivak, Dobson, Kumari, and Wu (`arXiv:1609.00061v2`):
uniqueness of `linkLo`, `linkHi`, and `linkRes`, the 1-ary identity wiring diagram
`WiringDiagram.idDiagram`, the naive cost `\eqref{eqn:naive_cost}`, the `C`-factorization
`(\Phi'_C, \Phi''_C)` (`\label{def:efficient_factorization}`) together with its operadic
factorization equality (`arrayMul_factorization`, `arrayMul_factorization_graft`), trivial and
nontrivial clusters (`\label{def:properly_internal_external}`), and the clustering speedup
proposition (`\label{prop:speedup}`, `\eqref{eqn:difference}`).

## Main declarations

- `Papers.arxiv_1609_00061.WiringDiagram.linkLo_unique`, `linkHi_unique`, `linkRes_unique`:
  uniqueness of link bounds and resolutions from surjectivity of `mapInner`.
- `Papers.arxiv_1609_00061.WiringDiagram.idDiagram`, `arrayMul_idDiagram`:
  1-ary identity wiring diagram and preservation of input arrays under `arrayMul`.
- `Papers.arxiv_1609_00061.WiringDiagram.linkCost`, `naiveCost`: naive computational cost
  `r^L = ∏ ℓ ∈ L, r(ℓ)` (`\eqref{eqn:naive_cost}`) and entry-count identity.
- `Papers.arxiv_1609_00061.WiringDiagram.interiorLinks`, `exteriorLinks`,
  `intermediateLinks`, `properlyInternalLinks`, `properlyExternalLinks`, `intermediatePack`,
  `interiorDiagram`, `exteriorDiagram`: the `C`-factorization of a wiring diagram.
- `Papers.arxiv_1609_00061.WiringDiagram.arrayMul_factorization_graft`,
  `arrayMul_factorization`: operadic factorization identity `Φ = Φ''_C ∘_C Φ'_C` under `arrayMul`.
- `Papers.arxiv_1609_00061.WiringDiagram.IsTrivialCluster`, `IsNontrivialCluster`,
  `speedup_nat`, `speedup_int`, `naiveCost_factorization_le`, `speedup_pos_iff`:
  nontriviality and clustering speedup (`\label{prop:speedup}`).

## Source correspondence

- `PixelArrays--SpivakDobsonKumariWu.tex` (`arXiv:1609.00061v2`):
  - `\label{def:wd}` uniqueness remark: `linkLo_unique`, `linkHi_unique`, `linkRes_unique`.
  - `\eqref{eqn:naive_cost}`: `linkCost`, `naiveCost`, `naiveCost_eq_card_entr`, `linkCost_const`.
  - `\label{def:efficient_factorization}` and Footnote 5: `interiorLinks`, `exteriorLinks`,
    `intermediateLinks`, `intermediatePack`, `interiorDiagram`, `exteriorDiagram`,
    `arrayMul_factorization_graft`, `arrayMul_factorization`.
  - `\label{def:properly_internal_external}`: `IsTrivialCluster`, `IsNontrivialCluster`,
    `properlyInternalLinks`, `properlyExternalLinks`.
  - `\label{prop:speedup}`, `\eqref{eqn:difference}`: `speedup_nat`, `speedup_int`,
    `naiveCost_factorization_le`, `speedup_pos_iff`.

## Formalization notes

In the proof of `\label{prop:speedup}` (line 790), the paper remarks that the cost difference
`\eqref{eqn:difference}` is strict if *any* of `r^{L'} ≥ 2`, `r^{L''} ≥ 2`, or `r^Q ≥ 1` is not at
its lower bound. In fact, `r^Q > 1` alone does not make the inequality strict when `r^{L'} = 2`
and `r^{L''} = 2`: `r^Q (2 * 2 - (2 + 2)) = 0`. Strict positivity holds if and only if
`2 < r^{L'} ∨ 2 < r^{L''}` (`speedup_pos_iff`), with the explicit counterexample formalized in
`Papers/arxiv-1609.00061/Counterexamples.lean` (see `Papers/arxiv-1609.00061/README.md`,
`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1609_00061

open scoped Pack WiringDiagram

namespace WiringDiagram

section UniquenessAndIdentity

variable {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
variable (Φ : WiringDiagram inner outer)

/-- Link lower bounds are uniquely determined by compatibility on inner ports (`def:wd`). -/
theorem linkLo_unique {f : Φ.Link → ℝ}
    (hf : ∀ i p, f (Φ.mapInner i p) = (inner i).lo p) :
    f = Φ.linkLo := by
  funext ℓ
  obtain ⟨⟨i, p⟩, rfl⟩ := Φ.surj_inner ℓ
  rw [hf, Φ.linkLo_inner]

/-- Link upper bounds are uniquely determined by compatibility on inner ports (`def:wd`). -/
theorem linkHi_unique {f : Φ.Link → ℝ}
    (hf : ∀ i p, f (Φ.mapInner i p) = (inner i).hi p) :
    f = Φ.linkHi := by
  funext ℓ
  obtain ⟨⟨i, p⟩, rfl⟩ := Φ.surj_inner ℓ
  rw [hf, Φ.linkHi_inner]

/-- Link resolutions are uniquely determined by compatibility on inner ports (`def:wd`). -/
theorem linkRes_unique {f : Φ.Link → ℕ}
    (hf : ∀ i p, f (Φ.mapInner i p) = (inner i).res p) :
    f = Φ.linkRes := by
  funext ℓ
  obtain ⟨⟨i, p⟩, rfl⟩ := Φ.surj_inner ℓ
  rw [hf, Φ.linkRes_inner]

/-- The 1-ary identity wiring diagram `P → P` with link set `P.Port`. -/
@[expose] def idDiagram (P : Pack) : WiringDiagram (fun _ : Unit ↦ P) P where
  Link := P.Port
  finiteLink := P.finitePort
  mapInner _ p := p
  mapOuter p := p
  surj_inner p := ⟨⟨(), p⟩, rfl⟩
  linkLo := P.lo
  linkHi := P.hi
  linkRes := P.res
  linkLo_inner _ _ := rfl
  linkLo_outer _ := rfl
  linkHi_inner _ _ := rfl
  linkHi_outer _ := rfl
  linkRes_inner _ _ := rfl
  linkRes_outer _ := rfl

/-- Array multiplication along the 1-ary identity wiring diagram returns the input array. -/
theorem arrayMul_idDiagram {β : Type} [CommSemiring β] (P : Pack) (A : P.Arr β) :
    (idDiagram P).arrayMul (fun _ ↦ A) = A := by
  classical
  funext e'
  rw [(idDiagram P).arrayMul_apply]
  let e₀ : (idDiagram P).linkPack.Entr := fun p ↦ e' p
  have hsum :
      ∑ e ∈ Finset.univ.filter (fun e : (idDiagram P).linkPack.Entr ↦
          (idDiagram P).entrOuter e = e'),
        ∏ i : Unit, A ((idDiagram P).entrInner i e) =
      ∏ i : Unit, A ((idDiagram P).entrInner i e₀) := by
    refine Finset.sum_eq_single e₀ ?_ ?_
    · intro e he hne
      exfalso
      apply hne
      have hout : (idDiagram P).entrOuter e = e' := (Finset.mem_filter.mp he).2
      funext p
      exact Fin.ext (congrArg (fun f ↦ (f p).val) hout)
    · intro hnot
      exfalso
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      funext p
      exact Fin.ext rfl
  rw [hsum, Fintype.prod_unique]
  congr 1

end UniquenessAndIdentity

section NaiveCost

variable {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
variable (Φ : WiringDiagram inner outer)

/-- Naive cost `r^L = ∏ ℓ ∈ L, r(ℓ)` associated to a link subset `L` (`\eqref{eqn:naive_cost}`). -/
noncomputable def linkCost (L : Finset Φ.Link) : ℕ :=
  ∏ ℓ ∈ L, Φ.linkRes ℓ

theorem linkCost_def (L : Finset Φ.Link) :
    Φ.linkCost L = ∏ ℓ ∈ L, Φ.linkRes ℓ := by
  unfold linkCost
  rfl

@[simp, grind =]
theorem linkCost_empty : Φ.linkCost ∅ = 1 := by
  simp [linkCost_def]

@[simp, grind =]
theorem linkCost_singleton (ℓ : Φ.Link) : Φ.linkCost {ℓ} = Φ.linkRes ℓ := by
  simp [linkCost_def]

/-- Total naive cost `r^Λ = ∏ ℓ, r(ℓ)` of performing generalized array multiplication on `Φ`. -/
noncomputable def naiveCost : ℕ :=
  Φ.linkCost Finset.univ

theorem naiveCost_def : Φ.naiveCost = Φ.linkCost Finset.univ := by
  unfold naiveCost
  rfl

/-- `Φ.naiveCost` equals the cardinality of the link entry set `Entr(Λ)`. -/
theorem naiveCost_eq_card_entr : Φ.naiveCost = Fintype.card Φ.linkPack.Entr := by
  rw [naiveCost_def, linkCost_def, Pack.card_entr]
  rfl

/-- Constant-resolution simplification `r^L = r₀ ^ #L`. -/
theorem linkCost_const {L : Finset Φ.Link} {r₀ : ℕ} (hr : ∀ ℓ ∈ L, Φ.linkRes ℓ = r₀) :
    Φ.linkCost L = r₀ ^ L.card := by
  rw [linkCost_def]
  exact Finset.prod_eq_pow_card hr

/-- Every link subset has naive cost at least `1` (including `L = ∅`, where `r^∅ = 1`). -/
theorem one_le_linkCost (L : Finset Φ.Link) : 1 ≤ Φ.linkCost L := by
  rw [linkCost_def]
  exact Finset.one_le_prod fun ℓ _ ↦ le_trans (by decide : 1 ≤ 2) (Φ.two_le_linkRes ℓ)

/-- Positivity of `Φ.linkCost L` for every link subset `L`. -/
theorem linkCost_pos (L : Finset Φ.Link) : 0 < Φ.linkCost L :=
  Φ.one_le_linkCost L

/-- Any nonempty subset of links has naive cost at least `2`. -/
theorem two_le_linkCost_of_nonempty {L : Finset Φ.Link} (hL : L.Nonempty) :
    2 ≤ Φ.linkCost L := by
  classical
  obtain ⟨ℓ, hℓ⟩ := hL
  rw [linkCost_def, ← Finset.mul_prod_erase L Φ.linkRes hℓ]
  have h1 : 2 ≤ Φ.linkRes ℓ := Φ.two_le_linkRes ℓ
  have h2 : 1 ≤ ∏ m ∈ L.erase ℓ, Φ.linkRes m := by
    rw [← linkCost_def]
    exact Φ.one_le_linkCost _
  exact le_trans (by omega : 2 ≤ 2 * 1) (Nat.mul_le_mul h1 h2)

/-- Multiplicativity of `linkCost` over disjoint unions of link subsets. -/
theorem linkCost_union_disjoint [DecidableEq Φ.Link] {L₁ L₂ : Finset Φ.Link}
    (h : Disjoint L₁ L₂) :
    Φ.linkCost (L₁ ∪ L₂) = Φ.linkCost L₁ * Φ.linkCost L₂ := by
  rw [linkCost_def, linkCost_def, linkCost_def]
  exact Finset.prod_union h

end NaiveCost

section ClusterFactorization

variable {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
variable (Φ : WiringDiagram inner outer)

/-- Set `Λ'_C` of `C`-interior links incident to at least one inner pack in `C`. -/
noncomputable def interiorLinks (C : Finset ι) : Finset Φ.Link := by
  classical
  exact Finset.univ.filter fun ℓ ↦ ∃ i ∈ C, ∃ p : (inner i).Port, Φ.mapInner i p = ℓ

/-- Set `Λ''_C` of `C`-exterior links incident to an inner pack outside `C` or an outer port. -/
noncomputable def exteriorLinks (C : Finset ι) : Finset Φ.Link := by
  classical
  exact Finset.univ.filter fun ℓ ↦
    (∃ i : ι, i ∉ C ∧ ∃ p : (inner i).Port, Φ.mapInner i p = ℓ) ∨
      ∃ p : outer.Port, Φ.mapOuter p = ℓ

/-- Set `Q_C = Λ'_C ∩ Λ''_C` of `C`-intermediate links (`\label{def:efficient_factorization}`). -/
noncomputable def intermediateLinks (C : Finset ι) : Finset Φ.Link := by
  classical
  exact Φ.interiorLinks C ∩ Φ.exteriorLinks C

/-- Set `L' = Λ'_C \ Q_C` of properly internal links
(`\label{def:properly_internal_external}`). -/
noncomputable def properlyInternalLinks (C : Finset ι) : Finset Φ.Link := by
  classical
  exact Φ.interiorLinks C \ Φ.intermediateLinks C

/-- Set `L'' = Λ''_C \ Q_C` of properly external links
(`\label{def:properly_internal_external}`). -/
noncomputable def properlyExternalLinks (C : Finset ι) : Finset Φ.Link := by
  classical
  exact Φ.exteriorLinks C \ Φ.intermediateLinks C

theorem intermediateLinks_def [DecidableEq Φ.Link] (C : Finset ι) :
    Φ.intermediateLinks C = Φ.interiorLinks C ∩ Φ.exteriorLinks C := by
  unfold intermediateLinks
  convert rfl

theorem properlyInternalLinks_def [DecidableEq Φ.Link] (C : Finset ι) :
    Φ.properlyInternalLinks C = Φ.interiorLinks C \ Φ.intermediateLinks C := by
  unfold properlyInternalLinks
  convert rfl

theorem properlyExternalLinks_def [DecidableEq Φ.Link] (C : Finset ι) :
    Φ.properlyExternalLinks C = Φ.exteriorLinks C \ Φ.intermediateLinks C := by
  unfold properlyExternalLinks
  convert rfl

@[simp, grind =]
theorem mem_interiorLinks_iff {C : Finset ι} {ℓ : Φ.Link} :
    ℓ ∈ Φ.interiorLinks C ↔ ∃ i ∈ C, ∃ p : (inner i).Port, Φ.mapInner i p = ℓ := by
  classical
  simp [interiorLinks]

@[simp, grind =]
theorem mem_exteriorLinks_iff {C : Finset ι} {ℓ : Φ.Link} :
    ℓ ∈ Φ.exteriorLinks C ↔
      (∃ i : ι, i ∉ C ∧ ∃ p : (inner i).Port, Φ.mapInner i p = ℓ) ∨
        ∃ p : outer.Port, Φ.mapOuter p = ℓ := by
  classical
  simp [exteriorLinks]

@[simp, grind =]
theorem mem_intermediateLinks_iff {C : Finset ι} {ℓ : Φ.Link} :
    ℓ ∈ Φ.intermediateLinks C ↔ ℓ ∈ Φ.interiorLinks C ∧ ℓ ∈ Φ.exteriorLinks C := by
  classical
  rw [intermediateLinks_def, Finset.mem_inter]

@[simp, grind =]
theorem mem_properlyInternalLinks_iff {C : Finset ι} {ℓ : Φ.Link} :
    ℓ ∈ Φ.properlyInternalLinks C ↔ ℓ ∈ Φ.interiorLinks C ∧ ℓ ∉ Φ.exteriorLinks C := by
  classical
  simp only [properlyInternalLinks_def, Finset.mem_sdiff, mem_intermediateLinks_iff]
  tauto

@[simp, grind =]
theorem mem_properlyExternalLinks_iff {C : Finset ι} {ℓ : Φ.Link} :
    ℓ ∈ Φ.properlyExternalLinks C ↔ ℓ ∈ Φ.exteriorLinks C ∧ ℓ ∉ Φ.interiorLinks C := by
  classical
  simp only [properlyExternalLinks_def, Finset.mem_sdiff, mem_intermediateLinks_iff]
  tauto

/-- Every link of `Φ` belongs to `Λ'_C ∪ Λ''_C`. -/
theorem interiorLinks_union_exteriorLinks [DecidableEq Φ.Link] (C : Finset ι) :
    Φ.interiorLinks C ∪ Φ.exteriorLinks C = Finset.univ := by
  ext ℓ
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  obtain ⟨⟨i, p⟩, hℓ⟩ := Φ.surj_inner ℓ
  by_cases hi : i ∈ C
  · exact Or.inl (Φ.mem_interiorLinks_iff.mpr ⟨i, hi, p, hℓ⟩)
  · exact Or.inr (Φ.mem_exteriorLinks_iff.mpr (Or.inl ⟨i, hi, p, hℓ⟩))

/-- `interiorLinks` is monotone under subset inclusion of clusters. -/
theorem interiorLinks_subset_of_subset {C₁ C₂ : Finset ι} (h : C₁ ⊆ C₂) :
    Φ.interiorLinks C₁ ⊆ Φ.interiorLinks C₂ := by
  intro ℓ hℓ
  obtain ⟨i, hi, p, rfl⟩ := Φ.mem_interiorLinks_iff.mp hℓ
  exact Φ.mem_interiorLinks_iff.mpr ⟨i, h hi, p, rfl⟩

/-- `exteriorLinks` is antitone under subset inclusion of clusters. -/
theorem exteriorLinks_subset_of_subset {C₁ C₂ : Finset ι} (h : C₁ ⊆ C₂) :
    Φ.exteriorLinks C₂ ⊆ Φ.exteriorLinks C₁ := by
  intro ℓ hℓ
  rcases Φ.mem_exteriorLinks_iff.mp hℓ with ⟨i, hi, p, rfl⟩ | ⟨p, rfl⟩
  · exact Φ.mem_exteriorLinks_iff.mpr (Or.inl ⟨i, fun hc ↦ hi (h hc), p, rfl⟩)
  · exact Φ.mem_exteriorLinks_iff.mpr (Or.inr ⟨p, rfl⟩)

theorem disjoint_intermediate_properlyInternal (C : Finset ι) :
    Disjoint (Φ.intermediateLinks C) (Φ.properlyInternalLinks C) := by
  classical
  rw [properlyInternalLinks_def]
  exact disjoint_sdiff_self_right

theorem disjoint_intermediate_properlyExternal (C : Finset ι) :
    Disjoint (Φ.intermediateLinks C) (Φ.properlyExternalLinks C) := by
  classical
  rw [properlyExternalLinks_def]
  exact disjoint_sdiff_self_right

theorem disjoint_properlyInternal_properlyExternal (C : Finset ι) :
    Disjoint (Φ.properlyInternalLinks C) (Φ.properlyExternalLinks C) := by
  rw [Finset.disjoint_left]
  intro ℓ h1 h2
  exact (Φ.mem_properlyInternalLinks_iff.mp h1).2 (Φ.mem_properlyExternalLinks_iff.mp h2).1

theorem disjoint_intermediate_properly_union [DecidableEq Φ.Link] (C : Finset ι) :
    Disjoint (Φ.intermediateLinks C)
      (Φ.properlyInternalLinks C ∪ Φ.properlyExternalLinks C) :=
  Finset.disjoint_union_right.mpr
    ⟨Φ.disjoint_intermediate_properlyInternal C, Φ.disjoint_intermediate_properlyExternal C⟩

theorem properlyInternal_union_intermediate [DecidableEq Φ.Link] (C : Finset ι) :
    Φ.properlyInternalLinks C ∪ Φ.intermediateLinks C = Φ.interiorLinks C := by
  ext ℓ
  simp only [Finset.mem_union, mem_properlyInternalLinks_iff, mem_intermediateLinks_iff]
  tauto

theorem properlyExternal_union_intermediate [DecidableEq Φ.Link] (C : Finset ι) :
    Φ.properlyExternalLinks C ∪ Φ.intermediateLinks C = Φ.exteriorLinks C := by
  ext ℓ
  simp only [Finset.mem_union, mem_properlyExternalLinks_iff, mem_intermediateLinks_iff]
  tauto

theorem intermediate_union_properly_eq_univ [DecidableEq Φ.Link] (C : Finset ι) :
    Φ.intermediateLinks C ∪ (Φ.properlyInternalLinks C ∪ Φ.properlyExternalLinks C) =
      Finset.univ := by
  ext ℓ
  have huniv : ℓ ∈ Φ.interiorLinks C ∪ Φ.exteriorLinks C := by
    rw [Φ.interiorLinks_union_exteriorLinks]
    exact Finset.mem_univ ℓ
  simp only [Finset.mem_union, mem_intermediateLinks_iff, mem_properlyInternalLinks_iff,
    mem_properlyExternalLinks_iff, Finset.mem_univ, iff_true] at huniv ⊢
  tauto

/-- The `C`-intermediate pack `Q_C` with ports given by `Φ.intermediateLinks C`. -/
@[expose] noncomputable def intermediatePack (C : Finset ι) : Pack where
  Port := {ℓ : Φ.Link // ℓ ∈ Φ.intermediateLinks C}
  lo q := Φ.linkLo q.1
  hi q := Φ.linkHi q.1
  lo_le_hi q := Φ.linkLo_le_linkHi q.1
  res q := Φ.linkRes q.1
  two_le_res q := Φ.two_le_linkRes q.1

/-- The `C`-interior diagram `Φ'_C : (i ∈ C) → Q_C` (`\label{def:efficient_factorization}`). -/
@[expose] noncomputable def interiorDiagram (C : Finset ι) :
    WiringDiagram (fun i : {i : ι // i ∈ C} ↦ inner i.1) (Φ.intermediatePack C) where
  Link := {ℓ : Φ.Link // ℓ ∈ Φ.interiorLinks C}
  mapInner i p := ⟨Φ.mapInner i.1 p, Φ.mem_interiorLinks_iff.mpr ⟨i.1, i.2, p, rfl⟩⟩
  mapOuter q := ⟨q.1, (Φ.mem_intermediateLinks_iff.mp q.2).1⟩
  surj_inner ℓ := by
    obtain ⟨i, hi, p, hp⟩ := Φ.mem_interiorLinks_iff.mp ℓ.2
    exact ⟨⟨⟨i, hi⟩, p⟩, Subtype.ext hp⟩
  linkLo ℓ := Φ.linkLo ℓ.1
  linkHi ℓ := Φ.linkHi ℓ.1
  linkRes ℓ := Φ.linkRes ℓ.1
  linkLo_inner i p := Φ.linkLo_inner i.1 p
  linkLo_outer _ := rfl
  linkHi_inner i p := Φ.linkHi_inner i.1 p
  linkHi_outer _ := rfl
  linkRes_inner i p := Φ.linkRes_inner i.1 p
  linkRes_outer _ := rfl

/-- The `C`-exterior diagram `Φ''_C : Q_C, (i ∉ C) → outer`
(`\label{def:efficient_factorization}`). -/
@[expose] noncomputable def exteriorDiagram (C : Finset ι) :
    WiringDiagram
      (fun j : Unit ⊕ {i : ι // i ∉ C} ↦ match j with
        | .inl () => Φ.intermediatePack C
        | .inr i => inner i.1)
      outer where
  Link := {ℓ : Φ.Link // ℓ ∈ Φ.exteriorLinks C}
  mapInner j := match j with
    | .inl () => fun q ↦ ⟨q.1, (Φ.mem_intermediateLinks_iff.mp q.2).2⟩
    | .inr i => fun p ↦ ⟨Φ.mapInner i.1 p, Φ.mem_exteriorLinks_iff.mpr (Or.inl ⟨i.1, i.2, p, rfl⟩)⟩
  mapOuter p := ⟨Φ.mapOuter p, Φ.mem_exteriorLinks_iff.mpr (Or.inr ⟨p, rfl⟩)⟩
  surj_inner ℓ := by
    rcases Φ.mem_exteriorLinks_iff.mp ℓ.2 with ⟨i, hi, p, hp⟩ | ⟨p, hp⟩
    · exact ⟨⟨.inr ⟨i, hi⟩, p⟩, Subtype.ext hp⟩
    · obtain ⟨⟨i, q⟩, hq⟩ := Φ.surj_inner ℓ.1
      by_cases hi : i ∈ C
      · have hQ : ℓ.1 ∈ Φ.intermediateLinks C :=
          Φ.mem_intermediateLinks_iff.mpr ⟨Φ.mem_interiorLinks_iff.mpr ⟨i, hi, q, hq⟩, ℓ.2⟩
        exact ⟨⟨.inl (), ⟨ℓ.1, hQ⟩⟩, rfl⟩
      · exact ⟨⟨.inr ⟨i, hi⟩, q⟩, Subtype.ext hq⟩
  linkLo ℓ := Φ.linkLo ℓ.1
  linkHi ℓ := Φ.linkHi ℓ.1
  linkRes ℓ := Φ.linkRes ℓ.1
  linkLo_inner j := match j with
    | .inl () => fun _ ↦ rfl
    | .inr i => fun p ↦ Φ.linkLo_inner i.1 p
  linkLo_outer p := Φ.linkLo_outer p
  linkHi_inner j := match j with
    | .inl () => fun _ ↦ rfl
    | .inr i => fun p ↦ Φ.linkHi_inner i.1 p
  linkHi_outer p := Φ.linkHi_outer p
  linkRes_inner j := match j with
    | .inl () => fun _ ↦ rfl
    | .inr i => fun p ↦ Φ.linkRes_inner i.1 p
  linkRes_outer p := Φ.linkRes_outer p

/-- Naive cost of the `C`-interior diagram equals `r^{Λ'_C}`. -/
theorem naiveCost_interiorDiagram (C : Finset ι) :
    (Φ.interiorDiagram C).naiveCost = Φ.linkCost (Φ.interiorLinks C) := by
  rw [naiveCost_def, linkCost_def, linkCost_def]
  refine Finset.prod_bij (fun ℓ _ ↦ ℓ.1) (fun ℓ _ ↦ ℓ.2) ?_ ?_ ?_
  · intro a _ b _ h
    exact Subtype.ext h
  · intro ℓ hℓ
    exact ⟨⟨ℓ, hℓ⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

/-- Naive cost of the `C`-exterior diagram equals `r^{Λ''_C}`. -/
theorem naiveCost_exteriorDiagram (C : Finset ι) :
    (Φ.exteriorDiagram C).naiveCost = Φ.linkCost (Φ.exteriorLinks C) := by
  rw [naiveCost_def, linkCost_def, linkCost_def]
  refine Finset.prod_bij (fun ℓ _ ↦ ℓ.1) (fun ℓ _ ↦ ℓ.2) ?_ ?_ ?_
  · intro a _ b _ h
    exact Subtype.ext h
  · intro ℓ hℓ
    exact ⟨⟨ℓ, hℓ⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

/-- Inner index type for each slot of the `C`-factorization graft. -/
@[expose] def factorSubIdx (C : Finset ι) : Unit ⊕ {i : ι // i ∉ C} → Type
  | .inl () => {i : ι // i ∈ C}
  | .inr _ => Unit

/-- Canonical finiteness instance for `factorSubIdx`. -/
scoped instance instFiniteFactorSubIdx (C : Finset ι) (j : Unit ⊕ {i : ι // i ∉ C}) :
    Finite (factorSubIdx C j) :=
  match j with
  | .inl () => inferInstanceAs (Finite {i : ι // i ∈ C})
  | .inr _ => inferInstanceAs (Finite Unit)

/-- Inner pack family for each slot of the `C`-factorization graft. -/
@[expose] def factorSubPack (inner : ι → Pack) (C : Finset ι) :
    ∀ j : Unit ⊕ {i : ι // i ∉ C}, factorSubIdx C j → Pack
  | .inl (), i => inner i.1
  | .inr i, () => inner i.1

/-- Subdiagram family plugged into `Φ.exteriorDiagram C` in the `C`-factorization graft. -/
@[expose] noncomputable def factorSubDiagram (C : Finset ι) :
    ∀ j : Unit ⊕ {i : ι // i ∉ C},
      WiringDiagram (factorSubPack inner C j)
        (match j with | .inl () => Φ.intermediatePack C | .inr i => inner i.1)
  | .inl () => Φ.interiorDiagram C
  | .inr i => idDiagram (inner i.1)

private noncomputable def factorLinkToPhi (C : Finset ι) :
    (Φ.exteriorDiagram C).Link ⊕
      (Σ j : Unit ⊕ {i : ι // i ∉ C}, (Φ.factorSubDiagram C j).Link) → Φ.Link
  | .inl ℓ => ℓ.1
  | .inr ⟨.inl (), ℓ⟩ => ℓ.1
  | .inr ⟨.inr i, p⟩ => Φ.mapInner i.1 p

private theorem factorLinkToPhi_eqv (C : Finset ι)
    {a b : (Φ.exteriorDiagram C).Link ⊕
      (Σ j : Unit ⊕ {i : ι // i ∉ C}, (Φ.factorSubDiagram C j).Link)}
    (h : (graftSetoid (Φ.exteriorDiagram C) (Φ.factorSubDiagram C)).r a b) :
    factorLinkToPhi Φ C a = factorLinkToPhi Φ C b := by
  induction h with
  | rel _ _ hstep =>
    cases hstep with
    | attach j q =>
      rcases j with u | i
      · cases u
        rfl
      · rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private noncomputable def factorLinkInv [DecidableEq Φ.Link] (C : Finset ι) (ℓ : Φ.Link) :
    ((Φ.exteriorDiagram C).graft (Φ.factorSubDiagram C)).Link :=
  if h : ℓ ∈ Φ.exteriorLinks C then
    Quotient.mk _ (Sum.inl ⟨ℓ, h⟩)
  else
    have hInt : ℓ ∈ Φ.interiorLinks C := by
      have hu : ℓ ∈ Φ.interiorLinks C ∪ Φ.exteriorLinks C := by
        rw [Φ.interiorLinks_union_exteriorLinks]
        exact Finset.mem_univ ℓ
      exact (Finset.mem_union.mp hu).resolve_right h
    Quotient.mk _ (Sum.inr ⟨.inl (), ⟨ℓ, hInt⟩⟩)

private theorem factorLinkInv_of_mem [DecidableEq Φ.Link] (C : Finset ι) {ℓ : Φ.Link}
    (h : ℓ ∈ Φ.exteriorLinks C) :
    factorLinkInv Φ C ℓ = Quotient.mk _ (Sum.inl ⟨ℓ, h⟩) := by
  simp [factorLinkInv, h]
  rfl

private theorem factorLinkInv_of_notMem [DecidableEq Φ.Link] (C : Finset ι) {ℓ : Φ.Link}
    (h : ℓ ∉ Φ.exteriorLinks C) (hInt : ℓ ∈ Φ.interiorLinks C) :
    factorLinkInv Φ C ℓ = Quotient.mk _ (Sum.inr ⟨.inl (), ⟨ℓ, hInt⟩⟩) := by
  simp [factorLinkInv, h]
  rfl

private noncomputable def factorLinkEquiv [DecidableEq Φ.Link] (C : Finset ι) :
    ((Φ.exteriorDiagram C).graft (Φ.factorSubDiagram C)).Link ≃ Φ.Link where
  toFun := Quotient.lift (factorLinkToPhi Φ C) (fun _ _ h ↦ factorLinkToPhi_eqv Φ C h)
  invFun := factorLinkInv Φ C
  left_inv c := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    rcases x with ⟨ℓ, hℓ⟩ | ⟨u | i, d⟩
    · change factorLinkInv Φ C ℓ = _
      exact factorLinkInv_of_mem Φ C hℓ
    · cases u
      change factorLinkInv Φ C d.1 = _
      by_cases hExt : d.1 ∈ Φ.exteriorLinks C
      · rw [factorLinkInv_of_mem Φ C hExt]
        have hQ : d.1 ∈ Φ.intermediateLinks C :=
          Φ.mem_intermediateLinks_iff.mpr ⟨d.2, hExt⟩
        let q : (Φ.intermediatePack C).Port := ⟨d.1, hQ⟩
        exact Quotient.sound
          (Relation.EqvGen.rel _ _
            (GraftStep.attach (Φ := Φ.exteriorDiagram C) (Ψ := Φ.factorSubDiagram C)
              (Sum.inl ()) q))
      · exact factorLinkInv_of_notMem Φ C hExt d.2
    · have hExt : Φ.mapInner i.1 d ∈ Φ.exteriorLinks C :=
        Φ.mem_exteriorLinks_iff.mpr (Or.inl ⟨i.1, i.2, d, rfl⟩)
      change factorLinkInv Φ C (Φ.mapInner i.1 d) = _
      rw [factorLinkInv_of_mem Φ C hExt]
      let q : (inner i.1).Port := d
      exact Quotient.sound
        (Relation.EqvGen.rel _ _
          (GraftStep.attach (Φ := Φ.exteriorDiagram C) (Ψ := Φ.factorSubDiagram C)
            (Sum.inr i) q))
  right_inv ℓ := by
    by_cases hExt : ℓ ∈ Φ.exteriorLinks C
    · change Quotient.lift (factorLinkToPhi Φ C) _ (factorLinkInv Φ C ℓ) = ℓ
      rw [factorLinkInv_of_mem Φ C hExt]
      rfl
    · have hInt : ℓ ∈ Φ.interiorLinks C := by
        have hu : ℓ ∈ Φ.interiorLinks C ∪ Φ.exteriorLinks C := by
          rw [Φ.interiorLinks_union_exteriorLinks]
          exact Finset.mem_univ ℓ
        exact (Finset.mem_union.mp hu).resolve_right hExt
      change Quotient.lift (factorLinkToPhi Φ C) _ (factorLinkInv Φ C ℓ) = ℓ
      rw [factorLinkInv_of_notMem Φ C hExt hInt]
      rfl

private theorem factorLinkEquiv_linkRes [DecidableEq Φ.Link] (C : Finset ι)
    (c : ((Φ.exteriorDiagram C).graft (Φ.factorSubDiagram C)).Link) :
    ((Φ.exteriorDiagram C).graft (Φ.factorSubDiagram C)).linkRes c =
      Φ.linkRes (factorLinkEquiv Φ C c) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  rcases x with ℓ | ⟨u | i, d⟩
  · rfl
  · cases u
    rfl
  · exact (Φ.linkRes_inner i.1 d).symm

private noncomputable def factorEntrEquiv [DecidableEq Φ.Link] (C : Finset ι) :
    ((Φ.exteriorDiagram C).graft (Φ.factorSubDiagram C)).linkPack.Entr ≃ Φ.linkPack.Entr where
  toFun e ℓ :=
    Fin.cast (factorLinkEquiv_linkRes Φ C ((factorLinkEquiv Φ C).symm ℓ))
      (e ((factorLinkEquiv Φ C).symm ℓ)) |>.cast
      (congrArg Φ.linkRes ((factorLinkEquiv Φ C).apply_symm_apply ℓ))
  invFun e c :=
    Fin.cast (factorLinkEquiv_linkRes Φ C c).symm (e (factorLinkEquiv Φ C c))
  left_inv e := by
    funext c
    apply Fin.ext
    exact congrArg (fun x ↦ (e x).val) ((factorLinkEquiv Φ C).symm_apply_apply c)
  right_inv e := by
    funext ℓ
    apply Fin.ext
    exact congrArg (fun x ↦ (e x).val) ((factorLinkEquiv Φ C).apply_symm_apply ℓ)

private theorem factorEntrEquiv_symm_apply_val [DecidableEq Φ.Link] (C : Finset ι)
    (e : Φ.linkPack.Entr)
    (c : ((Φ.exteriorDiagram C).graft (Φ.factorSubDiagram C)).linkPack.Port) :
    ((factorEntrEquiv Φ C).symm e c).val = (e (factorLinkEquiv Φ C c)).val :=
  rfl

/-- Operadic factorization identity via `graft` (`\label{def:efficient_factorization}`, Footnote 5).
-/
theorem arrayMul_factorization_graft {β : Type} [CommSemiring β]
    (C : Finset ι) (A : ∀ i : ι, (inner i).Arr β) :
    ((Φ.exteriorDiagram C).graft (Φ.factorSubDiagram C)).arrayMul
        (fun p ↦ match p with
          | ⟨.inl (), i⟩ => A i.1
          | ⟨.inr i, ()⟩ => A i.1) =
      Φ.arrayMul A := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype ((j : Unit ⊕ {i : ι // i ∉ C}) × factorSubIdx C j) := Fintype.ofFinite _
  let G := (Φ.exteriorDiagram C).graft (Φ.factorSubDiagram C)
  let B : ∀ p : Σ j : Unit ⊕ {i : ι // i ∉ C}, factorSubIdx C j,
      (factorSubPack inner C p.1 p.2).Arr β :=
    fun p ↦ match p with
      | ⟨.inl (), i⟩ => A i.1
      | ⟨.inr i, ()⟩ => A i.1
  let eIdx : (Σ j : Unit ⊕ {i : ι // i ∉ C}, factorSubIdx C j) ≃ ι :=
    { toFun := fun p ↦ match p with | ⟨.inl (), i⟩ => i.1 | ⟨.inr i, ()⟩ => i.1
      invFun := fun i ↦ if hi : i ∈ C then ⟨.inl (), ⟨i, hi⟩⟩ else ⟨.inr ⟨i, hi⟩, ()⟩
      left_inv := by
        rintro ⟨u | i, x⟩
        · cases u
          dsimp [factorSubIdx] at x
          rcases x with ⟨k, hk⟩
          simp [hk]
        · cases x
          simp [i.2]
      right_inv := fun i ↦ by by_cases hi : i ∈ C <;> simp [hi] }
  funext e'
  change G.arrayMul B e' = Φ.arrayMul A e'
  rw [G.arrayMul_apply, Φ.arrayMul_apply]
  refine Finset.sum_bij (fun e _ ↦ factorEntrEquiv Φ C e) ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    funext q
    apply Fin.ext
    have hq := congrArg (fun f ↦ (f q).val) he.2
    exact (congrArg (fun c ↦ (e c).val)
      ((factorLinkEquiv Φ C).symm_apply_eq.mpr rfl)).trans hq
  · intro e₁ _ e₂ _ h
    exact (factorEntrEquiv Φ C).injective h
  · intro e₀ he₀
    rw [Finset.mem_filter] at he₀
    refine ⟨(factorEntrEquiv Φ C).symm e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (factorEntrEquiv Φ C).apply_symm_apply e₀⟩
    funext q
    apply Fin.ext
    have hq := congrArg (fun f ↦ (f q).val) he₀.2
    exact (factorEntrEquiv_symm_apply_val Φ C e₀ _).trans hq
  · intro e _
    refine Finset.prod_bij (fun p _ ↦ eIdx p) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ _ p₂ _ h ↦ eIdx.injective h)
      (fun i _ ↦ ⟨eIdx.symm i, Finset.mem_univ _, eIdx.apply_symm_apply i⟩)
      fun p _ ↦ ?_
    rcases p with ⟨u | i, x⟩
    · cases u
      dsimp [B, eIdx]
      congr 1
      funext q
      apply Fin.ext
      exact congrArg (fun c ↦ (e c).val)
        ((factorLinkEquiv Φ C).symm_apply_eq.mpr rfl).symm
    · cases x
      dsimp [B, eIdx]
      congr 1
      funext q
      apply Fin.ext
      exact congrArg (fun c ↦ (e c).val)
        ((factorLinkEquiv Φ C).symm_apply_eq.mpr rfl).symm

/-- Direct two-stage `arrayMul` factorization identity across `interiorDiagram` and
`exteriorDiagram` (`\label{def:efficient_factorization}`). -/
theorem arrayMul_factorization {β : Type} [CommSemiring β]
    (C : Finset ι) (A : ∀ i : ι, (inner i).Arr β) :
    (Φ.exteriorDiagram C).arrayMul
        (fun j ↦ match j with
          | .inl () => (Φ.interiorDiagram C).arrayMul (fun i ↦ A i.1)
          | .inr i => A i.1) =
      Φ.arrayMul A := by
  have h1 := Φ.arrayMul_factorization_graft C A
  rw [arrayMul_graft] at h1
  refine Eq.trans ?_ h1
  congr 1
  funext j
  rcases j with _ | i
  · rfl
  · exact (arrayMul_idDiagram (inner i.1) (A i.1)).symm

end ClusterFactorization

section Speedup

variable {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
variable (Φ : WiringDiagram inner outer)

/-- A cluster `C` is *trivial* if `Λ'_C = Q_C` or `Λ''_C = Q_C`
(`\label{def:properly_internal_external}`). -/
def IsTrivialCluster (C : Finset ι) : Prop :=
  Φ.interiorLinks C = Φ.intermediateLinks C ∨ Φ.exteriorLinks C = Φ.intermediateLinks C

/-- A cluster `C` is *nontrivial* if neither `Λ'_C = Q_C` nor `Λ''_C = Q_C` holds. -/
def IsNontrivialCluster (C : Finset ι) : Prop :=
  ¬ Φ.IsTrivialCluster C

theorem isTrivialCluster_def (C : Finset ι) :
    Φ.IsTrivialCluster C ↔
      Φ.interiorLinks C = Φ.intermediateLinks C ∨ Φ.exteriorLinks C = Φ.intermediateLinks C := by
  unfold IsTrivialCluster
  rfl

theorem isNontrivialCluster_def (C : Finset ι) :
    Φ.IsNontrivialCluster C ↔ ¬ Φ.IsTrivialCluster C := by
  unfold IsNontrivialCluster
  rfl

/-- `C` is trivial if and only if either `L' = ∅` or `L'' = ∅`
(`\label{def:properly_internal_external}`). -/
theorem isTrivialCluster_iff_empty (C : Finset ι) :
    Φ.IsTrivialCluster C ↔
      Φ.properlyInternalLinks C = ∅ ∨ Φ.properlyExternalLinks C = ∅ := by
  classical
  rw [isTrivialCluster_def]
  have h1 : Φ.interiorLinks C = Φ.intermediateLinks C ↔ Φ.properlyInternalLinks C = ∅ := by
    rw [properlyInternalLinks_def, Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ h.le, fun h ↦ Finset.Subset.antisymm h Finset.inter_subset_left⟩
  have h2 : Φ.exteriorLinks C = Φ.intermediateLinks C ↔ Φ.properlyExternalLinks C = ∅ := by
    rw [properlyExternalLinks_def, Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ h.le, fun h ↦ Finset.Subset.antisymm h Finset.inter_subset_right⟩
  exact or_congr h1 h2

/-- `C` is nontrivial if and only if both `L'` and `L''` are nonempty. -/
theorem isNontrivialCluster_iff_nonempty (C : Finset ι) :
    Φ.IsNontrivialCluster C ↔
      (Φ.properlyInternalLinks C).Nonempty ∧ (Φ.properlyExternalLinks C).Nonempty := by
  rw [isNontrivialCluster_def, isTrivialCluster_iff_empty]
  simp only [not_or, Finset.nonempty_iff_ne_empty]

/-- Exact factorization of the naive cost savings `\eqref{eqn:difference}` in `ℤ`. -/
theorem naiveCost_sub_factorization [DecidableEq Φ.Link] (C : Finset ι) :
    (Φ.naiveCost : ℤ) -
        ((Φ.interiorDiagram C).naiveCost + (Φ.exteriorDiagram C).naiveCost : ℤ) =
      (Φ.linkCost (Φ.intermediateLinks C) : ℤ) *
        ((Φ.linkCost (Φ.properlyInternalLinks C ∪ Φ.properlyExternalLinks C) : ℤ) -
          ((Φ.linkCost (Φ.properlyInternalLinks C) : ℤ) +
            (Φ.linkCost (Φ.properlyExternalLinks C) : ℤ))) := by
  have hΦ : Φ.naiveCost =
      Φ.linkCost (Φ.intermediateLinks C) *
        Φ.linkCost (Φ.properlyInternalLinks C ∪ Φ.properlyExternalLinks C) := by
    rw [naiveCost_def, ← Φ.intermediate_union_properly_eq_univ C]
    exact Φ.linkCost_union_disjoint (Φ.disjoint_intermediate_properly_union C)
  have hInt : (Φ.interiorDiagram C).naiveCost =
      Φ.linkCost (Φ.intermediateLinks C) * Φ.linkCost (Φ.properlyInternalLinks C) := by
    rw [Φ.naiveCost_interiorDiagram C, ← Φ.properlyInternal_union_intermediate C,
      Φ.linkCost_union_disjoint (Φ.disjoint_intermediate_properlyInternal C).symm, mul_comm]
  have hExt : (Φ.exteriorDiagram C).naiveCost =
      Φ.linkCost (Φ.intermediateLinks C) * Φ.linkCost (Φ.properlyExternalLinks C) := by
    rw [Φ.naiveCost_exteriorDiagram C, ← Φ.properlyExternal_union_intermediate C,
      Φ.linkCost_union_disjoint (Φ.disjoint_intermediate_properlyExternal C).symm, mul_comm]
  rw [hΦ, hInt, hExt]
  push_cast
  ring

/-- Natural-number speedup inequality for a nontrivial cluster: `r^{L'} + r^{L''} ≤ r^{L' + L''}`.
-/
theorem speedup_nat [DecidableEq Φ.Link] {C : Finset ι} (hC : Φ.IsNontrivialCluster C) :
    Φ.linkCost (Φ.properlyInternalLinks C) + Φ.linkCost (Φ.properlyExternalLinks C) ≤
      Φ.linkCost (Φ.properlyInternalLinks C ∪ Φ.properlyExternalLinks C) := by
  obtain ⟨hL', hL''⟩ := (Φ.isNontrivialCluster_iff_nonempty C).mp hC
  have ha : 2 ≤ Φ.linkCost (Φ.properlyInternalLinks C) := Φ.two_le_linkCost_of_nonempty hL'
  have hb : 2 ≤ Φ.linkCost (Φ.properlyExternalLinks C) := Φ.two_le_linkCost_of_nonempty hL''
  rw [Φ.linkCost_union_disjoint (Φ.disjoint_properlyInternal_properlyExternal C)]
  nlinarith

/-- Proposition `\label{prop:speedup}` (`\eqref{eqn:difference}`): for any nontrivial cluster `C`,
the factored cost difference `r^Q (r^{L' + L''} - (r^{L'} + r^{L''}))` is nonnegative. -/
theorem speedup_int [DecidableEq Φ.Link] {C : Finset ι} (hC : Φ.IsNontrivialCluster C) :
    0 ≤ (Φ.linkCost (Φ.intermediateLinks C) : ℤ) *
      ((Φ.linkCost (Φ.properlyInternalLinks C ∪ Φ.properlyExternalLinks C) : ℤ) -
        ((Φ.linkCost (Φ.properlyInternalLinks C) : ℤ) +
          (Φ.linkCost (Φ.properlyExternalLinks C) : ℤ))) := by
  have hnat := Φ.speedup_nat hC
  have hdiff :
      0 ≤ (Φ.linkCost (Φ.properlyInternalLinks C ∪ Φ.properlyExternalLinks C) : ℤ) -
        ((Φ.linkCost (Φ.properlyInternalLinks C) : ℤ) +
          (Φ.linkCost (Φ.properlyExternalLinks C) : ℤ)) := by
    omega
  exact mul_nonneg (Nat.cast_nonneg _) hdiff

/-- Total naive cost of `C`-factorization is at most the unclustered naive cost for any
nontrivial cluster `C`. -/
theorem naiveCost_factorization_le {C : Finset ι} (hC : Φ.IsNontrivialCluster C) :
    (Φ.interiorDiagram C).naiveCost + (Φ.exteriorDiagram C).naiveCost ≤ Φ.naiveCost := by
  classical
  have h0 := Φ.speedup_int hC
  rw [← Φ.naiveCost_sub_factorization C] at h0
  omega

/-- Exact characterization of strict speedup in `\eqref{eqn:difference}`:
strict positivity holds iff `2 < r^{L'}` or `2 < r^{L''}`. -/
theorem speedup_pos_iff [DecidableEq Φ.Link] {C : Finset ι} (hC : Φ.IsNontrivialCluster C) :
    0 < (Φ.linkCost (Φ.intermediateLinks C) : ℤ) *
        ((Φ.linkCost (Φ.properlyInternalLinks C ∪ Φ.properlyExternalLinks C) : ℤ) -
          ((Φ.linkCost (Φ.properlyInternalLinks C) : ℤ) +
            (Φ.linkCost (Φ.properlyExternalLinks C) : ℤ))) ↔
      2 < Φ.linkCost (Φ.properlyInternalLinks C) ∨
        2 < Φ.linkCost (Φ.properlyExternalLinks C) := by
  obtain ⟨hL', hL''⟩ := (Φ.isNontrivialCluster_iff_nonempty C).mp hC
  have ha : 2 ≤ Φ.linkCost (Φ.properlyInternalLinks C) := Φ.two_le_linkCost_of_nonempty hL'
  have hb : 2 ≤ Φ.linkCost (Φ.properlyExternalLinks C) := Φ.two_le_linkCost_of_nonempty hL''
  have hq : 0 < (Φ.linkCost (Φ.intermediateLinks C) : ℤ) :=
    Int.natCast_pos.mpr (Φ.linkCost_pos _)
  rw [Φ.linkCost_union_disjoint (Φ.disjoint_properlyInternal_properlyExternal C)]
  set a : ℕ := Φ.linkCost (Φ.properlyInternalLinks C)
  set b : ℕ := Φ.linkCost (Φ.properlyExternalLinks C)
  have hpos : 0 < ((a * b : ℕ) : ℤ) - ((a : ℤ) + (b : ℤ)) ↔ 2 < a ∨ 2 < b := by
    push_cast
    constructor
    · intro h
      by_contra hnot
      push Not at hnot
      have ha2 : a = 2 := le_antisymm hnot.1 ha
      have hb2 : b = 2 := le_antisymm hnot.2 hb
      rw [ha2, hb2] at h
      omega
    · rintro (ha3 | hb3) <;> nlinarith
  rw [← hpos]
  constructor
  · intro h
    exact pos_of_mul_pos_right h (le_of_lt hq)
  · intro h
    exact mul_pos hq h

end Speedup

end WiringDiagram

end Papers.arxiv_1609_00061
