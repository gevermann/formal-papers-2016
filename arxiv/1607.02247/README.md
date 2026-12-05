# Note on Caranti's Method of Construction of Miller Groups (`arXiv:1607.02247v1`)

Formalization in Lean 4 with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`;
zero `sorry` or custom axioms) of:

- **Title**: *Note on Caranti's Method of Construction of Miller groups*
- **Authors**: Rahul Dattatraya Kitture, Manoj K. Yadav
- **Paper**: [arXiv:1607.02247v1](https://arxiv.org/abs/1607.02247)
- **Lean namespace**: `Papers.arxiv_1607_02247` (with subnamespace `ClassTwoExt`)
- **Module root**: `Papers.arxiv_1607_02247` (`Papers/arxiv_1607_02247/*.lean`)
- **Build**: `lake build Papers_arxiv_1607_02247`

## Source & Attribution

- **Title**: *Note on Caranti's Method of Construction of Miller groups*
- **Author(s)**: Rahul Dattatraya Kitture, Manoj K. Yadav
- **Source**: [https://arxiv.org/abs/1607.02247](https://arxiv.org/abs/1607.02247) (staged
  revision: [`arXiv:1607.02247v1`](https://arxiv.org/abs/1607.02247v1), 2016-07-08)
- **Copyright**: Dedicated to the public domain by the authors (2016) via CC0 1.0.
- **Source Paper License**: [CC0 1.0 Universal (CC0 1.0) Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is made available under CC0 1.0 without warranties of any kind (Section 4(b) of [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1607_02247/**/*.lean`) and accompanying formalization notes are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, constructions, and proofs were translated into Lean 4 declarations with machine-checked proofs, and statement/proof-step discrepancies identified during formalization are documented in [Formalization Notes](#formalization-notes). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Scope

All theoretical definitions, lemmas, structural claims, Theorems A–D, order lower bounds, explicit
special Miller $p$-group constructions ($H$, $H_1$, $H_2$), closed-form subgroup counts in Column 3
of the Section 5 table ($81, 625, 2401$ for $H_1$ and $324, 3750, 19208$ for $H_2$), and the
Section 5 open quotient questions are formalized unconditionally in Lean with standard Lean axioms.

- **Section 5 Table Column 4 computational search remarks (`main.tex:771–779`)**: alongside the
  formalized closed-form Column 3 counts, Column 4 records experimental GAP and Magma search counts
  of admissible subgroups $M$ with special Miller quotient $H_i / M$ (`76`, `616`, `2388` for $H_1$
  at $p = 3, 5, 7$, and `318`, `3740`, `19197` for $H_2$ at $p = 3, 5, 7$). Constructively in Lean,
  we build explicit admissible subgroups $\langle [a, b] \rangle$ proving unconditionally for every
  odd prime $p$ that $H_1 / \langle [a, b] \rangle$, $H_2 / \langle [a, b] \rangle$, and
  $H / \langle [a, b] \rangle$ are special Miller $p$-groups
  (`exists_quotient_isMillerGroup_minimumOrderH1`, `exists_quotient_isMillerGroup_minimumOrderH2`,
  `exists_quotient_isMillerGroup_counterexampleH`).
- **Section 5 open question**: `Papers.arxiv_1607_02247.MethodOneQuotientQuestion` and
  `Papers.arxiv_1607_02247.MethodTwoQuotientQuestion` are defined as `Prop` predicates, and the
  conditional constructions of non-special Miller $p$-groups from an affirmative answer are proved in
  Lean with standard Lean axioms under those explicit `Prop` hypotheses.

## Module Organization

### Supporting `PaperLib` Modules

- `PaperLib.GroupTheory.Automorphism.Central`: central automorphisms
  (`MulAut.centralAutSubgroup`), stability subgroups and Zassenhaus's lemma, Hopkins's theorem on
  Miller groups (`Group.IsMillerGroup`), and Bidwell–Curran–McCaughan automorphism factorization for
  finite direct products without common direct factors.
- `PaperLib.GroupTheory.SemidirectProduct.Amalgamated`: internal
  (`Subgroup.IsInternalAmalgamatedSemidirect`) and external (`Group.AmalgamatedSemidirect`)
  amalgamated semidirect products.
- `PaperLib.GroupTheory.PGroup.SpecialAutomorphism`: odd-prime $p$-th power homomorphisms,
  commutator rank bounds, explicit class-$2$ extensions over $\mathbb{F}_p$
  (`Group.ClassTwoZModExtension`), and Caranti's automorphism lifting characterization.

### Paper Modules (`Papers/arxiv_1607_02247/`)

All paper declarations live in `namespace Papers.arxiv_1607_02247`:

- `Preliminaries.lean`: Caranti's conditions `(I)`–`(II)` (`HasInjectivePowerMap`,
  `IsAdmissibleAmalgamSubgroup`, `IsMethodOneBase`, `IsMethodTwoBase`), external amalgamated
  compatibility helpers (`amalgamated_*`), and `ClassTwoExt` lifting/center/commutator APIs
  (`ClassTwoExt.liftOfPi`).
- `MethodStructure.lean`: Method 1 and Method 2 structural theorems
  (`methodOneQuotientMulEquiv`, `methodOne_structure`, `center_quotient_methodOne_eq_map`,
  `methodTwo_structure`).
- `CarantiTheorems.lean`: class-2 commutator bilinearity
  (`commutatorElement_mul_left_right_of_classTwo`), Caranti's automorphism lifting theorem with
  condition `(III)` and sharpness counterexample (`lemma3_1_*`), Claims 1–3, and internal/external
  forms of Theorem C (`theoremC`, `theoremC_external`) and Theorem D (`theoremD`,
  `theoremD_external`).
- `CounterexampleGroup.lean`: commutator-image helpers (`commImageSubgroup`, `ClassTwoExt.commVec`)
  and construction of the order-$p^{10}$ special Miller $p$-group $H$ (`CounterexampleH p`,
  Example 5.1 / Lemma 5.2) with admissible subgroups `commABSubgroup p` and `commADSubgroup p`.
- `CounterexampleTheorems.lean`: quotient $H / \langle [a, b] \rangle$ (`CounterexampleHAB p`),
  the non-inner central automorphism `counterexampleGamma p`, the cyclic action
  `counterexamplePsi p`, and both internal and external forms of Theorems A and B (`theoremA`,
  `theoremA_external`, `theoremB`, `theoremB_external`).
- `MinimumOrderGroups.lean`: lower bounds `4 ≤ Group.rank H`, `p ^ 9 ≤ Nat.card H` (Method 1), and
  `p ^ 10 ≤ Nat.card H` (Method 2), together with the order-$p^9$ special Miller $p$-group $H_1$
  (`MinimumOrderH1 p`, relations $R_1$) satisfying `(I)`–`(II)` and failing `(III)`.
- `MinimumOrderH2.lean`: construction and verification of the order-$p^{10}$ special Miller
  $p$-group $H_2$ (`MinimumOrderH2 p`, relations $R_2$) satisfying `(I)`–`(III)` together with the
  special Miller quotient $H_2 / \langle [a, b] \rangle$.
- `SectionFiveNotes.lean`: Section 5 order lower bounds on $H / [H, H]$ and $[H, H]$, exact closed
  form and $p = 3, 5, 7$ counts for Table Column 3, Section 5 open quotient questions
  (`MethodOneQuotientQuestion`, `MethodTwoQuotientQuestion`), unconditional quotient witnesses on
  $H_1, H_2, H$, and the witness `theoremD_proof_line520_counterexample`.

## Paper-to-Lean Correspondence

All paper identifiers below are in `namespace Papers.arxiv_1607_02247` unless prefixed with
`Group.` or `MulAut.`.

| Paper Reference (`arXiv:1607.02247v1`) | Lean Declaration(s) | Module(s) |
| :--- | :--- | :--- |
| Sec. 1 (`lines 118–131`), conditions (i)–(iii) | `HasInjectivePowerMap`, `IsAdmissibleAmalgamSubgroup`, `IsMethodOneBase`, `IsMethodTwoBase` | `Preliminaries` |
| Sec. 1 & 5, Theorem A (`lines 92–100, 657–716`) | `theoremA`, `theoremA_external`, `CounterexampleHAB`, `isMillerGroup_counterexampleHAB` | `CounterexampleTheorems` |
| Sec. 1 & 5, Theorem B (`lines 102–114, 719–753`) | `theoremB`, `theoremB_external`, `counterexampleGamma`, `counterexamplePsi` | `CounterexampleTheorems` |
| Sec. 1 & 4, Theorem C (`lines 121–124, 420–481`) | `methodOne_quotient_centralAutSubgroup_eq_top`, `methodOne_centralAutSubgroup_eq_top`, `methodOne_mulAut_le_stabilitySubgroup_commutator`, `theoremC`, `theoremC_external` | `CarantiTheorems` |
| Sec. 1 & 4, Theorem D (`lines 128–131, 485–528`) | `theoremD`, `theoremD_external`, `theoremD_proof_line520_counterexample` | `CarantiTheorems`, `SectionFiveNotes` |
| Sec. 2 (`lines 158–161`), class-2 bilinearity | `commutatorElement_mul_left_right_of_classTwo` | `CarantiTheorems` |
| Sec. 2 (`lines 178–189`), amalgamated products | `Subgroup.IsInternalAmalgamatedSemidirect`, `Group.AmalgamatedSemidirect`, `amalgamated_*` | `PaperLib`, `Preliminaries` |
| Sec. 2, Lemma 2.4 & Theorems 2.5–2.8 | `MulAut.stabilitySubgroup`, `Group.IsMillerGroup`, `MulAut.centralAutSubgroup_eq_innerAut_iff`, `MulAut.prodFstAut`, `MulAut.prodSndAut`, `MulAut.bijective_fst_inl_of_hasNoCommonDirectFactor`, `MulAut.bijective_snd_inr_of_hasNoCommonDirectFactor`, `MulAut.snd_inl_mem_center_of_hasNoCommonDirectFactor`, `MulAut.fst_inr_mem_center_of_hasNoCommonDirectFactor` | `PaperLib` |
| Sec. 3, Lemma 3.1 (`lines 311–320`) | `lemma3_1_exists_lifting`, `lemma3_1_centralAutSubgroup_eq_top_iff`, `lemma3_1_of_hasFreeCommutatorBasis`, `lemma3_1_counterexample_without_freeCommutatorBasis` | `CarantiTheorems` |
| Sec. 3 (`lines 334–408`), Method 1 & 2 structure | `methodOneQuotientMulEquiv`, `methodOne_structure`, `center_quotient_methodOne_eq_map`, `methodTwo_structure` | `MethodStructure` |
| Sec. 5 (`lines 537–540`), rank & order bounds | `IsMethodOneBase.four_le_rank`, `IsMethodOneBase.pow_nine_le_natCard`, `IsMethodTwoBase.pow_ten_le_natCard`, `IsMethodOneBase.pow_four_le_natCard_quotient_commutator`, `IsMethodOneBase.pow_five_le_natCard_commutator`, `IsMethodTwoBase.pow_six_le_natCard_commutator` | `MinimumOrderGroups`, `SectionFiveNotes` |
| Sec. 5, Example 5.1 & Lemma 5.2 (`lines 543–643`) | `CounterexampleH`, `commABSubgroup`, `commADSubgroup`, `isMillerGroup_counterexampleH`, `isMethodTwoBase_counterexampleH` | `CounterexampleGroup` |
| Sec. 5 (`lines 756–765`), groups $H_1$ & $H_2$ | `MinimumOrderH1`, `isMethodOneBase_minimumOrderH1`, `not_isMethodTwoBase_minimumOrderH1`, `MinimumOrderH2`, `isMethodTwoBase_minimumOrderH2` | `MinimumOrderGroups`, `MinimumOrderH2` |
| Sec. 5 Table Col. 3 (`lines 767–778`) | `card_admissibleAmalgamSubgroup_mul_sub_one`, `natCard_admissibleAmalgamSubgroup_minimumOrderH1_three_five_seven`, `natCard_admissibleAmalgamSubgroup_minimumOrderH2_three_five_seven` | `SectionFiveNotes` |
| Sec. 5 Table Col. 4 (`lines 771–779`) | GAP/Magma computational search remarks; constructive quotient witnesses proved: `exists_quotient_isMillerGroup_*` | `SectionFiveNotes` |
| Sec. 5 Question (`lines 783–792`) | `MethodOneQuotientQuestion`, `MethodTwoQuotientQuestion`, `.to_methodTwo`, `.exists_nonSpecial_isMillerGroup` | `SectionFiveNotes` |

## Formalization Notes

Formalization target: Rahul Dattatraya Kitture and Manoj K. Yadav, *Note on Caranti's Method of
Construction of Miller groups* (`arXiv:1607.02247v1`, `main.tex`).

---

### Formalization Note #1: Condition `(III)` in Lemma 3.1

1. **Source location**: `arXiv:1607.02247v1`, `main.tex:303–320` (Section 3, Lemma 3.1).
2. **Mathematical discrepancy**: Lemma 3.1 is stated for an arbitrary finite
   special $p$-group $H$ with presentation `(*)` (allowing nontrivial commutator
   relations `l = 1, ..., t`), defining $\hat{\alpha} \colon H' \to H'$ by
   $\hat{\alpha}([x, y]) = [\alpha(x H'), \alpha(y H')]$ for $\alpha \in \mathrm{Aut}(H / H')$
   and asserting that $\alpha$ is induced by an automorphism of $H$ if and only if
   $\hat{\alpha} \circ f = f \circ \alpha$. Without the free-commutator condition `(III)`
   (`IsSpecialPGroup.HasFreeCommutatorBasis p H`, meaning $|H'| = p^{\binom{n}{2}}$ where
   $n = \mathrm{rank}(H)$), $\hat{\alpha}$ need not be well-defined on $H'$, because distinct
   pairs modulo $H'$ can yield conflicting relations in $H'$. Moreover, even when $\alpha$ lifts
   to $\mathrm{Aut}(H)$, specifying $\hat{\alpha}$ in the unquantified form $\hat{\alpha}([x, y]) =
   [\alpha(x H'), \alpha(y H')]$ cannot be realized as a homomorphism $H' \to H'$ for arbitrary
   $\alpha \in \mathrm{Aut}(H / H')$ unless `HasFreeCommutatorBasis p H` holds (in Section 3,
   Caranti's Method 2 and Theorem D assume `(III)` explicitly, whereas Method 1 and Lemma 3.1 do
   not).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_1607_02247.lemma3_1_counterexample_without_freeCommutatorBasis` in
   [`Papers/arxiv_1607_02247/CarantiTheorems.lean`](Papers/arxiv_1607_02247/CarantiTheorems.lean) proves for every prime
   `p` that the order-$p^5$ central product $E$ of two copies of the Heisenberg group over
   $\mathbb{F}_p$ is a finite non-abelian special $p$-group failing `HasFreeCommutatorBasis p E`,
   and constructs an automorphism $\alpha \in \mathrm{Aut}(E / E')$ swapping one generator from
   each factor with a commuting generator so that no homomorphism
   $\hat{\alpha} \colon E' \to E'$ satisfies $\hat{\alpha}([x, y]) = [\alpha(x E'), \alpha(y E')]$
   (and $\alpha$ does not lift to $\mathrm{Aut}(E)$).
4. **Repaired Lean theorems**:
   - Existential characterization valid for every finite non-abelian special $p$-group $H$ (odd
     prime $p$): `Papers.arxiv_1607_02247.lemma3_1_exists_lifting` and
     `Papers.arxiv_1607_02247.lemma3_1_centralAutSubgroup_eq_top_iff` in
     [`Papers/arxiv_1607_02247/CarantiTheorems.lean`](Papers/arxiv_1607_02247/CarantiTheorems.lean) quantify over the
     existence of $\hat{\alpha} \in \mathrm{Aut}(H')$ compatible with both commutators and the
     $p$-th power map.
   - Canonical $\hat{\alpha}$ under condition `(III)`:
     `Papers.arxiv_1607_02247.existsUnique_commutatorAut_of_hasFreeCommutatorBasis` and
     `Papers.arxiv_1607_02247.lemma3_1_of_hasFreeCommutatorBasis` in
     [`Papers/arxiv_1607_02247/CarantiTheorems.lean`](Papers/arxiv_1607_02247/CarantiTheorems.lean).

---

### Formalization Note #2: Proof-Step Exponent Typo in Section 4 (`main.tex:520`)

1. **Source location**: `arXiv:1607.02247v1`, `main.tex:520` (Section 4, Proof of Theorem D).
2. **Mathematical discrepancy**: At line 490 of `main.tex`, the proof sets $z = w^{p^{m-1}}$ and
   $G_1 = H \langle z \rangle$ (with $o(w) = p^{m+1}$ and $m \ge 2$). Line 520 then writes
   $$Z(G_1) = \langle Z(H), z \rangle = \langle Z(H), w^{p^{m-2}} \rangle \le \langle Z(H), w^p \rangle = Z(G_2),$$
   replacing $w^{p^{m-1}}$ by $w^{p^{m-2}}$. For $m = 2$, $w^{p^{m-2}} = w$, which acts non-centrally
   on $H$ (by a non-inner central automorphism) and therefore does not belong to $Z(G_2)$. The
   intended element is $z = w^{p^{m-1}}$, which does satisfy $w^{p^{m-1}} \in \langle w^p \rangle \le
   Z(G_2)$ since $m \ge 2$, leaving Theorem D itself valid.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_1607_02247.theoremD_proof_line520_counterexample` in
   [`Papers/arxiv_1607_02247/SectionFiveNotes.lean`](Papers/arxiv_1607_02247/SectionFiveNotes.lean) constructs the concrete
   Theorem D instance at $p = 3$ and $m = 2$ on `CounterexampleH 3` amalgamated with
   $\mathbb{Z}/27\mathbb{Z}$ over `commABSubgroup 3` under `counterexamplePsi 3`, verifies all
   hypotheses of Theorem D, and proves both `w ^ (3 ^ (2 - 2)) ∉ Subgroup.center G₂` and
   `¬ (Z(H₂) ⊔ ⟨w ^ (3 ^ (2 - 2))⟩ ≤ Subgroup.center G₂)`, while `w ^ (3 ^ (2 - 1)) ∈
   Subgroup.center G₂` and `Z(H₂) ⊔ ⟨w ^ (3 ^ (2 - 1))⟩ ≤ Subgroup.center G₂`.
4. **Repaired Lean theorems**:
   `Papers.arxiv_1607_02247.theoremD` and `Papers.arxiv_1607_02247.theoremD_external` in
   [`Papers/arxiv_1607_02247/CarantiTheorems.lean`](Papers/arxiv_1607_02247/CarantiTheorems.lean) formalize Theorem D
   using the intended subgroup generated by $w^{p^{m-1}}$.
