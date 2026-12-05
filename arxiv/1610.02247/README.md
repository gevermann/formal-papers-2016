# Logic as a Distributive Law (`arXiv:1610.02247`)

Lean 4 (`v4.36.0`) formalization of Mike Stay and Lucius Gregory Meredith's *"Logic as a distributive law"* (`arXiv:1610.02247`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

## Source & Attribution

- **Title**: *Logic as a distributive law*
- **Author(s)**: Mike Stay, Lucius Gregory Meredith
- **Copyright**: Copyright © 2016 Mike Stay, Lucius Gregory Meredith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1610.02247 (`arXiv:1610.02247`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_1610_02247` and are exported through the umbrella module `Papers/arxiv_1610_02247.lean`. Upstream canonical structures from `Mathlib` and `Cslib` (`CategoryTheory.Monad`, `CategoryTheory.Bicategory`, `CategoryTheory.Monoidal.Free`, `MonCat.adj`, `BoolAlg`, `OrderHom.gfp`, `Cslib.SKI`, `Cslib.SKI.Red`, `Cslib.SKI.MRed.diamond`) are reused directly.

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `DistributiveLaw.lean` | §§1, 3, 8 | Beck distributive laws, composite monads, monad coproducts, section-retraction theorem, non-vacuity via exception monads, retraction vs. fullness counterexample, `Mon ∘ 𝒫 ⇒ 𝒫 ∘ Mon`, positive-fragment natural interpretation |
| `LawvereMonoid.lean` | §3 | `FinSetSkel`, `SingleSortedLawvere`, `Th(Mon)` and equivalence `ThMonModel ≌ MonCat`, printed `Th(BoolAlg)` presentation counterexample (`Fin 3`) and complement-law repair |
| `FreeBoolAlgLogic.lean` | §3 | `FreeBoolAlg`, finite-support DNF completeness, `FreeBoolAlg.adj`, `freeBoolAlgMonad`, impossibility of `Mon ∘ FreeBoolAlg ⇒ FreeBoolAlg ∘ Mon`, `FormExpr` semantics, worked example, primality in `FreeMonoid X` and `ℕ`, naturality/subalgebra obstructions |
| `MonoidTwoTheory.lean` | §4 | `Th₂(Mon)` binary trees `MonTree`, directed normalization, unique normal forms, Mac Lane pentagon/triangle equations, coherence functor into `FreeMonoidalCategory`, proof-relevant `(e · ⊤)` and `((r ∘ l) ∨ y)` |
| `MultisortedLawvere.lean` | §§5–7 | `FinSetOver`, multisorted Lawvere 1- and 2-theories, `promoteTo2Theory`, `Th(GrpAct) ≌ BundledMulAction`, `Th(Digraph)`, `Th(SKI)` via `Cslib.SKI`, Church–Rosser normal-form uniqueness, distinct proof-relevant SKI paths |
| `ModalOperators.lean` | §9 | One-hole term context equivalence, generic two-hole context modalities (`contextModalPoint`, `contextModalExists`, `contextModalArrow`), `Th(SKIArr)` combinator realizability (`I`, `K`, `S`), join vs. arrow separation, confluence vs. non-termination |
| `RHOpi.lean` | §10 | Greatest fixed-point recursion (`OrderHom.gfp`), `Th(RHOpi)` syntax and `StructEq`, `CHIStep` vs. `ConsumableCHIStep`, contention/message-order nondeterminism & non-confluence, replication `!P`, Caires' rely-guarantee `u ▷ v`, namespaces, syntactic vs. behavioural liveness, firewall confinement |

## Main Formalized Results

| Source location (`main.tex`) | Formalized Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §§1, 8 (`main.tex:61-67, 488-492`) | `Papers.arxiv_1610_02247.BeckDistributiveLaw.compositeMonad`, `MonadCoproduct.sectionTrans_comp_interp`, `monadCoproduct_distLaw_nonempty`, `functor_surjective_of_section` | Composite monad `S ∘ T`, section-retraction identity `σ ≫ ⟦-⟧ = 𝟙 (S ∘ T)`, non-degenerate exception-monad witness, and global surjectivity |
| §8 (`main.tex:491`) | `Papers.arxiv_1610_02247.retraction_not_full`, `PosForm.posForm_dist_same_interp` | Separating a strict section `G ⋙ F = 𝟭 B` from functor fullness `F.Full` |
| §3 (`main.tex:237-282`) | `Papers.arxiv_1610_02247.thMon`, `thMon_assoc`, `thMon_left_unit`, `thMon_right_unit`, `thMonModelEquivMonCat`, `monMonadIsoAdj` | Single-sorted Lawvere theory `Th(Mon)` and category equivalence `ThMonModel.{u} ≌ MonCat.{u}` |
| §3 (`main.tex:290-307`) | `Papers.arxiv_1610_02247.deMorganThree_not_booleanAlgebra`, `booleanAlgebraOfPaperAxiomsCompl`, `FreeBoolAlg.adj`, `freeBoolAlgMonad` | Complement-law counterexample/repair for `Th(BoolAlg)` and free Boolean algebra monad |
| §3 (`main.tex:338-367`) | `Papers.arxiv_1610_02247.monPowersetDistLaw`, `PosForm.interpNatTrans`, `no_distributive_law_mon_freeBoolAlg`, `FormExpr.interp_worked_example`, `FormExpr.interp_prime_freeMonoid`, `FormExpr.interp_prime_nat`, `FormExpr.interp_not_natural_top`, `FormExpr.interp_not_natural_and`, `FormExpr.interp_not_natural_neg`, `FormExpr.interp_neg_mul_not_in_freeBoolAlg_range` | Positive Beck law `Mon ∘ 𝒫 ⇒ 𝒫 ∘ Mon`, impossibility for `Mon ∘ FreeBoolAlg`, worked example `((a ∨ (b · d)) · (c ∨ d))`, primality in `FreeMonoid X` and `(ℕ, *, 1)`, and naturality/subalgebra obstructions |
| §4 (`main.tex:371-406`) | `Papers.arxiv_1610_02247.MonTree.reduces_to_normalize`, `MonTree.unique_normal_form`, `MonTree.toFreeMonoidal_map_eq`, `MonTree.leftChildUnitSet_eq_pointwise`, `MonTree.exampleProof_or_sound` | Normalization and unique normal forms in `Th₂(Mon)`, Mac Lane coherence into `FreeMonoidalCategory`, and proof-relevant monoid-tree formulae |
| §§5–7 (`main.tex:410-467`) | `Papers.arxiv_1610_02247.promoteTo2Theory`, `grpActModelEquivMulAction`, `grpActModel_nonempty`, `digraphModel_nonempty`, `ski_church_rosser_unique_nf`, `ski_distinct_rewrite_paths` | Multisorted Lawvere 1-/2-theories, `Th(GrpAct)`, `Th(Digraph)`, and `Th(SKI)` normal-form uniqueness and distinct rewrite paths |
| §9 (`main.tex:502-552`) | `Papers.arxiv_1610_02247.oneHoleContextEquiv`, `contextModalArrow_variance`, `ski_I_mem_arrow`, `ski_K_mem_arrow`, `ski_S_mem_arrow`, `ski_existential_arrow_ne_universal`, `ski_confluent_possible_reaches_closed`, `ski_possible_ne_inevitable_termination` | One-hole context equivalence, context-parametric modalities, SKI combinator typing, join vs. arrow separation, and confluence vs. non-termination |
| §10 (`main.tex:553-631`) | `Papers.arxiv_1610_02247.rhopi_comm_nondecreasing`, `rhopi_consumable_comm_decreases`, `rhopi_comm_nondet_contention`, `rhopi_comm_nondet_msg_order`, `rhopi_not_confluent`, `rhopi_replication_step`, `mem_cairesRelyGuarantee`, `quotedNames_ssubset_allNames`, `structLivenessFormula_empty`, `behavLivenessFormula_nonempty`, `firewallFormula_nonempty`, `firewallFormula_confinement` | `Th(RHOpi)` operational semantics, non-confluence, replication `!P`, Caires' rely-guarantee, namespaces, syntactic vs. behavioural liveness, and firewall confinement |

## Formalization Notes

During formalization of `arXiv:1610.02247`, six subtle points in the preprint required clarification; in each case we formalize both the exact counterexample or separation theorem and the sharpened positive version under standard Lean axioms:

1. **Complement axioms in the printed `Th(BoolAlg)` presentation (`main.tex:298-303`)**:
   The printed equations for `Th(BoolAlg)` list associativity, commutativity, and unit laws for `∧` and `∨`, distributivity of `∧` over `∨`, involution of `¬`, and De Morgan's laws, but omit complement laws (`a ∧ ¬a = ⊥`, `a ∨ ¬a = ⊤`). `Papers.arxiv_1610_02247.deMorganThree_not_booleanAlgebra` shows that the 3-element De Morgan chain `Fin 3` satisfies every printed equation (`PaperBoolAlgAxioms`) without admitting a compatible `BooleanAlgebra` structure. `Papers.arxiv_1610_02247.booleanAlgebraOfPaperAxiomsCompl` proves that adjoining `a ∧ ¬a = ⊥` suffices to recover a full `BooleanAlgebra`.

2. **Distributive law `Mon ∘ FreeBoolAlg ⇒ FreeBoolAlg ∘ Mon`, naturality, and powerset semantics (`main.tex:338-360`)**:
   - `Papers.arxiv_1610_02247.no_distributive_law_mon_freeBoolAlg` proves that no Beck distributive law `δ : Mon ∘ FreeBoolAlg ⇒ FreeBoolAlg ∘ Mon` can simultaneously satisfy distributivity `(a ∨ b) · c = (a · c) ∨ (b · c)` and annihilation `⊤ · ⊥ = ⊥`.
   - On the covariant powerset monad `𝒫`, `Papers.arxiv_1610_02247.monPowersetDistLaw` gives a genuine Beck distributive law `Mon ∘ 𝒫 ⇒ 𝒫 ∘ Mon`, inducing a natural interpretation `PosForm.interpNatTrans` on the positive fragment (`⊥, ∨, e, ·`).
   - On full `FormExpr` (including `⊤, ∧, ¬`), pointwise interpretation `FormExpr.interp` satisfies all eight equations of `main.tex:353-360`, the worked example (`FormExpr.interp_worked_example`), and primality (`FormExpr.interp_prime_freeMonoid`, `FormExpr.interp_prime_nat`), while failing covariant naturality on `⊤`, `∧`, and `¬` (`FormExpr.interp_not_natural_top`, `FormExpr.interp_not_natural_and`, `FormExpr.interp_not_natural_neg`) and leaving the singleton-generated Boolean subalgebra (`FormExpr.interp_neg_mul_not_in_freeBoolAlg_range`).

3. **Printed orientation of the `Th₂(Mon)` associator (`main.tex:390` vs. `main.tex:371, 396-397`)**:
   Line 390 prints `a : · ∘ (S × ·) ⇒ · ∘ (· × S)`, opposite to the right-associating direction `((x · y) · z) ⇒ (x · (y · z))` used in the prose (`main.tex:371`) and required for the pentagon and triangle equations (`main.tex:396-397`). `MonoidTwoTheory.lean` adopts the right-associating orientation `((x · y) · z) ⭢ (x · (y · z))`, under which normalization, pentagon, triangle, and Mac Lane coherence hold.

4. **Section-retraction vs. fullness in Section 8 (`main.tex:491`)**:
   The Section 8 argument constructs a section `σ : S ∘ T ⇒ S + T` satisfying `σ ≫ ⟦-⟧ = 𝟙 (S ∘ T)` (`MonadCoproduct.sectionTrans_comp_interp`), which implies surjectivity on objects and global surjectivity on morphisms (`functor_surjective_of_section`) rather than functor fullness (`F.Full`). `Papers.arxiv_1610_02247.retraction_not_full` exhibits a 3-object counterexample `F : ThreeObj ⥤ ArrowObj` with a strict section `G ⋙ F = 𝟭 ArrowObj` that is not full.

5. **SKI arrow lifting and confluence vs. eventuality (`main.tex:504, 506, 510, 536-537`)**:
   - Applying the covariant join `μ = ⋃` (`main.tex:510, 536`) to `α(u ⇛ v) = { t | (t ⬝ u) ↠ v }` (`main.tex:537`) yields `skiArrowExists A B = { t | ∃ u ∈ A, ∃ v ∈ B, (t ⬝ u) ↠ v }`, whereas the prose (`main.tex:504`) describes the universal-input realizability arrow `skiArrow A B = { t | ∀ u ∈ A, ∃ v ∈ B, (t ⬝ u) ↠ v }`. `Papers.arxiv_1610_02247.ski_existential_arrow_ne_universal` separates the two on `A = {S, K}`, `B = {S}`, while `ski_I_mem_arrow`, `ski_K_mem_arrow`, and `ski_S_mem_arrow` verify standard combinator realizability under `skiArrow`.
   - Regarding `main.tex:506` (whether confluence identifies possibility and eventuality in SKI): `ski_confluent_possible_reaches_closed` proves via `Cslib.SKI.MRed.diamond` that every state reachable from `t` can still reach any reduction-closed target `B` reachable from `t`, whereas `ski_possible_ne_inevitable_termination` proves that `(K ⬝ I) ⬝ Ω` (with `Ω = ((S ⬝ I) ⬝ I) ⬝ ((S ⬝ I) ⬝ I)`) reduces in one step to the normal form `I` yet also admits an infinite reduction sequence never reaching `I`.

6. **RHOpi liveness fixed point and message-order typo (`main.tex:609, 620-622`)**:
   - On well-founded finite inductive syntax `RHOProc X`, structural decomposition without computational reduction yields an empty greatest fixed point for `μ X. recv(⊤, x ↦ X) | ⊤` (`Papers.arxiv_1610_02247.structLivenessFormula_empty`), since `recvDepth` strictly decreases on unfolding. Allowing computational reduction (`CHIStep`), `Papers.arxiv_1610_02247.behavLivenessFormula_nonempty` constructs a reflective self-replicating listener in `RHOProc X` unconditionally inhabiting `behavLivenessFormula X`.
   - In `main.tex:608-609`, for `send(x, P) | send(x, Q) | recv(x, R) | comm`, the prose writes "continuation `P` is invoked on `⌜R⌝` / `⌜Q⌝`" where the receiver continuation is `R` invoked on `⌜P⌝` and `⌜Q⌝`; `Papers.arxiv_1610_02247.rhopi_comm_nondet_msg_order` formalizes the intended communication reductions invoking `R`.
