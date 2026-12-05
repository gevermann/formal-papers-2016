# Guarded Cubical Type Theory: Path Equality for Guarded Recursion

Lean 4 formalization of *Guarded Cubical Type Theory: Path Equality for Guarded Recursion* (`arXiv:1606.05223`), proving all syntactic examples and propositions of Section 2, all semantic lemmas and fibrancy/univalence constructions of Section 3 over presheaves on $\mathcal{C} \times \omega$, and the complete presheaf model `presheafGcttCwF : GcttCwF` with non-degenerate witnesses under standard Lean axioms.

## Source & Attribution

- **Title**: *Guarded Cubical Type Theory: Path Equality for Guarded Recursion*
- **Author(s)**: Lars Birkedal, Aleš Bizjak, Ranald Clouston, Hans Bugge Grathwohl, Bas Spitters, Andrea Vezzosi
- **Copyright**: Copyright © 2016 Lars Birkedal, Aleš Bizjak, Ranald Clouston, Hans Bugge Grathwohl, Bas Spitters, Andrea Vezzosi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1606.05223 (`arXiv:1606.05223`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_1606_05223` and are exported via `Papers/arxiv_1606_05223.lean`:

- **Foundations & Site (`Cube × ω`)**:
  - `DeMorgan.lean` — De Morgan algebras, free De Morgan algebras `FreeDeMorgan`, finitary disjunction property, category of cubes `Cube`, and `cubeInterval`.
  - `Faces.lean` — Internal disjunctive De Morgan algebras, face lattice `𝔽`, and the Section 3.1 lemma (`facePresheafDistribLattice`, `eqOneToFaceHom`, `eqOneToFace_not_injective_in_general`).
  - `ProductSite.lean` — Product site `Cube × D`, pullback/pushforward adjunctions, interval exponentiation, and universal quantification over `𝕀` (`exists_forall_right_adjoint`).
- **Presheaf CwF & Kan Fibrancy**:
  - `PresheafCwF.lean` — Presheaf Category with Families over any base category (`PshCtx`, `PshTy`, `PshTm`, `sigmaTy`, `piTy`, `pathTy`, `natTy`, `intervalTy`, `faceTy`, `isTrueTy`).
  - `Fibrancy.lean` — Context paths `CtxPath`, partial lines `PartialLine`, Kan composition structures `CompStruct`, fibrant types `FibTy`, filling `fillVal`, and `sigmaCompStruct`.
  - `FibrancyFormers.lean` — Kan composition structures for `Path` (`pathCompStruct`), backward filling (`backFill`), and dependent products `Π` (`piCompStruct`).
- **Later Modality Semantics (Section 3.3)**:
  - `LaterSemantics.lean` — Site `CubeOmega := Cube × ℕ`, `omegaInterval`, `laterPsh`, semantic delayed substitutions `SemDelSubst`, `laterTy`, `nextTm`, Figures 4–5 rules, and `dfixTm`.
  - `LaterFibrancy.lean` — Section 3.3 results: `type_iso_pi_later_constant`, `later_pi_and_faces`, and `laterCompStruct` / `later_preserves_composition`.
- **Glueing, Fibrant Universe & Univalence (Section 3.2)**:
  - `Glueing.lean` — Strictification `strictifyTy`, pre-glueing `gluePrimeTy`, strictified `glueTy`, and cubical equivalences `IsEquivMap`.
  - `Universe.lean` — Hofmann–Streicher universe `hsUniverse`, fibrant universe `fibUniverse` (`𝒰^ω_f`), decoding `elFib`, and coding `codeFib` / `codeFibTy`.
  - `GlueFibrancySteps.lean`, `GlueFibrancyStep3.lean`, `GlueFibrancy.lean` — 3-step Kan composition for `Glue` (`glueCompStruct`).
  - `BackFillSteps.lean`, `BackFillEquiv.lean` — Identity equivalence (`idEquivMap`) and backward Kan transport equivalence (`backFillEquiv`).
  - `UniverseFibrancy.lean` — Kan composition for `𝒰^ω_f` (`fibUniverseCompStruct`, `fibUniverse_isFibrant`).
  - `UnglueEquiv.lean`, `Univalence.lean` — Equivalence proof for `unglue` (`unglueMap_isEquiv`), univalence of `𝒰^ω_f` (`fibUniverse_univalent`), `uaPath`, and `pathToEquiv_isEquiv`.
- **Syntactic Signature & Section 2 Theorems**:
  - `GcttCwF.lean` — Two-level algebraic signature `BaseCwF` and `GcttCwF` capturing Figures 1–6 (path types, delayed substitutions, later types, `dfix`, Russell-style `U`, `comp`, and face systems).
  - `GcttCubicalOps.lean` — Derived cubical operations (`transp`, `fill`, `transitivity`, `transp_inv_path`) in any `GcttCwF`.
  - `Examples.lean` — Function extensionality (`funext`), later extensionality (`laterExt`), canonical unfold lemma (`canonicalUnfoldPath`), unique guarded fixed points (`uniqueGuardedFix`), guarded recursive types (`recTy`), and Curry's guarded `Y` combinator (`yComb_is_fixed_point_combinator`, `yComb_path_eq_fix`).
  - `StreamBase.lean`, `Streams.lean` — Guarded streams (`gstream`, `hdStream`, `tlStream`, `consStream`), `zipWith`, and commutativity preservation (`zipWith_preserves_comm`).
- **Complete Presheaf Model Assembly & Witnesses**:
  - `PresheafModelBase.lean`, `PresheafModelSigma.lean`, `PresheafModelPi.lean`, `PresheafModelPath.lean`, `PresheafModelLater.lean` — Two-level fibrant codes, term constructors, and strict substitution laws for `Nat`, `U`, `Σ`, `Π`, `Path`, `▷`, `dfix`, faces, systems, and `comp`.
  - `PresheafModel.lean` — Assembled model `presheafGcttCwF : GcttCwF`, Section 2 instantiations in `presheafGcttCwF`, and unconditional non-degeneracy witnesses.

## Correspondence with the Source Paper

All line numbers refer to the compiled source `main.tex` (`arXiv:1606.05223`).

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1606_05223` | Module |
| :--- | :--- | :--- |
| §2.1 & Figure 1 (`fig:path-typing-rules`, L307–331): Path types, faces, systems, `comp` | `GcttCwF`, `GcttCwF.transp`, `GcttCwF.fill`, `GcttCwF.transitivity` | `GcttCwF.lean`, `GcttCubicalOps.lean` |
| §2.1 (L336): Function extensionality | `GcttCwF.funext`, `presheaf_funext` | `Examples.lean`, `PresheafModel.lean` |
| §2.2 & Figures 2–5 (`fig:del-substs`, `fig:typing-rules-later`, `fig:ty-eq-rules-later`, `fig:tm-eq-rules-later`, L443–542): Delayed substitutions & later rules | `GcttCwF` (`DelSub`, `later`, `next`, `later_weaken`, `later_exchange`, `later_beta`, `next_weaken`, `next_exchange`, `next_beta`, `next_eta`); semantic versions `laterTy_*`, `nextTm_*` | `GcttCwF.lean`, `LaterSemantics.lean`, `PresheafModelLater.lean` |
| §2.2 Example (`eq:later_ext`, L544–564): Extensionality for `▷` | `GcttCwF.laterExt`, `GcttCwF.laterExt0`, `presheaf_laterExt` | `Examples.lean`, `PresheafModel.lean` |
| §2.3 & Figure 6 (`fig:dfix`, L582–599): Delayed fixed points `dfix` & `fix` | `GcttCwF.dfix`, `GcttCwF.dfix_one`, `GcttCwF.fix`, `dfixTm`, `dfixTm_one` | `GcttCwF.lean`, `LaterSemantics.lean`, `PresheafModelLater.lean` |
| §2.3 Lemma (`prop:unfold-lemma`, L601–604): Canonical unfold lemma | `GcttCwF.canonicalUnfoldPath`, `presheaf_canonicalUnfoldPath` | `Examples.lean`, `PresheafModel.lean` |
| §2.3 Proposition (`prop:unique-fix`, L611–634): Unique guarded fixed points | `GcttCwF.uniqueGuardedFix`, `presheaf_uniqueGuardedFix` | `Examples.lean`, `PresheafModel.lean` |
| §2.4 (L636–684): Guarded streams & `zipWith` | `GcttCwF.gstream`, `GcttCwF.hdStream`, `GcttCwF.tlStream`, `GcttCwF.consStream`, `GcttCwF.zipWith`, `GcttCwF.zipWithUnfoldPath` | `StreamBase.lean`, `Streams.lean` |
| §2.4 Proposition (`prop:zipwith-preserves-comm`, L685–744): `zipWith` preserves commutativity | `GcttCwF.isCommTy`, `GcttCwF.zipWith_preserves_comm`, `presheaf_zipWith_preserves_comm`, `presheaf_zipWith_natAdd_comm` | `Streams.lean`, `PresheafModel.lean` |
| §2.4 Proposition (`prop:Y-is-fixed-point-combinator`, L762–770): Guarded Curry `Y` combinator & `Y ~ fix` | `GcttCwF.yComb`, `GcttCwF.yComb_is_fixed_point_combinator`, `GcttCwF.yComb_path_eq_fix`, `presheaf_yComb_is_fixed_point_combinator`, `presheaf_yComb_path_eq_fix` | `Examples.lean`, `PresheafModel.lean` |
| §3.1 Lemma (L828–834): `𝔽` is a lattice; `· = 1 : 𝕀 → 𝔽` is a lattice homomorphism and not injective in general | `InternalDeMorganAlgebra.facePresheafDistribLattice`, `InternalDeMorganAlgebra.facePresheafBoundedOrder`, `InternalDeMorganAlgebra.faceInclusionHom`, `InternalDeMorganAlgebra.eqOneToFaceHom`, `eqOneToFace_not_injective_in_general` | `Faces.lean` |
| §3.1 (L846–899): Presheaf CwF on `widehat(Cube × ω)`, Kan compositions for `Path`/`Π`/`Σ`/`Nat`, `∀_I` right adjoint | `productInterval_isDisjunctive`, `exists_forall_right_adjoint`, `sigmaCompStruct`, `pathCompStruct`, `piCompStruct`, `constCompStruct` | `ProductSite.lean`, `Fibrancy.lean`, `FibrancyFormers.lean` |
| §3.2 (L900–944): Strictified `Glue`, fibrant universe `𝒰^ω_f`, fibrancy & univalence | `glueTy`, `glueCompStruct`, `fibUniverse`, `fibUniverseCompStruct`, `fibUniverse_isFibrant`, `unglueMap_isEquiv`, `fibUniverse_univalent`, `uaPath`, `pathToEquiv_isEquiv` | `Glueing.lean`, `GlueFibrancy.lean`, `Universe.lean`, `UniverseFibrancy.lean`, `UnglueEquiv.lean`, `Univalence.lean` |
| §3.3 Lemma (`lem:type-iso-pi-later-constant`, L971–980): `▷[ξ] (Π x : A. B) ≅ Π x : A. ▷[ξ] B` | `type_iso_pi_later_constant` | `LaterFibrancy.lean` |
| §3.3 Corollary (`cor:later-pi-and-faces`, L982–988): `▷[ξ] (A^[φ]) ≅ (▷[ξ] A)^[φ]` | `later_pi_and_faces` | `LaterFibrancy.lean` |
| §3.3 Lemma (`lem:later-preserves-composition`, L990–1046): `▷[ξ]` preserves Kan compositions | `laterCompStruct`, `later_preserves_composition` | `LaterFibrancy.lean` |
| §3 Combined model & non-degeneracy witnesses | `presheafGcttCwF`, `presheaf_nat_nondegenerate`, `presheaf_gstream_nondegenerate`, `presheafNatAdd_one_two`, `presheaf_yComb_nat_witness`, `boolNot_ua_witness` | `PresheafModel.lean` |

## Formalization Notes

- **Two-level universe modeling**: `GcttCwF` indexes types by `ℓ : Bool` (`false` for small types in `U` and `true` for large types containing `U`), mirroring the paper's Russell-style universe `U` (`Type 0` codes inside the `Type 1` fibrant universe `𝒰^ω_f` of `presheafGcttCwF`).
- **Appendix A external file**: Appendix A (`main.tex:1134`) cites an external cubical prototype script (`zipWith_preserves_comm.ctt`) that is not bundled in the staged LaTeX source. The mathematical statement and proof of Proposition `prop:zipwith-preserves-comm` from Section 2.4 (`main.tex:685–744`) are formalized in full in `Streams.lean` and instantiated on internal commutative `Nat` addition (`presheafNatAdd`) in `PresheafModel.lean`.
