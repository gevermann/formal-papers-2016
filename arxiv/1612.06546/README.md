# Quantum States Cannot Be Transmitted Efficiently Classically (`arXiv:1612.06546`)

Lean 4 (`v4.36.0`) formalization of Ashley Montanaro, *"Quantum states cannot be transmitted
efficiently classically"* (`arXiv:1612.06546`, source `commcomp-v7.tex`, updated 2019-06-27;
*Quantum* 3, 154 (2019)).

All definitions, intermediate lemmas, main lower bounds, quantum upper bounds, and appendices are
proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no additional axioms. Every declaration lives in `namespace Papers.arxiv_1612_06546` and
is re-exported from `Papers/arxiv_1612_06546.lean`.

## Main Results Formalized

| Source item (`commcomp-v7.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`thm:main`, L157–160, L330–357) | `dfs_comm_lower_bound`, `dfs_transcript_comm_lower_bound`, `dqs_comm_lower_bound` | `MainResults.lean` |
| Corollary 2 (`cor:query`, L178–181) | `rand_query_fourier_sampling_lower_bound`, `cslib_randomizedDecisionTree_fourier_sampling_lower_bound` | `MainResults.lean` |
| Corollary 3 (`cor:ddfs`, L214–217) | `ddfs_comm_lower_bound` | `MainResults.lean` |
| Section 1 quantum protocols (L111–224) | `dfs_quantum_exact`, `dfs_of_dqs`, `ddfs_quantum_pair_prob`, `ddfs_quantum_xor_dist` | `QuantumProtocols.lean` |
| Definition 1 (`dfn:xi`, L291–294) | `xiDist`, `xiRectProb` | `Defs.lean` |
| Lemma 4 (`lem:proto`, L304–311) | `proto_rectangle_characterization`, `proto_rectangle_characterization_transcript` | `CommunicationLemmas.lean` |
| Lemma 5 (`lem:prototoaccprob`, L313–321) | `dfs_to_two_outcome_accuracy`, `dfs_to_two_outcome_expectations`, `dfs_to_two_outcome_expectations_literal` | `CommunicationLemmas.lean` |
| Lemma 6 (`lem:tech`, L323–328) | `lem_tech` | `CubeAnticoncentration.lean` |
| Fact 7 (`claim:avgprob`, L392–395) | `xiDist_expect_sq_inner_div` | `XiFacts.lean` |
| Fact 8 (`fact:techbound`, L397–402) | `xiPaddedDist_inner_prob_le`, `xiPaddedSignedDist_le_uniform` | `XiFacts.lean` |
| Fact 9 (`claim:cosh`, L470–475) | `cosh_expect_ge_of_klDiv_lt`, `cosh_integral_ge_of_klDiv_lt` | `GaussianCosh.lean` |
| Theorem 10 (`thm:gaussian`, L479–484) | `gaussian_skewed_anticoncentration` | `GaussianAnticoncentration.lean` |
| Corollary 11 (`cor:cube`, L538–543) | `cube_skewed_anticoncentration` | `CubeAnticoncentration.lean` |
| Lemma 12 (`lem:randomproj`, L649–655) | `haar_acceptProb_law`, `bennett_randomproj_bound`, `lem_randomproj_repaired`, `lem_randomproj_three_tenths`, `lem_randomproj_literal_false` | `HaarProjection.lean` |
| Appendix A (`app:raz`, L640–711) | `razProtocol`, `raz_vector_in_subspace_upper_bound`, `raz_vector_in_subspace_sqrt` | `VectorInSubspace.lean` |
| Appendix B Proposition 13 (L719–721) | `det_query_fourier_sampling_lower_bound` | `DetQueryLowerBound.lean` |

Unconditional non-degenerate non-vacuity witnesses for every headline predicate (`SolvesDFS`,
`SolvesDQS`, `SolvesDDFS`, `SolvesFourierSampling`, `SolvesFourierSamplingDet`) are provided in
`MainResults.lean` (`exists_solvesDFS_nondegenerate`, `exists_solvesDQS_nondegenerate`,
`exists_solvesDDFS_nondegenerate`, `exists_solvesFourierSampling_nondegenerate`, and
`exists_solvesFourierSamplingDet_nondegenerate`).

## Module Structure

- `Papers/arxiv_1612_06546.lean`: Thin root module re-exporting all 12 submodules.
- `Papers/arxiv_1612_06546/Defs.lean`: Core definitions built on `Cslib.Communication.PublicCoin`,
  `Cslib.DecisionTree`, `Cslib.RandomizedDecisionTree`, `Cslib.BitString.fourierCoeff`,
  `Cslib.Quantum.POVM`, and `Mathlib` / `TauCeti` Gaussian measures.
- `Papers/arxiv_1612_06546/QuantumProtocols.lean`: Exact quantum upper bounds for DFS ($n$ qubits),
  DQS-to-DFS reduction, and DDFS ($0$ communication with $n$ shared Bell pairs).
- `Papers/arxiv_1612_06546/DetQueryLowerBound.lean`: Appendix B direct $\Omega(2^n)$ deterministic
  query lower bound for Fourier Sampling.
- `Papers/arxiv_1612_06546/XiFacts.lean`: Properties of $\xi_p^N$, binary entropy, Stirling bounds,
  and the padded-distribution uniformity estimates (Facts `claim:avgprob` and `fact:techbound`).
- `Papers/arxiv_1612_06546/CommunicationLemmas.lean`: Rectangle characterization (`lem:proto`) and
  reduction from DFS to two-outcome protocols (`lem:prototoaccprob`), including both the direct
  sign-symmetrized expectation bound and the literal form with the shared sign mask absorbed into
  the public coin.
- `Papers/arxiv_1612_06546/GaussianCosh.lean`: Pinsker/KL-divergence $\cosh$ lower bound
  (`claim:cosh`), correlated Gaussian density formulas, thin-shell concentration, and conditional
  KL chain rule.
- `Papers/arxiv_1612_06546/GaussianAnticoncentration.lean`: Gaussian skewed anticoncentration
  (`thm:gaussian`).
- `Papers/arxiv_1612_06546/CubeAnticoncentration.lean`: Reduction from the Boolean hypercube to
  Gaussian space via Grothendieck's orthant identity (`cor:cube` and `lem:tech`).
- `Papers/arxiv_1612_06546/MainResults.lean`: Main lower bounds (`thm:main`, DQS, `cor:query`,
  `cor:ddfs`) and non-degenerate witnesses.
- `Papers/arxiv_1612_06546/HaarProjection.lean`: Complex Haar sphere measure, exact
  $\mathrm{Beta}(r, N - r)$ projection law, Bennett et al. tail bound, refutation of the
  literal constant $1/3$ in `lem:randomproj`, and sharp repair.
- `Papers/arxiv_1612_06546/VectorInSubspaceHelpers.lean`: Dimension-doubling embedding, complement
  projective measurements, and orthogonal subspace projection domination helpers.
- `Papers/arxiv_1612_06546/VectorInSubspace.lean`: Appendix A $O(\sqrt{N})$ public-coin classical
  protocol for Vector in Subspace (Raz's protocol).

## Formalization Notes

1. **Constant in Lemma 12 (`lem:randomproj`, `commcomp-v7.tex:649-655`, `arXiv:1612.06546`)**:
   Lemma 12 (`lem:randomproj`) states that for a Haar-random unit vector $\ket{\psi} \in \mathbb{C}^N$,
   a rank-$r$ projective measurement $P$, and any $\delta \ge 0$,
   $\Pr[\bra{\psi}P\ket{\psi} \ge (1 + \delta) r / N] \le \exp(-r \min(\delta, \delta^2) / 3)$.
   In the underlying bound of Bennett et al. (2005), the exact exponent is
   $-r(\delta - \log(1 + \delta))$, which attains $-(1 - \log 2) r \approx -0.30685 r > -r / 3$
   at $\delta = 1$ (equivalently, the decay-rate magnitude $r(\delta - \log(1 + \delta))$ attains
   $(1 - \log 2) r \approx 0.30685 r < r / 3$). Consequently, the literal constant $1 / 3$ does not
   hold near $\delta = 1$ for large $r$ and $N$: the public theorem
   `Papers.arxiv_1612_06546.lem_randomproj_literal_false` constructs a concrete rank-$500$
   coordinate projector in $\mathbb{C}^{200000}$ at $\delta = 1$ for which
   $\Pr[\bra{\psi}P\ket{\psi} \ge 2 r / N] > \exp(-500 / 3)$ under standard Lean axioms.
   We formalize the exact Bennett et al. inequality (`bennett_randomproj_bound`), the sharp
   repaired constant $1 - \log 2 > 3 / 10$ (`lem_randomproj_repaired` and
   `lem_randomproj_three_tenths`), and complete the full Appendix A proof of Raz's $O(\sqrt{N})$
   Vector in Subspace upper bound (`raz_vector_in_subspace_upper_bound` and
   `raz_vector_in_subspace_sqrt`) using the sharp constant.

## Source & Attribution

- **Title**: *Quantum states cannot be transmitted efficiently classically*
- **Author(s)**: Ashley Montanaro
- **Copyright**: Copyright © 2016 Ashley Montanaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1612.06546 (`arXiv:1612.06546`); DOI: https://doi.org/10.22331/q-2019-06-28-154; Quantum 3, 154 (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
