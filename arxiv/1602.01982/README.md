# On the Capacity of the Half-Duplex MIMO Gaussian Diamond Channel

Lean 4 formalization of Antony V. Mampilly and Srikrishna Bhashyam, *"On the Capacity of the Half-Duplex MIMO Gaussian Diamond Channel"*, `arXiv:1602.01982v1` (2016).

## Formalization Notes

The following typographical discrepancies appear in the compiled LaTeX source (`antony-isit16.tex`) of Antony V. Mampilly and Srikrishna Bhashyam, *"On the Capacity of the Half-Duplex MIMO Gaussian Diamond Channel"*, `arXiv:1602.01982v1`:

1. **Switching threshold $\Gamma'$ (`antony-isit16.tex`, Section III.A, line 281)**:
   The threshold governing whether $R_{up}^1$ (Eq. (4), $\Gamma' \le 0$) or $R_{up}^2$ (Eq. (5), $\Gamma' > 0$) applies is printed as
   $$\Gamma' = C_{02}[C_{123} - C_{23}] - C_{01}[C_{123} - C_{23}],$$
   repeating $C_{23}$ in the second bracket instead of $C_{13}$ (compare [BagMotKha14, Eq. (37)] and the dual weights used in the proof of $R_{up}^1$ and $R_{up}^2$). With the repeated $C_{23}$, the inequality $C_{CS} \le R_{up}^1$ for $\Gamma' \le 0$ fails: in `errata_gammaPrimeLiteral_counterexample` (`Papers/arxiv_1602_01982/CapacityGap.lean`), the $1 \times 1$ channel $(H_{01}, H_{02}, H_{13}, H_{23}) = (5, 4, 4, 2)$ satisfies $\Delta > 0$ and $\Gamma'_{\mathrm{lit}} < 0$, yet $R_{up}^1 < C_{CS}$ while the corrected threshold $\Gamma' = C_{02}(C_{123} - C_{23}) - C_{01}(C_{123} - C_{13}) > 0$ selects $R_{up}^2 \ge C_{CS}$.

2. **Numerator signs in $R_{\mathrm{MAC\text{-}MDF}}^1$ and $R_{\mathrm{MAC\text{-}MDF}}^2$ (`antony-isit16.tex`, Section III.B, Eq. (11) at line 322 and unnumbered display at line 351)**:
   In Eq. (11) (line 322), the leading numerator term of $R_{\mathrm{MAC\text{-}MDF}}^1$ is printed as $C_{01}(C_{02} - C_{13})C'_{\mathrm{MAC}}$ instead of $C_{01}(C_{02} + C_{13})C'_{\mathrm{MAC}}$, and symmetrically in the unnumbered display at line 351 $R_{\mathrm{MAC\text{-}MDF}}^2$ is printed with $C_{02}(C_{01} - C_{23})C'_{\mathrm{MAC}}$ instead of $C_{02}(C_{01} + C_{23})C'_{\mathrm{MAC}}$. With the minus sign, the closed-form expression does not equal the linear-program objective $t_1 C_{01} + t_2 C_{02}$ at the schedule in Eq. (11) (lines 319–321) and can even be strictly negative when $\Delta > 0$: in `errata_R_macMdf1_literal_counterexample` (`Papers/arxiv_1602_01982/CapacityGap.lean`), the $1 \times 1$ channel $(H_{01}, H_{02}, H_{13}, H_{23}) = (4, 1, 8, 0)$ satisfies $\Delta > 0$ and $t_1 C_{01} + t_2 C_{02} > 0$, whereas the literal printed expression is strictly negative. Using $C_{01}(C_{02} + C_{13})C'_{\mathrm{MAC}}$ (and symmetrically $C_{02}(C_{01} + C_{23})C'_{\mathrm{MAC}}$) restores exact agreement with the LP objective and yields the gap identities in Eqs. (12) and (13).

3. **Minor print typos in intermediate formulas (`antony-isit16.tex`, lines 225, 303, 319, 325)**:
   - Section II, line 225 prints $C_{13} = \frac{1}{2}\log\det(\mathbf{I} + \mathbf{H}_{13}\mathbf{K}_{13}\mathbf{H}_{23}^T)$ with $\mathbf{H}_{23}^T$ in place of $\mathbf{H}_{13}^T$.
   - Section III.B, line 303 prints $t_i \le 0$ instead of $t_i \ge 0$ in the nonnegativity constraint of the pre-elimination linear program (corrected in Eq. (10), line 314).
   - Section III.B, Eq. (11) (line 319) prints the first term of the numerator of $t_1$ as $C_{13}(C'_{\mathrm{MAC}} - C_{13})$ instead of $C_{13}(C'_{\mathrm{MAC}} - C'_{13})$, and line 325 omits a closing parenthesis in $C_{\mathrm{den}} = (C'_{\mathrm{MAC}} - C'_{13})(C_{01} + C_{13}) + C_{02}(C_{01} + C'_{13}) + (C'_{13} - C_{13})C_{23}$. At the chosen specialization $C'_{13} = C_{13}$, both forms coincide.

## Source & Attribution

- **Title**: *On the Capacity of the Half-Duplex MIMO Gaussian Diamond Channel*
- **Author(s)**: Antony V. Mampilly, Srikrishna Bhashyam
- **Copyright**: Copyright © 2016 Antony V. Mampilly, Srikrishna Bhashyam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1602.01982 (`arXiv:1602.01982v1`); arXiv cs.IT (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization establishes the main constant-gap capacity theorem of Mampilly and Bhashyam (`arXiv:1602.01982v1`) for the 2-relay half-duplex multiple-input multiple-output (MIMO) Gaussian diamond channel with $n$ antennas at each node ($\mathcal{S}, \mathcal{R}_1, \mathcal{R}_2, \mathcal{D}$) under unit transmit power constraints ($P_0 = P_1 = P_2 = 1$). Whenever the hop-product asymmetry parameter $\Delta = C_{01} C_{02} - C_{13} C_{23}$ is strictly positive, the multihopping decode-and-forward with multiple access (MDF-MAC) protocol—using one-step iterative waterfilling covariances $(\mathbf{K}_{13}, \mathbf{K}'_{23})$ when $\Gamma' \le 0$ and $(\mathbf{K}'_{13}, \mathbf{K}_{23})$ when $\Gamma' > 0$—achieves rates within $n \log_2(\sqrt{8} n)$ bits of the half-duplex cut-set capacity upper bound (`mdfMac_capacity_gap`, `mdfMac_capacity_gap_lt`).

All theorems in this formalization, including Fiedler's upper determinant inequality for sums of Hermitian matrices (`PaperLib.Analysis.Matrix.Fiedler`) and the one-step iterative waterfilling sum-rate convergence bound (`Csum_sub_Cmac1'_lt`, `Csum_sub_Cmac2'_lt`), are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv_1602_01982/Defs.lean`: Positive semidefinite spectraplex (`spectraplexOf`, `spectraplex`), point-to-point MIMO Gaussian rates in bits and nats (`mimoRateBits`, `mimoRateNats`), capacity and optimal covariance attainment (`mimoCapacity`, `optimalCov`), the 2-relay MIMO diamond channel (`DiamondChannel`), stacked hop matrices (`H012`, `H123`), link and cut capacities (`C01`–`C123`), hop-product parameter (`deltaParam`), half-duplex cut-set capacity (`cutSetCapacity`), MIMO MAC pentagons and sum capacity (`inMacPentagon`, `inMacCapacityRegion`, `Csum`), MDF-MAC achievable rate (`mdfMacRate`), and one-step iterative waterfilling covariances (`K23'`, `K13'`).
- `Papers/arxiv_1602_01982/RateBounds.lean`: Section III.A dual cut-set upper bounds (`R_up1`, `R_up2`, `cutSetUpperBound`, `cutSetCapacity_le_cutSetUpperBound`), Section III.B Fourier–Motzkin elimination (`fmElim_iff`), explicit closed-form time-sharing schedules and achievable rates (`R_macMdf1`, `R_macMdf2`, `R_macMdf1_le_mdfMacRate`, `R_macMdf2_le_mdfMacRate`), and exact gap identities and upper bounds (`kappaMac1_eq`, `kappaMac2_eq`, `kappaMac1_le`, `kappaMac2_le`).
- `Papers/arxiv_1602_01982/Waterfilling.lean`: Appendix Lemma 3 (`prop1Fun`, `prop1_le`, `prop1_tendsto_atTop`, `prop1_sSup`), Appendix Lemma 4 (`fiedler_det_add_le`, `fiedler_det_add_le_posSemidef`, proved via `PaperLib.Analysis.Matrix.Fiedler`), and the one-step iterative waterfilling sum-rate convergence bound (`Csum_sub_Cmac1'_lt`, `Csum_sub_Cmac2'_lt`).
- `Papers/arxiv_1602_01982/CapacityGap.lean`: Section III.C sum-rate gap bound (`C123_sub_Cmac1'_lt`, `C123_sub_Cmac2'_lt`, Lemma 1), Section III.D excess MAC cut bound (`deltaExcess_le`, Lemma 2), Section III.E main constant-gap theorem (`mdfMac_capacity_gap_lt`, `mdfMac_capacity_gap`, Theorem 1), a non-commuting $2 \times 2$ channel witness (`nonvacuous_diamond_fin_two`), and counterexamples to typographical discrepancies in `arXiv:1602.01982v1` (`errata_gammaPrimeLiteral_counterexample`, `errata_R_macMdf1_literal_counterexample`).
- `PaperLib/Analysis/Matrix/Fiedler.lean`: General, universe-polymorphic proof of Fiedler's upper determinant inequality (`Matrix.IsHermitian.det_add_le_prod_eigenvalues₀_add_rev`, `Matrix.PosSemidef.det_add_le_prod_eigenvalues₀_add_rev`) for Hermitian and positive semidefinite matrices over `ℝ` and `ℂ`.
