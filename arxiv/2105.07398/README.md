# On the Secrecy Rate of Downlink NOMA in Underlay Spectrum Sharing with Imperfect CSI

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, derivations, and theorems in Vaibhav Kumar, Mark F. Flanagan, Daniel Benevides da Costa, and Le-Nam Tran, *"On the Secrecy Rate of Downlink NOMA in Underlay Spectrum Sharing with Imperfect CSI"* (`arXiv:2105.07398v1`).

## Source & Attribution

- **Title**: *On the Secrecy Rate of Downlink NOMA in Underlay Spectrum Sharing with Imperfect CSI*
- **Author(s)**: Vaibhav Kumar, Mark F. Flanagan, Daniel Benevides da Costa, Le-Nam Tran
- **Copyright**: Copyright © 2021 Vaibhav Kumar, Mark F. Flanagan, Daniel Benevides da Costa, Le-Nam Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07398 (`arXiv:2105.07398v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, intermediate integral/distributional identity, and analytical theorem in `Invited.tex` (`arXiv:2105.07398v1`, Sections II–V and Appendices A–B) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering the full admissible parameter domain including both imperfect CSI ($\sigma_\epsilon^2 > 0$) and perfect CSI ($\sigma_\epsilon^2 = 0$), as well as both non-resonant ($B_{\boldsymbol{\eta}}^{-1} \neq I_{\mathrm{p}}\Omega$) and resonant ($B_{\boldsymbol{\eta}}^{-1} = I_{\mathrm{p}}\Omega$) regimes.
- Section V's numerical discussions of Figs. 2–5 and the one-dimensional numerical bisection search used to equalize $\bar{R}_{\mathrm{s}}$ and $\bar{R}_{\mathrm{s,OMA}}$ in those simulation curves are empirical numerical evaluations rather than theorem statements in the source; the exact analytical properties discussed in Section IV (asymptotic zero slope with respect to $I_{\mathrm{p}}$—both in instantaneous derivative and finite-difference/secant senses—and independence from the number and link quality of primary receivers as $I_{\mathrm{p}} \to \infty$) are proved in `MainTheorems.lean`, alongside explicit parameter witnesses on Section V's system parameters (`sectionIV_closed_form_witness`), the perfect-CSI limit $\sigma_\epsilon^2 = 0$ (`perfectCSI_closed_form_witness`), and the resonant locus (`resonant_locus_closed_form_witness`, `resonant_locus_formula_discrepancy_counterexample`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2105_07398/SystemModel.lean` | Link indexing (`LinkIndex M`), circularly symmetric complex Gaussian laws $\mathcal{CN}(0, v)$, channel estimation variances, instantaneous SINRs ($\gamma_{\mathrm{s}}, \gamma_{\mathrm{w}}, \gamma_{\mathrm{e,s}}, \gamma_{\mathrm{e,w}}$), ergodic secrecy rates ($\bar{R}_{\mathrm{s}}, \bar{R}_{\mathrm{w}}, \bar{R}_{\mathrm{sum}}, \bar{R}_{\mathrm{sum,OMA}}$), asymptotic $I_{\mathrm{p}} \to \infty$ rate convergence, and canonical product probability space |
| `Papers/arxiv_2105_07398/ExpIntegrals.lean` | Closed-form exponential-logarithmic integrals $\mathbb{J}_1$ and $\mathbb{J}_2$ (generic and resonant $B^{-1} = I_{\mathrm{p}}\Omega$ regimes), improper integral evaluations for all $\sigma_\epsilon^2 \ge 0$, resonant formula discrepancy (`expLogIntegralJ2Formula_ne_integral_of_resonant`), and $I_{\mathrm{p}} \to \infty$ vanishing of $\mathbb{J}_2$ and its $I_{\mathrm{p}}$-derivative |
| `Papers/arxiv_2105_07398/ChannelDistributions.lean` | Order-statistic and shifted-gain PDFs, CDFs, and CCDFs ($f_{\hat{g}_{\mathrm{s}}}, \mathcal{F}_{\hat{g}_{\mathrm{s}}}, f_{\hat{g}_{\mathrm{w}}}, \mathcal{F}_{\hat{g}_{\mathrm{w}}}, f_{\check{g}_{\mathrm{w}}}, \mathcal{F}_{\check{g}_{\mathrm{w}}}, f_{\hat{g}_{\mathrm{e}}}, \mathscr{F}_{\hat{g}_{\mathrm{e}}}, \mathscr{F}_{\check{g}_{\mathrm{e}}}$), primary maximum-gain PDF $f_{\tilde{g}_{\mathrm{p}}}$ via binary vectors $\Phi$, and joint independence laws |
| `Papers/arxiv_2105_07398/SecrecyIntegrals.lean` | 2D exponential-mixture secrecy expectation evaluations (`innerSecrecyConstIntegral`, `integral_log_sub_mul_const_eq`, `integral_log_sub_mul_transmitPower_eq`) |
| `Papers/arxiv_2105_07398/ClosedFormRates.lean` | Closed-form integral terms $\mathscr{I}_{\mathrm{s},1..4}$, $\mathscr{I}_{\mathrm{w},1..4}$, $\mathcal{I}_{\mathrm{s}}$, $\mathcal{I}_{\mathrm{w}}$, Theorem 1 (`strongUserESR_eq_closed`), Theorem 2 (`weakUserESR_eq_closed`), and closed-form NOMA ESSR (`nomaSumSecrecyRate_eq_closed`) |
| `Papers/arxiv_2105_07398/MainTheorems.lean` | Theorem 3 (`asympNomaSumSecrecyRate_eq_closed`, `tendsto_nomaSumSecrecyRate_atTop_closed`), zero asymptotic slope (`tendsto_deriv_nomaSumSecrecyRate_atTop`, `tendsto_nomaSumSecrecyRate_slope_zero`), primary-receiver independence (`asympNomaSumSecrecyRate_indep_PR`), OMA baseline nonnegativity, and Section V / perfect-CSI / resonant-locus witnesses |

## Theorem Correspondence

| Source Item (`Invited.tex`, `arXiv:2105.07398v1`) | Lean Declaration(s) |
| :--- | :--- |
| Section III SINRs & ESR definitions (Eqs. (1), (9), (15)) | `strongUserSINR`, `weakUserSINR`, `eaveStrongSINR`, `eaveWeakSINR`, `strongUserESR`, `weakUserESR`, `nomaSumSecrecyRate`, `omaStrongUserESR`, `omaWeakUserESR`, `omaSumSecrecyRate`, `omaSumSecrecyRate_nonneg` |
| Section III channel gain densities & primary max-gain PDF | `hasPDF_hatStrongGain`, `hasPDF_hatWeakGain`, `hasPDF_checkWeakGain`, `hasPDF_hatEaveGain`, `hasPDF_checkEaveGain`, `hasPDF_primaryMaxGain`, `indepFun_hatStrong_hatEave_primaryMax`, `indepFun_checkWeak_checkEave_primaryMax`, `indepFun_hatWeak_hatEave_primaryMax` |
| Eqs. (7)–(8) & Appendices A–B integrals | `expLogIntegralJ1`, `expLogIntegralJ2Formula`, `expLogIntegralJ2Resonant`, `expLogIntegralJ2`, `integral_log_one_add_mul_exp_neg_div`, `integral_exp_neg_mul_J1`, `integral_exp_neg_mul_inner_J1_of_ne`, `expLogIntegralJ2Formula_ne_integral_of_resonant` |
| **Theorem 1** (Eqs. (2)–(6)) | `strongUserESR_eq_closed`, `strongUserESR_eq_closed_of_nonresonant` |
| **Theorem 2** (Eqs. (10)–(14)) | `weakUserESR_eq_closed`, `weakUserESR_eq_closed_of_nonresonant` |
| Section III NOMA ESSR $\bar{R}_{\mathrm{sum}} = \bar{R}_{\mathrm{s}} + \bar{R}_{\mathrm{w}}$ | `nomaSumSecrecyRate_eq_closed` |
| **Theorem 3** (Section IV, Eqs. (16)–(18)) | `asympNomaSumSecrecyRate_eq_closed`, `tendsto_nomaSumSecrecyRate_atTop_closed` |
| Section IV zero asymptotic slope & PR independence ($I_{\mathrm{p}} \to \infty$), and Section V parameter witnesses | `tendsto_deriv_nomaSumSecrecyRate_atTop`, `tendsto_deriv_nomaSumSecrecyRateClosed_atTop`, `tendsto_nomaSumSecrecyRate_slope_zero`, `asympNomaSumSecrecyRate_indep_PR`, `sectionIV_closed_form_witness`, `perfectCSI_closed_form_witness`, `resonant_locus_closed_form_witness`, `resonant_locus_formula_discrepancy_counterexample` |

## Formalization Notes

All citations below refer to `Invited.tex` (`arXiv:2105.07398v1`).

1. **Removable division-by-zero singularity on the resonant locus $B_{\boldsymbol{\eta}}^{-1} = I_{\mathrm{p}}\Omega$ in Eq. (8) (`Invited.tex:312`)**:
   - **Statement discrepancy**: Under the paper's standing positive parameter assumptions ($M \ge 1$, $d_i > 0$, $\alpha > 0$, $P_{\max} > 0$, $I_{\mathrm{p}} > 0$, $0 \le \sigma_\epsilon^2 < \Omega_i$, $0 < a_{\mathrm{s}} < a_{\mathrm{w}}$, $a_{\mathrm{s}} + a_{\mathrm{w}} = 1$), Eq. `(8)` expresses $\mathbb{J}_2(\Omega)$ with the rational prefactor $-\frac{B_{\boldsymbol{\eta}}^{-1}}{B_{\boldsymbol{\eta}}^{-1} - I_{\mathrm{p}}\Omega}$. On the codimension-one resonant locus $B_{\boldsymbol{\eta}}^{-1} = I_{\mathrm{p}}\Omega$, the denominator $B_{\boldsymbol{\eta}}^{-1} - I_{\mathrm{p}}\Omega$ vanishes even though the underlying improper integral remains finite (and under Lean's totalized real division $x / 0 = 0$, Eq. `(8)` differs from the integral by $e^{-u} - u E_1(u) > 0$ where $u = B_{\boldsymbol{\eta}}(\Theta + I_{\mathrm{p}}\sigma_\epsilon^2)$, proved in `expLogIntegralJ2Formula_ne_integral_of_resonant`).
   - **Compiling counterexample, witness, and repair**: In `Papers/arxiv_2105_07398/MainTheorems.lean`, `resonant_locus_formula_discrepancy_counterexample` and `resonant_locus_closed_form_witness` construct an explicit parameter tuple satisfying all standing assumptions ($M = 1$, $d_1 = 1$, $d_{\mathrm{n}} = 1$, $d_{\mathrm{f}} = 2$, $d_{\mathrm{e}} = 3$, $\alpha = 2$, $\sigma_\epsilon^2 = 1/16$, $a_{\mathrm{s}} = 1/3$, $a_{\mathrm{w}} = 2/3$, $P_{\max} = 10$, $I_{\mathrm{p}} = 3$) on which $B_{\boldsymbol{\eta}}^{-1} - I_{\mathrm{p}} a_{\mathrm{s}} \Xi_1 = 0$ and the verbatim Eq. `(8)` formula `expLogIntegralJ2Formula` strictly disagrees with the true outer integral. In `Papers/arxiv_2105_07398/ExpIntegrals.lean`, `expLogIntegralJ2Formula` implements Eq. `(8)` verbatim on the non-resonant locus $B_{\boldsymbol{\eta}}^{-1} \neq I_{\mathrm{p}}\Omega$ (`strongUserESR_eq_closed_of_nonresonant` and `weakUserESR_eq_closed_of_nonresonant` in `ClosedFormRates.lean`), while `expLogIntegralJ2Resonant` and `expLogIntegralJ2` supply the exact continuous extension at $B_{\boldsymbol{\eta}}^{-1} = I_{\mathrm{p}}\Omega$, giving unconditional equality across all admissible parameters $0 \le \sigma_\epsilon^2 < \Omega_i$ (`strongUserESR_eq_closed`, `weakUserESR_eq_closed`, and `nomaSumSecrecyRate_eq_closed`).

2. **Typographical subscript omissions in Section III (`Invited.tex:291` and Eq. (6), `Invited.tex:306`)**:
   - Following Eq. `(2)` (`Invited.tex:291`), the inline definition of $\Xi_{\ell,\mathrm{e}}$ writes $\tilde{\Omega}^{-1}$ with the subscript $\mathrm{e}$ omitted for $\tilde{\Omega}_{\mathrm{e}}^{-1}$ (compare Eq. `(24)` at `Invited.tex:603`, which uses $\Xi_\ell^{-1} + \tilde{\Omega}_{\mathrm{e}}^{-1} = \Xi_{\ell,\mathrm{e}}^{-1}$).
   - In Eq. `(6)` (`Invited.tex:306`), the factor $\Xi_{\ell,2}$ appears as a typographical misprint for the undefined symbol's intended counterpart $\Xi_{\ell,\mathrm{e}}$ (compare Eq. `(23)` at `Invited.tex:593` and Eq. `(17)` at `Invited.tex:394`, both of which contain $\Xi_{\ell,\mathrm{e}}$).
   - `xiStrongEave` (`ChannelDistributions.lean`) and `strongIntegral4` (`ClosedFormRates.lean`) use the intended eavesdropper variance $\tilde{\Omega}_{\mathrm{e}}$ and $\Xi_{\ell,\mathrm{e}}$.

3. **OMA baseline SINR expression in Eq. (15) (`Invited.tex:371-374`)**:
   - Eq. `(15)` defines $\bar{R}_{\mathrm{sum,OMA}}$ using $\tilde{g}_k P$ and $\tilde{g}_{\mathrm{e}} P$ without dividing by the channel-estimation-error interference term $1 + \sigma_\epsilon^2 P$ present in the imperfect-CSI SINRs of Section III (`Invited.tex:228`). `omaStrongUserESR`, `omaWeakUserESR`, and `omaSumSecrecyRate` (`SystemModel.lean`) formalize the exact compiled formula Eq. `(15)`.
