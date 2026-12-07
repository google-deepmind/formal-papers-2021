# Opportunistic Relay in Multicast Channels with Generalized Shadowed Fading Effects: A Physical Layer Security Perspective

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: S. M. S. Shahriyer, A. S. M. Badrudduza, S. Shabab, M. K. Kundu, Heejung Yu
- **Preprint**: `arXiv:2106.08810v2` ([https://arxiv.org/abs/2106.08810](https://arxiv.org/abs/2106.08810))
- **Lean Modules**: `Papers.arxiv_2106_08810.Model` through `Papers.arxiv_2106_08810.SecrecyMetrics` (namespace `Papers.arxiv_2106_08810`)

## Overview & Mathematical Scope

This formalization covers the analytical derivations and closed-form performance expressions in Sections II and III of `arXiv:2106.08810v2` for physical-layer security in a dual-hop wireless multicast network with $P$ amplify-and-forward relays, $Q$ multi-antenna destination receivers ($G_Q$ antennas each), and $W$ multi-antenna eavesdroppers ($G_W$ antennas each) over independent $\kappa$-$\mu$ shadowed fading links.

All definitions and theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section IV of the preprint presents Monte-Carlo simulation plots and parameter sweeps illustrating the analytical expressions of Section III and does not state additional mathematical theorems.

## Module Map

- **`Papers.arxiv_2106_08810.Model`** (`Papers/arxiv_2106_08810/Model.lean`): Baseband signal equations (Eqs. (1)–(3)), link SNRs, single-hop $\kappa$-$\mu$ shadowed fading PDFs (Eqs. (4)–(7)) and Table 1 special cases, dual-hop and best-relay CDFs/PDFs (Eqs. (8)–(27)), multicast minimum and eavesdropper maximum order-statistic multinomial expansions (Eqs. (28)–(41)), and integral and closed-form definitions for SOPM, PNSMC, and ESMC (Eqs. (42)–(48)).
- **`Papers.arxiv_2106_08810.ChannelDistributions`** (`Papers/arxiv_2106_08810/ChannelDistributions.lean`): Hypergeometric-to-Gamma-exponential series identity (Eqs. (4)–(5)), unit normalization on $(0, \infty)$, classical special-case reductions (Nakagami-$m$, Rayleigh, one-sided Gaussian, shadowed Rician, and Rician-$K$; Table 1), canonical `Mathlib`/`TauCeti` distribution bridges (`gammaPDFReal`/`gammaMeasure`, `exponentialPDFReal`/`expMeasure`, `nakagamiMeasure`), Table 1 $m \to \infty$ limits for Nakagami-$m$, Rayleigh, and one-sided Gaussian, upper incomplete Gamma CCDF tail integration (Eqs. (13)–(14)), continuity and limiting asymptotics of `kappaMuCCDFSeries`, `dualHopCDF`, and `bestRelayCDF`, double-series CDF/PDF identities (Eqs. (15)–(18)), derivative identities (Eqs. (8)–(9), (22), (27)), supporting Erlang-tail and multinomial-partition expansions (`kappaMuCCDFTerm_eq_erlang`, `summable_kappaMuPDFTerm`, `hasSum_multinomialPartition`), and a concrete counterexample for the stray rate powers in Eqs. (16) and (18) (`dualHopPDFRaw_ne_dualHopPDF`).
- **`Papers.arxiv_2106_08810.OrderStatistics`** (`Papers/arxiv_2106_08810/OrderStatistics.lean`): End-to-end SNR selection combinators (Eqs. (19), (24)), identification with `TauCeti.orderStatistic`, large-shadowing ($m \to \infty$) convergence to the Rician-$K$ PDF (Table 1), the dual-hop Erlang-multinomial series framework (`dualHopPartitionSeries`, `dualHopBranch1Term`, `dualHopBranch2Term`, `dualHopPartitionSeries_eq_mul_pow`), exact binomial-multinomial Erlang series expansions for $f_{\lambda_{\min}}$ and $f_{\lambda_{\max}}$ (Eqs. (28)–(41)), and a counterexample for Eq. (31), line 397 (`receiverBranch2CoeffRaw_ne_receiverBranch2Coeff`).
- **`Papers.arxiv_2106_08810.SeriesIntegrals`** (`Papers/arxiv_2106_08810/SeriesIntegrals.lean`): Series-density integral representations `sopmSeriesIntegral` and `esmcSeriesIntegral`, Lebesgue integrability and dominated series interchange on $(0, \infty)$, unit normalization of `minReceiverPDFOrderStat` and `maxEavesdropperPDFOrderStat`, `[0, 1]` probability bounds (`sopmIntegral_bounds`, `pnsmcIntegral_bounds`), bridges `sopmIntegral_eq_sopmSeriesIntegral` and `esmcIntegral_eq_esmcSeriesIntegral`, Fubini/Tonelli integral duality $\Pr(\mathcal{C}_{s,m} > 0) = 1 - P_{\mathrm{out}}(0)$ (Eqs. (45), (46)), and a unit-Rayleigh counterexample for the omitted `1 -` in Eq. (43) (`sopmDoubleIntegralRaw_ne_sopmIntegral_counterexample`).
- **`Papers.arxiv_2106_08810.SopmClosedForm`** (`Papers/arxiv_2106_08810/SopmClosedForm.lean`): Closed-form series and end-to-end order-statistic integral evaluations for the secure outage probability for multicasting (`sopmSeriesIntegral_eq_sopmClosedForm`, `sopmIntegral_eq_sopmClosedForm`, Eqs. (42)–(44)) and PNSMC (`pnsmcSeriesIntegral_eq_pnsmcClosedForm`, `pnsmcIntegral_eq_pnsmcClosedForm`, Eqs. (45), (46)).
- **`Papers.arxiv_2106_08810.SecrecyMetrics`** (`Papers/arxiv_2106_08810/SecrecyMetrics.lean`): Closed-form series and end-to-end order-statistic integral evaluations for the ergodic secrecy multicast capacity (`esmcSeriesIntegral_eq_esmcClosedForm`, `esmcIntegral_eq_esmcClosedForm`, Eqs. (47), (48)), concrete unit-parameter series- and integral-level counterexamples for the sign discrepancies in Eq. (44), line 588, and Eq. (48), line 703 (`sopmClosedFormRaw_ne_sopmIntegral_counterexample`, `esmcClosedFormRaw_ne_esmcIntegral_counterexample`), and a joint non-degenerate multi-node witness (`multiNode_nondegenerate_witness`).
- **[Formalization Notes](#formalization-notes)**: Detailed notes and counterexample references for typographical discrepancies in the source preprint.

### Supporting Library Module

- **`PaperLib/Analysis/SpecialFunctions/LogarithmicGammaIntegral.lean`**: Evaluates the shifted logarithmic Laplace–Gamma integrals $\int_0^\infty \log(1 + x)\, x^n\, \mathrm{e}^{-c x}\,\mathrm{d}x$ and $\int_0^\infty \log_2(1 + x)\, x^n\, \mathrm{e}^{-c x}\,\mathrm{d}x$ for $n \in \mathbb{N}$ and $c > 0$ (Gradshteyn–Ryzhik 4.222.8) in terms of the exponential integral $E_1(c)$ (`Real.expIntegralE1`).

## Formalization Notes

This section records verified mathematical discrepancies found in `main.tex` (`arXiv:2106.08810v2`, *Opportunistic Relay in Multicast Channels with Generalized Shadowed Fading Effects: A Physical Layer Security Perspective* by S. M. S. Shahriyer, A. S. M. Badrudduza, S. Shabab, M. K. Kundu, and Heejung Yu), together with the corresponding formal repairs and counterexamples.

### 1. Uncancelled Rate Powers in Dual-Hop PDF Coefficients (Eq. (16), `main.tex` lines 238–246; Eq. (18), `main.tex` lines 259–267)

- **Source statement**: In Eq. (16) (`main.tex`, lines 238–246) and Eq. (18) (`main.tex`, lines 259–267), the series coefficients for $f_{s,b}(\lambda)$ (and analogously $f_{s,c}(\lambda)$) keep $\mathcal{A}_2^{-\mu_a - s_2}$ in $\lambda_{e_4}$ (resp. $\lambda_{e_6}$) and keep $\mathcal{B}_2^{-G_Q\mu_b - e_5}$ in $\lambda_{e_5}$ (resp. $\mathcal{C}_2^{-G_W\mu_c - e_7}$ in $\lambda_{e_7}$).
- **Note**: Differentiating the upper incomplete Gamma factors via $\frac{\mathrm{d}}{\mathrm{d}\lambda}\Gamma(\alpha, r\lambda) = -r^\alpha \lambda^{\alpha - 1}\mathrm{e}^{-r\lambda}$ cancels $\mathcal{A}_2^{-\mu_a - s_2}$ against $\mathcal{A}_2^{\mu_a + s_2}$ in the first branch and cancels $\mathcal{B}_2^{-G_Q\mu_b - e_5}$ against $\mathcal{B}_2^{G_Q\mu_b + e_5}$ (resp. $\mathcal{C}_2^{-G_W\mu_c - e_7}$ against $\mathcal{C}_2^{G_W\mu_c + e_7}$) in the second branch. Note that the downstream coefficients $\lambda_{e_{10}}, \lambda_{e_{11}}$ (Eq. (31), `main.tex` lines 396–397) and $\lambda_{e_{15}}, \lambda_{e_{16}}$ (Eq. (38), `main.tex` lines 496–497) reference $\lambda_{e_4}$–$\lambda_{e_7}$ symbolically and therefore avoid the stray power once $\lambda_{e_4}$–$\lambda_{e_7}$ are repaired (whereas $\lambda_{e_{13}}$ at line 406 and $\lambda_{e_{18}}$ at line 507 expand directly without the stray power).
- **Formalization & Counterexample**:
  - `Papers.arxiv_2106_08810.dualHopPDF`, `hasDerivAt_dualHopCDF`, and `dualHopPDF_eq_tsum` (`Papers/arxiv_2106_08810/ChannelDistributions.lean`) use the true derivative with the cancelled rate powers.
  - `Papers.arxiv_2106_08810.dualHopPDFRaw` preserves the uncancelled rate powers from Eqs. (16) and (18), and `dualHopPDFRaw_ne_dualHopPDF` (`Papers/arxiv_2106_08810/ChannelDistributions.lean`) proves that at unit Rayleigh fading parameters with $\bar{\lambda}_1 = \bar{\lambda}_2 = 1/2$ ($\kappa_1 = \kappa_2 = 0$, $\mu_1 = \mu_2 = m_1 = m_2 = 1$) and $\lambda = 1$, `dualHopPDFRaw` equals $2\mathrm{e}^{-4}$ while the true density `dualHopPDF` equals $4\mathrm{e}^{-4}$.

### 2. Index Typo in $\lambda_{e_{11}}$ (Eq. (31), `main.tex` line 397)

- **Source statement**: In Eq. (31) (`main.tex`, lines 391–397), the second inner sum expands $\Gamma(\mu_a + s_3, \mathcal{A}_2 \lambda)$ via Gradshteyn–Ryzhik 8.352.7 as
  $$\sum_{s_3=0}^{\infty}\sum_{e_5=0}^{\infty}\sum_{e_{11}=0}^{\mu_a + s_3 - 1} \lambda_{e_{11}} \lambda^{G_Q\mu_b + e_5 + e_{11} - 1},$$
  and line 397 writes $\lambda_{e_{11}} = \frac{\lambda_{e_5}\Gamma(e_5 + \mu_a)}{e_{11}!\mathcal{A}_2^{-e_{11}}}$.
- **Note**: Expanding $\Gamma(\mu_a + s_3, \mathcal{A}_2\lambda)$ for positive integer $\mu_a + s_3$ produces $(\mu_a + s_3 - 1)! = \Gamma(s_3 + \mu_a)$, not $\Gamma(e_5 + \mu_a)$. Using $\Gamma(e_5 + \mu_a)$ breaks the equality between `minReceiverPDFOrderStat` and `minReceiverPDFSeries` whenever $s_3 \neq e_5$ and $\mu_a + s_3 \neq 1, 2$ (and similarly for $e_7$ vs. $s_5$ in $\lambda_{e_{16}}$ in Eq. (38), line 497, where the paper already writes $\Gamma(s_5 + \mu_a)$).
- **Formalization & Counterexample**:
  - `Papers.arxiv_2106_08810.receiverBranch2Coeff` uses the repaired factor $(\mu_a + s_3 - 1)! = \Gamma(s_3 + \mu_a)$ in `minReceiverPDFSeries` and `minReceiverPDFOrderStat_eq_series` (`Papers/arxiv_2106_08810/OrderStatistics.lean`).
  - `Papers.arxiv_2106_08810.receiverBranch2CoeffRaw` preserves the un-repaired factor $(\mu_a + e_5 - 1)! = \Gamma(e_5 + \mu_a)$, and `receiverBranch2CoeffRaw_ne_receiverBranch2Coeff` (`Papers/arxiv_2106_08810/OrderStatistics.lean`) proves that at unit fading parameters $(\mu_a, \mu_{b,\mathrm{tot}}, \kappa_a, m_a, \bar{\lambda}_{sa}, \kappa_b, m_b, \bar{\lambda}_{ab}) = (1, 1, 1, 1, 1, 0, 1, 1)$ ($\kappa_a = 1$, $\kappa_b = 0$) and $(s_3, e_5, e_{11}) = (2, 0, 0)$, the raw coefficient equals $1 / 16$ while the true coefficient equals $1 / 8$.

### 3. Omitted `1 -` and Swapped Differentials in Double-Integral SOPM (Eq. (43), `main.tex` lines 614–626)

- **Source statement**: In Eq. (43) (`main.tex`, lines 614–626), substituting Eqs. (35) and (41) into Eq. (42) prints
  $$P_{\mathrm{out}}(\xi_s) = \int_0^\infty \int_{\psi_s}^\infty \cdots \, \mathrm{d}\lambda_c^*\,\mathrm{d}\lambda_b^*.$$
- **Note**: Eq. (43) omits the leading `1 -` present in Eq. (42) (`main.tex`, line 608) — yielding the complementary quantity $1 - P_{\mathrm{out}}(\xi_s)$ instead of $P_{\mathrm{out}}(\xi_s)$ whenever $P_{\mathrm{out}}(\xi_s) \neq 1/2$ — and swaps $\mathrm{d}\lambda_c^*\,\mathrm{d}\lambda_b^*$ opposite to the integration limits $\int_0^\infty \int_{\psi_s}^\infty$.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2106_08810.sopmSeriesIntegral` and `sopmIntegral_eq_sopmSeriesIntegral` (`Papers/arxiv_2106_08810/SeriesIntegrals.lean`) restore the leading `1 -` and the matching integration order (`\int_0^\infty ... d\lambda_c \int_{\psi_s}^\infty ... d\lambda_b`).
  - `Papers.arxiv_2106_08810.sopmDoubleIntegralRaw` preserves the omitted `1 -` from Eq. (43), and `sopmDoubleIntegralRaw_ne_sopmIntegral_counterexample` (`Papers/arxiv_2106_08810/SeriesIntegrals.lean`) proves that at symmetric unit Rayleigh parameters ($P = Q = W = G_Q = G_W = \mu_a = \mu_b = \mu_c = 1$, $\kappa_a = \kappa_b = \kappa_c = 0$, $m_a = m_b = m_c = \bar{\lambda}_{sa} = \bar{\lambda}_{ab} = \bar{\lambda}_{ac} = 1$, $\xi_s = 1$), `sopmDoubleIntegralRaw` equals $\frac{1}{3}\mathrm{e}^{-2}$ whereas `sopmIntegral` equals $1 - \frac{1}{3}\mathrm{e}^{-2}$.

### 4. Sign Typo in Closed-Form SOPM (Eq. (44), `main.tex` line 588)

- **Source statement**: In Eq. (44) (`main.tex`, lines 583–593), the closed-form secure outage probability for multicasting is written as
  $$P_{\mathrm{out}}(\xi_s) = 1 - \sum \cdots \Bigg[ \sum_{s_2,e_4,e_{10},f_2,f_4} \left[\cdots \omega_5 \cdots\right] - \sum_{s_3,e_5,e_{11},f_3,f_5} \left[\cdots \omega_6 \cdots\right] \Bigg].$$
- **Note**: Because $f_{\lambda_{\min}}(\lambda_b^*)$ in Eq. (35) is the **sum** of its two branches ($\mathcal{J}_1$ and $\mathcal{J}_2$), integrating $f_{\lambda_{\min}}(\lambda_b^*) f_{\lambda_{\max}}(\lambda_c^*)$ over $\lambda_b^* > \psi_s$ and $\lambda_c^* > 0$ yields a **plus** sign between the $\omega_5$ branch and the $\omega_6$ branch inside $1 - [\cdots]$. With the printed minus sign, the two symmetric branches cancel when the first and second hops have identical distributions.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2106_08810.sopmClosedForm` uses the repaired `+` sign, and `sopmSeriesIntegral_eq_sopmClosedForm` and `sopmIntegral_eq_sopmClosedForm` (`Papers/arxiv_2106_08810/SopmClosedForm.lean`) prove equality with `sopmSeriesIntegral` and `sopmIntegral`.
  - `Papers.arxiv_2106_08810.sopmClosedFormRaw` preserves the printed `-` sign, and `sopmClosedFormRaw_ne_sopmSeriesIntegral_counterexample` and `sopmClosedFormRaw_ne_sopmIntegral_counterexample` (`Papers/arxiv_2106_08810/SecrecyMetrics.lean`) prove that at symmetric unit Rayleigh parameters ($P = Q = W = G_Q = G_W = \mu_a = \mu_b = \mu_c = 1$, $\kappa_a = \kappa_b = \kappa_c = 0$, $m_a = m_b = m_c = \bar{\lambda}_{sa} = \bar{\lambda}_{ab} = \bar{\lambda}_{ac} = 1$, $\xi_s = 0$), `sopmIntegral` and `sopmSeriesIntegral` equal $1/2$ whereas `sopmClosedFormRaw` equals $1$.

### 5. Sign Typo in Closed-Form ESMC (Eq. (48), `main.tex` line 703)

- **Source statement**: In Eq. (48) (`main.tex`, lines 690–704), the subtracted eavesdropper ergodic capacity sum prints `- \sum_{s_5=0}^{\infty}` on line 703:
  $$-\sum_{e_{14}=0}^{PW-1}\sum_{\varpi_{e_{14}}} \Biggl[ \sum_{s_4,e_6,e_{15}} \left[\cdots D_7 \cdots\right] - \sum_{s_5,e_7,e_{16}} \left[\cdots D_8 \cdots\right] \Biggl].$$
- **Note**: Because $f_{\lambda_{\max}}(\lambda_c^*)$ in Eq. (41) is the **sum** of its two branches ($\mathcal{J}_6$ and $\mathcal{J}_7$), integrating $\log_2(1 + \lambda_c^*) f_{\lambda_{\max}}(\lambda_c^*)$ over $(0, \infty)$ yields a **plus** sign between the $D_7$ branch and the $D_8$ branch inside the outer bracket $-\sum [\cdots]$. With the printed minus sign, the two eavesdropper branches cancel at symmetric link parameters instead of subtracting the eavesdropper capacity.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2106_08810.esmcClosedForm` uses the repaired `+` sign, and `esmcSeriesIntegral_eq_esmcClosedForm` and `esmcIntegral_eq_esmcClosedForm` (`Papers/arxiv_2106_08810/SecrecyMetrics.lean`) prove equality with `esmcSeriesIntegral` and `esmcIntegral`.
  - `Papers.arxiv_2106_08810.esmcClosedFormRaw` preserves the printed `-` sign, and `esmcClosedFormRaw_ne_esmcSeriesIntegral_counterexample` and `esmcClosedFormRaw_ne_esmcIntegral_counterexample` (`Papers/arxiv_2106_08810/SecrecyMetrics.lean`) prove that at symmetric unit Rayleigh parameters ($P = Q = W = G_Q = G_W = \mu_a = \mu_b = \mu_c = 1$, $\kappa_a = \kappa_b = \kappa_c = 0$, $m_a = m_b = m_c = \bar{\lambda}_{sa} = \bar{\lambda}_{ab} = \bar{\lambda}_{ac} = 1$), `esmcIntegral` and `esmcSeriesIntegral` equal $0$ whereas `esmcClosedFormRaw` equals $\mathrm{e}^2 E_1(2) / \ln 2 > 0$.

### Minor Notational Typos (Non-Substantive)

- In `main.tex` line 188 ($\iota_{e_3}$ following Eq. (7)), the denominator prints $\Gamma(G_W u_c + e_3)$ with Latin $u_c$ instead of Greek $\mu_c$.
- In `main.tex` line 495 ($\lambda_{e_{14}}$), the binomial coefficient prints $\binom{PR-1}{e_{14}}$ with $R$ instead of $W$, whereas Eq. (37) (line 479) and Eq. (38) (line 485) correctly use $PW - 1$.
- In `main.tex` line 517 ($\lambda_{\varpi_{e_{14}}}$), the right-hand side prints an extraneous $\sum_{\varpi_{e_{14}}}$ inside the definition of $\lambda_{\varpi_{e_{14}}}$.
- In `main.tex` line 519 ($\lambda_{\varpi_{e_{14}}}$), the multinomial index upper bound prints $\mu_a + s_5 - 1$ instead of $\mu_a + e_1 - 1$ (compare Eq. (39), line 502).
- In Eq. (48) (`main.tex` lines 693, 696, 700, 703), the printed expression omits outer grouping parentheses around $\sum_{d_2=0}^{\mathcal{J}_3} \frac{D_5}{\ln(2)}(\cdots)$ before $+\sum_{d_3=1}^{D_1}\cdots$, although the upper limit $D_1$ stays indexed by $d_2$ (`esmcSingleTerm` groups this inner sum cleanly).

## Source & Attribution

- **Title**: *Opportunistic Relay in Multicast Channels with Generalized Shadowed Fading Effects: A Physical Layer Security Perspective*
- **Author(s)**: S. M. S. Shahriyer, A. S. M. Badrudduza, S. Shabab, M. K. Kundu, Heejung Yu
- **Copyright**: Copyright © 2021 S. M. S. Shahriyer, A. S. M. Badrudduza, S. Shabab, M. K. Kundu, Heejung Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.08810 (`arXiv:2106.08810v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying documentation (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
