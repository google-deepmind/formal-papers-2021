# Physical Layer Security in Relay Networks with Outdated Relay Selection (`arXiv:2110.11102v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies between the literal formulas printed in Shahla Mohsenifard, *Physical Layer Security in Relay Networks with Outdated Relay Selection* (`arXiv:2110.11102v1`) and the integrals/derivations defining those quantities.

### 1. Secrecy Outage Probability Threshold Exponent (Section III.B, Eq. (11) & Appendix B)

- **Compiled location**: `PhysicalLayerSecurity.tex`, Eq. (11) (lines 227–234) and Appendix B (lines 484–498).
- **Printed formula**: Eq. (11) writes $2^{R_s}$ throughout (`secrecyOutageProbPaperFormula`), and Appendix B drops the $\frac{1}{2}$ factor from Eq. (5) when expanding $\mathrm{pr}(C_s < R_s \mid \gamma_{opr} > \gamma_{opr,e})$ into $\log_2(1 + \gamma_{opr}) - \log_2(1 + \gamma_{opr,e}) < R_s$.
- **Note**: Because Eq. (5) defines $C_s = \frac{1}{2}(\log_2(1 + \gamma_{opr}) - \log_2(1 + \gamma_{opr,e}))$ for $\gamma_{opr} > \gamma_{opr,e}$, the condition $C_s < R_s$ for $R_s > 0$ is equivalent to $\gamma_{opr} < 2^{2 R_s}(1 + \gamma_{opr,e}) - 1$ (`secrecyCapacity_lt_iff` in `Defs.lean`), so every occurrence of $2^{R_s}$ in Eq. (11) must be $2^{2 R_s}$ (`secrecyOutageProbFormula`).
- **Counterexample and formalization**:
  - At $N = 1$, $\bar{\gamma}_c = 2$, $\bar{\gamma}_{SD} = 1$, $\bar{\gamma}_{ce} = 2$, $\bar{\gamma}_{SE} = 1$, $\rho = 0$, $R_s = 1$, `secrecyOutageProbPaperFormula_ne_secrecyOutageProb_counterexample` (`SecrecyOutage.lean`) proves `secrecyOutageProb 1 2 1 2 1 0 1 ≠ secrecyOutageProbPaperFormula 1 2 1 2 1 0 1`.
  - `secrecyOutageProb_eq_formula` (`SecrecyOutage.lean`) proves equality with the repaired expression `secrecyOutageProbFormula` using $2^{2 R_s}$.

### 2. Two Bracket Sign discrepancies in Ergodic Secrecy Capacity (Section III.C, Eq. (14))

- **Compiled location**: `PhysicalLayerSecurity.tex`, Eq. (14) (lines 253–259).
- **Printed formula**: The second and third bracket terms for each $n$ in Eq. (14) are printed as
  $$+ (\bar{\gamma}_{ce} - \bar{\gamma}_{SD})\, H(\bar{\gamma}_{SD}, \bar{\gamma}_{ce}) + (\bar{\gamma}_{SE} - g_n)\, H(g_n, \bar{\gamma}_{SE})$$
  (`ergodicSecrecyCapacityPaperFormula` / `ergodicSecrecyPaperTerm`), where $H(a, b) = \frac{1}{1/a + 1/b} \exp(\frac{1}{a} + \frac{1}{b}) \mathrm{Ei}(\frac{1}{a} + \frac{1}{b})$.
- **Note**: Expanding $I_1 - I_2$ from Eq. (13) and Appendix C (Eqs. (19)–(20)):
  - From
    $$I_1 \propto \bar{\gamma}_{ce}\bigl(J(g_n) - H(g_n, \bar{\gamma}_{ce}) - J(\bar{\gamma}_{SD}) + H(\bar{\gamma}_{SD}, \bar{\gamma}_{ce})\bigr) - \bar{\gamma}_{SE}\bigl(J(g_n) - H(g_n, \bar{\gamma}_{SE}) - J(\bar{\gamma}_{SD}) + H(\bar{\gamma}_{SD}, \bar{\gamma}_{SE})\bigr)$$
    and
    $$I_2 \propto g_n\bigl(H(g_n, \bar{\gamma}_{ce}) - H(g_n, \bar{\gamma}_{SE})\bigr) - \bar{\gamma}_{SD}\bigl(H(\bar{\gamma}_{SD}, \bar{\gamma}_{ce}) - H(\bar{\gamma}_{SD}, \bar{\gamma}_{SE})\bigr),$$
    subtracting $I_1 - I_2$ yields $+\bar{\gamma}_{ce} - (-\bar{\gamma}_{SD}) = +(\bar{\gamma}_{ce} + \bar{\gamma}_{SD})$ on $H(\bar{\gamma}_{SD}, \bar{\gamma}_{ce})$ and $+\bar{\gamma}_{SE} - (-g_n) = +(\bar{\gamma}_{SE} + g_n)$ on $H(g_n, \bar{\gamma}_{SE})$. The printed Eq. (14) flips the sign of $\bar{\gamma}_{SD}$ in the second line and the sign of $g_n$ in the third line.
- **Counterexample and formalization**:
  - At $N = 1$, $\bar{\gamma}_c = 2$, $\bar{\gamma}_{SD} = 1$, $\bar{\gamma}_{ce} = 2$, $\bar{\gamma}_{SE} = 1$, $\rho = 0$, `ergodicSecrecyPaperFormula_ne_counterexample` (`ErgodicCapacity.lean`) proves `ergodicSecrecyCapacity 1 2 1 2 1 0 ≠ ergodicSecrecyCapacityPaperFormula 1 2 1 2 1 0` (the discrepancy equals $(2 \ln 2)^{-1}(2 H(1, 2) + 4 H(2, 1)) > 0$).
  - `ergodicSecrecyCapacity_eq_formula` (`ErgodicCapacity.lean`) proves equality with the repaired expression `ergodicSecrecyCapacityFormula`.

### 3. Formalization Notes on Boundary Cases and Typos

These minor notational/typographical items in `arXiv:2110.11102v1` do not affect the value of the continuous integrals or main formulas once standard conventions are fixed:
- **Equality case $\gamma_{opr} = \gamma_{opr,e}$ in Eq. (5)**: Eq. (5) specifies $\gamma_{opr} > \gamma_{opr,e}$ and $\gamma_{opr} < \gamma_{opr,e}$ without $\gamma_{opr} = \gamma_{opr,e}$; `secrecyCapacity` assigns $0$ for $\gamma_{opr} \le \gamma_{opr,e}$ (matching $C_s = \max(C_M - C_E, 0)$, a Lebesgue null-set difference).
- **Appendix A Eq. (15) lower summation index and Appendix C notation**: Appendix A (line 454) prints $\sum_{n=0}^N$ (whose $n=0$ term divides by $0$ in $g_0$) rather than $\sum_{n=1}^N$ from Eq. (7) and Eq. (9); Appendix C (lines 509 and 513) prints $b$ instead of $g$ and omits the factor $1/2$ inside the rewritten right-hand side of Eq. (19) (line 507 onward). All closed-form derivations follow the intended definitions.
- **Distinctness assumptions in Eqs. (7)–(9), (11), (14)**: The formulas explicitly divide by $\bar{\gamma}_{ce} - \bar{\gamma}_{SE}$ and $g_n - \bar{\gamma}_{SD}$, so the closed-form theorems carry the corresponding non-coincidence hypotheses (`γBarCE ≠ γBarSE`, `outdatedBranchSNR γBarC ρ n ≠ γBarSD`) and positivity/correlation assumptions ($\bar{\gamma}_c, \bar{\gamma}_{SD}, \bar{\gamma}_{ce}, \bar{\gamma}_{SE} > 0$, $\rho < 1$).

## Source & Attribution

- **Title**: *Physical Layer Security in Relay Networks with Outdated Relay Selection*
- **Author(s)**: Shahla Mohsenifard
- **Copyright**: Copyright © 2021 Shahla Mohsenifard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11102 (`arXiv:2110.11102v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All analytical derivations in Sections II–III (Eqs. (1)–(14)) and Appendices A–C (including Eqs. (15)–(20)) of `arXiv:2110.11102v1` are formalized inside `namespace Papers.arxiv_2110_11102` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or `megatheorem` dependencies.

Two source scope boundaries apply:
1. **Density Eqs. (7)–(8) as Rayleigh-fading starting points**: The eavesdropper SNR density `pdfGammaOprE` (Eq. (8)) is derived directly from `TauCeti.Probability.hypoexponentialPDFReal` for independent exponential hop SNRs (`pdfGammaOprE_eq_hypoexponentialPDFReal`), and both `pdfGammaOpr` (Eq. (7)) and `pdfGammaOprE` (Eq. (8)) are verified to integrate to $1$ over $(0, \infty)$ under distinct branch parameters. The order-statistic correlation derivation of Eq. (7) from Torabi–Haccoun (`[13]`) is taken as the paper's stated input density `pdfGammaOpr` rather than re-derived from correlated bivariate exponential random variables.
2. **Numerical validation plots & repaired source discrepancies**: Section IV contains numerical validation plots (Figs. 1–6) rather than mathematical theorems and is outside the theorem-proving scope. Two algebraic discrepancies in the printed closed-form expressions (Eq. (11) using $2^{R_s}$ instead of $2^{2 R_s}$, and two bracket sign discrepancies in Eq. (14)) are amended in the main theorems and strictly refuted in their printed forms; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2110_11102.lean`](Papers/arxiv_2110_11102/) — root umbrella exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2110_11102/Defs.lean) — Section II–III system model (`gammaOpr`, `gammaOprE`, `gammaBarC`, `gammaBarCE`, `outdatedBranchSNR`), capacities (`mainCapacity`, `eavesdropperCapacity`, `secrecyCapacity`), SNR PDFs (`pdfGammaOpr`, `pdfGammaOprE`), normalization theorems, the `TauCeti.Probability.hypoexponentialPDFReal` equivalence (`pdfGammaOprE_eq_hypoexponentialPDFReal`), and integral performance definitions (`probNonZeroSecrecy`, `secrecyOutageProb`, `ergodicSecrecyCapacity`).
- [`SecrecyOutage.lean`](Papers/arxiv_2110_11102/SecrecyOutage.lean) — Section III.A–B and Appendices A–B: closed-form non-zero secrecy capacity `probNonZeroSecrecy_eq_formula` (Eq. (9)), repaired secrecy outage probability `secrecyOutageProb_eq_formula` (Eq. (11)), and counterexample `secrecyOutageProbPaperFormula_ne_secrecyOutageProb_counterexample` refuting the literal printed Eq. (11).
- [`ErgodicCapacity.lean`](Papers/arxiv_2110_11102/ErgodicCapacity.lean) — Section III.C and Appendix C: exponential-logarithmic integral identity `integral_Ioi_log_add_one_mul_exp_neg_div` (Eq. (20)), integral split `ergodicSecrecyCapacity_eq_split` (Eq. (13)), repaired ergodic secrecy capacity `ergodicSecrecyCapacity_eq_formula` (Eq. (14)), counterexample `ergodicSecrecyPaperFormula_ne_counterexample`, and a non-degenerate $N = 2$, $\rho = 1/2$ joint non-vacuity witness `ergodicSecrecyCapacity_joint_nonvacuity_example`.
