# On the Relation of the COVID-19 Reproduction Number to the Explosive Timescales (`arXiv:2101.06101v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the deductive mathematical models, Next Generation Matrix derivations, and analytical SIRD timescale theorems in Dimitrios G. Patsatzis, *"On the relation of the COVID-19 reproduction number to the explosive timescales: the case of Italy"* (`arXiv:2101.06101v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies, typographical inconsistencies, and explicit side conditions identified in `elsarticle-template.tex` (`arXiv:2101.06101v1`) during formalization (see [`Papers/arxiv_2101_06101/Errata.lean`](Papers/arxiv_2101_06101/Errata.lean), [`Papers/arxiv_2101_06101/Models.lean`](Papers/arxiv_2101_06101/Models.lean), and [`Papers/arxiv_2101_06101/NextGenerationMatrix.lean`](Papers/arxiv_2101_06101/NextGenerationMatrix.lean)).

### 1. Converse Implication from Absence of Explosive Timescales to $R_t < 1$ (Sections 3 and 3.1)

- **Source location**: `elsarticle-template.tex`, Section 3 (item (i), line 224) and Section 3.1 (Eq. (8) and line 239): *"the existence of an explosive timescale implies $R_t > 1$, while its absence implies $R_t < 1$."*
- **Note**: In the SIRD model with $\beta > 0$, $I > 0$, and $\gamma + \mu > 0$, the non-zero Jacobian eigenvalues $\lambda_{1,2} = \frac{1}{2}(X \pm \sqrt{X^2 - 4Y})$ satisfy $\operatorname{Re}(\lambda_{1,2}) > 0 \iff \frac{\beta(S - I)}{\gamma + \mu} > 1$ (`sird_explosive_iff_gt_one`). Because $S - I < 1$, the forward implication $\operatorname{Re}(\lambda_{1,2}) > 0 \implies R_t^{\mathrm{SIRD}} = \frac{\beta}{\gamma + \mu} > 1$ holds unconditionally (`sird_explosive_imp_rt_gt_one`). However, the absence of explosive timescales ($\operatorname{Re}(\lambda_{1,2}) \le 0$) is equivalent to $\frac{\beta(S - I)}{\gamma + \mu} \le 1$, which does **not** imply $R_t^{\mathrm{SIRD}} < 1$ once the susceptible fraction $S$ has decreased below the herd-immunity threshold.
- **Formal counterexample**: `Papers.arxiv_2101_06101.sird_absence_explosive_not_imp_rt_lt_one` exhibits $\beta = 2$, $\gamma = 1/2$, $\mu = 1/2$, and normalized state $(S, I, R, D) = (1/4, 1/8, 1/2, 1/8)$ ($S + I + R + D = 1$), where $\operatorname{Re}(\lambda_{1,2}) = -3/8 < 0$ while $R_t^{\mathrm{SIRD}} = 2 > 1$.

### 2. Prefactor Denominator in Eq. (A.11) for $R_t^{\mathrm{SEInsRD}}$ (Appendix A)

- **Source location**: `elsarticle-template.tex`, Appendix A, Eq. (A.11) (line 433), compared with Section 2.3, Eq. (5) (line 192).
- **Note**: Eq. (A.11) prints the prefactor as $\frac{\sigma}{\sigma + \mu}$ instead of $\frac{\sigma}{\sigma + \mu_{TP}}$ (note that SEInsRD has normal and severe mortality parameters $\mu_N, \mu_S$ and physiological mortality $\mu_{TP}$, and no unsubscripted $\mu$). Computing $\rho(\mathbf{F}\mathbf{V}^{-1})$ from Eq. (A.10) yields $\frac{\sigma}{\sigma + \mu_{TP}}\left(\frac{(1-ss)\beta_N}{\gamma + \mu_N} + \frac{ss\beta_S}{\gamma + \mu_S}\right)$, matching Eq. (5) (`seinsrd_ngm_spectralRadius`, `seinsrd_eq_SEInsRD3_discrepancy`).

### 3. Sign Typo in the First Component of Eq. (A.13) for SIDARTHE (Appendix A)

- **Source location**: `elsarticle-template.tex`, Appendix A, Eq. (A.13) (lines 447 and 453).
- **Note**: The susceptible-compartment entry in the unnumbered first display of Eq. (A.13) (line 447) writes $-S(\alpha I - \beta D - \gamma A - \delta R)$, and the first entry of the loss vector $\mathbf{V}^-$ in Eq. (A.13) (line 453) repeats the same minus-sign typo as $S(\alpha I - \beta D - \gamma A - \delta R)$, whereas the second component ($I'$) and the new-infection vector $\mathbf{F}$ on line 447 write $S(\alpha I + \beta D + \gamma A + \delta R)$ (matching Giordano et al., 2020). Using the minus signs breaks total-population conservation (`sidarthe_eq_SIDARTHE1_sign_discrepancy`), whereas the plus signs preserve $\sum_{i=1}^8 \frac{dy_i}{dt} = 0$ (`sidartheField_sum`).

### 4. Sign Typo in Row 5 of SIDARTHE Matrix $\mathbf{V}$ in Eq. (A.14) (Appendix A)

- **Source location**: `elsarticle-template.tex`, Appendix A, Eq. (A.14) (line 461).
- **Note**: For the infected subsystem $(I, D, A, R, T)$ of the SIDARTHE model, the fifth component of $\mathbf{V}(\mathbf{y}) = \mathbf{V}^-(\mathbf{y}) - \mathbf{V}^+(\mathbf{y})$ is $(\sigma + \tau)T - \mu A - \nu R$, whose partial derivatives with respect to $A$ and $R$ are $-\mu$ and $-\nu$. Eq. (A.14) prints $+\mu$ and $+\nu$ in row 5 of $\mathbf{V}$. The formalization uses the exact Fréchet Jacobian entries $-\mu$ and $-\nu$ (`sidartheMatV`, `sidarthe_fderiv_V`). Because row 1 of $\mathbf{F}$ has a zero in column 5 (and rows 2–5 of $\mathbf{F}$ are identically zero), row 5 of $\mathbf{V}$ does not affect $\mathbf{F}\mathbf{V}^{-1}$ or $R_t^{\mathrm{SIDARTHE}}$ in Eq. (A.15).

### 5. Disease-Free Equilibrium and Conservation Condition $\mu_{TP} = 0$ for SEInsRD (Section 2.1 and Appendix A)

- **Source location**: `elsarticle-template.tex`, Section 2.1, Eq. (4) (line 138) and Appendix A (line 425).
- **Note**: In the SEInsRD vector field of Eq. (4), the physiological death terms $-\mu_{TP} S$, $-\mu_{TP} E$, and $-\mu_{TP} R$ yield $\sum_{i=1}^6 \frac{dy_i}{dt} = -\mu_{TP}(S + E + R)$ (`seinsrdField_sum`) and $S' = -\mu_{TP} S(0)$ at $\mathbf{y}^* = (S(0), 0, 0, 0, 0, 0)$. Accordingly, $(S(0), 0, 0, 0, 0, 0)$ is an exact equilibrium of Eq. (4) and total population is conserved when $\mu_{TP} = 0$, so the formalization makes the hypothesis `p.μTP = 0` explicit in `seinsrdField_dfe` and `seinsrdField_sum_of_muTP_eq_zero` (while computing the NGM Jacobian matrices $\mathbf{F}, \mathbf{V}$ and $R_t^{\mathrm{SEInsRD}}$ for arbitrary $\mu_{TP} > 0$ in `NextGenerationMatrix.lean`).

## Source & Attribution

- **Title**: *On the relation of the COVID-19 reproduction number to the explosive timescales: the case of Italy*
- **Author(s)**: Dimitrios G. Patsatzis (listed as Dimitris G. Patsatzis in the manuscript)
- **Copyright**: Copyright © 2021 Dimitrios G. Patsatzis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.06101 (`arXiv:2101.06101v1`); arXiv q-bio.PE (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All deductive mathematical definitions, derivations, and analytical results in `arXiv:2101.06101v1` are formalized under standard Lean axioms:

1. **Compartmental ODE Models (`Papers/arxiv_2101_06101/Models.lean`)**:
   - Vector fields, disease-free equilibria (DFEs), and total-population conservation laws for the 4-compartment **SIRD**, 5-compartment **SEIRD**, 6-compartment **SEInsRD**, and 8-compartment **SIDARTHE** systems (Section 2.1, Eqs. (1)–(4), and Appendix A, Eq. (A.13)).
2. **Next Generation Matrix Derivation of $R_t$ (`Papers/arxiv_2101_06101/NextGenerationMatrix.lean`)**:
   - Infected-subsystem decompositions $\frac{d\mathbf{y}_{\mathrm{inf}}}{dt} = \mathbf{F}(\mathbf{y}) + \mathbf{V}^+(\mathbf{y}) - \mathbf{V}^-(\mathbf{y})$, Fréchet derivative evaluations at the DFE yielding the Jacobian matrices $\mathbf{F}$ and $\mathbf{V}$, explicit inverse matrices $\mathbf{V}^{-1}$, and spectral radius proofs $\rho(\mathbf{F}\mathbf{V}^{-1}) = R_t$ for SIRD, SEIRD, SEInsRD, and SIDARTHE, plus the $\mu_{TP} = 0$ and $ss = 0$ reductions (Section 2.3, Eq. (5), and Appendix A, Eqs. (A.1)–(A.15)).
3. **Analytical SIRD Jacobian Eigenvalues & Explosive Timescales (`Papers/arxiv_2101_06101/SirdTimescales.lean`)**:
   - Fréchet derivative proof of the $4 \times 4$ SIRD Jacobian matrix $\mathbf{J}(\mathbf{y})$, factorization of its characteristic polynomial as $\lambda^2(\lambda^2 - X\lambda + Y)$ with $X = -\gamma - \beta I - \mu + \beta S$ and $Y = \beta I (\gamma + \mu)$, explicit complex quadratic roots $\lambda_{1,2} = \frac{1}{2}(X \pm \sqrt{X^2 - 4Y})$, equivalence between positive real parts $\operatorname{Re}(\lambda_{1,2}) > 0$ (explosive timescales) and $\frac{\beta(S - I)}{\gamma + \mu} > 1$, and the forward implication $R_t^{\mathrm{SIRD}} = \frac{\beta}{\gamma + \mu} > 1$ when $S - I < 1$ (Sections 2.4 and 3.1, Eqs. (6)–(8)).
4. **Statement Discrepancies & Counterexamples (`Papers/arxiv_2101_06101/Errata.lean`)**:
   - Formal counterexample to the converse claim in Sections 3 and 3.1 (showing $\operatorname{Re}(\lambda_{1,2}) < 0$ while $R_t^{\mathrm{SIRD}} > 1$ after susceptible depletion) and consistency checks for two typographical formulas in Appendix A (see `## Formalization Notes`).

### Scope Boundary

The numerical parameter estimation (weekly COPASI genetic-algorithm calibration against Italian COVID-19 case data) and numerical eigenvalue/timescale trajectories for the higher-dimensional SEIRD, SEInsRD, and SIDARTHE models in Sections 2.2, 3.1–3.3, and Appendix B are empirical computational simulations rather than deductive mathematical theorems and are not part of the formalized theorem statements.
