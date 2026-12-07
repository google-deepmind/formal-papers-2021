# A Multi-Stage Model of Cell Proliferation and Death (`arXiv:2112.00371v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Giulia Belluccini, Martín López-García, Grant Lythe, and Carmen Molina-París, *"A multi-stage model of cell proliferation and death: tracking cell divisions with Erlang distributions"* (`arXiv:2112.00371v1`, `q-bio.CB` / `math.DS`, 2021).

## Module Overview

- `Papers/arxiv_2112_00371.lean` — Root module re-exporting all five sections.
- `Papers/arxiv_2112_00371/SingleCycle.lean` — Section 2 and Section 2.1: continuous phase-type sub-generator $(\boldsymbol{\tau}, \mathbf{T})$ (Figure 1), general and identical-rate multi-stage ODE systems for expected stage counts $M_j(t)$, rescaling $m_j(t) = e^{(\lambda+\mu)t}M_j(t)$, reduction to the $N$-th order homogeneous ODE $\frac{d^N m_N}{dt^N} = 2\lambda^N m_N$, root-of-unity closed forms for $M_j(t)$ and total population $M(t)$, global uniqueness, and $\frac{dM}{dt} = \lambda M_N(t) - \mu M(t)$.
- `Papers/arxiv_2112_00371/Asymptotics.lean` — Section 2.2 and Section 2.3: real parts of the $N$ mode exponents and strict dominance of the $k = 0$ mode, long-time limits ($t \to +\infty$) in the critical ($\mu = (2^{1/N} - 1)\lambda$), subcritical ($\mu > (2^{1/N} - 1)\lambda$), and supercritical ($\mu < (2^{1/N} - 1)\lambda$) regimes, asymptotic ratio $\lim_{t \to +\infty} M_1(t)/M_N(t) = 2^{(N-1)/N}$, strict growth-rate, prefactor, and Eq. (2.12) asymptotic comparison with the single-stage model ($N \ge 2$), nonlinear autonomous ODE for mean stage proportions $P_j(t) = M_j(t)/M(t)$, and closed-form steady-state distribution $P_j^* = 2^{(N-j)/N}(2^{1/N} - 1)$.
- `Papers/arxiv_2112_00371/Generations.lean` — Section 3 and Section 3.1: generation-tracking ODE system for $M^g_j(t)$ (Figure 3), truncated block lower-bidiagonal generator matrix $\mathbf{A}$ for $g = 0, \dots, G$ and matrix exponential solution $\mathbf{M}(t) = e^{\mathbf{A}t}\mathbf{n}_0$, total generation populations $M^g(t)$ and their ODEs, closed-form single-stage ($N_g = 1$) solution with distinct rates, closed-form Erlang solutions $M^g_j(t)$ and $M^g(t)$ for generation-independent parameters, per-generation extinction $\lim_{t \to +\infty} M^g_j(t) = 0$, infinite generation summation $\sum_{g=0}^\infty M^g_j(t) = M_j(t)$ with explicit $N = 1$ (exponential) and $N = 2$ ($\cosh/\sinh$) corollaries, and the pointwise inequality $M(t) < M^{(1)}(t)$ for $N \ge 2$ and $t > 0$.
- `Papers/arxiv_2112_00371/CytonModel.lean` — Section 3.2: Cyton model renewal fluxes $n^{\mathrm{div}}_g(t)$ and $n^{\mathrm{die}}_g(t)$, differential equations for expected generation counts $\widetilde{M}^g(t)$, uniqueness on $[0, +\infty)$, and inductive proofs that $n^{\mathrm{div}}_g(t) = \lambda_g M^g(t)$, $n^{\mathrm{die}}_g(t) = \mu_g M^g(t)$ in the exponential regime ($N_g = 1, \gamma_g = 1$) and $n^{\mathrm{div}}_g(t) = \lambda M^g_N(t)$, $n^{\mathrm{die}}_g(t) = \mu M^g(t)$ in the Erlang-division / exponential-death regime ($N_g = N, \gamma_g = 1$).
- `Papers/arxiv_2112_00371/Calibration.lean` — Section 4 and Section 5: density-dependent birth rate $\lambda(P) = \bar{\lambda} e^{-\delta P}$, generation-linear death rate $\mu_g = \alpha g$, merged $5+$ generation tail class and its telescoping ODE, standardized ABC-SMC calibration distance $d(\mathrm{model}, \mathrm{data} \mid \boldsymbol{\theta})$, and mean inter-division times $N_0 / \lambda_0$ and $N / \lambda$ as first moments of the $\mathrm{Gamma}(N, \lambda)$ distribution.

## Scope and Verification

- All definitions, equations, and mathematical derivations in Sections 2, 3, 4, and 5 of `arXiv:2112.00371v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Experimental CFSE datasets for OT-I and F5 murine T lymphocytes and numerical ABC-SMC posterior plots in Section 4 are empirical data and simulation outputs rather than mathematical theorems; all mathematical formulas appearing in Section 4 (Eqs. (4.1), (4.2), (4.3), the merged $5+$ generation sum, and mean division times $N_0/\lambda_0$, $N/\lambda$) are formalized.
- Minor printed formula discrepancies in `main.tex` (the omitted denominator factor in the critical total-population limit at `main.tex:348`, the missing $1/\sqrt{2}$ in the $N = 2$ $\sinh$ display at `main.tex:586`, and the $C_0$ and $\lambda^{N-1}$ factors in $M^0_N(t)$ at `main.tex:693`) are documented with counterexamples and exact statements in `## Formalization Notes`.

## Formalization Notes

1. **Section 2.2, Case 1 (`main.tex:348`): Missing denominator factor in the critical total-population limit.**
   - **Printed statement**: When $\mu = (2^{1/N} - 1)\lambda$, the preprint writes
     $$\lim_{t \to +\infty} M(t) = \frac{2^{\frac{1}{N}} C_0}{N}.$$
   - **Correction**: Summing the exact stage limits $\lim_{t \to +\infty} M_j(t) = 2^{(1-j)/N} C_0 / N$ for $j = 1, \dots, N$ (or taking the $k = 0$ term of Eq. (2.7), line 328, and Eq. (2.12), line 371) yields
     $$\lim_{t \to +\infty} M(t) = \sum_{j=1}^N \frac{2^{\frac{1-j}{N}} C_0}{N} = \frac{2^{\frac{1}{N}} C_0}{2 N \left(2^{\frac{1}{N}} - 1\right)}.$$
   - **Counterexample and formalization**: Taking $N = 1$, $C_0 = 1$, $\lambda = 1$, and $\mu = (2^{1/1} - 1)\lambda = 1$ gives $M(t) = 1$ identically, so $\lim_{t \to +\infty} M(t) = 1$, whereas $2^{1/1} C_0 / 1 = 2 \ne 1$. Both the counterexample (`Papers.arxiv_2112_00371.totalMean_critical_counterexample`) and the exact critical limit (`Papers.arxiv_2112_00371.tendsto_totalMean_critical`) are formalized in `Papers/arxiv_2112_00371/Asymptotics.lean`.

2. **Section 3.1 (`main.tex:586`): Missing factor $1 / \sqrt{2}$ in the $N = 2$ hyperbolic-sine expression for $M_2(t)$.**
   - **Printed statement**: In the $N = 2$ series expansion of Eq. (3.10), the middle expression writes
     $$M_2(t) = C_0 e^{-(\lambda + \mu)t} \sinh(\sqrt{2}\lambda t) = \frac{C_0}{\sqrt{2}} e^{-(\lambda + \mu)t} \frac{e^{\sqrt{2}\lambda t} - e^{-\sqrt{2}\lambda t}}{2}.$$
   - **Correction**: The middle expression omits the factor $1/\sqrt{2}$ present on the right-hand side and in line 580:
     $$M_2(t) = \frac{C_0}{\sqrt{2}} e^{-(\lambda + \mu)t} \sinh(\sqrt{2}\lambda t).$$
   - **Counterexample and formalization**: For $C_0 = 1$, $\lambda = 1$, $\mu = 0$, $t = 1$, the exact sum is $\frac{e^{-1}}{\sqrt{2}} \sinh(\sqrt{2}) \ne e^{-1}\sinh(\sqrt{2})$. Both the exact identity (`Papers.arxiv_2112_00371.hasSum_erlangGenStageMean_two`) and the counterexample (`Papers.arxiv_2112_00371.hasSum_erlangGenStageMean_two_erratum_counterexample`) are formalized in `Papers/arxiv_2112_00371/Generations.lean`.

3. **Section 3.2.2 (`main.tex:693`): Missing $C_0$ and shifted $\lambda$-exponent in $M^0_N(t)$.**
   - **Printed statement**: In comparing $n^{\mathrm{div}}_0(t)$ with $\lambda M^0_N(t)$, line 693 prints
     $$M^0_N(t) = \frac{\lambda^N t^{N-1}}{(N-1)!} e^{-(\lambda + \mu)t}.$$
   - **Correction**: By Eq. (3.8) (line 554) with $g = 0$ and $j = N$, the exact expression is
     $$M^0_N(t) = C_0 \lambda^{N-1} \frac{t^{N-1}}{(N-1)!} e^{-(\lambda + \mu)t},$$
     matching $n^{\mathrm{div}}_0(t) = \lambda M^0_N(t) = \frac{C_0 \lambda^N t^{N-1}}{(N-1)!} e^{-(\lambda+\mu)t}$ on lines 687 and 695.
   - **Counterexample and formalization**: For $N = 2$, $C_0 = 1$, $\lambda = 2$, $\mu = 0$, $t = 1$, $M^0_2(1) = 2e^{-2}$ whereas the printed formula gives $4e^{-2} \ne 2e^{-2}$ (`Papers.arxiv_2112_00371.cytonRates_erlang_zero_erratum_counterexample` and `cytonRates_erlang_eq` in `Papers/arxiv_2112_00371/CytonModel.lean`).

## Source & Attribution

- **Title**: *A multi-stage model of cell proliferation and death: tracking cell divisions with Erlang distributions*
- **Author(s)**: Giulia Belluccini, Martín López-García, Grant Lythe, Carmen Molina-París
- **Copyright**: Copyright © 2021 Giulia Belluccini, Martín López-García, Grant Lythe, Carmen Molina-París (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.00371 (`arXiv:2112.00371v1`); arXiv q-bio.CB (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
