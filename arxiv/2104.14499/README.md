# On Exact Solutions of Some Important Nonlinear Conformable Time-Fractional Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2104.14499v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture hypotheses.

## Formalization Notes

This file records mathematical discrepancies and real-domain clarifications encountered while
formalizing Erdoğan Mehmet Özkan, *On exact solutions of some important nonlinear conformable
time-fractional differential equations*, `arXiv:2104.14499v1` (`newarticle.tex`).

### 1. Prefactor Sign in Case 1 of the Riccati Solution (`arXiv:2104.14499v1`, Section 3, Step 4, Eq. (3.6), lines 113–116)

- **Compiled source statement**: Under $\lambda \ne 0$, $\mu \ne 1$ (integers, line 97), $\lambda \mu > 0$, and nonzero constants $C, D$ (line 131), Case 1 states that
  $$W(\varepsilon) = \sqrt{\frac{\mu}{\lambda}}\left(\frac{C\cos(\sqrt{\mu\lambda}\,\varepsilon) + D\sin(\sqrt{\mu\lambda}\,\varepsilon)}{D\cos(\sqrt{\mu\lambda}\,\varepsilon) - C\sin(\sqrt{\mu\lambda}\,\varepsilon)}\right)$$
  is a solution of Eq. (3.5), $W'(\varepsilon) = \mu + \lambda W(\varepsilon)^2$.
- **Note**: Using the principal real square root, $W'(\varepsilon) = \sqrt{\mu/\lambda}\,\sqrt{\mu\lambda}\bigl(1 + (N/M)^2\bigr) = |\mu| + |\lambda| W(\varepsilon)^2$. When $\lambda > 0$ and $\mu > 0$, this equals $\mu + \lambda W(\varepsilon)^2$. When $\lambda < 0$ and $\mu < 0$ (which also satisfies $\lambda\mu > 0$), $W'(\varepsilon) = -(\mu + \lambda W(\varepsilon)^2)$, opposite in sign to Eq. (3.5).
- **Lean counterexample**: At $\lambda = -1 \in \mathbb{Z} \setminus \{0\}$, $\mu = -2 \in \mathbb{Z} \setminus \{1\}$, $C = 1 \ne 0$, $D = 1 \ne 0$, and $\varepsilon = 0$ (where $\lambda\mu = 2 > 0$ and denominator $D\cos 0 - C\sin 0 = 1 \ne 0$), `Papers.arxiv_2104_14499.hasDerivAt_riccatiTrigRatio_neg_one_neg_two`, `Papers.arxiv_2104_14499.not_hasDerivAt_riccatiTrigRatio_neg_one_neg_two`, and `Papers.arxiv_2104_14499.not_isRiccatiSolOn_riccatiTrigRatio_neg` (`Papers/arxiv_2104_14499/ExpansionMethod.lean`) prove that $W'(0) = 4$ while $\mu + \lambda W(0)^2 = -4$.
- **Formalized statement**: `Papers.arxiv_2104_14499.isRiccatiSolOn_riccatiTrigRatio` proves Eq. (3.6) as written for $\lambda > 0$ and $\mu > 0$, while `Papers.arxiv_2104_14499.isRiccatiSolOn_riccatiTrigRatioSigned` proves that replacing the prefactor $\sqrt{\mu/\lambda}$ by $\sqrt{\mu\lambda}/\lambda$ (parallel to $-\sqrt{|\mu\lambda|}/\lambda$ in Eq. (3.7)) solves Eq. (3.5) across the entire $\lambda\mu > 0$ regime. Because every trigonometric solution in Section 4 uses only even powers $W^{\pm 2}$ (`Papers.arxiv_2104_14499.riccatiTrigRatio_sq_eq_signed`, `Papers.arxiv_2104_14499.laurentDegTwo_riccatiTrigRatio_eq_signed`), all Section 4 trigonometric PDE solutions remain valid for all $\lambda\mu > 0$ as written.

### 2. Sign of the $a_1 a_0$ Term in the Section 4.1 $(G'/G^2)^1$ Equation (`arXiv:2104.14499v1`, Section 4.1, line 170)

- **Compiled source statement**: Substituting the degree-two Laurent expansion Eq. (4.4) (``) and Eq. (3.5) (``) into $U'' + (k^2 - 1)U - U^2 = 0$ (``), line 170 lists the $(G'/G^2)^1$ coefficient equation as $2\mu\lambda a_1 + (k^2 - 1)a_1 - 2b_1 a_2 + 2a_1 a_0 = 0$ (and line 173 prints the exponent label of $6\lambda^2 a_2 - a_2^2 = 0$ as $-4$ rather than $4$).
- **Note**: Expanding $-U^2$ contributes $-2a_1 a_0 (G'/G^2)^1$ (symmetric with $-2b_1 a_0 (G'/G^2)^{-1}$ in line 167), so the $(G'/G^2)^1$ coefficient of $U'' + (k^2 - 1)U - U^2$ is $2\mu\lambda a_1 + (k^2 - 1)a_1 - 2b_1 a_2 - 2a_1 a_0$.
- **Lean counterexample**: `Papers.arxiv_2104_14499.boussinesq_w1_coeff_discrepancy` (`Papers/arxiv_2104_14499/Boussinesq.lean`) evaluates $U(\varepsilon) = 1 + W(\varepsilon)$ (`a₀ = 1, a₁ = 1, a₂ = b₁ = b₂ = 0, k = 1, λ = 1, μ = 0`) with $W(\varepsilon) = -1/\varepsilon$ solving $W' = W^2$ on $(0, \infty)$, verifying that the true $W^1$ coefficient is $-2$ whereas the printed expression evaluates to $+2$.
- **Formalized statement**: `Papers.arxiv_2104_14499.IsBoussinesqAlgSystem` uses $-2a_1 a_0$ (`Papers.arxiv_2104_14499.isBoussinesqReducedODEOn_laurentDegTwo`), and `Papers.arxiv_2104_14499.isBoussinesqPrintedAlgSystem_iff_algSystem` proves that whenever $\lambda \ne 0$, the $(G'/G^2)^4$ and $(G'/G^2)^3$ equations force $a_1 = 0$, so the solution set (Parameter Sets 1–6) is unaffected.

### 3. Real Parameters and Nonnegative Radicands for Real-Valued Traveling Waves (`arXiv:2104.14499v1`, Sections 3, 4.1, and 4.2, lines 97, 182–360, 443–731)

- **Compiled source statement**: Section 3 (line 97) specifies that $\lambda \ne 0$ and $\mu \ne 1$ are integers, while Section 4.1 Solutions 1(ii), 2(ii), 3(ii) state hyperbolic solutions under $\lambda\mu < 0$ with $k = \mp\sqrt{16\lambda\mu + 1}$ or $k = \mp\sqrt{4\lambda\mu + 1}$, Solutions 4(i), 5(i), 6(i) state trigonometric solutions under $\lambda\mu > 0$ with $k = \mp\sqrt{1 - 4\lambda\mu}$ or $k = \mp\sqrt{1 - 16\lambda\mu}$, and Section 4.2 Solutions 1–6 write $k = \mp c\sqrt{\lambda\gamma\mu}$ (Sets 1, 2, 5) or $k = \mp c\sqrt{-\lambda\gamma\mu}$ (Sets 3, 4, 6) without recording the sign condition on $\gamma$. In Figures 1 and 2 (lines 367 and 740), the paper itself evaluates at real parameters $\lambda = 0.5, \mu = -0.3$, $\mu = 1$, and $\gamma = \pm 1$.
- **Note**: Because the conformable fractional derivative in Section 2 is defined for real-valued functions $f \colon [0, \infty) \to \mathbb{R}$, real-valued traveling-wave solutions require real wave speeds $k \in \mathbb{R}$. For integers $\lambda, \mu \in \mathbb{Z}$, $\lambda\mu < 0$ implies $\lambda\mu \le -1$, so $16\lambda\mu + 1 \le -15 < 0$ and $4\lambda\mu + 1 \le -3 < 0$; symmetrically, $\lambda\mu > 0$ implies $\lambda\mu \ge 1$, so $1 - 4\lambda\mu \le -3 < 0$ and $1 - 16\lambda\mu \le -15 < 0$. Similarly, in Section 4.2, real wave speeds require $\lambda\gamma\mu \ge 0$ in Sets 1, 2, 5 and $-\lambda\gamma\mu \ge 0$ in Sets 3, 4, 6.
- **Lean counterexamples**:
  - `Papers.arxiv_2104_14499.boussinesq_no_real_speed_int_neg_set1`, `Papers.arxiv_2104_14499.boussinesq_no_real_speed_int_neg_set23`, `Papers.arxiv_2104_14499.boussinesq_no_real_speed_int_pos_set45`, and `Papers.arxiv_2104_14499.boussinesq_no_real_speed_int_pos_set6` (`Papers/arxiv_2104_14499/Boussinesq.lean`) prove that no real $k \in \mathbb{R}$ satisfies $k^2 = 16\lambda\mu + 1$ or $k^2 = 4\lambda\mu + 1$ for integers $\lambda\mu < 0$, nor $k^2 = 1 - 4\lambda\mu$ or $k^2 = 1 - 16\lambda\mu$ for integers $\lambda\mu > 0$.
  - `Papers.arxiv_2104_14499.coupled_no_real_speed_pos_neg_gamma` and `Papers.arxiv_2104_14499.coupled_no_real_speed_pos_pos_gamma` (`Papers/arxiv_2104_14499/CoupledBoussinesq.lean`) prove that no real $k \in \mathbb{R}$ satisfies $k^2 = 4\lambda\gamma\mu$ or $16\lambda\gamma\mu$ when $\lambda\mu > 0$ and $\gamma < 0$, nor $k^2 = -4\lambda\gamma\mu$ or $-16\lambda\gamma\mu$ when $\lambda\mu > 0$ and $\gamma > 0$.
- **Formalized statement**: Allowing real parameters $\lambda, \mu \in \mathbb{R}$ (consistent with Figures 1 and 2) and making the nonnegative-radicand hypotheses explicit ($0 \le 16\lambda\mu + 1$, $0 \le 4\lambda\mu + 1$, $0 \le 1 - 4\lambda\mu$, $0 \le 1 - 16\lambda\mu$ in Section 4.1, and $0 \le \lambda\gamma\mu$ or $0 \le -\lambda\gamma\mu$ with $\beta \ne 0$ in Section 4.2, including stationary rational waves $k = 0$ at $\mu = 0$) yields smooth real-valued PDE solutions on nonempty open domains across all 32 solution families (`Papers.arxiv_2104_14499.isConformableBoussinesqSolOn_boussinesqSol1`–`Papers.arxiv_2104_14499.isConformableBoussinesqSolOn_boussinesqSol16` and `Papers.arxiv_2104_14499.isCoupledConformableBoussinesqSolOn_coupledSol1`–`Papers.arxiv_2104_14499.isCoupledConformableBoussinesqSolOn_coupledSol16`).

## Source & Attribution

- **Title**: *On exact solutions of some important nonlinear conformable time-fractional differential equations*
- **Author**: Erdoğan Mehmet Özkan (Department of Mathematics, Yildiz Technical University, Istanbul, Turkey)
- **Source**: [https://arxiv.org/abs/2104.14499](https://arxiv.org/abs/2104.14499) (formalized version: `arXiv:2104.14499v1`, 26 April 2021)
- **Copyright**: Copyright © 2021 Erdoğan Mehmet Özkan, retained under the Creative Commons license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the `CC BY 4.0` legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2104_14499.lean`, `Papers/arxiv_2104_14499/`, and this `README.md` constitute an AI-generated formalization adapted from `arXiv:2104.14499v1` by translating and formalizing the paper's mathematical definitions, equations, algebraic parameter classifications, and exact traveling-wave solutions in Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

Every definition, theorem, ordinary differential equation reduction, algebraic parameter system,
and explicit traveling-wave solution family in `arXiv:2104.14499v1` is formalized unconditionally in
standard Lean axioms:

- **Conformable fractional calculus (Section 2)**: Khalil's conformable fractional derivative of
  order $\alpha$ defined directly via punctured difference-quotient limits, equivalence on
  $(0, \infty)$ with $t^{1-\alpha} f'(t)$, linearity, power rule for arbitrary real exponents,
  constant rule, Leibniz product rule, quotient rule, chain rules, sequential conformable
  derivatives, and fractional traveling-wave coordinate identities.
- **The $(G'/G^2)$-expansion method (Section 3)**: the differential ratio $G'/G^2$ and explicit
  antiderivative generating functions $G = -H^{-1}$, autonomous scalar Riccati equations
  $(G'/G^2)' = \mu + \lambda (G'/G^2)^2$ with real-analytic bootstrapping on open sets, homogeneous
  balancing degree rules yielding $M = 2$, degree-two Laurent expansions with exact second-order
  derivative formulas, and the trigonometric ($\lambda\mu > 0$), hyperbolic ($\lambda\mu < 0$), and
  rational ($\lambda \ne 0, \mu = 0$) solution families.
- **Conformable time-fractional Boussinesq equation (Section 4.1)**: classical space-time PDE
  formulation with temporal sequential $\alpha$-differentiability and $C^4$ spatial regularity,
  traveling-wave reduction to the fourth-order and twice-integrated second-order ODEs (including
  converse integration on preconnected open intervals), the 9-equation Laurent algebraic system and
  bidirectional classification of Parameter Sets 1–6, all 16 explicit trigonometric, hyperbolic,
  and rational exact solutions $u_1, \dots, u_{16}$ verified on open nonempty regular domains, and
  concrete non-constant witnesses at the Figure 1 parameter values.
- **Coupled conformable time-fractional Boussinesq system (Section 4.2)**: classical coupled PDE
  system formulation with temporal $\alpha$-differentiability and spatial $C^3 \times C^1$
  regularity, traveling-wave reduction through first integrals to the scalar second-order ODE
  $-k^2 U + \beta U^2 - \gamma U'' = 0$, the 9-equation Laurent algebraic system and bidirectional
  classification of Parameter Sets 1–6, all 16 explicit coupled solution pairs
  $(u_1, v_1), \dots, (u_{16}, v_{16})$ verified on open nonempty regular domains, and concrete
  non-constant witnesses at the Figure 2 parameter values.

Statement adjustments for prefactor sign conventions and real-radicand wave-speed conditions are
documented in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section (`arXiv:2104.14499v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Conformable fractional derivative, Theorem 1, Theorem 2 | `PaperLib/Analysis/FractionalCalculus/Conformable.lean` | `HasConformableDerivAt`, `ConformableDifferentiableAt`, `conformableDeriv`, `iteratedConformableDeriv`, `conformableDeriv_linear_comb`, `conformableDeriv_rpow`, `conformableDeriv_const`, `conformableDeriv_mul`, `conformableDeriv_div`, `conformableDeriv_comp_of_pos`, `conformableWaveCoord` |
| Section 3: Algorithm of the $(G'/G^2)$-expansion method, Steps 1–4, Eqs. (3.1)–(3.8) | `Papers/arxiv_2104_14499/ExpansionMethod.lean` | `Papers.arxiv_2104_14499.invSqDerivRatio`, `Papers.arxiv_2104_14499.balanceDerivDeg`, `Papers.arxiv_2104_14499.balanceMonomialDeg`, `Papers.arxiv_2104_14499.laurentExpansion`, `Papers.arxiv_2104_14499.laurentDegTwo`, `Papers.arxiv_2104_14499.iteratedDeriv_two_laurentDegTwo`, `Papers.arxiv_2104_14499.riccatiTrigRatio`, `Papers.arxiv_2104_14499.riccatiTrigRatioSigned`, `Papers.arxiv_2104_14499.riccatiHypRatio`, `Papers.arxiv_2104_14499.riccatiRatRatio`, `Papers.arxiv_2104_14499.riccatiTrigGen`, `Papers.arxiv_2104_14499.riccatiHypGen`, `Papers.arxiv_2104_14499.riccatiRatGen` |
| Section 4.1: Conformable time-fractional Boussinesq equation, Eqs. (4.1)–(4.4), Sets 1–6, Solutions 1–6 ($u_1$–$u_{16}$), Figure 1 | `Papers/arxiv_2104_14499/Boussinesq.lean` | `Papers.arxiv_2104_14499.IsConformableBoussinesqSolOn`, `Papers.arxiv_2104_14499.IsBoussinesqFourthOrderODEOn`, `Papers.arxiv_2104_14499.IsBoussinesqReducedODEOn`, `Papers.arxiv_2104_14499.IsBoussinesqAlgSystem`, `Papers.arxiv_2104_14499.isBoussinesqAlgSystem_iff_sets`, `Papers.arxiv_2104_14499.boussinesqSol1`–`Papers.arxiv_2104_14499.boussinesqSol16`, `Papers.arxiv_2104_14499.isConformableBoussinesqSolOn_boussinesqSol1`–`Papers.arxiv_2104_14499.isConformableBoussinesqSolOn_boussinesqSol16` |
| Section 4.2: Coupled conformable time-fractional Boussinesq equations, Eqs. (4.5)–(4.10), Sets 1–6, Solutions 1–6 ($(u_1,v_1)$–$(u_{16},v_{16})$), Figure 2 | `Papers/arxiv_2104_14499/CoupledBoussinesq.lean` | `Papers.arxiv_2104_14499.IsCoupledConformableBoussinesqSolOn`, `Papers.arxiv_2104_14499.IsCoupledWaveODESystemOn`, `Papers.arxiv_2104_14499.IsCoupledIntegratedSystemOn`, `Papers.arxiv_2104_14499.IsCoupledScalarODEOn`, `Papers.arxiv_2104_14499.IsCoupledAlgSystem`, `Papers.arxiv_2104_14499.isCoupledAlgSystem_iff_sets`, `Papers.arxiv_2104_14499.coupledSolU1`–`Papers.arxiv_2104_14499.coupledSolU16`, `Papers.arxiv_2104_14499.coupledSolV1`–`Papers.arxiv_2104_14499.coupledSolV16`, `Papers.arxiv_2104_14499.isCoupledConformableBoussinesqSolOn_coupledSol1`–`Papers.arxiv_2104_14499.isCoupledConformableBoussinesqSolOn_coupledSol16` |
| Top-level paper export | `Papers/arxiv_2104_14499.lean` | Re-exports all modules above |
