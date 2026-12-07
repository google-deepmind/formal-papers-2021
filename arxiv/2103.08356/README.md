# The BLUES Function Method Applied to Partial Differential Equations and Analytic Approximants for Interface Growth Under Shear

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The BLUES function method applied to partial differential equations and analytic approximants for interface growth under shear*
- **Author(s)**: Jonas Berx, Joseph O. Indekeu
- **Copyright**: Copyright © 2021 Jonas Berx, Joseph O. Indekeu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.08356 (`arXiv:2103.08356v4`); DOI: https://doi.org/10.1103/PhysRevResearch.3.033113; Phys. Rev. Research 3, 033113 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes the analytical definitions, recursive approximation schemes, integral evaluations, Fourier mode expansions, perturbation-theory comparisons, and asymptotic size-excess formulas of `arXiv:2103.08356v4` in Lean 4 (`namespace Papers.arxiv_2103_08356`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical PDE simulations and plotted figures (`Figures 1–14`) are visual/numerical illustrations outside deductive verification, while the analytical formulations and exact asymptotic quantities reported alongside them (including the GVIM error limit $(16\mathrm{e})^{-1}$ and the benchmark size-excess sequence $\Delta^{(n=0,\dots,4)}_{\mathrm{BLUES}}$) are formalized and proved; the seven minor algebraic/typographical formula discrepancies in the compiled preprint are documented with explicit counterexamples and exact repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2103_08356.lean`](Papers/arxiv_2103_08356/): Top-level export module importing all formalization components.
- [`OperatorFramework.lean`](Papers/arxiv_2103_08356/OperatorFramework.lean): Section 2 general BLUES operator decomposition $\mathcal{R}_x = \mathcal{L}_{t,x} - \mathcal{N}_{t,x}$, one-dimensional heat kernel, space-time Duhamel convolution, recursive approximants $u^{(n)}$, initial-condition preservation, and spatially derivative-free specialization $\mathcal{L}_t u = u_t + \lambda u$.
- [`TestCasesRamosPorous.lean`](Papers/arxiv_2103_08356/TestCasesRamosPorous.lean): Sections 3.1 and 3.2 benchmark PDEs comparing exact solutions, the Adomian decomposition method (ADM), variational iteration method (VIM), Green-function VIM (GVIM), and BLUES iteration on the reaction–diffusion–convection equation $u_t - u_{xx} + u u_x + u(u+2) = 0$ with $u(x,0) = \mathrm{e}^{-x}$ (including the GVIM error limit $(16\mathrm{e})^{-1}$) and the quadratic porous medium equation with growth/decay $w_t - 2 w w_{xx} - 2 w_x^2 - \beta w = 0$ with $w(x,0) = x$.
- [`TestCasesBlackScholes.lean`](Papers/arxiv_2103_08356/TestCasesBlackScholes.lean): Section 3.3 nonlinear Black–Scholes equation $u_t + \frac{\sigma^2 s^2}{2} u_{ss}(1 + 2\rho s u_{ss}) + r s u_s - r u = 0$ comparing exact, ADM, VIM, GVIM, and BLUES approximants.
- [`GeneralNonlinearity.lean`](Papers/arxiv_2103_08356/GeneralNonlinearity.lean): Section 4 diffusion equation $u_t - D u_{xx} - u^m u_x^n = 0$ with Gaussian initial condition, spreading variance $\Sigma^2(t) = \sigma^2 + 2Dt$, first-order Duhamel reduction, and closed-form shifted Gaussian moments $\Xi(\alpha,\mu,n)$ in terms of Kummer's confluent hypergeometric function $_1F_1$ (`Complex.kummerM`) and physicist's Hermite polynomials $H_n$ (`Polynomial.physicistsHermite`).
- [`InterfaceGaussian.lean`](Papers/arxiv_2103_08356/InterfaceGaussian.lean): Section 5.1 and Appendix A minimalistic Burgers–KPZ shear interface growth model $u_t - D u_{xx} + \alpha u u_x + \beta u_x^2 = 0$ with Gaussian initial profile, closed-form first BLUES approximant in terms of $\exp$ and $\mathrm{erf}$ (`TauCeti.Real.erf`), parity decomposition, and integrated bump excess mass.
- [`InterfacePeriodic.lean`](Papers/arxiv_2103_08356/InterfacePeriodic.lean): Section 5.2 and Appendix B space-periodic initial condition $f(x) = \sin x$, Gaussian–trigonometric convolution identities, first and second BLUES approximants $u^{(1)}$ and $u^{(2)}$, and exact Fourier coefficients $a_0,\dots,a_4$ and $b_0,\dots,b_4$.
- [`InterfacePeriodicFourier.lean`](Papers/arxiv_2103_08356/InterfacePeriodicFourier.lean): Section 5.2 and Appendix B Fourier harmonic projection, long-time decay of positive harmonics, second-order perturbation theory hierarchy $u_{\mathrm{PT}}^{(2)}$ with exact heat damping, and second-order asymptotic size excess $\Delta^{(n=0,1,2)}_{\mathrm{BLUES}}$.
- [`SizeExcessKernel.lean`](Papers/arxiv_2103_08356/SizeExcessKernel.lean): Pure `Init`-only kernel-reducible rational and trigonometric-exponential polynomial arithmetic and decision checks supporting [`InterfacePeriodicSizeExcess.lean`](Papers/arxiv_2103_08356/InterfacePeriodicSizeExcess.lean).
- [`InterfacePeriodicSizeExcess.lean`](Papers/arxiv_2103_08356/InterfacePeriodicSizeExcess.lean): Equivalence of `bluesIter` at $n = 0, 1, 2$ with closed-form periodic approximants and exact rational evaluation at $D = \alpha = 1, \beta = -1$ of $\Delta^{(n=0,\dots,4)}_{\mathrm{BLUES}}$ (`0`, `1/4`, `25/96`, `9818293/40550400`, and `783426724572559095135349494055765093820463409/3322108186398257987231020009530877752115200000`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2103_08356/ErrataCounterexamples.lean) & [Formalization Notes](#formalization-notes): Verified counterexamples under standing assumptions and exact repairs for the seven compiled formula discrepancies in `arXiv:2103.08356v4`.

## Formalization Notes

The following typographical and algebraic discrepancies appear in the compiled LaTeX source (`BLUESPDE21JulyResub.tex`) of Jonas Berx and Joseph O. Indekeu, *The BLUES function method applied to partial differential equations and analytic approximants for interface growth under shear*, `arXiv:2103.08356v4` (*Phys. Rev. Research* 3, 033113 (2021)). Each discrepancy is accompanied by a verified counterexample in `Papers/arxiv_2103_08356/ErrataCounterexamples.lean` and the exact formula in the corresponding formalization module.

### 1. Nonlinear Black–Scholes First BLUES Approximant (`eq:black_scholes_blues_approximants`, line 516)

- **Compiled statement**: In the first $\mathrm{e}^{rt}$ constant coefficient of $u^{(1)}(s,t)$, the numerator of the $S_0$ term is printed with a plus sign:
  $$-\frac{S_0(4r + \sigma^2)}{16 r \rho}\mathrm{e}^{rt}.$$
- **Discrepancy**: Integrating the first residual step $u^{(1)} = u^{(0)} + \int_0^t \mathrm{e}^{r(t-\tau)} \mathcal{R}_s u^{(0)}\,d\tau$ yields $-\frac{S_0(4r - \sigma^2)}{16 r \rho}\mathrm{e}^{rt}$. With $(4r + \sigma^2)$, the $\mathrm{e}^{rt}$ and $\mathrm{e}^{2rt}$ terms fail to cancel to $f(s)$ at $t = 0$ whenever $S_0 \sigma^2 \ne 0$.
- **Counterexample & repair**: `bsBluesOnePrinted_ne_ic` evaluates at $r = 1, \sigma = 1, \rho = -2, S_0 = 4, s = 1, t = 0$, giving $u^{(1)}_{\mathrm{printed}}(1,0) = 11/4 \ne 5/2 = f(1)$. Replacing $4r + \sigma^2$ with $4r - \sigma^2$ restores $u^{(1)}(s,0) = f(s)$ and exact agreement with `bluesOdeIter` at $n = 1$ in `TestCasesBlackScholes.lean`.

### 2. Nonlinear Black–Scholes Second BLUES Approximant (`eq:black_scholes_blues_approximants`, line 518)

- **Compiled statement**: In the first $\mathrm{e}^{rt}$ coefficient of $u^{(2)}(s,t)$, the denominator is printed as $512 r \rho^3$:
  $$-\frac{S_0 (4r - \sigma^2)^2 (8r - \sigma^2)}{512 r \rho^3}\mathrm{e}^{rt}.$$
- **Discrepancy**: In the BLUES iteration $u^{(n+1)} = u^{(0)} + B \ast \mathcal{R}_s u^{(n)}$ with linear operator $\mathcal{L}_t u = u_t - r u$, every term in $u^{(0)}, u^{(1)}, u^{(2)}$ scales linearly with $\rho^{-1}$, whereas each integration of $\mathrm{e}^{rt}$ against $\mathcal{R}_s u^{(1)}$ divides by $r$, producing $512 r^3 \rho$ rather than $512 r \rho^3$. With $512 r \rho^3$, $u^{(2)}(s,0)$ fails to match $f(s)$ whenever $r^2 \ne \rho^2$.
- **Counterexample & repair**: `bsBluesTwoPrinted_ne_ic` evaluates at $r = 1, \sigma = 1, \rho = -2, S_0 = 4, s = 1, t = 0$, giving $u^{(2)}_{\mathrm{printed}}(1,0) = 9484/4096 \ne 5/2 = f(1)$. Replacing $512 r \rho^3$ with $512 r^3 \rho$ restores $u^{(2)}(s,0) = f(s)$ and exact agreement with `bluesOdeIter` at $n = 2$ in `TestCasesBlackScholes.lean`.

### 3. Nonlinear Black–Scholes First GVIM Approximant (`eq:black_scholes_gvim_approximants`, line 476)

- **Compiled statement**: In $u^{(1)}(s,t)$ for the generalized variational iteration method, the exponential factor is printed with a minus sign:
  $$u^{(1)}(s,t) = s - \frac{1}{8r\rho}\left(\frac{S_0}{2} + \sqrt{s S_0}\right)\left(\mathrm{e}^{-rt}(4r + \sigma^2) - \sigma^2\right) - \frac{\sqrt{s S_0}}{2\rho}.$$
- **Discrepancy**: For $\mathcal{L}_t u = u_t - r u$, the Green function is $G(\tau) = \Theta(\tau)\mathrm{e}^{r\tau}$, so the GVIM update $u^{(1)}(s,t) = u^{(0)}(s,t) - \int_0^t \mathrm{e}^{r(t-\tau)} \mathcal{N}_{t,s} u^{(0)}(s,\tau)\,d\tau$ produces $\mathrm{e}^{+rt}$ rather than $\mathrm{e}^{-rt}$ (consistent with the $+rt$ and $+2rt$ exponents in $u^{(2)}$ at lines 477–479).
- **Counterexample & repair**: `bsGvimOnePrinted_ne_recurrence` evaluates at $r = 1, \sigma = 2, \rho = -1, S_0 = 4, s = 1, t = \log 2$, proving $u^{(1)}_{\mathrm{printed}}(1,\log 2) = 2 \ne 8$ against both `blackScholesGvimOne` and the GVIM integral recurrence in `TestCasesBlackScholes.lean`.

### 4. Nonlinear Black–Scholes Second GVIM Approximant (`eq:black_scholes_gvim_approximants`, lines 477–479)

- **Compiled statement**: In $u^{(2)}(s,t)$ for the generalized variational iteration method, the $\mathrm{e}^{2rt}$ coefficient prints $-\frac{S_0(4r + \sigma^3)^2}{1024 r^3 \rho}\mathrm{e}^{2rt}$.
- **Discrepancy**: Computing $u^{(2)} = u^{(1)} - \int_0^t \mathrm{e}^{r(t-\tau)} \mathcal{N}_{t,s} u^{(1)}\,d\tau$ from the corrected $u^{(1)}$ gives $-\frac{S_0 \sigma^2 (4r + \sigma^2)^2}{1024 r^3 \rho}\mathrm{e}^{2rt}$: the printed formula omits the leading factor $\sigma^2$ and replaces $\sigma^2$ by $\sigma^3$ inside $(4r + \sigma^2)^2$, violating both dimensional consistency and the initial condition $u^{(2)}(s,0) = f(s)$.
- **Counterexample & repair**: `bsGvimTwoPrinted_ne_expected` proves at $r = 1, \sigma = 2, \rho = -1, S_0 = 4, s = 1$ both failure of the initial condition ($u^{(2)}_{\mathrm{printed}}(1,0) = 57/16 \ne 4 = f(1)$) and discrepancy at $t = \log 2$ ($u^{(2)}_{\mathrm{printed}}(1,\log 2) = 29/4 \ne 9$), matching `blackScholesGvimTwo` and `blackScholesGvimTwo_recurrence` in `TestCasesBlackScholes.lean`.

### 5. Odd Shifted Gaussian Moment Sign (`eq:lambda`, line 596)

- **Compiled statement**: For odd $n$, equation (65) (`eq:lambda`, line 596) prints
  $$\Xi(x,t,s,m,n) = \alpha^{-\frac{n+1}{2}} n \sqrt{\alpha c^2 x^2}\, \Gamma\!\left(\frac{n}{2}\right){}_1F_1\!\left(-\frac{n-1}{2}, \frac{3}{2}, -\alpha c^2 x^2\right).$$
- **Discrepancy**: Because $\sqrt{\alpha c^2 x^2} = |cx|\sqrt{\alpha}$ ignores the sign of $\mu = cx$, the formula yields the wrong sign whenever $x < 0$ (where $c(t,s) > 0$, $\alpha(t,s) > 0$). The exact moment $\int_{\mathbb{R}} y^{2k+1}\mathrm{e}^{-\alpha(y-\mu)^2}\,dy$ is odd in $\mu = cx$ and carries the factor $cx\sqrt{\alpha}$ rather than $\sqrt{\alpha c^2 x^2}$.
- **Counterexample & repair**: `xiOddPrinted_ne_shiftedGaussianMoment_of_neg` proves the sign mismatch for all $\alpha > 0, \mu < 0$ at $k = 0$ ($n = 1$), and `xiOddPrinted_ne_shiftedGaussianMoment` instantiates this at Section 4 parameters ($\sigma = D = 1, m = 0, n = 1, t = 2, s = 1, x = -1$). `GeneralNonlinearity.lean` proves the sign-exact identity `shiftedGaussianMoment_two_mul_add_one`.

### 6. Appendix B Second BLUES Fourier Coefficient $a_0(t)$ (`app:fourier`, line 911)

- **Compiled statement**: Line 911 prints
  $$a_0(t) = -\frac{\beta(1 - \mathrm{e}^{-2Dt})}{2D} - \frac{\beta(\alpha^2 + \beta^2)(1 - \mathrm{e}^{-2Dt})^3 (3 + \mathrm{e}^{-2Dt})}{96 D^3}.$$
- **Discrepancy**: Direct integration of the zeroth harmonic in $u^{(2)} = u^{(0)} + B \ast \mathcal{R}_x u^{(1)}$ yields $(1 - \mathrm{e}^{-2Dt})^3 (1 + 3\mathrm{e}^{-2Dt}) = 1 - 6\mathrm{e}^{-4Dt} + 8\mathrm{e}^{-6Dt} - 3\mathrm{e}^{-8Dt}$. For $D = \alpha = 1, \beta = -1$, the true formula gives $\lim_{t\to\infty} a_0(t)/2 = 25/96 \approx 0.2604$, matching the paper's own reported $\Delta^{(n=2)}_{\mathrm{BLUES}} = 0.2604$ in `eq:Delta` (line 820), whereas $(3 + \mathrm{e}^{-2Dt})$ yields $9/32 = 0.28125$.
- **Counterexample & repair**: `a0BluesPrinted_limit_ne_delta` verifies $\lim_{t\to\infty} a_{0,\mathrm{printed}}(t)/2 = 9/32 \ne 25/96$ at $D = \alpha = 1, \beta = -1$; the exact coefficient `a0Blues` and its limit are proved in `InterfacePeriodic.lean` and `InterfacePeriodicFourier.lean`.

### 7. Appendix B Second-Order Perturbation Theory Coefficients $a_1(t), a_3(t), b_3(t)$ (`app:fourier`, lines 923, 939, 971, 813, 980, 984)

- **Compiled statements**: Lines 923, 939, and 971 print
  $$a_1^{\mathrm{PT}}(t) = \frac{\alpha\beta(16 - 15\mathrm{e}^{-Dt} - 10\mathrm{e}^{-3Dt} + 9\mathrm{e}^{-5Dt})}{96 D^2}, \qquad a_3^{\mathrm{PT}}(t) = \frac{7\alpha\beta(2 - 5\mathrm{e}^{-3Dt} + 3\mathrm{e}^{-5Dt})}{120 D^2},$$
  $$b_3^{\mathrm{PT}}(t) = \frac{(3\alpha^2 - 4\beta^2)(2 - 5\mathrm{e}^{-3Dt} + 3\mathrm{e}^{-5Dt})}{120 D^2},$$
  and lines 813, 980, and 984 state that these second-order perturbation theory modes tend to nonzero constants as $t \to \infty$.
- **Discrepancy**: In second-order perturbation theory $u_{\mathrm{PT}}^{(2)} = u_{0,0} + \alpha u_{1,0} + \alpha^2 u_{2,0} + \beta u_{0,1} + \beta^2 u_{0,2} + \alpha\beta u_{1,1}$, each higher-order term satisfies $\partial_t u_{i,j} - D \partial_{xx} u_{i,j} = \mathrm{RHS}_{i,j}$ with $u_{i,j}(x,0) = 0$. Every spatial harmonic $p \ge 1$ is damped by $\mathrm{e}^{-p^2 D(t-s)}$, so $a_1^{\mathrm{PT}}(t) = a_1^{\mathrm{BLUES}}(t)$, $a_3^{\mathrm{PT}}(t) = a_3^{\mathrm{BLUES}}(t)$, and $b_3^{\mathrm{PT}}(t) = b_3^{\mathrm{BLUES}}(t)$, all of which decay exponentially to $0$ as $t \to \infty$ for $D > 0$.
- **Counterexamples & repairs**: `ptPrinted_limits_ne_zero` proves that the printed expressions tend to $-1/6$, $-7/60$, and $-1/60$ at $D = \alpha = 1, \beta = -1$ whereas `a1Pt`, `a3Pt`, and `b3Pt` tend to $0$; the exact forced heat-equation hierarchy and decay are proved in `InterfacePeriodicFourier.lean`.
