# Formalization of `arXiv:2107.05860v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lidia Aceto and Paolo Novati, *"Exponentially convergent trapezoidal rules to approximate fractional powers of operators"*, `arXiv:2107.05860v1` (published in *Journal of Scientific Computing*, Vol. 91, article 55, 2022).

## Formalization Notes

The notes below record the mathematical statement discrepancies found while formalizing `Aceto_Novati_ArXiv2021.tex` (`arXiv:2107.05860v1`), together with compiling counterexamples satisfying the paper's standing assumptions and the amended theorems proved in the formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 3: Boundary Poles at $d = \pi/2$ in the Single-Exponential Bounds (`L385`, `` `L394`, `L403–414`, `` `L434`, `` `L465`)

- **Source location**: `Aceto_Novati_ArXiv2021.tex` (`arXiv:2107.05860v1`), Section 3, lines 382–468.
- **Note**: The integrand $g_{\lambda,\psi_{\mathrm{SE}}}(z) = e^{2\alpha z}(1 + e^{2z}\lambda)^{-1}$ is holomorphic on the open strip $\mathcal{D}_{\pi/2}$ (`differentiableOn_seIntegrandComplex_openStrip`), but possesses simple poles $x_k = -\frac{1}{2}\ln\lambda - i(2k+1)\frac{\pi}{2}$ on the boundary lines $\operatorname{Im} z = \pm \pi/2$.
  1. For $|\eta| < \pi/2$ and $\lambda \ge 1$, the denominator bound `\|(1 + e^{2(x+i\eta)}\lambda)^{-1}\| \le \min(1, e^{-2x})` (`L385`) and integrand bound `` (`L394`) fail when $|\eta| > \pi/4$ because $\cos(2\eta) < 0$ allows partial cancellation near $e^{2x}\lambda = 1$; at $\lambda = 1$, $x = 0$, $\eta = 3\pi/8$, we have $\|(1 + e^{2(0 + i\cdot 3\pi/8)})^{-1}\| = (2 - \sqrt{2})^{-1/2} > 1$.
  2. As $\eta \to (\pi/2)^-$, the horizontal $L^1$ integral diverges logarithmically near $-\frac{1}{2}\ln\lambda + i\frac{\pi}{2}$, so $g_{\lambda,\psi_{\mathrm{SE}}} \notin B(\mathcal{D}_{\pi/2})$ for every $\alpha \in (0, 1)$ and $\lambda > 0$ (`L403–414`).
  3. Taking $d = \pi/2$ in `` (`L434`) and `` (`L465`) is false at $\alpha = 1/2$, $\lambda = 1$, $h = \pi$, $M = N = 1$ ($n = 3$), where $\mathcal{E}_{1,1,\pi}(g_{1,\psi_{\mathrm{SE}}}) = \pi/\cosh\pi > 6 e^{-\pi}$ and $E_{1,1,\pi}(\mathcal{L}) \ge 2/\cosh\pi > \frac{12}{\pi} e^{-\pi\sqrt{3/2}}$ on both `benchmarkOp` (``) and `unboundedSeqOp`.
- **Compiling counterexamples** (`Papers/arxiv_2107_05860/SingleExponentialErrata.lean`):
  - `not_forall_seDenomBound_L385`
  - `not_forall_seIntegrandBound_st_L394`
  - `not_memHardyStrip_seIntegrandComplex_pi_div_two`
  - `not_forall_seTruncError_trexp_L434`
  - `seOperatorError_stima_L465_benchmarkOp_gt`, `seOperatorError_stima_L465_unboundedSeqOp_gt`, `not_forall_seOperatorError_stima_L465`
- **Repairs** (`Papers/arxiv_2107_05860/SingleExponential.lean`):
  - The literal bounds hold verbatim on $0 < d \le \pi/4$ (matching Bonito–Pasciak's choice $d = \pi/4$): `norm_seDenom_inv_le_pi_div_four`, `hardyStripNorm_seIntegrandComplex_le_pi_div_four`, `quadError_seIntegrand_le_pi_div_four`, and `opFracError_seTransform_balanced_le_pi_div_four`.
  - On every interior substrip $0 < d < \pi/2$, sharp amended bounds hold with the explicit factor $(\cos d)^{-1}$ (and $(1 - e^{-2\pi d/h})^{-1}$ for $\frac{e^{-t}}{2\sinh t}$): `norm_seDenom_inv_le_of_lt_pi_div_two`, `memHardyStrip_seIntegrandComplex`, `hardyStripNorm_seIntegrandComplex_le`, `quadError_seIntegrand_le`, `opFracError_seTransform_balanced_le`, `opFracError_seTransform_budget_le`, `opFracError_benchmarkOp_seTransform_le`, and `opFracError_unboundedSeqOp_seTransform_le`. In particular, every rate $2\sqrt{\pi d \alpha(1 - \alpha)} < \pi\sqrt{2\alpha(1 - \alpha)}$ is rigorously achieved uniformly across unbounded self-adjoint operators with $\sigma(\mathcal{L}) \subseteq [1, +\infty)$.

### 2. Section 4.1: Pointwise Denominator and Modulus Bounds (`L559`, `L565`)

- **Source location**: `Aceto_Novati_ArXiv2021.tex` (`arXiv:2107.05860v1`), Section 4.1, lines 556–568.
- **Note**: Applying the $\lambda = \tau$ bound from Okayama–Matsuo–Sugihara (`\cite[p. 388]{OK1}`) across $|\eta| < \operatorname{Im} x_0$ when $\lambda \ne \tau$ asserts
  $$\left|\frac{1}{1 + (\lambda/\tau)\exp(\pi\sinh(x + i\eta))}\right| \le \frac{1}{1 + (\lambda/\tau)\exp(\pi\sinh x \cos\eta)\cos(\frac{\pi}{2}\sin\eta)}$$
  and the resulting pointwise integrand bound (`L565`). However, when $\lambda \ne \tau$, the imaginary oscillation angle $\theta = \pi\cosh x \sin\eta$ differs from $\frac{\pi}{2}\sin\eta$ and can satisfy $\cos\theta < 0$ at $u = (\lambda/\tau)\exp(\pi\sinh x \cos\eta) = 1$. At $\lambda = e^\pi$, $\tau = 1$, $\eta = \pi/6 < \operatorname{Im} x_0$, $x = \operatorname{arsinh}(-2/\sqrt{3})$, one has $u = 1$ and $\theta = \pi\sqrt{7/3}/2 \in (3\pi/4, \pi)$, so $\|1 + (\lambda/\tau)\exp(\pi\sinh(x + i\eta))\| < 1$ while both right-hand sides are strictly smaller than $1$.
- **Compiling counterexamples** (`Papers/arxiv_2107_05860/DoubleExpSubstrip.lean`):
  - `not_forall_deDenomBound_L559`
  - `not_forall_deModulusBound_L565`
- **Repairs** (`Papers/arxiv_2107_05860/DoubleExpSubstrip.lean`): On every closed substrip $|\operatorname{Im} z| \le \eta < \operatorname{Im} x_0$, a uniform positive denominator lower bound $c(1 + u) \le \|1 + (\lambda/\tau)\exp(\pi\sinh(x+iy))\|$ holds (`exists_substrip_denom_lower_bound`), giving a uniform envelope bound (`exists_substrip_modulus_bound_deIntegrandComplex`) and `HasBiExpStripDecay` (`exists_hasBiExpStripDecay_deIntegrandComplex`).

### 3. Section 4.2: Unrestricted Hardy-Strip Norm Bound as $d \to (\operatorname{Im} x_0)^-$ (`L610`)

- **Source location**: `Aceto_Novati_ArXiv2021.tex` (`arXiv:2107.05860v1`), Section 4.2, lines 595–612.
- **Note**: Inequality `L610` bounds $\mathcal{N}(g_{\lambda,\psi_{\mathrm{DE}}}, d) \le \frac{\xi(d)}{\alpha(1-\alpha)}\lambda^{-\alpha}$ for $d < \operatorname{Im} x_0$. When $\lambda \ne \tau$, $\operatorname{Im} x_0 < \pi/2$ so $\xi(d)$ remains uniformly bounded on $(0, \operatorname{Im} x_0)$, whereas the pole at $x_0$ forces the boundary $L^1$ integral to diverge logarithmically as $d \to (\operatorname{Im} x_0)^-$.
- **Compiling counterexample** (`Papers/arxiv_2107_05860/DoubleExpScalarErrata.lean`):
  - `not_forall_hardyStripNorm_deIntegrandComplex_le_L610` (witnessed at $\alpha = 1/2$, $\lambda = e^\pi$, $\tau = 1$).
- **Repairs** (`Papers/arxiv_2107_05860/DoubleExpScalar.lean`):
  - The literal $\xi(d)$ bound holds on $0 < d \le \frac{1}{3}\operatorname{Im} x_0$ (`hardyStripNorm_deIntegrandComplex_le_xi_of_le_third`).
  - For every strip fraction $r \in (0, 1)$, a uniform bound $\frac{C(r)}{\alpha(1-\alpha)}\lambda^{-\alpha}$ with $C(r) = \mathrm{deStripBoundConst}\,r$ independent of $\alpha, \lambda, \tau$ holds for all $0 < d \le r\,\operatorname{Im} x_0$ (`hardyStripNorm_deIntegrandComplex_le_const`).

### 4. Section 4.2: Non-Monotone Tail Sums (`L645`) and Extraneous $h$ Factor (`L654`)

- **Source location**: `Aceto_Novati_ArXiv2021.tex` (`arXiv:2107.05860v1`), Section 4.2, lines 634–660.
- **Discrepancies**:
  1. Left and right tail integrals (`L641–646`, symmetric right tail `L649–659`): the envelope $x \mapsto \exp(\alpha\pi\sinh x)\cosh x$ fails to be monotone increasing on $(-\infty, -Mh]$ when $\alpha\pi < 1/2$ and $Mh < \operatorname{arsinh}(1/(\alpha\pi))$, so the discrete sum $h\sum_{\ell \le -M-1}$ is not bounded by the integral $\int_{-\infty}^{-Mh}$ without an extra hypothesis or additive $O(h)$ peak term (and symmetrically for $1 - \alpha$ and $Nh$). Under the paper's positive-integer assumption $M, N \ge 1$, at $\alpha = 10^{-5}$, $\lambda = \tau = 1$, $M = 1$, $h = 5$ (and symmetrically $\alpha = 1 - 10^{-5}$, $N = 1$, $h = 5$), the $k = 0$ tail sample at $x = \mp 10$ already exceeds the `L645` bound.
  2. Extraneous $h$ in `L654`: in `L654`, the integral $\int_{Nh}^{+\infty} \exp(-(1-\alpha)\pi\sinh x)\cosh x\,\mathrm{d}x$ is multiplied by a stray factor $h$ (dropped on the next line `L656`), rendering the literal intermediate inequality `L654` false even for $N \ge 1$, e.g., at $\alpha = 1/2$, $\lambda = \tau = 1$, $N = 1$, $h = 1/10$.
- **Compiling counterexamples** (`Papers/arxiv_2107_05860/DoubleExpScalarErrata.lean`):
  - `not_forall_leftTruncError_deIntegrand_le_L645`
  - `not_forall_rightTruncError_deIntegrand_le`
  - `not_forall_rightTruncError_le_mul_h_L654`
- **Repairs** (`Papers/arxiv_2107_05860/DoubleExpScalar.lean`):
  - Under $d \le \frac{1}{3}\operatorname{Im} x_0$ and the exact monotonicity regimes ($1/(2\pi) \le \alpha$ or $Mh \ge \operatorname{arsinh}(1/(\alpha\pi))$, and symmetrically for $1 - \alpha, N$), Proposition 1 (``–``) holds verbatim (`quadError_deIntegrand_le_prop1`).
  - Using a three-piece monotonicity envelope, `quadError_deIntegrand_le_unconditional` proves a completely unconditional bound valid for all $\alpha \in (0, 1)$, $r \in (0, 1)$, $0 < d \le r\,\operatorname{Im} x_0$, $M, N \in \mathbb{N}$, and $h > 0$, recovering the clean `L678–718` step-size estimates once $Mh \ge \operatorname{arsinh}(1/(\alpha\pi))$ and $Nh \ge \operatorname{arsinh}(1/((1-\alpha)\pi))$ (`quadError_deIntegrand_le_const_of_large_MN`, `quadError_deIntegrand_le_stepSize`).

### 5. Section 4.4.3 & Section 4.5: $\lambda = 1$ Asymptotic Exponent (`L1042–1044`) and Minimax Rate at $\tau^*$ (`L1100–1112`)

- **Source location**: `Aceto_Novati_ArXiv2021.tex` (`arXiv:2107.05860v1`), Section 4.4.3 (`L1036–1045`, ``) and Section 4.5 (`L1054–1120`, ``, ``, ``).
- **Discrepancies**:
  1. In `L1042` (``), omitting $-\ln(\ln\tau)$ from $\ln(c_2 n) - \ln(\ln\tau)$ gives $\ln\varphi(1, \tau) \sim -s_n^2 / \ln\tau$ in the slow-growth regime $\ln(\ln\tau) / \ln(c_2 n) \to 0$ (`tendsto_log_deErrorFactor_one_of_slow_tau`). On the Section 4.5 optimal scaling $\tau_n = \exp(c s_n / \sqrt{\alpha})$, however, $\ln\tau_n \asymp \sqrt{n/\ln n}$ gives $\ln(\ln\tau_n) / \ln(c_2 n) \to 1/2$, so $\ln(c_2 n) - \ln(\ln\tau_n) \sim \frac{1}{2}\ln(c_2 n)$ and the true $\lambda = 1$ exponent doubles to $-2 s_n^2 / \ln\tau_n$ (`tendsto_log_deErrorFactor_one_of_sn_tau`). (Balancing this exact exponent against $-3\sqrt{\alpha}s_n - \alpha\ln\tau_n$ yields quadratic root $c = (-3+\sqrt{17})/2$, proved in `deQuadBalance_true_unique_pos`, versus $(-3+\sqrt{13})/2 \approx 0.3028$ in `deQuadBalance_unique_pos`.)
  2. In `L1100–1112` (``, ``), the paper substitutes $\lambda^*$ (``) into the asymptotic `` at $\tau^* = \exp(0.3 s_n / \sqrt{\alpha})$ to write the heuristic approximations $\varphi(\lambda^*, \tau^*) \approx 2\exp(-3.3\sqrt{\alpha}s_n)$ and $E_{n,h}(\mathcal{L}) \approx \overline{K}_\alpha \exp(-3.3\sqrt{\alpha}s_n)$. Along the true minimax peak ray $\lambda_{\mathrm{peak}} = \tau^*(n)\exp(\sqrt{2}\,s_n/\sqrt{\alpha})$ ($\beta = \sqrt{2}$ minimizes $\beta + 2/\beta = 2\sqrt{2}$), $\ln\varphi(\lambda_{\mathrm{peak}}, \tau^*(n)) / (\sqrt{\alpha} s_n) \to -(0.3 + 2\sqrt{2}) \approx -3.1284 > -3.3$, so $\varphi(\lambda_{\mathrm{peak}}, \tau^*(n)) > \varphi(\lambda^*, \tau^*(n))$ eventually in $n$. Additionally, an operator quadrature rule `opFracQuad` must choose a single $\lambda$-independent scalar step size $h_n$ rather than $h(\lambda) = \frac{1}{n}\ln(4 d(\lambda,\tau) n / \mu)$.
- **Formalized witnesses and repairs** (`Papers/arxiv_2107_05860/DoubleExpMinimax.lean`, `Papers/arxiv_2107_05860/DoubleExpOperator.lean`):
  - Exact $\lambda = 1$ regime separation: `tendsto_log_deErrorFactor_one_of_slow_tau` (limit $-1$) vs. `tendsto_log_deErrorFactor_one_of_sn_tau` (limit $-2$).
  - Exact peak-ray comparison at $\tau^*$: `tendsto_log_deErrorFactor_approxLocalMax_deTauOpt` (`-3.3`) vs. `tendsto_log_deErrorFactor_crit_deTauOpt` (`-(0.3 + 2\sqrt{2})`) and `eventually_deErrorFactor_crit_gt_approxLocalMax`.
  - Using the uniform $\lambda$-independent step size `deUnifStepSize` defined from the cutoff strip width at $\Lambda_n = \tau_n \exp(\max(4, c + 1) s_n / \sqrt{\alpha})$, `opFracError_deScaledTransform_exp_tau_eventually_le` establishes uniform operator convergence across all self-adjoint $\mathcal{L}$ with $\sigma(\mathcal{L}) \subseteq [1, +\infty)$ for every $c_{\mathrm{target}} < \min(2/c,\, c + 2\sqrt{2})$. At $\tau^*$ ($c = 0.3$), this rigorously achieves prefactor $\overline{K}_\alpha$ (`deOpPrefactor`) and rate $-3\sqrt{\alpha} s_n$ (`opFracError_deScaledTransform_tauOpt_le_prefactor`, and any $c_{\mathrm{target}} < 0.3 + 2\sqrt{2}$); along the balanced scale $c = 2 - \sqrt{2}$, where $\min(2/c, c + 2\sqrt{2}) = 2 + \sqrt{2} \approx 3.4142$, it rigorously achieves both $\overline{K}_\alpha$ and the full `-3.3` exponent (`opFracError_deScaledTransform_balanced_eventually_le`).

## Source & Attribution

- **Title**: *Exponentially convergent trapezoidal rules to approximate fractional powers of operators*
- **Author(s)**: Lidia Aceto, Paolo Novati
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2107.05860 (`arXiv:2107.05860v1`); DOI: https://doi.org/10.1007/s10915-022-01837-4; Journal of Scientific Computing, Volume 91, article number 55, (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- All compiled definitions, constructions, inequalities, asymptotic limits, and operator convergence theorems in `Aceto_Novati_ArXiv2021.tex` (`arXiv:2107.05860v1`, Sections 1–4) are formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
  - Unbounded self-adjoint operators `L : H →ₗ.[ℂ] H` with `L.HasLowerBound 1` ($\sigma(\mathcal{L}) \subseteq [1, +\infty)$), `LinearPMap.rpow`, `LinearPMap.realSpectralPVM`, `HilbertBasis` expansions, and Bochner resolvent integrals.
  - Lund–Bowers strip Hardy class $B(\mathcal{D}_d)$ (`Quadrature.MemHardyStrip`) and infinite sinc quadrature error Theorem 2.20, contributed to `PaperLib.NumericalAnalysis.Quadrature.HardyStrip`.
  - Section 2 quadrature decompositions and Theorems 1–2, Section 3 single-exponential (SE) analysis, Section 4.1–4.5 double-exponential (DE) poles, substrip decay, Proposition 1, minimax error asymptotics, and uniform operator convergence.
  - Non-theorem empirical MATLAB experiments and heuristic approximations ($\approx$, Figures 1–4) are replaced where appropriate by exact asymptotic limits, rigorous upper bounds, and formal formalization notes counterexamples (see `## Formalization Notes`).

## Module Map

| Module | Contents & Key Declarations |
|:--- |:--- |
| [`PaperLib/NumericalAnalysis/Quadrature/HardyStrip.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Quadrature/HardyStrip.lean) | Lund–Bowers Hardy strip class `Quadrature.MemHardyStrip`, boundary norm `Quadrature.hardyStripNorm`, substrip integrability & monotonicity, `HasBiExpStripDecay` bridge, aliasing bound `Quadrature.norm_integral_sub_sincQuadInf_le_of_memHardyStrip` |
| [`Papers/arxiv_2107_05860.lean`](Papers/arxiv_2107_05860/) | Top-level umbrella module exporting all paper modules |
| [`Basic.lean`](Papers/arxiv_2107_05860/Basic.lean) | Section 2 scalar trapezoidal error split (`quadError_le_discretizationError_add_trunc`), conformal change of variables (`transformedIntegrand`, `integral_transformedIntegrand_Ioi`), and scalar resolvent integral (`scalarResolventIntegrand`, `scalarFracQuad`, `scalarFracError`) |
| [`OperatorSpectral.lean`](Papers/arxiv_2107_05860/OperatorSpectral.lean) | Unbounded self-adjoint operators (`hasLowerBound_one_iff_spectrum_subset`), bounded negative fractional powers (`opNegFracPower`, `opNegFracPower_eq_tsum_of_hilbertBasis`), Bochner resolvent representation (`opNegFracPower_eq_integral_invOneAddSmul`), spectral error bounds (`opFracError_le_of_scalarFracError_le`, `scalarFracError_le_opFracError_of_eigenvector`), `benchmarkOp`, and unbounded `unboundedSeqOp` on $\ell^2(\mathbb{N}, \mathbb{C})$ |
| [`SingleExponential.lean`](Papers/arxiv_2107_05860/SingleExponential.lean) | Theorems 1–2 (`discretizationError_re_le_of_memHardyStrip`, `quadError_re_le_of_memHardyStrip_exp_decay`), SE substitution (`seTransform`), analyticity on $\mathcal{D}_{\pi/2}$, literal bounds on $0 < d \le \pi/4$, and uniform $(\cos d)^{-1}$-repaired SE operator convergence on $0 < d < \pi/2$ |
| [`SingleExponentialErrata.lean`](Papers/arxiv_2107_05860/SingleExponentialErrata.lean) | Compiling counterexamples at $d = \pi/2$ for SE intermediate bounds, $B(\mathcal{D}_{\pi/2})$ non-membership, truncated error, and operator estimate on `benchmarkOp` and `unboundedSeqOp` |
| [`DoubleExpTransform.lean`](Papers/arxiv_2107_05860/DoubleExpTransform.lean) | DE substitution (`deTransform`, `deScaledTransform`), integrand (`deIntegrand`, `deIntegrandComplex`), horizontal strip identities, envelope `deEnvelopeG`, and DE parameters (`deXi`, `deMu`, `deStepSize`, `deConstK`, `dePrincipalPole`, `deStripWidth`, `deErrorFactor`) |
| [`DoubleExpPoles.lean`](Papers/arxiv_2107_05860/DoubleExpPoles.lean) | Complete DE pole classification (`dePole_iff_exists_int`), principal pole `dePrincipalPole` optimality & uniqueness, trigonometric pole identities, and asymptotic limits as $\lambda/\tau \to +\infty$ and $\tau \to +\infty$ |
| [`DoubleExpSubstrip.lean`](Papers/arxiv_2107_05860/DoubleExpSubstrip.lean) | Uniform denominator lower bounds (`exists_substrip_denom_lower_bound`), uniform substrip modulus bounds, `HasBiExpStripDecay` on $|\operatorname{Im} z| \le d < \operatorname{Im} x_0$, and counterexamples to L559/L565 |
| [`DoubleExpScalar.lean`](Papers/arxiv_2107_05860/DoubleExpScalar.lean) | `MemHardyStrip` for DE integrands, $\xi(d)$ bound on $0 < d \le \frac{1}{3}\operatorname{Im} x_0$, uniform $C(r)$ strip bound for all $r \in (0, 1)$, Proposition 1 (`quadError_deIntegrand_le_prop1`), unconditional bound (`quadError_deIntegrand_le_unconditional`), and $h = \frac{1}{n}\ln(4dn/\mu)$ error bounds |
| [`DoubleExpScalarErrata.lean`](Papers/arxiv_2107_05860/DoubleExpScalarErrata.lean) | Compiling counterexamples to unrestricted L610 as $d \to (\operatorname{Im} x_0)^-$, unrestricted tail bounds L645 (for $\alpha < 1/(2\pi)$ and small $Mh$), and stray factor $h$ in L654 |
| [`DoubleExpMinimax.lean`](Papers/arxiv_2107_05860/DoubleExpMinimax.lean) | Section 4.4 `deXi` bounds, critical-point derivative equation (`hasDerivAt_deAsympErr`, `deriv_deAsympErr_eq_zero_iff`), approximate local maximum `deApproxLocalMax` ($\lambda^*$), step condition (`eventually_deStepCond_approxLocalMax`), `deSn` ($s_n$), and logarithmic error asymptotics at $\lambda^*$ and $\lambda = 1$ |
| [`DoubleExpOperator.lean`](Papers/arxiv_2107_05860/DoubleExpOperator.lean) | Section 4.5 quadratic minimax balance (`deQuadBalance_unique_pos`, `deQuadBalance_true_unique_pos`), $\tau^*$ (`deTauOpt`), exact root `deTauOptExact`, operator prefactor `deOpPrefactor`, uniform step size `deUnifStepSize`, minimax peak ray $\beta = \sqrt{2}$, and uniform DE operator convergence (`opFracError_deScaledTransform_exp_tau_eventually_le`, `opFracError_deScaledTransform_tauOpt_le_prefactor`, `opFracError_deScaledTransform_balanced_eventually_le`, plus `benchmarkOp` and `unboundedSeqOp` specializations) |

## Verification

On the frozen commit, the entire formalization builds and passes scoped linting, module-system validation, axiom inspection, source/style/statement checks, and dual-pass audits with zero warnings and zero `sorry`s, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build --no-ansi -q PaperLib.NumericalAnalysis.Quadrature.HardyStrip 'Papers.arxiv_2107_05860'
lake exe runLinter --no-build PaperLib.NumericalAnalysis.Quadrature.HardyStrip 'Papers.arxiv_2107_05860'
lake env .lake/build/bin/module-system PaperLib.NumericalAnalysis.Quadrature.HardyStrip 'Papers.arxiv_2107_05860'
```
