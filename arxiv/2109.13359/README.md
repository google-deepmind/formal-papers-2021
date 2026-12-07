# Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, architecture properties, RePU approximation
theory, empirical risk certification theorems, unrestricted-parameter counterexamples,
control-Lyapunov extensions, comparison loss functionals, and benchmark dynamical systems from:

> Nathan Gaby, Fumin Zhang, and Xiaojing Ye, *"Lyapunov-Net: A Deep Neural Network Architecture for
> Lyapunov Function Approximation"*, `arXiv:2109.13359v2` (2021).

---

## Source & Attribution

- **Title**: *Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation*
- **Authors**: Nathan Gaby (Department of Mathematics and Statistics, Georgia State University),
  Fumin Zhang (School of Electrical and Computer Engineering, Georgia Institute of Technology), and
  Xiaojing Ye (Department of Mathematics and Statistics, Georgia State University)
- **Copyright**: Copyright © 2021 Nathan Gaby, Fumin Zhang, and Xiaojing Ye (retained under the
  source license)
- **Source**: [https://arxiv.org/abs/2109.13359](https://arxiv.org/abs/2109.13359), formalized
  version `arXiv:2109.13359v2`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source paper is licensed under CC BY 4.0 and provided "as-is"
  without warranties or representations of any kind, as described in Section 5 (Disclaimer of
  Warranties and Limitation of Liability) of the CC BY 4.0 legal code
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2109_13359.lean` and
  `Papers/arxiv_2109_13359/*.lean`) and companion documentation (`README.md`) are an AI-generated
  mathematical formalization adapted from `arXiv:2109.13359v2`. The adaptation translates the
  paper's definitions, lemmas, theorem statements, proofs, and benchmark dynamical systems into
  machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

---

## Scope & Overview

All definitions, lemmas, theorems, and counterexamples in this formalization are placed strictly
inside `namespace Papers.arxiv_2109_13359` and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, and `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms:

- **Section III Preamble & Section III-A (`Architecture.lean`)**: Formalizes autonomous dynamical
  systems $x' = f(x)$ on $\Omega \subseteq \mathbb{R}^d$, orbital derivatives $DV(x) \cdot f(x)$
  (via `Dynamics.orbitalDeriv`), positive definiteness, Lyapunov functions (Definition 1,
  ``), punctured domains $\Omega_\delta = \Omega \setminus B(0; \delta)$,
  $\delta$-accurate Lyapunov functions (Equation (1)) with trajectory decay and finite-time exit
  bounds, the Lyapunov-Net architecture $V_\theta(x) = |\phi_\theta(x) - \phi_\theta(0)| +
  \bar{\alpha}\|x\|$ (Equation (2), ``) instantiated both abstractly and on
  feedforward neural networks `NeuralNetwork.ANNChain d 1`, and Remarks 1–4.
- **Section III-B (`Risk.lean`)**: Formalizes the population Lyapunov risk (Equation (3),
  ``) and empirical $L^2$ and $L^1$ Lyapunov risk functionals (Equation (4),
  ``), together with exact zero-risk characterizations.
- **Section III-C (`RepuNetworks.lean`, `Approximation.lean`, `Certification.lean`,
  `CertificationCounterexamples.lean`)**: Formalizes the squared RePU activation
  $\mathrm{RePU}(x) = \max\{0, x\}^2$ (via `NeuralNetwork.repu 2`) and its $C^1$ regularity,
  layerwise $[-1, 1]$-bounded parameter reduction, exact polynomial synthesis, uniform $C^{1,1}$
  gradient bounds on bounded-weight RePU networks, universal $W^{1,\infty}(\Omega)$ approximation
  (Lemma 1, ``), density of bounded-weight RePU Lyapunov-Nets in $\mathcal{S}$
  under the $W^{1,\infty}(\Omega_\delta)$ norm (Lemma 2, ``), Assumptions 1 and
  2 with comparison classes $\mathcal{K}_\infty$ (`ODE.IsClassKInf`) and $\mathcal{L}$
  (`ODE.IsClassL`), orbital-derivative approximation on $\Omega_\delta$ (Lemma 3,
  ``, Equation (6)), finite relative-radius open-ball coverings of
  $\Omega_\delta$ (Lemma 4, ``), counterexamples to the unrestricted-$\Theta$
  Lipschitzness claim (line 471) and literal Theorem 1 over $\Theta = [-1, 1]^m$, the sharp
  repaired certification guarantee over the sign-definite parameter subset
  `signDefiniteParamSet c₀ δ` with a **proved** uniform orbital-derivative Lipschitz constant
  $M > 0$ and universal quantification over every Lemma 4 relative-ball covering (Theorem 1), and
  unconditional joint intended-domain non-vacuity in every dimension $d \ge 2$ (`0 < d`
  parametrically and `2 ≤ d` unconditionally). (`PolyApprox.lean` and the parameter-vector
  wrappers `affineLayerOfParams`/`annChainOfParams` in `Architecture.lean` remain local to
  this package because upstream `PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis`
  and `PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension` currently fail to build under
  Lean `v4.36.0`.)
- **Section III-D & Section IV (`Control.lean`, `Benchmarks.lean`)**: Formalizes closed-loop
  controlled systems $x' = f(x, u(x))$, componentwise $\beta \tanh$ box-constrained neural
  controllers, population and empirical Control-Lyapunov Function (CLF) risk functionals
  (Equation (7), ``), the 2D inverted pendulum benchmark with
  linear state-feedback control and sublevel Region of Attraction (ROA) forward invariance
  (reusing `Dynamics.sublevelSet`), the 2D curve-tracking system (Equations (8a)–(8b)), $k$-fold
  block-concatenated high-dimensional synthetic systems (10D and 30D), and the Deep Lyapunov
  (Equation (9), ``) and Neural Lyapunov (Equation (10),
  ``) comparison empirical risk functionals. Numerical training experiments,
  timing tables, and simulation plots in Section IV (Figures 1–3 and Table I) are empirical
  benchmarks and are not formalized as theorems.
- **Statement Discrepancies (`## Formalization Notes`)**: Six statement discrepancies in
  `arXiv:2109.13359v2` (origin non-differentiability in Assumption 2, $C^1$ target regularity in
  Lemma 1, the $\sqrt{d}$ factor and near-origin `(5a)` lower bound in Lemma 3, failure of uniform
  orbital-derivative Lipschitzness at line 471 and empirical-risk certification in Theorem 1 over
  unrestricted $\Theta = [-1, 1]^m$, the shifted curve-tracking equilibrium when $e = 0.15 \ne 0$
  in Section IV-B, and reversed hinge signs in the printed Deep Lyapunov comparison loss (9)) are
  documented in `## Formalization Notes` below alongside machine-checked counterexamples and sharp
  repaired theorems.

---

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2109_13359`.

| Paper Section / Item (`arXiv:2109.13359v2`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section III preamble & Section III-A: Definition 1 (``), Equation (1), Equation (2) (``), Remarks 1–4 | `Papers.arxiv_2109_13359.Architecture` | `orbitalDeriv`, `IsPositiveDefiniteOn`, `IsPositiveDefiniteAtOn`, `IsLyapunovFunctionOn`, `puncturedDomain`, `IsDeltaAccurateLyapunovOn`, `isLyapunovFunctionOn_iff_forall_pos_isDeltaAccurateLyapunovOn`, `trajectory_decay_on_puncturedDomain`, `trajectory_exit_time_le_on_puncturedDomain`, `lyapunovNet`, `isPositiveDefiniteOn_lyapunovNet`, `hasFDerivAt_lyapunovNet_of_gt`, `hasFDerivAt_lyapunovNet_of_lt`, `orbitalDeriv_lyapunovNet_of_gt`, `orbitalDeriv_lyapunovNet_of_lt`, `annScalarRealize`, `annLyapunovNet`, `isPositiveDefiniteOn_annLyapunovNet`, `genLyapunovNet`, `quadLowerBound`, `logLowerBound`, `lipschitzWith_lyapunovNet`, `lipschitzOnWith_lyapunovNet`, `lyapunovNetAt` |
| Section III-B: Equations (3)–(4) (``, ``) | `Papers.arxiv_2109_13359.Risk` | `posPart`, `lyapunovRisk`, `lyapunovRisk_eq_zero_of_orbitalDeriv_le`, `orbitalDeriv_le_of_lyapunovRisk_eq_zero`, `isLyapunovFunctionOn_lyapunovNet_of_lyapunovRisk_eq_zero`, `empiricalLyapunovRisk`, `empiricalLyapunovRiskL1`, `empiricalLyapunovRisk_eq_zero_iff`, `empiricalLyapunovRiskL1_eq_zero_iff` |
| Section III-C (RePU machinery): $\mathrm{RePU}(x) = \max(0, x)^2$, $\Theta = [-1, 1]^m$, exact polynomial synthesis, uniform $C^{1,1}$ bounds, parallel addition | `Papers.arxiv_2109_13359.RepuNetworks` | `repu2`, `contDiff_repu2`, `contDiff_annScalarRealize_repu2`, `boundedParamSet`, `toBoundedChain`, `realize_toBoundedChain`, `annChainToParams_toBoundedChain_mem_boundedParamSet`, `mvPolyRepuChain`, `exists_bounded_repu_annChain_eq_mvPolynomial`, `exists_uniform_fderiv_bounds_annScalarRealize_repu2`, `HasHalfBoundedLastLayer`, `SameArch`, `parallelAddBounded` |
| Section III-C: Lemma 1 (``), Lemma 2 (``), sign-definite parameter sets | `Papers.arxiv_2109_13359.Approximation` | `unitSymmCube`, `coordPartialDeriv`, `w1InftyENormOn`, `absFirstCoord`, `memSobolevBall_absFirstCoord`, `not_exists_repu_annChain_w1InftyENormOn_approx_absFirstCoord`, `not_exists_repu_annChain_memSobolevBall_approx_absFirstCoord`, `exists_bounded_repu_annChain_w1Infty_approx_of_contDiffOn`, `exists_bounded_repu_annChain_w1Infty_approx`, `positiveBranchParamSet`, `signDefiniteParamSet`, `lyapunovTargetSpace`, `exists_halfBounded_repu_lyapunovNet_w1Infty_approx_on_puncturedDomain`, `exists_bounded_repu_lyapunovNet_w1Infty_approx_on_puncturedDomain` |
| Section III-C: Assumptions 1–2 (``, ``), $\mathcal{K}_\infty$ & $\mathcal{L}$, Lemma 3 (``, ``), Lemma 4 (``), Repaired Theorem 1, joint non-vacuity | `Papers.arxiv_2109_13359.Certification` | `IsLipschitzEquilibriumFieldOn`, `IsClassKInfty`, `IsClassL`, `isLyapunovFunctionOn_of_comparison_bounds`, `not_differentiableAt_zero_of_norm_lower_bound`, `not_exists_contDiff_on_unitSymmCube_with_norm_squeeze`, `IsTargetLyapunovFor`, `lyapunovDecayRate`, `lyapunovDecayRateUnscaled`, `exists_coordPartialDeriv_bound_orbitalDeriv_exceeds_unscaled`, `not_exists_differentiableAt_zero_lyapunovNet_ge_alpha_norm`, `not_exists_repu_annLyapunovNet_ge_alpha_norm`, `exists_bounded_repu_lyapunovNet_orbitalDeriv_le`, `exists_relative_ball_cover_puncturedDomain`, `exists_lipschitz_orbitalDeriv_annLyapunovNet_on_signDefinite`, `certification_of_signDefinite_empiricalLyapunovRiskL1_minimizer`, `exists_zero_minimizer_and_isDeltaAccurateLyapunovOn_of_empiricalLyapunovRiskL1`, `exists_zero_minimizer_and_isDeltaAccurateLyapunovOn_of_empiricalLyapunovRisk`, `intended_domain_certification_nonvacuous`, `intended_domain_certification_witness` |
| Section III-C: Counterexamples to line 471 (uniform Lipschitzness on $\Theta$) and literal Theorem 1 over unrestricted $\Theta = [-1, 1]^m$ | `Papers.arxiv_2109_13359.CertificationCounterexamples` | `not_exists_uniform_lipschitz_orbitalDeriv_on_boundedParamSet`, `not_all_boundedParamSet_empiricalLyapunovRisk_minimizers_deltaAccurate` |
| Section III-D (``, Equation (7) ``) and Section IV-D (``) | `Papers.arxiv_2109_13359.Control` | `closedLoopField`, `annVecRealize`, `boundedTanhControl`, `IsControlLyapunovPairOn`, `clfLyapunovRisk`, `empiricalClfLyapunovRisk`, `invertedPendulumField`, `benchmarkInvertedPendulumField`, `linearControlPolicy`, `linearControlParams`, `annVecRealize_single_linearControlParams`, `sublevelROA`, `trajectory_mem_sublevelROA_of_orbitalDeriv_nonpos` |
| Section IV-B (``, ``, 10D/30D systems) and Section IV-C (``, Equations (9)–(10)) | `Papers.arxiv_2109_13359.Benchmarks` | `curveTrackingField`, `benchmarkCurveTrackingField`, `curveTrackingField_at_target`, `curveTrackingField_at_shifted_target`, `curveTrackingField_eq_zero_iff`, `concatVectorField`, `sumBlockCandidate`, `gruneEmpiricalRiskLiteral`, `gruneEmpiricalRiskLiteral_pos_of_ne_zero`, `gruneEmpiricalRisk`, `gruneEmpiricalRisk_eq_zero_iff`, `changEmpiricalRisk`, `changEmpiricalRisk_eq_zero_iff`, `changEmpiricalRisk_lyapunovNet_eq_zero_of_empiricalLyapunovRisk_eq_zero` |
| Section III-C (supporting $C^k$ polynomial approximation) | `Papers.arxiv_2109_13359.PolyApprox` | `exists_mvPolynomial_iteratedFDeriv_sub_lt_of_contDiffOn` |
| Top-level paper umbrella | `Papers.arxiv_2109_13359` | Re-exports `Architecture`, `Risk`, `PolyApprox`, `RepuNetworks`, `Approximation`, `Certification`, `CertificationCounterexamples`, `Control`, and `Benchmarks` |

---

## Formalization Notes

The notes below record six statement discrepancies identified while formalizing
Nathan Gaby, Fumin Zhang, and Xiaojing Ye, *"Lyapunov-Net: A Deep Neural Network Architecture for
Lyapunov Function Approximation"* (`arXiv:2109.13359v2`, compiled source
`lyapunov_net.tex`), together with the corresponding machine-checked
Lean 4 counterexamples (all proved under standard Lean axioms) and sharp repaired theorems inside
`namespace Papers.arxiv_2109_13359`.

### 1. Assumption 2 (``, Section III-C, `lyapunov_net.tex`:348–355) vs. Target Space $\mathcal{S}$

In Section III-C (`lyapunov_net.tex`:337, 348–355), on $\Omega = [-1, 1]^d$, Assumption 2 requires
$V^* \in C^1(\Omega; \mathbb{R})$ with $\alpha \|x\| \le V^*(x) \le \beta \|x\|$ (5a) and
$DV^*(x) \cdot f(x) \le -\gamma \|x\|$ (5b) for constants $\alpha, \beta, \gamma > 0$. Lemma 2
(``, `lyapunov_net.tex`:397) subsequently defines
$\mathcal{S} := \{\bar{g}(x) + \alpha \|x\| : \bar{g} \in C^1(\Omega; \mathbb{R}_+),\, \bar{g}(0) = 0\}$,
and the proof of Lemma 3 (``, `lyapunov_net.tex`:459) invokes $V^* \in \mathcal{S}$.

For any $d \ge 1$ and $\alpha > 0$, no function $V^*$ satisfying $\alpha \|x\| \le V^*(x) \le \beta \|x\|$
on $[-1, 1]^d$ can be differentiable at the interior point $0 \in (-1, 1)^d$: forcing $V^*(0) = 0$
yields opposite-sign difference quotients $\ge \alpha$ and $\le -\alpha$ along $\pm t e_1$. Every
$V^*(x) = \bar{g}(x) + \alpha \|x\| \in \mathcal{S}$ is instead $C^1$ on $\Omega \setminus \{0\}$
(and hence on every $\Omega_\delta$ for $\delta > 0$).

- **Counterexamples (`Certification.lean`)**:
  `Papers.arxiv_2109_13359.not_differentiableAt_zero_of_norm_lower_bound` and
  `Papers.arxiv_2109_13359.not_exists_contDiff_on_unitSymmCube_with_norm_squeeze`.
- **Repaired target class (`Certification.lean`)**:
  `Papers.arxiv_2109_13359.IsTargetLyapunovFor` places $V^* \in \mathcal{S}$
  (`Papers.arxiv_2109_13359.lyapunovTargetSpace d α`), requires (5a) on $[-1, 1]^d$ and (5b) on
  $[-1, 1]^d \setminus \{0\}$, and is jointly inhabited for every $d \ge 1$
  (`Papers.arxiv_2109_13359.isTargetLyapunovFor_normTargetLyapunov`).

### 2. Regularity Hypothesis in Lemma 1 (``, Section III-C, `lyapunov_net.tex`:382–393)

Lemma 1 (`lyapunov_net.tex`:382–393, citing Theorem 4.9 of Gühring, Kutyniok, and Petersen 2020)
states that for any $g$ with $\|g\|_{W^{1,\infty}(\Omega)} \le B$ and $\epsilon \in (0, 1/2)$, a
RePU feedforward network $\phi_\theta$ satisfies $\|\phi_\theta - g\|_{W^{1,\infty}(\Omega)} \le \epsilon$.
Because $\mathrm{RePU}(x) = \max\{0, x\}^2$ is $C^1(\mathbb{R})$, every RePU network $\phi_\theta$
is $C^1(\mathbb{R}^d)$ (`Papers.arxiv_2109_13359.contDiff_annScalarRealize_repu2`), so its partial
derivatives are continuous on $[-1, 1]^d$ and cannot approximate a non-$C^1$ function in
$W^{1,\infty}(\Omega)$ whose weak derivative has an interior jump, such as $g(x) = c |x_0|$
($0 < c \le B$). In Lemma 2 (``, `lyapunov_net.tex`:401–423), approximation is
needed only at $0$ and on $\Omega_\delta$ (where $\|x\| \ge \delta > 0$ is smooth), so smoothly
modifying $g$ inside $B(0; \delta/2)$ yields a $C^1$ target agreeing with $g$ on $\{0\} \cup \Omega_\delta$
and establishes Lemma 2 in full generality.

- **Counterexamples (`Approximation.lean`)**:
  `Papers.arxiv_2109_13359.w1InftyENormOn_absFirstCoord_le`,
  `Papers.arxiv_2109_13359.memSobolevBall_absFirstCoord`,
  `Papers.arxiv_2109_13359.not_exists_contDiff_w1InftyENormOn_approx_absFirstCoord`,
  `Papers.arxiv_2109_13359.not_exists_repu_annChain_w1InftyENormOn_approx_absFirstCoord`,
  `Papers.arxiv_2109_13359.not_exists_contDiff_memSobolevBall_approx_absFirstCoord`, and
  `Papers.arxiv_2109_13359.not_exists_repu_annChain_memSobolevBall_approx_absFirstCoord`.
- **Repaired Lemma 1 and Full Lemma 2 (`Approximation.lean`)**:
  `Papers.arxiv_2109_13359.exists_bounded_repu_annChain_w1Infty_approx_of_contDiffOn`,
  `Papers.arxiv_2109_13359.exists_bounded_repu_annChain_w1Infty_approx`, and
  `Papers.arxiv_2109_13359.exists_bounded_repu_lyapunovNet_w1Infty_approx_on_puncturedDomain`.

### 3. Dimension Factor $\sqrt{d}$ and Near-Origin Bound (5a) in Lemma 3 (``, Section III-C, `lyapunov_net.tex`:445–468)

Lemma 3 (`lyapunov_net.tex`:447–452) asserts for $\varepsilon \in (0, \frac{\gamma}{\sqrt{d} L_f})$
that some $\theta^* \in \Theta$ yields $V_{\theta^*}$ satisfying (5a) on $\Omega$ and
$DV_{\theta^*}(x) \cdot f(x) \le -a_{\gamma,\varepsilon} \|x\|$ on $\Omega_\delta$ with
$a_{\gamma,\varepsilon} := \gamma - \varepsilon L_f$. Two adjustments are needed:

1. **Missing $\sqrt{d}$ factor (line 452 vs. proof lines 465–466)**: Controlling coordinate partial
   derivatives by $\varepsilon$ bounds $\|DV_{\theta^*}(x) - DV^*(x)\|_2 \le \varepsilon \sqrt{d}$,
   giving the decay rate $a_{\gamma,\varepsilon} = \gamma - \varepsilon \sqrt{d} L_f$ used in the
   proof (lines 465–466) and matching $\varepsilon < \frac{\gamma}{\sqrt{d} L_f}$ (line 447).
2. **Near-origin lower bound (5a) for $d \ge 2$ when $0 < \bar{\alpha} < \alpha$**: Because
   $D\phi_{\theta^*}(0) : \mathbb{R}^d \to \mathbb{R}$ has a nontrivial kernel when $d \ge 2$,
   evaluating along $t v$ with $v \in \ker D\phi_{\theta^*}(0) \setminus \{0\}$ gives
   $V_{\theta^*}(t v) = \bar{\alpha} t \|v\| + o(t) < \alpha \|t v\|$ for small $t > 0$. On
   $\Omega$, $V_{\theta^*}$ instead satisfies the global lower bound $\bar{\alpha} \|x\| \le V_{\theta^*}(x)$
   together with $\alpha \|x\| - \varepsilon \le V_{\theta^*}(x) \le \beta \|x\| + \varepsilon$ on
   $\Omega_\delta$.

- **Counterexamples (`Certification.lean`)**:
  `Papers.arxiv_2109_13359.exists_coordPartialDeriv_bound_orbitalDeriv_exceeds_unscaled`,
  `Papers.arxiv_2109_13359.not_exists_differentiableAt_zero_lyapunovNet_ge_alpha_norm`, and
  `Papers.arxiv_2109_13359.not_exists_repu_annLyapunovNet_ge_alpha_norm`.
- **Repaired Lemma 3 (`Certification.lean`)**:
  `Papers.arxiv_2109_13359.exists_bounded_repu_lyapunovNet_orbitalDeriv_le` establishes both
  `lyapunovDecayRate d γ L_f ε` ($\gamma - \varepsilon \sqrt{d} L_f$) and
  `lyapunovDecayRateUnscaled γ L_f ε` ($\gamma - \varepsilon L_f$), along with positive definiteness
  on $\Omega$ and the $\varepsilon$-perturbed squeeze bounds on $\Omega_\delta$.

### 4. Uniform Orbital-Derivative Lipschitzness (`lyapunov_net.tex`:471) and Empirical-Risk Certification (Theorem 1, `lyapunov_net.tex`:495–511) over Unrestricted $\Theta = [-1, 1]^m$

Section III-C (`lyapunov_net.tex`:471) claims that for fixed architecture $V_\theta$ and bounded
weights $\Theta = [-1, 1]^m$, there exists $M > 0$ making $DV_\theta(\cdot) \cdot f(\cdot)$
$M$-Lipschitz on $\Omega$ for all $\theta \in \Theta$, and Theorem 1 (`lyapunov_net.tex`:495–511)
concludes that for a fixed finite covering set $X \subset \Omega_\delta$ from Lemma 4, every
minimizer $\hat{\theta} \in \Theta$ of $\hat{\ell}$ yields a $\delta$-accurate Lyapunov function.

Both statements fail over unrestricted $\Theta = [-1, 1]^m$ in every dimension $d \ge 2$, even for
$f(x) = -x$, $V^*(x) = \|x\|$ ($L_f = \alpha = \beta = \gamma = 1$) satisfying all standing
hypotheses of Assumptions 1–2: the absolute value $|\phi_\theta(x) - \phi_\theta(0)|$ creates a
jump discontinuity in $DV_\theta \cdot f$ across the level set $\{x \in \Omega_\delta : \phi_\theta(x) = \phi_\theta(0)\}$.
Using a fixed bounded-weight RePU architecture $c_0$ (independent of $N$ and $X$) combining a
Lemma 3 witness chain in parallel with a 3-layer directional bump family, one obtains (i) arbitrarily
close points in $\Omega_\delta$ with a uniform jump in $DV_{\hat{\theta}} \cdot f$ (disproving any
finite $M$), and (ii) for every finite collocation set $X \subset \Omega_\delta$, a bounded
parameter $\hat{\theta} \in [-1, 1]^m$ attaining exact zero $L^1$ and $L^2$ empirical risk (hence
globally minimizing both risks on $\Theta = [-1, 1]^m$) while placing a point $\delta u \in \Omega_\delta$
on the negative branch where $DV_{\hat{\theta}}(\delta u) \cdot f(\delta u) > 0$.

**Sharp repair**: Restricting the optimization domain to the sign-definite parameter subset
`Papers.arxiv_2109_13359.signDefiniteParamSet c₀ δ` ($\{\theta \in [-1, 1]^m : (\forall x \in \Omega_\delta,\, \phi_\theta(x) > \phi_\theta(0)) \lor (\forall x \in \Omega_\delta,\, \phi_\theta(x) < \phi_\theta(0))\}$)
retains the Lemma 3 witness $\theta^* \in \mathrm{positiveBranchParamSet}\;c_0\;\delta$, eliminates
the kink on $\Omega_\delta$, admits a **proved** uniform orbital-derivative Lipschitz constant
$M > 0$ derived from the uniform $C^{1,1}$ RePU gradient bounds, and restores the full Theorem 1
certification guarantee for every finite relative-ball covering $(N, X)$ from Lemma 4 without any
unproved Lipschitzness assumption.

- **Counterexamples (`CertificationCounterexamples.lean`)**:
  `Papers.arxiv_2109_13359.not_exists_uniform_lipschitz_orbitalDeriv_on_boundedParamSet` and
  `Papers.arxiv_2109_13359.not_all_boundedParamSet_empiricalLyapunovRisk_minimizers_deltaAccurate`.
- **Proved Uniform Lipschitz Constant, Repaired Theorem 1, and Joint Non-Vacuity (`Certification.lean`)**:
  `Papers.arxiv_2109_13359.exists_lipschitz_orbitalDeriv_annLyapunovNet_on_signDefinite`,
  `Papers.arxiv_2109_13359.certification_of_signDefinite_empiricalLyapunovRiskL1_minimizer`,
  `Papers.arxiv_2109_13359.exists_zero_minimizer_and_isDeltaAccurateLyapunovOn_of_empiricalLyapunovRiskL1`,
  `Papers.arxiv_2109_13359.exists_zero_minimizer_and_isDeltaAccurateLyapunovOn_of_empiricalLyapunovRisk`,
  `Papers.arxiv_2109_13359.intended_domain_certification_nonvacuous`, and
  `Papers.arxiv_2109_13359.intended_domain_certification_witness`.

### 5. Curve-Tracking Equilibrium Coordinates (Section IV-B, `lyapunov_net.tex`:592–605)

Equations (8a)–(8b) (`lyapunov_net.tex`:592–597) define
$\dot{\rho} = -\sin(\varphi)$, $\dot{\varphi} = (\rho - \rho_0)\cos(\varphi) - \mu\sin(\varphi) + e$
with $e = 0.15$, $\rho_0 = 1$, $\mu = 6.42$, while line 605 refers to the critical point $x^* = (1, 0)$.
At $(\rho_0, 0) = (1, 0)$, the field evaluates to $(0, e) = (0, 0.15) \ne (0, 0)$; the equilibrium
with $\varphi = 0$ is the shifted point $(\rho_0 - e, 0) = (0.85, 0)$ (agreeing with $(\rho_0, 0)$
when $e = 0$).

- **Verification (`Benchmarks.lean`)**:
  `Papers.arxiv_2109_13359.curveTrackingField_at_target`,
  `Papers.arxiv_2109_13359.curveTrackingField_at_shifted_target`, and
  `Papers.arxiv_2109_13359.curveTrackingField_eq_zero_iff`.

### 6. Hinge Term Signs in the Deep Lyapunov Comparison Risk (``, Section IV-C, `lyapunov_net.tex`:652–657)

Equation (9) (`lyapunov_net.tex`:652–656) prints the quadratic bound penalties as
$(20\|x_i\|^2 - V_\theta^{DL}(x_i))_+^2 + (V_\theta^{DL}(x_i) - 0.2\|x_i\|^2)_+^2$, whereas line 657
states the intended inequalities $0.2\|x\|^2 \le V_\theta^{DL}(x) \le 20\|x\|^2$. Because
$(z)_+ = 0 \iff z \le 0$, the printed hinge terms require $20\|x_i\|^2 \le V_\theta^{DL}(x_i) \le 0.2\|x_i\|^2$,
making the literal sum strictly positive whenever any sample point $x_{i_0} \ne 0$. Reversing the
signs inside the two bound penalties restores the exact equivalence with line 657.

- **Counterexample (`Benchmarks.lean`)**:
  `Papers.arxiv_2109_13359.gruneEmpiricalRiskLiteral_pos_of_ne_zero`.
- **Repaired Functional and Characterization (`Benchmarks.lean`)**:
  `Papers.arxiv_2109_13359.gruneEmpiricalRisk` and
  `Papers.arxiv_2109_13359.gruneEmpiricalRisk_eq_zero_iff`.
