# Slow and Fast Minimal Speed Traveling Waves of the FKPP Equation with Chemotaxis (`arXiv:2102.06065v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christopher Henderson, *"Slow and fast minimal speed traveling waves of the FKPP equation with chemotaxis"*, `arXiv:2102.06065v2` (*Journal de Mathématiques Pures et Appliquées*, 2022, DOI: https://doi.org/10.1016/j.matpur.2022.09.004).

All definitions, kernel examples, intermediate lemmas, propositions, and main theorems from `negative_chemo.tex` are formalized inside `namespace Papers.arxiv_2102_06065` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional megatheorem axioms or unproved external hypotheses.

## Formalization Notes

Source analyzed: Christopher Henderson, *"Slow and fast minimal speed traveling waves of the FKPP equation with chemotaxis"*, `arXiv:2102.06065` (`negative_chemo.tex`).

All main theorems and propositions of `arXiv:2102.06065` hold as stated. Two minor parameter-range discrepancies in an introductory kernel example and an auxiliary slab-threshold formula are noted below together with their Lean counterexamples and amended formulations.

### 1. Remark 1.1(iii) (`negative_chemo.tex`, line 257): Algebraic Kernel Exponent Range

- **Compiled statement**: Remark 1.1(iii) lists the power-law kernel
  $$K(x) = -\frac{\mathrm{sign}(x)}{2}\left(1 + \frac{|x|}{k - 1}\right)^{-k}$$
  as an admissible choice of $K$ for $k > 2$.
- **Note**: Standing assumption `(1.4)` (`negative_chemo.tex`, lines 242–247) requires $K = \overline{K}'$ for some tail antiderivative $\overline{K}$ satisfying $(1 + |x|)\overline{K}(x) \in L^1(\mathbb{R})$. For $k > 1$, the unique integrable antiderivative vanishing at $\pm\infty$ is
  $$\overline{K}(x) = \frac{1}{2}\left(1 + \frac{|x|}{k - 1}\right)^{1 - k}.$$
  While $K \in L^1(\mathbb{R})$, $\|K\|_{L^1(\mathbb{R})} = 1$, and $\overline{K} \in L^1(\mathbb{R})$ hold for every $k > 2$, the weighted function $(1 + |x|)\overline{K}(x)$ behaves like $\frac{(k - 1)^{k - 1}}{2}|x|^{2 - k}$ as $|x| \to \infty$, which is integrable on $\mathbb{R}$ if and only if $k > 3$. At $k = 3 > 2$, $(1 + |x|)\overline{K}(x) \notin L^1(\mathbb{R})$.
- **Counterexample & adjusted formulation in Lean**:
  - Counterexample at $k = 3$: `Papers.arxiv_2102_06065.errata_algebraicKernel_three_not_admissible` in `Papers/arxiv-2102.06065/KernelExamples.lean`.
  - Repaired admissibility theorem for all $k > 3$: `Papers.arxiv_2102_06065.isAdmissibleKernel_algebraicKernel` in `Papers/arxiv-2102.06065/KernelExamples.lean`.

### 2. Slab Normalization Threshold `(3.1)` (`negative_chemo.tex`, line 793; Lemma 3.1, lines 831–839)

- **Compiled statement**: Section 3.1 introduces the finite-slab normalization parameter $\theta \in (0, \theta_0)$ with
  $$\theta_0 < \min\left\{\frac{1}{100},\, \frac{1 - \frac{2|\chi|}{\sigma}}{1 + \frac{|\chi|}{\sigma}}\right\},$$
  and Lemma 3.1 states the finite-slab upper bound and right-half monotonicity for $\theta \in (0, \theta_0)$ under the paper's standing parameter assumption `(1.5)` ($\sigma > 0$, $\chi < 1/2$, $\chi / \sigma < 1/2$).
- **Note**: Standing assumption `(1.5)` includes the repulsive regime $\chi \le 0$ with $|\chi| / \sigma \ge 1/2$ (for example $\chi = -1$, $\sigma = 1$, as well as the strongly repulsive regime $-\chi \gg 1$). Whenever $|\chi| / \sigma \ge 1/2$, the fraction $(1 - 2|\chi|/\sigma)/(1 + |\chi|/\sigma)$ is nonpositive, so no $\theta_0 > 0$ satisfies `(3.1)` and the interval $(0, \theta_0)$ is empty. In Lemma 2.3 (`negative_chemo.tex`, lines 677–684), the actual small-density monotonicity threshold is $(1 + |\chi|/(2\sigma))^{-1} > 0$ when $\chi \le 0$ and $(1 - 2\chi/\sigma)/(1 - \chi/\sigma)^2 > 0$ when $0 < \chi < \sigma / 2$.
- **Counterexample & adjusted formulation in Lean**:
  - Counterexample on `kellerSegelKernel` at $\chi = -1$, $\sigma = 1$ (satisfying all standing kernel and parameter assumptions): `Papers.arxiv_2102_06065.errata_theta0_nonpos_counterexample` in `Papers/arxiv-2102.06065/SlabBounds.lean`.
  - Repaired positive threshold `Papers.arxiv_2102_06065.slabMonThreshold` (`min (1 / 100) (monThreshold χ σ)`, proved strictly positive for all $\sigma > 0$ and $\chi / \sigma < 1/2$ in `slabMonThreshold_pos`), used in `slab_speed_lower_bound`, `exists_slabSolution`, and `exists_travelingWave_of_slab_seq` (while `slab_upper_bound` requires no upper bound on $\theta$ and `slab_deriv_nonpos_right` uses `θ < monThreshold χ σ`).

## Source & Attribution

- **Title**: *Slow and fast minimal speed traveling waves of the FKPP equation with chemotaxis*
- **Author(s)**: Christopher Henderson
- **Copyright**: Copyright © 2022 Christopher Henderson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.06065 (`arXiv:2102.06065v2`); DOI: https://doi.org/10.1016/j.matpur.2022.09.004; Journal de Mathématiques Pures et Appliquées
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Main Results

The source paper studies traveling-wave solutions $u(t, x) = u(x - c t)$ of the one-dimensional Fisher–KPP reaction-diffusion equation with nonlocal chemotaxis advection:
$$u_t + (v u)_x = u_{xx} + u(1 - u), \qquad v = \chi\,(K_\sigma * u), \qquad K_\sigma(x) = \frac{1}{\sigma} K\!\left(\frac{x}{\sigma}\right),$$
for an odd, piecewise monotone kernel $K \in L^1(\mathbb{R}) \cap L^\infty(\mathbb{R})$ normalized by $\|K\|_{L^1} = 1$, $K(0^+) = -1/2$, and $(1 + |x|)\overline{K}(x) \in L^1(\mathbb{R})$, under the standing parameter conditions $\sigma > 0$, $\chi < 1/2$, and $\chi / \sigma < 1/2$.

Headline results formalized:

1. **Admissible chemotaxis kernels (Remark 1.1)**: Admissibility of the Keller–Segel exponential kernel (`isAdmissibleKernel_kellerSegelKernel`), the compactly-supported indicator kernel (`isAdmissibleKernel_indicatorKernel`), the algebraic power-law kernel for the sharp range $k > 3$ (`isAdmissibleKernel_algebraicKernel`), and the stretched-exponential kernel for $\alpha \in (0, 1)$ (`isAdmissibleKernel_stretchedExpKernel`).
2. **Existence and universal speed lower bound (Proposition 1.3, Proposition 3.5, Proposition 3.6, Proposition 3.7)**: Leray–Schauder degree construction of finite-slab solutions on $[-a, a]$, compactness extraction as $a \to \infty$ (`exists_travelingWave_of_slab`), and universal lower bound $c \ge 2$ (`travelingWave_speed_ge_two`, `existence_and_speed_lower`).
3. **Slow minimal-speed traveling waves (Theorem 1.4, Proposition 3.8, Lemma 3.9, Lemma 3.10, Lemma 3.11)**: Weighted Poincaré inequalities on $H^1_{\mathrm{per}}([-a, a])$ (`TauCeti.W1p` with equal endpoint traces, `slab_poincare`) and $C^1$ periodic functions (`slab_poincare_c1`), uniform right-tail exponential decay (`slab_exponential_decay`), Krein–Rutman periodic principal eigenpair nonnegativity and origin growth bound (`slab_eigenvalue_bounds`, `slab_transformedEigenvalue_bounds`), finite-slab bound $c \le 2$ (`slab_slow_speed_upper`), and existence of minimal-speed traveling waves of exact Fisher–KPP speed $c = 2$ when $|\chi|(\sigma^{-1} + \sigma^2) < \varepsilon_0$ (`exists_slow_minimalSpeedTravelingWave`, `exists_slow_travelingWave`).
4. **Fast repulsive traveling waves (Theorem 1.5)**: Linear growth of the minimal wave speed $c \ge (1 - \varepsilon)|\chi|/2$ whenever $\sigma > A_\varepsilon$ and $\sigma / (-\chi) > A_\varepsilon$ (`travelingWave_fast_speed_lower`), together with concrete repulsive fast-wave existence witnesses (`exists_fast_travelingWave`, `kellerSegel_exists_arbitrarily_fast_travelingWave`).

Two minor statement discrepancies in `arXiv:2102.06065` (the exponent threshold $k > 3$ vs. $k > 2$ in Remark 1.1(iii) and the sign of the slab normalization threshold in `(3.1)` when $\chi \le 0$ and $|\chi|/\sigma \ge 1/2$) are documented with compiling counterexamples in `## Formalization Notes`. Two routine proof-internal algebra slips that leave surrounding lemma statements unchanged—the sign of $\tilde{v}_x / 2$ under the Liouville substitution in `(3.10)`–`(3.11)` (`SlowWave.lean` proves Lemma 3.9 for both signs) and $A^2 (a/2) = 48 / a^2$ on line 1719 (`PeriodicEigenvalue.lean`)—are handled directly in the proofs.

## Module Map

| Module | Primary declarations | Source correspondence (`negative_chemo.tex`) |
|:--- |:--- |:--- |
| `Kernel.lean` | `IsAdmissibleKernel`, `scaledKernel`, `advection`, `kernelMeasure`, `advectionDeriv`, `hasDerivAt_advection`, `abs_advection_le`, `abs_advectionDeriv_le`, `kellerSegelKernel`, `isAdmissibleKernel_kellerSegelKernel` | `(1.2)`, `(1.3)`, `(1.4)`, `(2.1)`, `Remark 1.1(i)`, `Lemma 2.2` |
| `KernelExamples.lean` | `indicatorKernel`, `isAdmissibleKernel_indicatorKernel`, `algebraicKernel`, `isAdmissibleKernel_algebraicKernel`, `errata_algebraicKernel_three_not_admissible`, `stretchedExpScale`, `stretchedExpKernel`, `isAdmissibleKernel_stretchedExpKernel` | `Remark 1.1(ii)–(iv)` |
| `LinearODE.lean` | `harnack_exp_bound_Icc`, `harnack_exp_bound_univ`, `pos_of_nonneg_secondOrderODE_Icc`, `pos_of_nonneg_secondOrderODE_univ`, `linearDirichletBVP`, `exists_subseq_tendstoLocallyUniformly_c2` | 1D elliptic/ODE maximum principle, Harnack, Dirichlet BVP, and $C^2_{\mathrm{loc}}(\mathbb{R})$ compactness |
| `FKPPAsymptotics.lean` | `logisticReaction`, `fkppFront`, `fkppDecayRate`, `fkpp_solution_logDeriv_zero_le` | Canonical speed-`2` Fisher–KPP front and log-derivative bound for `Lemma 3.10` |
| `TravelingWave.lean` | `standingParamBounds`, `IsTravelingWaveEquation`, `IsTravelingWave`, `IsMinimalSpeedTravelingWave`, `isTravelingWave_iff_solves_pde`, `travelingWave_upper_bound`, `travelingWave_advection_bounds`, `monThreshold`, `travelingWave_deriv_nonpos_of_lt`, `tendsto_one_atBot_of_travelingWaveEquation` | `(1.1)`, `(1.5)`, `Definition 1.2`, `(1.7)`, `Lemma 2.1`, `Lemma 2.2`, `Lemma 2.3`, `Lemma 2.4` |
| `WaveSpeedLower.lean` | `travelingWave_speed_ge_two` | `Proposition 3.7` |
| `SlabBounds.lean` | `slabExt`, `slabAdvection`, `slabAdvectionDeriv`, `slabMonThreshold`, `errata_theta0_nonpos_counterexample`, `IsSlabSolution`, `slab_upper_bound`, `slab_advection_bounds`, `slab_deriv_nonpos_right`, `slab_speed_upper_bound`, `slab_harnack`, `slab_speed_lower_bound` | `(3.1)`, `(3.2)`, `(3.3)`, `Lemma 3.1`, `(3.4)`, `Lemma 3.2`, `Lemma 3.3`, `Lemma 3.4` |
| `SlabBVP.lean` | `slabLinearProfile`, `slabOpenBox`, `slabOp`, `isCompactAdmissibleHomotopyOn_slabOp` | Leray–Schauder operator and homotopy setup for `Proposition 3.5` |
| `SlabExistence.lean` | `exists_slabSolution`, `exists_slabSolution_uniform_small` | `Proposition 3.5` |
| `WaveExistence.lean` | `exists_travelingWave_of_slab_seq`, `exists_travelingWave_of_slab`, `existence_and_speed_lower` | `Proposition 3.6`, `Proposition 1.3` |
| `PeriodicEigenvalue.lean` | `picone_rayleigh_eq_self`, `picone_rayleigh_le_of_tent_bound`, `exists_periodicPrincipalEigenpair` | `(3.12)`, `(3.13)`, `(3.20)` |
| `SlabDecay.lean` | `slab_exponential_decay_at`, `slab_exponential_decay` | `Lemma 3.10` |
| `SlabPoincare.lean` | `slab_poincare`, `slab_poincare_abs`, `slab_poincare_c1`, `slab_poincare_c1_abs` | `Lemma 3.11`, `(3.17)`, `(3.18)` |
| `SlowWave.lean` | `slabPotential`, `slabTransformedPotential`, `slab_eigenvalue_bounds`, `slab_transformedEigenvalue_bounds`, `slab_slow_speed_upper`, `exists_slow_travelingWave`, `exists_slow_minimalSpeedTravelingWave`, `kellerSegel_slow_minimalSpeedTravelingWave` | `Lemma 3.9`, `Proposition 3.8`, `Theorem 1.4` |
| `FastWave.lean` | `travelingWave_fast_speed_lower`, `exists_fast_travelingWave`, `kellerSegel_exists_arbitrarily_fast_travelingWave` | `Theorem 1.5` |
