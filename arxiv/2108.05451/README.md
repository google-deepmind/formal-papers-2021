# Mean Field Analysis of Hypergraph Contagion Models (`arXiv:2108.05451`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Desmond John Higham and Henry-Louis de Kergorlay, *Mean Field Analysis of Hypergraph Contagion Models* (`arXiv:2108.05451`, single version `2021-08-11`), covering Sections 2–6 and Section 8 completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Mean Field Analysis of Hypergraph Contagion Models*
- **Author(s)**: Desmond J. Higham, Henry-Louis de Kergorlay
- **Copyright**: Copyright © 2021 Desmond J. Higham, Henry-Louis de Kergorlay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.05451 (`arXiv:2108.05451v1`, version `v1`, `2021-08-11`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Formalized scope**: All mathematical definitions, constructions, lemmas, propositions, theorems, and corollaries in Sections 2–6 and Section 8 of `main.tex` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Hypergraph V`, `Matrix`, `EuclideanSpace ℝ V`, `ODE.boxCube V 0 1`, `ConcaveOn`, and `ProbabilityTheory.IsMarkovJumpProcess` carriers.
- **Computational section boundary**: Section 7 (Figures 1–8) reports empirical Euler ODE integrations and Monte Carlo stochastic simulations rather than formal mathematical claims and is outside the theorem formalization scope.
- **Repaired hypotheses & domains**: Seven discrepancies in the source preprint (involving uncoupled expectations, omitted Lipschitz/quasimonotone hypotheses, global stability outside the physical invariant cube `[0, 1]^V`, binomial coefficient indices in Lemma 5.1/5.2, positivity of alternating differences in Lemma 5.3, and the collective-contagion partial-derivative bound) are documented with explicit compiling counterexamples in [Formalization Notes](#formalization-notes) and [`ErrataCounterexamples.lean`](Papers/arxiv_2108_05451/ErrataCounterexamples.lean), alongside the repaired theorems on `[0, 1]^V` and corrected algebraic/Lyapunov proofs.

## Module Inventory

| Module | Contents |
| :--- | :--- |
| `PaperLib.Analysis.ODE.CooperativeComparison` | Paper-independent hypercube `[l, u]^V` invariance & global forward existence, Kamke–Müller cooperative ODE system comparison (`ODE.IsEuclideanQuasimonotoneOn`), entrywise symmetric eigenvalue bound, and non-cooperative / backward counterexamples |
| [`Papers/arxiv_2108_05451.lean`](Papers/arxiv_2108_05451/) | Public root export module for the paper formalization |
| [`Papers/arxiv_2108_05451/Defs.lean`](Papers/arxiv_2108_05451/Defs.lean) | Hypergraph incidence & co-membership matrices ($W$, $W^{(s)}$), Bernoulli subset probability `psi`, vector fields (`mfField`, `upperField`, `altField`, `multiMfField`), scalar rate helpers (`cfRate`, `collectiveRate`), discrete concavity slopes, box invariance, and `[0, 1]^V` Lipschitz bounds |
| [`Papers/arxiv_2108_05451/BernoulliIdentities.lean`](Papers/arxiv_2108_05451/BernoulliIdentities.lean) | Corrected inclusion-exclusion identity (`lemma_bernoulli_sum`), partial derivatives (`psiPartialDeriv`), Abel summation (`sum_f_mul_psiPartialDeriv_eq_abel`), alternating forward-difference polynomial expansion (`lemma_rewrite_sum_partials`), and cube derivative/expectation bounds |
| [`Papers/arxiv_2108_05451/ExactProcess.lean`](Papers/arxiv_2108_05451/ExactProcess.lean) | SIS hypergraph CTMC Markov generator (`sisGeneratorMatrix`), non-decoupled Kolmogorov forward equation (`expectedInfection_nonDecoupling_deriv_eq`), repaired linear extinction in mean (`thm_vanishing_exact_linear`), scalar & cooperative ODI comparison (`thm_odi`, `thm_odi_system_forward`, `cor_odi_system_forward`, `thm_vanishing_upper_boxCube`), concave survival bound (`thm_exact_concave_decay`), and expected extinction time bound (`cor_exact_extinction_time`) |
| [`Papers/arxiv_2108_05451/MeanFieldStability.lean`](Papers/arxiv_2108_05451/MeanFieldStability.lean) | Full Fréchet Jacobian (`mfJacobian`, `hasFDerivAt_mfField`), local exponential stability (`thm_local_stability`), concave global stability on `[0, 1]^V` via quadratic Lyapunov and Hartman contraction (`thm_global_stability_concave_boxCube`, `thm_global_stability_concave_contraction`), collective contagion global stability (`thm_global_stability_collective_boxCube`), and threshold comparison (`sec_compare_threshold_le_deriv`) |
| [`Papers/arxiv_2108_05451/MultiType.lean`](Papers/arxiv_2108_05451/MultiType.lean) | Multi-type hyperedge partition matrices (`multiWeightedMatrix`), single-type specialization, linearization at `0` (`multiMfJacobianAtZero`, `hasFDerivAt_multiMfField_zero`), local stability (`thm_multi_local_stability`), and global `[0, 1]^V` stability for concave and collective multi-type models |
| [`Papers/arxiv_2108_05451/ErrataCounterexamples.lean`](Papers/arxiv_2108_05451/ErrataCounterexamples.lean) | Explicit genuine-carrier counterexamples (`erratum1_exact_decoupling_false` through `erratum7_collective_partial_bound_false`) corresponding to [Formalization Notes](#formalization-notes) |

## Statement Correspondence

| Source Reference (`main.tex`) | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| §2, Eqs. (2.1)–(2.6) (`eq:Xinf`) | Hypergraph SIS CTMC generator, active hyperedges, state-dependent infection rate $\lambda_i(x)$ | `activeEdges`, `infectionRate`, `sisRateKernel`, `sisGeneratorMatrix`, `sisGeneratorMatrix_isMarkovGenerator` |
| §3, Eqs. (3.1)–(3.3) (`eq: exact mf`, `eq:indep`) | Exact expected process derivative (non-decoupled repair) & Bernoulli subset polynomial $\Psi(h, l)$ | `expectedInfection`, `expectedInfection_nonDecoupling_deriv_eq`, `psi`, `sum_psi_eq_one`, `sum_mul_psi_eq_sum` |
| §3, Eqs. (3.4)–(3.5) (`eq:dynamical system`, `eq:gidef`) | First-order mean field ODE vector field $g$, `[0, 1]^V` invariance & global well-posedness | `mfField`, `mfField_inward_boxCube`, `lipschitzOnWith_mfField` |
| §4, `W`, Definition 4.1 | Co-membership matrix $W = \mathcal{I}\mathcal{I}^\top$, PSD/symmetry, peak rate constant $c_f$ | `coMembershipMatrix`, `coMembershipMatrix_posSemidef`, `cfRate`, `le_cfRate_mul`, `cfRate_le_of_concaveOn` |
| §4, Theorem 4.1 (`thm: ODI`) | Scalar ODE differential inequality comparison (repaired with Lipschitz hypothesis) | `thm_odi_on_Icc`, `thm_odi` |
| §4, Theorem 4.2 (`thm: ODI system result`) | System ODE comparison (repaired with quasimonotonicity, `[0, 1]^V` Lipschitz, forward $t \ge t_0$) | `thm_odi_system_forward`, `ODE.kamkeComparison_le_of_le` |
| §4, Corollary 4.1 (`cor: ODI system result`) | Autonomous forward system ODE comparison on `[0, 1]^V` | `cor_odi_system_forward`, `ODE.kamkeComparison_le_on_Ici` |
| §4, Eqs. (4.3)–(4.5), Theorem 4.3 (`thm: vanishing condition for exact mean field model`) | Quadratic upper system $\tilde{g}$ on `[0, 1]^V` & repaired linear CTMC extinction in mean | `upperField`, `thm_vanishing_upper_boxCube`, `expectedInfection_deriv_le_linear`, `thm_vanishing_exact_linear` |
| §5, Theorem 5.1 (`thm: local stability`), Eqs. (5.2)–(5.3) | Mean field Fréchet Jacobian $\nabla g(p)$, evaluation at $0$, local exponential stability | `mfJacobian`, `hasFDerivAt_mfField`, `mfJacobian_zero_eq`, `mfJacobian_zero_isHurwitzStable`, `thm_local_stability` |
| §5, Lemma 5.1 (`lemma: bernouilli sum`) | Inclusion-exclusion expansion of $\Psi(h, l)$ (repaired with $\binom{k}{l}$) | `lemma_bernoulli_sum` |
| §5, Lemma 5.2 (`lemma: rewrite sum of partials in terms of x_k`) & Abel identity | Partial derivative $\partial\Psi/\partial p_{j_0}$ & forward-difference / Abel-summation identities | `psiPartialDeriv`, `hasDerivAt_psi_coord`, `forwardDiffCoeff`, `sum_f_mul_psiPartialDeriv_eq_abel`, `lemma_rewrite_sum_partials` |
| §5, Lemma 5.3 (`lemma: x_k negative`) & bounds | Sharp $[0, 1]^V$ derivative & expectation bounds via Abel summation | `sum_f_mul_psiPartialDeriv_le`, `sum_f_mul_psiPartialDeriv_nonneg`, `sum_f_mul_psi_le_one_mul_sum` |
| §5, Theorem 5.2 (`thm: global stability concave`) | Global asymptotic stability on `[0, 1]^V` for concave $f$ (Lyapunov & Hartman contraction) | `thm_global_stability_concave_boxCube`, `mfJacobian_lpLogNorm_le`, `thm_global_stability_concave_contraction` |
| §5, Theorem 5.3 (`thm: global stability collective`) | Global asymptotic stability on `[0, 1]^V` for collective contagion $c_2 \mathbf{1}_{x \ge c_1}$ | `collectiveRate`, `sum_psi_filter_ge_le`, `thm_global_stability_collective_boxCube` |
| §6, Eqs. (6.1)–(6.3) | Alternative mean field vector field $\hat{g}$ & threshold comparison $f(1) \le f'(0)$ | `altField`, `concaveOn_one_le_hasDerivWithinAt_zero`, `sec_compare_threshold_le_deriv` |
| §6, Theorem 6.1 (`thm:exact_concave_decay`) | Exact CTMC exponential survival bound for concave $f$ | `thm_exact_concave_decay` |
| §6, Corollary 6.1 (Section 6 corollary) | Layer-cake expected extinction time bound $\mathbb{E}[\tau] \le (1 + \log n)/(\delta - \beta f(1)\lambda(W))$ | `extinctionTime`, `ae_absorbed_zero_state`, `ae_eventually_extinct`, `cor_exact_extinction_time` |
| §8, Eqs. (8.1)–(8.4), Theorems 8.1–8.3 (`thm:genralized local asymptotic stability`, `thm: generalized global stability concave`, `thm:generalized global stability collective`) | Multi-type partition co-membership matrices $W^{(s)}$, Jacobian at $0$, local & `[0, 1]^V` global stability | `familyCoMembershipMatrix`, `multiWeightedMatrix`, `multiMfField`, `multiMfJacobianAtZero`, `hasFDerivAt_multiMfField_zero`, `thm_multi_local_stability`, `thm_multi_global_stability_concave_boxCube`, `thm_multi_global_stability_collective_boxCube` |

## Verification

All modules compile without `sorry` and satisfy Lean's linter, module-system, and axiom checks under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build PaperLib.Analysis.ODE.CooperativeComparison
lake exe runLinter --no-build PaperLib.Analysis.ODE.CooperativeComparison
lake exe module-system Papers.arxiv_2108_05451 PaperLib.Analysis.ODE.CooperativeComparison
lake exe axioms --module Papers.arxiv_2108_05451
lake exe axioms --module PaperLib.Analysis.ODE.CooperativeComparison
```

## Formalization Notes

### Mathematical Discrepancies and Formalization Notes (`arXiv:2108.05451`)

This document records the mathematical discrepancies encountered when formalizing Desmond John Higham and Henry-Louis de Kergorlay, *Mean Field Analysis of Hypergraph Contagion Models* (`arXiv:2108.05451`, version 1, `2021-08-11`), against the compiled LaTeX source `main.tex`. Every discrepancy below is witnessed by a compiling, `sorry`-free counterexample on canonical hypergraph, matrix, Euclidean space, and concavity carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2108_05451/ErrataCounterexamples.lean), together with the repaired formulation proved in the corresponding module.

### 1. Exact expectation decoupling and upper differential inequality

- **Source location**: Section 3, Eq. (3.1) (`main.tex:508–512`) and Section 4, Eqs. (4.1)–(4.2) (`main.tex:587–610`).
- **Discrepancy**: Eq. (3.1) writes $\frac{dp_i}{dt} = \mathbb{E}[\lambda_i(X(t))](1 - p_i) - \delta p_i$, factoring $(1 - X_i(t))$ out of $\mathbb{E}[(1 - X_i(t))\lambda_i(X(t))]$ as if $X_i(t)$ and $\lambda_i(X(t))$ were uncorrelated. The same factorization is repeated in Eq. (4.1) (which also omits $\sum_{j=1}^n$ inside $f(X_j \mathcal{I}_{jh})$) and carried into Eq. (4.2):
  $$\frac{dp_i}{dt} \le c_f \beta \sum_{j=1}^n W_{ij} p_j (1 - p_i) - \delta p_i.$$
  In a general continuous-time Markov jump process on a hypergraph, the indicator $1 - X_i(t)$ and $\lambda_i(X(t))$ are negatively or positively correlated; when they are negatively correlated on $(X_i, \sum_{j \neq i} X_j)$ (so $(1 - X_i)\lambda_i$ correlates positively), $\mathbb{E}[(1 - X_i)\lambda_i(X)]$ can exceed both $(1 - p_i)\mathbb{E}[\lambda_i(X)]$ and $(1 - p_i) c_f (W p)_i$.
- **Counterexample (`erratum1_exact_decoupling_false`)**: On the single 3-vertex hyperedge `singleEdgeHypergraph 3` with $\beta = 1$ and $f(k) = k$ ($c_f = 1$), the joint distribution assigning probabilities $5/10$, $4/10$, and $1/10$ to `(true, false, false)`, `(false, true, true)`, and `(false, false, false)` has $p_0 = 5/10$ and
  $$(1 - p_0)\mathbb{E}[\lambda_0(X)] = (1 - p_0) c_f (Wp)_0 = \frac{13}{20} < \frac{4}{5} = \mathbb{E}[(1 - X_0)\lambda_0(X)].$$
- **Formalized repair**: [`ExactProcess.lean`](Papers/arxiv_2108_05451/ExactProcess.lean) retains the exact coupled birth term in `expectedInfection_nonDecoupling_deriv_eq` (`\mathbb{E}[(1 - X_i(t))\lambda_i(X(t))] - \delta p_i(t)`) and drops the factor $1 - p_i \le 1$ in `expectedInfection_deriv_le_linear`, yielding the exact linear differential inequality $\frac{dp_i}{dt} \le \beta c_f (Wp)_i - \delta p_i$ and proving exponential vanishing in mean (`thm_vanishing_exact_linear`) directly via the quadratic Lyapunov comparison `norm_le_exp_of_coMembership_bound`.

### 2. Omitted Lipschitz hypothesis in scalar ODE comparison

- **Source location**: Section 4, Theorem 4.1 (`main.tex:612–617`).
- **Discrepancy**: Theorem 4.1 assumes only $u'(t) \le f(u(t), t)$, $y'(t) = f(y(t), t)$, and $u(t_0) = y(t_0)$, omitting any uniqueness or one-sided Lipschitz hypothesis on $f(y, t)$. Without uniqueness/Lipschitz regularity, the initial value problem $y' = f(y, t)$, $y(t_0) = y_0$ admits nonunique branching solutions, so $u(t) > y(t)$ can occur for $t > t_0$.
- **Counterexample (`erratum2_odi_nonunique`)**: For the continuous Peano vector field $F(t, y) = 2\sqrt{\max(y, 0)}$, both $u(t) = (\max(t, 0))^2$ and $y(t) = 0$ satisfy $u' \le F(t, u)$, $y' = F(t, y)$, and $u(0) = y(0) = 0$, yet $y(1) = 0 < 1 = u(1)$.
- **Formalized repair**: `thm_odi_on_Icc` and `thm_odi` in [`ExactProcess.lean`](Papers/arxiv_2108_05451/ExactProcess.lean) add a Lipschitz condition in $y$ (`ODE.ode_comparison_le_of_le` / `ODE.ode_comparison_ge_of_backward` from `PaperLib.Analysis.ODE.NonlinearComparison`).

### 3. Omitted quasimonotonicity, domain restriction, and false backward direction in ODE system comparison

- **Source location**: Section 4, Theorem 4.2 (`main.tex:620–635`) and Corollary 4.1 (`main.tex:637–639`).
- **Discrepancy**: Three distinct issues affect the multidimensional extension:
  1. No **quasimonotonicity** (Kamke–Müller cooperativity: $f_i(x, t) \le f_i(y, t)$ whenever $x_i = y_i$ and $x \le y$ componentwise) or Lipschitz condition is assumed.
  2. The **backward-time inequality** ($\forall t < t_0,\, u_i(t) \ge y_i(t)$) does not extend to multidimensional cooperative systems: $u'_i \le f_i(u)$ with $y'_i = f_i(y)$ and $u(t_0) = y(t_0)$ preserves $u \le y$ forward in time ($t \ge t_0$), not $u \ge y$ backward in time ($t < t_0$).
  3. On all of $\mathbb{R}^n$, the upper-system field $\tilde{g}$ (`upperField`) is not even quasimonotone when a coordinate $p_i > 1$ because $(1 - p_i) < 0$ flips the sign of off-diagonal entries $W_{ij}$.
- **Counterexample (`erratum3_odi_system_and_backward`)**:
  1. Smooth non-cooperative linear system $v(x) = (-x_1, 0)$ with $u(t) = (t^2/2, -t)$, $y(t) = 0$, $u' \le v(u)$, $u(0) = y(0)$, yet $u(1)_0 = 1/2 > 0 = y(1)_0$.
  2. Smooth cooperative linear system $v(x) = (x_1, 0)$ with $u(t) = (-t^2/2, -t)$, $y(t) = 0$, $u' \le v(u)$, $u(0) = y(0)$, yet $u(-1)_0 = -1/2 < 0 = y(-1)_0$.
  3. On $K_2$ (`singleEdgeHypergraph 2`), `upperField (coMembershipMatrix H₂) 1 1 1` fails quasimonotonicity outside $[0, 1]^2$ at $x = (2, 0) \le y = (2, 1)$ (`x₀ = y₀`, `(gtilde y)₀ = -5 < -4 = (gtilde x)₀`).
- **Formalized repair**: `PaperLib.Analysis.ODE.CooperativeComparison` proves the forward Kamke–Müller theorem `ODE.kamkeComparison_le_of_le` / `ODE.kamkeComparison_le_on_Ici` on sup-closed domains under Lipschitz and `ODE.IsEuclideanQuasimonotoneOn` hypotheses; `upperField_isQuasimonotoneOn_boxCube` establishes cooperativity on `ODE.boxCube V 0 1`, powering `thm_odi_system_forward`, `cor_odi_system_forward`, and `thm_vanishing_upper_boxCube`.

### 4. Global asymptotic stability stated on $\mathbb{R}^n$ instead of $[0, 1]^n$

- **Source location**: Section 4, Theorem 4.3 (`main.tex:650–663`), Section 5, Theorems 5.2 and 5.3 (`main.tex:787–793`; `main.tex:972–980`), and Section 8, Theorems 8.2 and 8.3 (`main.tex:1372–1391`).
- **Discrepancy**: The global asymptotic stability conclusions for the ODE systems $\frac{dP}{dt} = \tilde{g}(P)$ and $\frac{dP}{dt} = g(P)$ are stated as "$0 \in \mathbb{R}^n$ is globally asymptotically stable" (and "for all initial conditions") without restricting trajectories to the physical invariant hypercube $[0, 1]^n$. Outside $[0, 1]^n$, even below the spectral threshold $\beta c \lambda(W)/\delta < 1$, both systems can admit nonzero equilibria (hence non-converging constant trajectories). Also, concavity of $f$ requires $f(0) = 0$ and $f(m) \ge 0$ (and collective contagion requires $c_1 \ge 1, c_2 \ge 0, \beta \ge 0, \delta > 0$).
- **Counterexample (`erratum4_gas_Rn_false`)**:
  1. On $K_2$ (`singleEdgeHypergraph 2`) with concave $f(x) = x$, $\beta = 1/4$, $\delta = 1$ ($\lambda(W) = 2$, spectral ratio $1/2 < 1$), $p_* = (-1, -1) \neq 0$ is a steady state of both `mfField` and `upperField`.
  2. On $K_3$ (`singleEdgeHypergraph 3`) with collective contagion $f = \mathbf{1}_{x \ge 2}$ ($c_1 = 2, c_2 = 1$), $\beta = 1/10$, $\delta = 1$ ($\lambda(W) = 3$, spectral ratio $3/20 < 1$), there exists a strictly positive equilibrium $p = (r, r, r)$ with $r \in [2, 4]$ where `mfField H₃ (1/10) 1 (collectiveRate 2 1) p = 0`.
- **Formalized repair**: `thm_vanishing_upper_boxCube`, `thm_global_stability_concave_boxCube`, `thm_global_stability_concave_contraction`, `thm_global_stability_collective_boxCube`, `thm_multi_global_stability_concave_boxCube`, and `thm_multi_global_stability_collective_boxCube` establish forward invariance, global existence/uniqueness, and exponential convergence to $0$ throughout the physical invariant hypercube `ODE.boxCube V 0 1`.

### 5. Binomial coefficient typo in the Bernoulli inclusion-exclusion lemma

- **Source location**: Section 5, Lemma 5.1 (`main.tex:810–822`, and repeated in Eq. (5.6), `main.tex:870`).
- **Discrepancy**: The lemma writes $\binom{l + k}{l}$ for the multiplicity coefficient in the alternating sum:
  $$\mathbb{P}\!\left(\sum_{i=1}^K z_i = l\right) = \sum_{J_l \subset [K]} \prod_{j \in J_l} p_j + \sum_{k=l+1}^K (-1)^{k-l}\binom{l+k}{l} \sum_{J_k \subset [K]} \prod_{j \in J_k} p_j.$$
  As the inclusion-exclusion double-counting in the proof itself indicates (a $k$-subset contains $\binom{k}{l}$ subsets of size $l$, not $\binom{l+k}{l}$), the correct binomial coefficient is $\binom{k}{l}$.
- **Counterexample (`erratum5_bernoulli_sum_typo`)**: On $h = \{0, 1, 2\}$, $l = 1$, and $p = (1/5, 3/10, 1/2)$, the true probability `psi h 1 p` (and the $\binom{k}{l}$ formula) equals $47/100$, whereas the literal formula with $\binom{l+k}{l}$ evaluates to $19/100$.
- **Formalized repair**: `lemma_bernoulli_sum` in [`BernoulliIdentities.lean`](Papers/arxiv_2108_05451/BernoulliIdentities.lean) proves the exact identity with `Nat.choose k l` for all `l : ℕ` (including `l = 0` and `h.card < l`).

### 6. Omitted top-degree term in Lemma 5.2, positivity of $x_k$ and forward differences in Lemma 5.3, and negative off-diagonal Jacobian entries

- **Source location**: Section 5, Lemma 5.2 (`main.tex:856–894`), Eq. (5.5), Lemma 5.3 (`main.tex:896–932`), and Proof of Theorem 5.2 (`main.tex:949–953`).
- **Discrepancy**: Four related issues arise in the polynomial expansion of $\sum_{l=1}^K f(l) \frac{\partial \Psi}{\partial p_K}(h, l)$:
  1. Lemma 5.2 defines $x_k := f(k) + \sum_{l=1}^{k-1} (-1)^l \binom{2k-l}{k-l} f(k-l)$ using the shifted binomial weight from Lemma 5.1 instead of the alternating forward difference $\Delta^k f(0) = \sum_{s=1}^k (-1)^{k-s}\binom{k}{s} f(s)$ (with $f(0) = 0$), and truncates the outer sum at $K - 1$ instead of $K$ (omitting the $k = K$ term over subsets of size $K - 1$).
  2. Lemma 5.3 claims $x_k \le 0$ for all $k \ge 2$ whenever $f$ is concave (and its proof assumes $f(0) = 0$ and monotonicity of $C_l f(k-l)$ in $l$ without checking them). Under Lemma 5.3's literal hypotheses (which omit $f(0) = 0$, nonnegativity, and monotonicity), the paper's literal quantity $x_k$ (`paperXk`) can already be strictly positive (`paperXk f₁ 3 = 1 > 0` for concave $f_1(x) = 2x - x^2$, where $f_1(3) = -3 < 0$). Moreover, even when $f$ is concave, monotone nondecreasing, and satisfies $f(0) = 0$, the *true* alternating forward difference $\Delta^k f(0)$ (`forwardDiffCoeff`) arising in the corrected expansion of Lemma 5.2 can still be strictly positive for $k \ge 3$ (because $(-1)^k f^{(k)} \le 0$ constrains odd and even finite differences with opposite signs).
  3. Furthermore, for a concave function $f$ that is nonnegative on $\{0, \dots, K\}$ with $f(0) = 0$ (without assuming $f$ is nondecreasing), the weighted partial derivative sum $\sum_{l=1}^K f(l) \frac{\partial \Psi}{\partial p_j}(h, l)$ and the matrix $B_{ij}$ (`main.tex:947–953`) need not satisfy $0 \le B_{ij}^{(S)}$.
- **Counterexample (`erratum6_lemma_53_and_xk_positive`)**:
  - (a) For concave $f_1(x) = 2x - x^2$ ($f_1(0) = 0$, $f_1(3) = -3$), `paperXk f₁ 3 = 1 > 0`.
  - (b) On $K_3$ with $f(l) = l$ and $p = (1/2, 1/2, 1/2)$, the literal Lemma 5.2 right-hand side evaluates to $0 \neq 1 = \sum_{l=1}^3 l \frac{\partial \Psi}{\partial p_2}$.
  - (c) Even for monotone concave $f_2(x) = \min(x, 1)$ ($f_2(0) = 0$), the true third forward difference satisfies $\Delta^3 f_2(0) = 1 > 0$.
  - (d) For concave $f_3(x) = 4x - x^2$ ($f_3(0) = 0$, $f_3(m) \ge 0$ for $m \le 4$) at the interior point $p = (4/5, 4/5, 4/5) \in [0, 1]^3$ on $K_3$, $\sum_{l=1}^3 f_3(l)\frac{\partial\Psi}{\partial p_2} = -1/5 < 0$ and `mfJacobian H₃ 1 1 f₃ p 0 2 = -1/25 < 0`.
- **Formalized repair**: `lemma_rewrite_sum_partials` proves the exact corrected polynomial identity with `forwardDiffCoeff f k` summed up to `h.card`. Rather than attempting to sign higher alternating differences, `sum_f_mul_psiPartialDeriv_eq_abel` applies Abel summation (summation by parts) to prove `sum_f_mul_psiPartialDeriv_le` ($\le f(1)$ for every concave $f$ with $f(0) = 0$, without monotonicity) and `sum_f_mul_psiPartialDeriv_nonneg` ($\ge 0$ when $f$ is nondecreasing). Global asymptotic stability in `thm_global_stability_concave_boxCube` holds for **all** concave $f$ with $f(0) = 0$ and $f(m) \ge 0$ ($m \in \mathbb{N}$) via the quadratic Lyapunov function $V(p) = \frac{1}{2}\|p\|^2$ on `[0, 1]^V`; when nonnegativity on $\mathbb{N}$ implies monotonicity (`concaveOn_mono_nat_of_nonneg`), `thm_global_stability_concave_contraction` also recovers Hartman's symmetric-Jacobian logarithmic-norm contraction theorem on `[0, 1]^V`.

### 7. Failure of the collective-contagion partial-derivative bound and Hartman contraction proof

- **Source location**: Section 5, discussion preceding and following Theorem 5.3 (`main.tex:957–982`; display at `main.tex:967` and proof note at `main.tex:982`).
- **Discrepancy**: On `main.tex:967`, the paper claims that for collective contagion $f(x) = c_2 \mathbf{1}(x \ge c_1)$,
  $$\sum_{l=1}^K f(l) \frac{\partial \Psi(h, l)}{\partial p_K} \le \frac{c_2}{c_1},$$
  and `main.tex:982` asserts that Theorem 5.3 follows by the proof of Theorem 5.2 (via Hartman's symmetrized-Jacobian criterion $\lambda((\nabla g(P))^{(S)}) < 0$ for all $P \in [0, 1]^n$). Both the partial-derivative inequality and the symmetrized-Jacobian negativity criterion fail inside the unit cube $[0, 1]^n$ below the spectral threshold.
- **Counterexample (`erratum7_collective_partial_bound_false`)**:
  - (a) On a pair hyperedge ($K = 2$) with $f = \mathbf{1}_{x \ge 2}$ ($c_1 = 2, c_2 = 1$) at $p = (1, 0) \in [0, 1]^2$, $\sum_{l=1}^2 f(l)\frac{\partial\Psi}{\partial p_1} = 1 > 1/2 = c_2/c_1$.
  - (b) On $K_3$ (`singleEdgeHypergraph 3`) with $f = \mathbf{1}_{x \ge 2}$, $\beta = 3/5$, and $\delta = 1$, we have $\lambda(W) = 3$ so the Theorem 5.3 spectral threshold $\beta(c_2/c_1)\lambda(W) = 9/10 < 1 = \delta$ holds; yet at $p = (1, 0, 0) \in [0, 1]^3$, the Jacobian $J = \nabla g(p)$ is symmetric with Rayleigh quotient $v^\top J v / \|v\|_2^2 = 1/5$ for $v = (0, 1, 1)$, so $\lambda_{\max}(J^{(S)}) \ge 1/5 > 0$ and the $L^2$-logarithmic norm `Matrix.lpLogNorm 2 J ≥ 1/5 > 0`.
- **Formalized repair**: In [`Defs.lean`](Papers/arxiv_2108_05451/Defs.lean) (`sum_psi_filter_ge_le`), [`MeanFieldStability.lean`](Papers/arxiv_2108_05451/MeanFieldStability.lean) (`thm_global_stability_collective_boxCube`), and [`MultiType.lean`](Papers/arxiv_2108_05451/MultiType.lean) (`thm_multi_global_stability_collective_boxCube`), Theorem 5.3 and Theorem 8.3 are proved cleanly on `ODE.boxCube V 0 1` by combining Markov's inequality for $\mathbb{P}(\sum_{j \in h} Z_j \ge c_1) \le \frac{1}{c_1} \sum_{j \in h} p_j$ (`sum_psi_filter_ge_le`) with the quadratic Lyapunov differential inequality for $V(p) = \|p\|_2^2$, bypassing Jacobian contraction completely.
