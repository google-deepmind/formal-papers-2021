# Formalization of `arXiv:2110.00715v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the convergence analysis and variational optimization model in Wanyu Bian,
Yunmei Chen, Xiaojing Ye, and Qingchao Zhang, *An Optimization-Based Meta-Learning Model for MRI
Reconstruction with Diverse Dataset* (`arXiv:2110.00715v1`).

## Formalization Notes

All references below are to the compiled LaTeX source
`template.tex` of `arXiv:2110.00715v1` (Wanyu Bian, Yunmei Chen,
Xiaojing Ye, and Qingchao Zhang, *An Optimization-Based Meta-Learning Model for MRI Reconstruction
with Diverse Dataset*). Every discrepancy below is accompanied by a compiling Lean 4 counterexample
in [`Counterexamples.lean`](Papers/arxiv_2110_00715/Counterexamples.lean) on genuine real Hilbert spaces satisfying all
standing assumptions (a1)–(a4) and $\kappa = \sigma(\omega) \in (0, 1)$, together with the
corresponding sharp amended theorem proved under standard Lean axioms.

---

### 1. Missing $\kappa m$ factor in the smoothing upper bound and Lyapunov potential

- **Source location**: `arXiv:2110.00715v1`, Section 3.1 (line 378), Appendix A Lemma `lem:inner`
  proof (line 1138), and Appendix A Lemma `lem:phi_decay` (lines 1152–1179).
- **Note**: Section 3.1 asserts $R_\varepsilon(x) \le R(x) \le R_\varepsilon(x) + \varepsilon$
  for all $x$ and $\varepsilon > 0$, Lemma `lem:inner` (line 1138) invokes
  $\phi_\varepsilon(x) \ge \phi(x) - \varepsilon$, and Lemma `lem:phi_decay` asserts
  $\phi_{\varepsilon_{t+1}}(x_{t+1}) + \varepsilon_{t+1} \le \phi_{\varepsilon_t}(x_t) +
  \varepsilon_t$. Because $R_\varepsilon(x) = \kappa \sum_{j=1}^m (\sqrt{\|g_j(x)\|^2 + \varepsilon^2}
  - \varepsilon)$ sums $m$ smoothed norms scaled by $\kappa = \sigma(\omega_i) \in (0, 1)$, summing
  the componentwise bound $r_{\varepsilon, j}(x) + \varepsilon \ge \|g_j(x)\|$ (and its monotonicity
  in $\varepsilon$) yields the additive term $\kappa m \varepsilon$ rather than $\varepsilon$. Both
  stated $+\varepsilon$ inequalities hold whenever $\kappa m \le 1$, but fail when $\kappa m > 1$.
- **Compiling counterexamples** (`Counterexamples.lean`):
  - `counterexample_smoothing_bound_without_kappa_m`: with $m = 4$, $\omega = 0$
    ($\kappa = \sigma(0) = 1/2$, so $\kappa m = 2 > 1$), $g_j(x) = x$, $x = 1$, and $\varepsilon = 1$,
    one obtains $R_1(1) + 1 = 2\sqrt{2} - 1 < 2 = R(1)$.
  - `counterexample_lem_phi_decay_without_kappa_m`: with $m = 4$, $\omega = 0$, $g_j(x) = x$,
    $f(x) = \frac{1}{2}(x - (10 + 20/\sqrt{101}))^2$, $x_0 = 10$, $\varepsilon_0 = 1$, and
    $\gamma = 1/2$, all standing assumptions (a1)–(a4) hold and Algorithm 1 produces
    $(x_1, \varepsilon_1) = (10, 1/2)$ with
    $\phi_{\varepsilon_0}(x_0) + \varepsilon_0 < \phi_{\varepsilon_1}(x_1) + \varepsilon_1$.
- **Amended statements**:
  - `Model.lean`: `totalObj_le_smoothedObj_add` proves
    $\phi(x) \le \phi_\varepsilon(x) + \kappa m \varepsilon$ unconditionally for $\kappa \ge 0$, and
    `totalObj_le_smoothedObj_add_eps` recovers $\phi(x) \le \phi_\varepsilon(x) + \varepsilon$ when
    $\kappa m \le 1$.
  - `Algorithm.lean`: `alg1Seq_lyapunov_decay` proves monotone decay of the sharp potential
    $\phi_{\varepsilon_{t+1}}(x_{t+1}) + \kappa m \varepsilon_{t+1} \le
    \phi_{\varepsilon_t}(x_t) + \kappa m \varepsilon_t$ for all $\kappa \ge 0$ and $m \in \mathbb{N}$,
    and `alg1Seq_phi_add_eps_decay` recovers the stated $+\varepsilon$ decay when $\kappa m \le 1$.
    The sharp potential suffices directly for Theorem `theorem a6` without restricting $\kappa m$.

---

### 2. Lemma `lem:inner` part (2): omitted $1/\eta^2$ factor, $L_\varepsilon$ notation, and `max` vs. cardinality / first hitting time

- **Source location**: `arXiv:2110.00715v1`, Appendix A, Lemma `lem:inner` (lines 1060–1067,
  proof lines 1083 and 1144–1148).
- **Discrepancies**:
  1. *Lipschitz constant formula (line 1061 vs. line 1083)*: Line 1061 writes
     $L_\varepsilon = L_f + L_h + m L_g + \frac{2M^2}{\varepsilon}$, introducing an undefined symbol
     $L_h$ and omitting the factor $m$ on $\frac{2M^2}{\varepsilon}$, whereas the proof at line 1083
     correctly uses $L_\varepsilon = L_f + m (L_g + \frac{2M^2}{\varepsilon})$ (for $\kappa \le 1$;
     more generally $L_f + \kappa m (L_g + \frac{2M^2}{\varepsilon})$).
  2. *Omitted $1/\eta^2$ factor (line 1065)*: The proof at line 1146 obtains
     $\kappa \eta^2 \le C (\phi_\varepsilon(x_0) - \phi^* + \varepsilon)$, where
     $C = \max\{a L_\varepsilon^2 / \delta^2, a^3\}$, but the statement at line 1065 omits the
     division by $\eta^2$ (as well as the $\kappa m$ factor on $\varepsilon$ from Item 1).
  3. *Non-monotonicity of $\|\nabla \phi_\varepsilon(x_t)\|$ (`max` at lines 1065 and 1144)*:
     Line 1144 deduces from $\kappa:= \max \{t \in \mathbb{N} \mid \|\nabla \phi_\varepsilon(x_{t+1})\|
     \ge \eta\}$ that $\|\nabla \phi_\varepsilon(x_{t+1})\| \ge \eta$ for every $t \le \kappa - 1$.
     For nonconvex objectives, $\|\nabla \phi_\varepsilon(x_t)\|$ is not necessarily monotone: an
     iterate trajectory initialized near a saddle or local maximum can spend arbitrarily many steps
     with small gradient norm before entering a steeper region where $\|\nabla \phi_\varepsilon(x_{t+1})\|
     \ge \eta$. Consequently, the `max` bound fails even after restoring both $1/\eta^2$ and
     $\kappa m \varepsilon$.
- **Compiling counterexamples** (`Counterexamples.lean`):
  - `counterexample_lem_inner_part2_missing_inv_eta_sq`: on the 1D quadratic
    $f(x) = \frac{1}{2} x^2$ ($L_f = 1$) with $m = 1$, $g_0 \equiv 0$ ($L_g = 0$, $M = 1$, so
    $L_\varepsilon = L_f + m(L_g + 2M^2/\varepsilon) = 3$), $\delta = 1/2 < 3/5$, $x_0 = 1$,
    $\alpha_t = 1/4 \ge \delta / L_\varepsilon$, $\tau_t = 1$, and $\eta = (3/4)^{56}$,
    `alg1FixedEpsSeq` produces $x_t = (3/4)^t$ (with executed step size $1/4 \ge \delta /
    L_\varepsilon$) and index $t = 55$ satisfies $\|\nabla \phi_1(x_{56})\| = \eta$ while
    $C (\phi_1(x_0) - \phi^* + \varepsilon) = 36 \cdot \frac{3}{2} = 54 < 55$.
  - `counterexample_lem_inner_part2_max_fails_nonconvex`: on the smooth coercive nonconvex objective
    $f(x) = \frac{1}{2} x^2 + 2 \cos x$ ($L_f = 4$, strict local maximum at $0$) with $m = 1$,
    $g_0 \equiv 0$ ($L_g = 0$, $M = 1$, so $L_\varepsilon = 6$), $a = 1$, $\delta = 3/5 < 6/8$,
    $\alpha_t = 1/10 = \delta / L_\varepsilon$, $\tau_t = 1$, $\eta = 1/3$, and
    $x_0 = \frac{1}{2}(10/11)^{5000}$, `alg1FixedEpsSeq` satisfies all assumptions (a1)–(a4) (and
    executed step size $1/10 \ge \delta / L_\varepsilon$) and reaches an index $t \ge 5000$ with
    $\|\nabla \phi_1(x_{t+1})\| \ge \eta$ while
    $(C / \eta^2) (\phi_1(x_0) - \phi^* + \max\{\kappa m \varepsilon, \varepsilon\}) \le
    900 \cdot \frac{11}{2} = 4950 < 5000 \le t$.
- **Amended statements** (`SmoothGrad.lean`, `Algorithm.lean`):
  - `lipschitz_gradient_smoothedObj` and `lipschitz_gradient_smoothedObj_of_le_one` establish the
    exact Lipschitz constant $L_\varepsilon = L_f + \kappa m (L_g + 2M^2/\varepsilon)$ (and
    $L_f + m (L_g + 2M^2/\varepsilon)$ for $\kappa \le 1$).
  - `lem_inner_ncard_le` and `alg1FixedEpsSeq_ncard_le` prove that
    $S_\eta = \{t \in \mathbb{N} \mid \|\nabla \phi_\varepsilon(x_{t+1})\| \ge \eta\}$ is finite and
    satisfies $\# S_\eta \le \frac{C}{\eta^2} (\phi_\varepsilon(x_0) - \phi^* + \kappa m \varepsilon)$.
  - `lem_inner_exists_first_lt` and `alg1FixedEpsSeq_exists_first_lt` prove the corresponding
    first-hitting-time bound $\exists t \le \frac{C}{\eta^2}(\phi_\varepsilon(x_0) - \phi^* +
    \kappa m \varepsilon)$ with $\|\nabla \phi_\varepsilon(x_{t+1})\| < \eta$.

---

### 3. Theorem `theorem a6` proof step: nonvanishing active-index ($I_0$) terms in $\nabla \phi_{\varepsilon_p}(x_{p+1})$

- **Source location**: `arXiv:2110.00715v1`, Appendix A, proof of Theorem `theorem a6`
  (lines 1264–1275, equation `eq:d_phi_epsj`).
- **Note**: In the proof of Theorem `theorem a6`, the active index set is defined at the
  accumulation point $\hat{x}$ by $I_0 = \{j \in [m] \mid \|g_j(\hat{x})\| = 0\}$. Lines 1264–1275
  then set the $j \in I_0$ summands of $\nabla r_{\varepsilon_p}(x_{p+1})$ equal to $\mathbf{0}$,
  obtaining equation `eq:d_phi_epsj` with only the $j \in I_1$ sum. However, $g_j(x_{p+1})$ need not
  vanish at finite iterates $x_{p+1} \to \hat{x}$, and the normalized ratios
  $w_{j,p} = g_j(x_{p+1}) / \sqrt{\|g_j(x_{p+1})\|^2 + \varepsilon_p^2}$ need not vanish or converge
  to $0$.
- **Compiling counterexample** (`Counterexamples.lean`):
  - `counterexample_theorem_a6_I0_term_nonzero`: with $m = 1$,
    $f(x) = \frac{1}{2} (x - (2\sqrt{2})^{-1})^2$, $g_0(x) = x$, $\omega = 0$ ($\kappa = 1/2$),
    $\hat{x} = 0$ (so $I_1(\hat{x}) = \emptyset$), and $u_p = \varepsilon_p = 2^{-p} \to 0$, one has
    $\nabla \phi_{\varepsilon_p}(u_p) = 2^{-p} \to 0$ as $p \to \infty$, while the difference
    between $\nabla \phi_{\varepsilon_p}(u_p)$ and the $I_1$-only expression equals
    $(2\sqrt{2})^{-1} \neq 0$ for every $p \in \mathbb{N}$.
- **Corrected proof of Theorem `theorem a6`** (`Convergence.lean`):
  - The statement of Theorem `theorem a6` remains completely valid as stated. Because
    $\|w_{j,p}\| < 1$ holds unconditionally for every $j \in I_0(\hat{x})$ and every $p$, the vectors
    $\xi_p = \nabla f(\hat{x}) + \kappa \sum_{j \in I_0(\hat{x})} \nabla g_j(\hat{x})^\top w_{j,p}
    + \kappa \sum_{j \in I_1(\hat{x})} \nabla g_j(\hat{x})^\top \frac{g_j(\hat{x})}{\|g_j(\hat{x})\|}$
    belong to $\partial \phi(\hat{x})$ for every $p$, and $\|\nabla \phi_{\varepsilon_p}(u_p) -
    \xi_p\| \to 0$ as $u_p \to \hat{x}$ and $\varepsilon_p \to 0$. This yields both
    $\mathrm{dist}(\nabla \phi_{\varepsilon_p}(u_p), \partial \phi(\hat{x})) \to 0$
    (`tendsto_infDist_clarkeGradSubdiff_of_tendsto`) and $0 \in \partial \phi(\hat{x})$
    (`zero_mem_clarkeGradSubdiff_of_tendsto_smoothedGrad`, `theorem_a6`, `theorem_a6_sigmoid`).

## Source & Attribution

- **Title**: *An Optimization-Based Meta-Learning Model for MRI Reconstruction with Diverse Dataset*
- **Author(s)**: Wanyu Bian, Yunmei Chen, Xiaojing Ye, Qingchao Zhang
- **Copyright**: Copyright © 2021 Wanyu Bian, Yunmei Chen, Xiaojing Ye, and Qingchao Zhang (source
  LaTeX metadata: `\copyrightyear{2020}`, `\pubyear{2021}`)
- **Source**: https://arxiv.org/abs/2110.00715 (`arXiv:2110.00715v1`); arXiv cs.CV, math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All formal mathematical definitions, lemmas, and theorems in the compiled
  source `template.tex` (`arXiv:2110.00715v1`) are formalized inside
  `namespace Papers.arxiv_2110_00715`:
  - Section 3.1: variational reconstruction model $\phi(x) = f(x) + \kappa r(x)$, smoothed $l_{2,1}$
    regularizer $r_\varepsilon$, quadratic MRI data fidelity $f(x) = \frac{1}{2}\|Ax - y\|^2$,
    smoothing inequalities, proximal/gradient-descent candidates, and Algorithm 1 (`alg:lda`).
  - Section 3.2: sigmoid task weight $\kappa = \sigma(\omega_i) \in (0, 1)$ (`Real.sigmoid`).
  - Section 4.1: smoothed ReLU activation $\varphi_\delta$ (`eq:sigma`) and its $C^{1,1}$
    regularity with derivative in $[0, 1]$ and Lipschitz constant $(2\delta)^{-1}$.
  - Appendix A: standing assumptions (a1)–(a4), Lemma `lem:r_subdiff` (`eq:r_subdiff`),
    Lemma `r_lips`, Lemma `lem:inner` (part (1) and repaired part (2)), repaired
    Lemma `lem:phi_decay`, and Theorem `theorem a6` (with corrected proof handling active indices
    $j \in I_0(\hat{x})$), plus a concrete 2D nonconvex nonsmooth MRI reconstruction witness.
- **Out of scope**: Empirical MRI experiments (Section 5), the heuristic bilevel training loop
  Algorithm 2 (Section 3.2, which carries no mathematical theorem in the paper), and uncompiled
  `\begin{comment}...\end{comment}` blocks (lines 1180–1241) are not formalized.
- **Statement discrepancies**: Adjusted formulations and compiling counterexamples for the smoothing bound
  ($\kappa m \varepsilon$ vs $\varepsilon$), Lemma `lem:phi_decay`, Lemma `lem:inner`(2) (missing
  $1/\eta^2$ factor and non-monotonicity of gradient norms), and an intermediate proof step in
  Theorem `theorem a6` are documented in `## Formalization Notes` and proved in
  [`Counterexamples.lean`](Papers/arxiv_2110_00715/Counterexamples.lean).

## Module Overview

| Module | Paper Section / Result | Main Declarations |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2110_00715/Model.lean) | Sec. 3.1 (`model`, `eq:r`, `eq:l21`), Sec. 4.1 (`eq:sigma`), App. A (a1)–(a4) | `featureReg`, `smoothedFeatureReg`, `totalObj`, `smoothedObj`, `totalObj_le_smoothedObj_add`, `exists_isMinOn_of_continuous_isCoercive`, `smoothedReLU`, `hasDerivAt_smoothedReLU`, `abs_smoothedReLUDeriv_sub_le`, `mriDataFidelity`, `lipschitz_gradient_mriDataFidelity` |
| [`SmoothGrad.lean`](Papers/arxiv_2110_00715/SmoothGrad.lean) | App. A, Lemma `r_lips` (`eq:h1-h2`), `eq:phi` | `smoothedFeatureDir`, `norm_smoothedFeatureDir_sub_le`, `gradient_smoothedFeatureReg`, `lipschitz_gradient_smoothedFeatureReg`, `smoothedObjGradLip`, `lipschitz_gradient_smoothedObj`, `descent_lemma_smoothedObj` |
| [`ClarkeSubdiff.lean`](Papers/arxiv_2110_00715/ClarkeSubdiff.lean) | App. A, Lemma `lem:r_subdiff` (`eq:r_subdiff`), `eq:d_phi_xhat` | `zeroFeatureIdx`, `nonzeroFeatureIdx`, `clarkeDirDeriv_featureReg`, `clarkeGradSubdiff_featureReg`, `clarkeGradSubdiff_featureReg_eq_proj`, `clarkeGradSubdiff_totalObj_eq_proj`, `mem_clarkeGradSubdiff_totalObj_of_norm_le_one` |
| [`Algorithm.lean`](Papers/arxiv_2110_00715/Algorithm.lean) | Sec. 3.1 (`alg:lda`, `grad_dst`, `vt+1`), App. A, Lemmas `lem:inner`, `lem:phi_decay` | `isMinOn_gradDescentSubproblem`, `backtrackStepSize`, `min_le_backtrackStepSize`, `alg1InnerNext`, `alg1FixedEpsSeq`, `alg1Seq`, `lem_inner_tendsto_zero`, `lem_inner_ncard_le`, `lem_inner_exists_first_lt`, `alg1FixedEpsSeq_tendsto_zero`, `alg1Seq_lyapunov_decay`, `alg1Seq_phi_add_eps_decay` |
| [`Convergence.lean`](Papers/arxiv_2110_00715/Convergence.lean) | App. A, Theorem `theorem a6` | `Alg1Reduces`, `alg1Seq_infinite_reduces`, `alg1ReductionIdx`, `tendsto_infDist_clarkeGradSubdiff_of_tendsto`, `zero_mem_clarkeGradSubdiff_of_tendsto_smoothedGrad`, `alg1Seq_isBounded`, `theorem_a6`, `theorem_a6_sigmoid`, `theorem_a6_intended_domain_witness` |
| [`Counterexamples.lean`](Papers/arxiv_2110_00715/Counterexamples.lean) | Formalization notes & sharpness counterexamples | `counterexample_smoothing_bound_without_kappa_m`, `counterexample_lem_phi_decay_without_kappa_m`, `counterexample_lem_inner_part2_missing_inv_eta_sq`, `counterexample_lem_inner_part2_max_fails_nonconvex`, `counterexample_theorem_a6_I0_term_nonzero` |
| [`../arxiv-2110.00715.lean`](Papers/arxiv_2110_00715/) | Umbrella export | Re-exports all six modules |

## Canonical Upstream Carriers

The formalization states its definitions and theorems directly on canonical shared carriers:
- `Optimization.smoothedNorm` (`PaperLib.Optimization.FirstOrder.SmoothedNorm`)
- `VariationalAnalysis.clarkeDirDeriv`, `VariationalAnalysis.clarkeSubdiff`
  (`PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus`)
- `VariationalAnalysis.clarkeGradSubdiff`
  (`PaperLib.Optimization.VariationalAnalysis.HilbertClarke`)
- `VariationalAnalysis.IsCoercive`
  (`PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity`)
- `Optimization.descent_lemma_of_gradient_lipschitzOn_segment`
  (`PaperLib.Optimization.NonlinearProgramming.MeritFunction`)
- `Real.sigmoid`, `ContinuousLinearMap.adjoint`, `Submodule.starProjection`, `gradient`, `fderiv`,
  and `EuclideanSpace` (`Mathlib`)
