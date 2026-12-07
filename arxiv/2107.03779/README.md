# Regularized Quasi-Monotone Method for Stochastic Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Vyacheslav Kungurtsev and Vladimir Shikhman**, *"Regularized quasi-monotone method for stochastic optimization"*, `arXiv:2107.03779v1` (2021).

## Formalization Notes

The notes below record one statement discrepancy in the compiled LaTeX source `rqm1.tex` of Vyacheslav Kungurtsev and Vladimir Shikhman, *"Regularized quasi-monotone method for stochastic optimization"*, `arXiv:2107.03779v1` (8 July 2021), together with brief formalization notes on two minor typographical slips inside proof derivations that do not affect the truth of the stated theorems.

---

### 1. Statement Discrepancy: Missing Squares in Equation (19) for Corollaries 1 and 2

* **Source location**: `rqm1.tex` (`arXiv:2107.03779v1`), Section 3, Equation (19) (lines 431–435), as invoked in **Corollary 1** (Equation (20), lines 437–461) and **Corollary 2** (Equation (22), lines 481–505).
* **Description**: Immediately preceding Corollary 1, lines 431–435 of `rqm1.tex` state:
  > *"We also assume that the subgradients' estimates of $f$ have uniformly bounded second moments, i.e. there exists $G > 0$ such that*
  > $$\mathbb{E}\left[\|w(x,\xi)\|_* \right] \leq G, \quad x \in \mathrm{dom}(f).\text{"}$$
  While the surrounding text explicitly specifies uniformly bounded **second moments**, the displayed formula omits the exponent $2$ on both $\|w(x, \xi)\|_*$ and $G$. In the proofs of Corollary 1 (line 456) and Corollary 2 (line 500), the authors upper-bound the second-moment sum $B_k = \frac{1}{2}\sum_{\ell=0}^k \frac{a_\ell^2}{\mu_\ell} \mathbb{E}[\|w(x_\ell, \xi_\ell)\|_*^2]$ by substituting $\mathbb{E}[\|w(x_\ell, \xi_\ell)\|_*^2] \le G^2$, confirming that the intended hypothesis is
  $$\mathbb{E}\left[\|w(x, \xi)\|_*^2\right] \le G^2, \quad x \in \mathrm{dom}(f).$$
  Under the literal displayed first-moment inequality $\mathbb{E}[\|w(x, \xi)\|_*] \le G$, both Corollary 1 and Corollary 2 fail to hold: a zero-mean finite-variance discrete random variable $\zeta$ taking values $\pm R$ with probability $\frac{1}{2R}$ each and $0$ with probability $1 - \frac{1}{R}$ satisfies $\mathbb{E}[|\zeta|] = 1 \le G := 1$ for every $R > 0$, while its second moment $\mathbb{E}[\zeta^2] = R$ makes $\mathbb{E}[F(x_1)] - F(x_*)$ arbitrarily large on quadratic regularizers $g(x) = \frac{1}{2}\|x\|_2^2$.
* **Machine-checked counterexamples (`Papers/arxiv_2107_03779/Counterexamples.lean`)**:
  * `Papers.arxiv_2107_03779.cor1_firstMoment_counterexample` constructs a genuine 2-dimensional `StochasticProblem` (`ceProblem1`) and filtered i.i.d. `StochasticRun` (`ceRun1`) on `EuclideanSpace ℝ (Fin 2)` with $\Xi = \mathrm{Fin}\,3$, $R = 1000$, $f(x, \xi) = \zeta(\xi) x_0$, $g(x) = \frac{1}{2}\|x\|_2^2$ ($\sigma = 0$), $\Psi(x) = \frac{1}{2}\|x\|_2^2$ ($\beta = 1$), $a_k = 1$, $\gamma_k = \sqrt{k+1}$, and unique minimizer $x_* = 0$, satisfying all standing assumptions of Section 2 and $\forall x, \mathbb{E}[\|w(x, \xi)\|_*] \le 1$, yet violating Equation (20) (Corollary 1) at $k = 1$.
  * `Papers.arxiv_2107_03779.cor2_firstMoment_counterexample` constructs the analogous strongly convex ($\sigma = 1 > 0$) instance (`ceProblem2`, `ceRun2`) with $a_k = 1$, $\gamma_k = \ln(2k + 3)$, satisfying all standing assumptions of Section 2 and Corollary 2 together with $\forall x, \mathbb{E}[\|w(x, \xi)\|_*] \le 1$, yet violating Equation (22) (Corollary 2) at $k = 1$.
* **Amended statements (`Papers/arxiv_2107_03779/Corollaries.lean`, `Papers/arxiv_2107_03779/GeneralIID.lean`)**:
  * `Papers.arxiv_2107_03779.cor_conv1`, `Papers.arxiv_2107_03779.cor_conv1_of_finiteIID`, `Papers.arxiv_2107_03779.cor_conv1_of_boundedIID`, `Papers.arxiv_2107_03779.cor_conv2_sharp`, `Papers.arxiv_2107_03779.cor_conv2`, `Papers.arxiv_2107_03779.cor_conv2_of_finiteIID`, and `Papers.arxiv_2107_03779.cor_conv2_of_boundedIID` prove the exact rate bounds of Corollaries 1 and 2 under the intended second-moment hypothesis $\mathbb{E}[\|w(x, \xi)\|_*^2] \le G^2$.

---

### 2. Formalization Notes on Proof Derivations (Statements Unaffected)

* **Predictable compensator vs. deterministic $B_k$ in the proof of Theorem 1 (`rqm1.tex`, lines 217, 251, 332, 347–352)**:
  Equation (10) defines $B_k = \frac{1}{2}\sum_{\ell=0}^k \frac{a_\ell^2}{\mu_\ell}\mathbb{E}\|w(x_\ell, \xi_\ell)\|_*^2$ using unconditional expectations, whereas lines 332 and 347 write $-\mathbb{E}[B_{k+1} \mid \mathcal{F}_k] + B_k = -\frac{a_{k+1}^2}{2\mu_{k+1}}\mathbb{E}[\|w(x_{k+1}, \xi_{k+1})\|_*^2 \mid \mathcal{F}_k]$ and $\mathbb{E}[V_{k+1} \mid \mathcal{F}_k] - V_k \le 0$. In `Papers/arxiv_2107_03779/Stochastic.lean`, both viewpoints are formalized cleanly: replacing $B_k$ by the predictable conditional second-moment compensator `StochasticRun.condB` yields an exact `MeasureTheory.Supermartingale` (`StochasticRun.supermartingale_condV`) with identical expectation $\mathbb{E}[\tilde{V}_k] = \mathbb{E}[V_k]$, while taking unconditional expectations directly yields $\mathbb{E}[V_{k+1}] \le \mathbb{E}[V_k]$ (`StochasticRun.integral_lyapunov_succ_le`) and **Theorem 1** (`thm_conv`) for the paper's exact deterministic $B_k$.
* **Conservative constant in the proof of Corollary 2 (`rqm1.tex`, line 502)**:
  When evaluating $\frac{G^2}{2\sigma(k+1)} \int_{-1/2}^{k+1/2} \frac{\mathrm{d}\tau}{\tau+1}$, line 502 omits the factor $\frac{1}{2}$ in the denominator, arriving at $\frac{G^2}{\sigma} \cdot \frac{\ln(2k+3)}{k+1}$ instead of $\frac{G^2}{2\sigma} \cdot \frac{\ln(2k+3)}{k+1}$. Because $\frac{\ln(2k+3)}{k+1} > 0$, the stated inequality in Corollary 2 remains valid as written; `Corollaries.lean` establishes both the sharp constant (`cor_conv2_sharp`) and the paper's stated constant (`cor_conv2`).

## Source & Attribution

* **Title**: *Regularized quasi-monotone method for stochastic optimization*
* **Authors**: Vyacheslav Kungurtsev and Vladimir Shikhman
* **Copyright**: Copyright © 2021 Vyacheslav Kungurtsev and Vladimir Shikhman (retained under the Creative Commons Attribution 4.0 International license)
* **Source**: https://arxiv.org/abs/2107.03779v1 (`arXiv:2107.03779v1`, submitted 8 July 2021; sole version on arXiv)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2107_03779/` and `README.md` constitute an AI-generated formalization adapted from `arXiv:2107.03779v1`, translating the preprint's mathematical definitions, algorithmic recursions, theorem statements, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All definitions, theorems, corollaries, closed-form proximal characterizations, multi-dimensional stochastic realizations, and counterexamples in this formalization are proved in Lean under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

### Summary of Formalized Content

1. **General Normed Convex Duality and Deterministic RQM Recursion (`Core.lean`)**:
   * Formulates the Regularized Quasi-Monotone (RQM) recursion on a real Hilbert space $E$ equipped with an arbitrary primal/dual norm pair $(p, q)$ (`TauCeti.IsDualNormPair p q`), strictly generalizing $\mathbb{R}^n$ with an arbitrary norm $\|\cdot\|$ and dual norm $\|\cdot\|_*$.
   * Establishes positivity and recursion properties of the cumulative weights $A_k = \sum_{\ell=0}^k a_\ell$ and strong convexity moduli $\mu_k = A_k \sigma + \gamma_k \beta$, the convex-combination representation $x_k = \frac{1}{A_k}\bigl(a_0 x_0 + \sum_{\ell=1}^k a_\ell x^+_{\ell-1}\bigr)$, and invariance of the closed convex domain $D = \mathrm{dom}(g)$.
   * Proves existence/uniqueness of the proximal forecast $x^+_k$, Fréchet differentiability and gradient identity $\nabla \varphi_k(-s) = x^+$ for the regularized Fenchel conjugate $\varphi_k(s) = \sup_{x \in D}\{\langle s, x\rangle - A_k g(x) - \gamma_k \Psi(x)\}$, $(1/\mu_k)$-smoothness (`TauCeti.IsSmoothWrt`), and $(1/\mu_k)$-Lipschitz continuity of $\nabla \varphi_k$.

2. **Analytical Rate Sums and Control Schedules (`RateBounds.lean`)**:
   * Proves elementary midpoint convexity bounds and telescoping partial-sum inequalities replacing the integral estimates in Section 3:
     $$\frac{1}{2(k+1)} \sum_{\ell=0}^k \frac{1}{\sqrt{\ell+1}} \le \frac{1}{\sqrt{k+1}}, \qquad \frac{1}{2(k+1)} \sum_{\ell=0}^k \frac{1}{\ell+1} \le \frac{\ln(2k+3)}{2(k+1)} \le \frac{\ln(2k+3)}{k+1},$$
     together with positivity and monotonicity of the canonical control schedules $a_k = 1$, $\gamma_k = \sqrt{k+1}$ and $a_k = 1$, $\gamma_k = \ln(2k+3)$.

3. **Stochastic Lyapunov Analysis and Individual Convergence (`Stochastic.lean`)**:
   * Models the composite stochastic problem $\min_{x \in D} F(x) = \bar{f}(x) + g(x)$ with $\bar{f}(x) = \int_\Xi f(x, \xi)\,\mathrm{d}\mu_\Xi(\xi)$, connects $\nabla \bar{f}(x)$ to `TauCeti.subdifferential` on extended-real functions $E \to \overline{\mathbb{R}}$, and defines filtered stochastic executions (`StochasticRun`) over genuine Mathlib probability spaces and filtrations $(\Omega, \{\mathcal{F}_k\}, \mathbb{P})$.
   * Proves the pathwise and conditional Lyapunov estimates, shows that the predictable conditional second-moment compensator yields a genuine `MeasureTheory.Supermartingale`, proves unconditional expected descent $\mathbb{E}[V_{k+1}] \le \mathbb{E}[V_k] \le \mathbb{E}[V_0] \le 0$, and establishes **Theorem 1** (`thm_conv`, Equation (11)):
     $$0 \le \mathbb{E}[F(x_k)] - F(x_*) \le \frac{\gamma_k}{A_k}\Psi(x_*) + \frac{B_k}{A_k}.$$

4. **Filtered I.I.D. Realizations on Discrete and Continuous Sample Spaces (`IIDExecution.lean`, `GeneralIID.lean`)**:
   * Constructs canonical filtered `StochasticRun`s over the step-history filtration $\mathcal{F}_k = \sigma(\xi_0, \dots, \xi_k)$ (`sampleFiltration`) from `ProbabilityTheory.IsIIDSample` sequences both for finite discrete sample spaces (`mkStochasticRunOfFiniteIID` on arbitrary real Hilbert spaces) and for general measurable sample spaces including uncountable continuous distributions (`mkStochasticRunOfBoundedIID` on finite-dimensional real Hilbert spaces), together with domain-to-trajectory second-moment transfer and a concrete Gaussian-noise Huber-$\ell_1$ witness on $\mathbb{R}^2$.

5. **Optimal $O((k+1)^{-1/2})$ and Strongly Convex $O(\ln(2k+3)/(k+1))$ Rates (`Corollaries.lean`, `Counterexamples.lean`)**:
   * Proves **Corollary 1** (`cor_conv1`, `cor_conv1_of_finiteIID`) and **Corollary 2** (`cor_conv2`, `cor_conv2_sharp`, `cor_conv2_of_finiteIID`) under uniformly bounded second moments $\mathbb{E}[\|w(x, \xi)\|_*^2] \le G^2$ (see `## Formalization Notes` and `Counterexamples.lean` regarding the typographical omission of the exponent $2$ in Equation (19) of `arXiv:2107.03779v1`).
   * Instantiates multi-dimensional i.i.d. witnesses on `EuclideanSpace ℝ (Fin 2)` for both $\ell_1$-regularized ($\sigma = 0$) and elastic-net ($\sigma > 0$) Huber regression.

6. **Huber-$\ell_1$ Regression and Closed-Form RQM / SRSG Proximal Updates (`HuberL1Example.lean`)**:
   * Formalizes all analytical definitions and closed-form proximal subproblem solutions in Section 4: differentiability, convexity, and subgradient bounds for the scaled Huber loss $L_\delta$; affine intercept feature augmentation $(\mathbf{a}, b) \mapsto \langle (\mathbf{a}, b), (x, 1)\rangle$; exact coordinatewise soft-thresholding formulas for both the RQM $\ell_1$ subproblem (including $x_0 = 0$) and the Nesterov-extrapolated SRSG $\ell_1$ subproblem. (The empirical 100-trial random simulation plot in Figure 1 of Section 4 is a numerical illustration rather than a formal theorem statement.)

## Section-to-Module Mapping

| Paper Section (`rqm1.tex`, `arXiv:2107.03779v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Eqs. (1)–(5)), Section 3 (Eqs. (6)–(9)) | `Papers/arxiv_2107_03779/Core.lean` | `cumWeight`, `strongParam`, `proxConj`, `proxArgmin`, `hasGradientAt_proxConj`, `isSmoothWrt_proxConj`, `primal_norm_sub_le_inv_mul_dual_norm`, `Trajectory`, `mkTrajectory`, `Trajectory.x_eq_convex_comb` |
| Section 3 (Eqs. (18) and (21), sum-to-integral rate bounds) | `Papers/arxiv_2107_03779/RateBounds.lean` | `half_div_sum_inv_sqrt_le`, `half_div_sum_inv_succ_le_half_log`, `half_div_sum_inv_succ_le_log`, `cpar1Weights`, `cpar1Gamma`, `cpar2Weights`, `cpar2Gamma` |
| Sections 2–3 (Eqs. (1), (2), (10), **Theorem 1** / Eq. (11)) | `Papers/arxiv_2107_03779/Stochastic.lean` | `StochasticProblem`, `fBarSubgrad_mem_subdifferential`, `StochasticRun`, `supermartingale_condV`, `integral_lyapunov_succ_le`, `integral_lyapunov_zero_nonpos`, `thm_conv_of_mem`, `thm_conv` |
| Sections 2–3 (filtered i.i.d. RQM execution on discrete sample spaces) | `Papers/arxiv_2107_03779/IIDExecution.lean` | `sampleFiltration`, `mkStochasticRunOfFiniteIID`, `supermartingale_condV_mkStochasticRunOfFiniteIID`, `sampleFiltration_q_w_sq_integral_le` |
| Sections 2–4 (filtered i.i.d. RQM execution on general / continuous sample spaces) | `Papers/arxiv_2107_03779/GeneralIID.lean` | `continuous_dualGauge_of_finiteDimensional`, `mkStochasticRunOfBoundedIID`, `supermartingale_condV_mkStochasticRunOfBoundedIID`, `boundedIID_q_w_sq_integral_le`, `cor_conv1_of_boundedIID`, `cor_conv2_of_boundedIID` |
| Sections 3–4 (**Corollary 1** / Eq. (20), **Corollary 2** / Eq. (22), 2D witnesses) | `Papers/arxiv_2107_03779/Corollaries.lean` | `cor_conv1`, `cor_conv1_of_finiteIID`, `cor_conv2_sharp`, `cor_conv2`, `cor_conv2_of_finiteIID`, `huberL1Concrete_cor_conv1`, `huberElasticNetConcrete_cor_conv2` |
| Section 3 (Eq. (19) first-moment vs. second-moment counterexamples) | `Papers/arxiv_2107_03779/Counterexamples.lean` | `cor1_firstMoment_counterexample`, `cor2_firstMoment_counterexample` |
| Section 4 (Huber-$\ell_1$ objective, Huber loss $L_\delta$, RQM & SRSG $\ell_1$ closed forms) | `Papers/arxiv_2107_03779/HuberL1Example.lean` | `huberLossScaled`, `hasDerivAt_huberLossScaled`, `huberRegressionLoss_subgrad_le`, `rqmL1Subproblem_argmin_iff`, `rqmL1Subproblem_init_zero`, `srsgL1Subproblem_argmin_iff`, `srsgL1Step_isMinOn` |
