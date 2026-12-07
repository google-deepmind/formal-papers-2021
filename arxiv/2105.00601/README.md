# Maximum Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Amanda Gute and Xingjie Helen Li, *Maximum Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems*.

## Formalization Notes

All notes below refer strictly to the compiled text of `main.tex` from Amanda Gute and Xingjie Helen Li, *Maximum Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems* (`arXiv:2105.00601`, 2021-05-02 snapshot). Each item is paired with a compiling Lean counterexample on genuine mathematical carriers satisfying the paper's standing assumptions (`ErrataWitnesses.lean` and `OrderErrataWitnesses.lean`) and with its sharp amended statement.

### 1. Kernel Second-Moment Normalization (`\eqref{NLKer}`, Section 1, line 96)

- **Source location**: `main.tex`, Section 1, `\eqref{NLKer}` (lines 92–99).
- **Note**: Equation `\eqref{NLKer}` writes the second-moment normalization as $\int_{-\delta}^{\delta} |s|^2 \gamma(|s|)\,ds = 1$ with unrescaled $\gamma$ supported in $[0, 1]$ and $\gamma_\delta(|s|) = \delta^{-3} \gamma(|s|/\delta)$. Throughout the paper—for instance in `\eqref{DMP_2}` (line 582), $\int_0^\delta s^2 \gamma_\delta(s)\,ds = 1$, and in the constant kernel $\gamma_\delta(s) = 3\delta^{-3}\chi_{[-\delta,\delta]}(s)$ (Section 7, line 890)—the intended normalization is $\int_0^1 s^2 \gamma(s)\,ds = 1$, which scales to $\int_0^\delta s^2 \gamma_\delta(s)\,ds = 1$ and $\int_{-\delta}^\delta s^2 \gamma_\delta(s)\,ds = 2$.
- **Lean witness**: `Papers.arxiv_2105_00601.erratum_nlker_normalization` (`ErrataWitnesses.lean`) verifies that `constKernelProfile` ($\gamma(s) = 3$ on $[0, 1]$) gives $\int_{-1/2}^{1/2} |s|^2 \gamma(|s|)\,ds = 1/4$ at $\delta = 1/2$ and $\int_{-1}^{1} |s|^2 \gamma(|s|)\,ds = 2$ at $\delta = 1$, while $\int_{-\delta}^\delta s^2 \gamma_\delta(s)\,ds = 2$ and $\int_0^\delta s^2 \gamma_\delta(s)\,ds = 1$ for every $\delta > 0$.
- **Amended formalization**: `IsQNLProfile.moment_two_integral`, `integral_zero_horizon_sq_mul_rescaledKernel` (`= 1`), and `integral_neg_horizon_horizon_sq_mul_rescaledKernel` (`= 2`) in `KernelAndOperator.lean`.

### 2. Interface Assignment at $x = 0$ (`\eqref{QNL_op}`, Section 2, lines 162–166 vs `\eqref{QNL_FDM}`, line 182 & Section 3, line 291)

- **Source location**: `main.tex`, Section 2, `\eqref{QNL_op}` (lines 160–170) and `\eqref{QNL_FDM}` (lines 180–191); Section 3 (line 291).
- **Note**: Equation `\eqref{QNL_op}` places the interface $x = 0$ in the transitional branch $[0, \delta]$ (`transitionalOp`), whereas `\eqref{QNL_FDM}` (with $x_i / \Delta x + 1 = 1$ at $x_N = 0$ producing $(j - 1) = 0$ in the transitional denominator) and Section 3 (line 291, writing "$x_i < 0$ or simply $i \in \{1, \dots, N\}$" where $x_N = 0$) evaluate the nonlocal discrete operator at $i = N$. Whenever $\mathcal{L}_{\delta}^{nl} u(0) \neq \mathcal{L}_{\delta}^{tr} u(0)$—even for smooth $C^3$ solutions—the scheme incurs an $O(\Delta t)$ single-step consistency gap at $i = N$ and an $O(1)$ global error.
- **Lean witnesses**: `Papers.arxiv_2105_00601.erratum_interface_consistency_failure` and `Papers.arxiv_2105_00601.erratum_interface_convergence_failure` (`ErrataWitnesses.lean`) use the $C^3$ stationary solution $u(x, t) = \mathrm{phiBump}(x)$ (`phiBump x = (x + 1)^4 (1 - x)` on $[-1, \infty)$) under unmodified `IsQNLSolution` (`δ = 1/2`, `constKernelProfile`) to prove a lower bound $\ge \frac{1}{2}\Delta t$ on the single-step truncation error at $i = N$ and a lower bound $\ge \frac{1}{200}$ on the global $\ell^\infty$ error for all $N \ge 40$.
- **Amended formalization**: `qnlOpNonlocalInterface` in `TaylorQuotients.lean` assigns $x \le 0$ to `nonlocalOp` (`qnl_consistency` in `Consistency.lean`, `qnl_convergence` in `Convergence.lean`). Unmodified `IsQNLSolution` is also proved consistent off the interface (`i ≠ N`, `qnl_consistency_of_isQNLSolution_ne`) and convergent whenever `nonlocalOp` and `transitionalOp` agree at $x = 0$ (`qnl_convergence_of_isQNLSolution_of_interface_match`).

### 3. Transitional Weight and Denominator Between Section 2 (`\eqref{QNL_FDM}`, line 184) and Section 4 (`\eqref{TMaxP_2}`, line 505 & `\eqref{DMP_5}`, line 599)

- **Source location**: `main.tex`, Section 2, `\eqref{QNL_FDM}` (line 184) vs Section 4, `\eqref{TMaxP_2}` (line 505) and `\eqref{DMP_5}` (line 599).
- **Note**: In the first transitional sum over $j$ (or $k$) from $x_i/\Delta x + 1$ to $r$, `\eqref{QNL_FDM}` (line 184) specifies denominator $2(j-1)\Delta x$ and first-moment weight $\int_{(j-1)\Delta x}^{j\Delta x} s \gamma_\delta(s)\,ds$, whereas `\eqref{TMaxP_2}` (line 505) and `\eqref{DMP_5}` (line 599) rewrite the same operator with denominator $2(k-1)^2(\Delta x)^2$ and second-moment weight $\int_{(k-1)\Delta x}^{k\Delta x} s^2 \gamma_\delta(s)\,ds$. The two formulas are not identically equal on general grid functions.
- **Lean witness**: `Papers.arxiv_2105_00601.erratum_sec2_sec4_operator_mismatch` (`ErrataWitnesses.lean`) shows that for $N = 4$, $r = 2$, `constKernelProfile`, and $v_k = \mathbf{1}_{k=6}$ at the transitional node $i = 5$, `discreteQNLOpSec4 N r γ_δ v 5 - discreteQNLOp N r γ_δ v 5 = 5 / 2 ≠ 0`.
- **Amended formalization**: Both operators are formalized independently as `discreteQNLOp` and `discreteQNLOpSec4` (`KernelAndOperator.lean`), related by `discreteQNLOpSec4_transitional_le_discreteQNLOp`, and proved consistent, DMP-stable, and convergent (`Consistency.lean`, `Stability.lean`, `Convergence.lean`).

### 4. Spatial Regularity in Theorem 3.1 (``, Section 3, line 236)

- **Source location**: `main.tex`, Section 3, Theorem `` (line 236).
- **Note**: Theorem 3.1 states $u \in C^2([-1-\delta, 1] \times [0, T])$, whereas the finite-difference Taylor remainders in the local and nonlocal regions require higher spatial regularity (note line 269 already refers to expanding up to fourth-order derivatives). On a function in $C^2 \setminus C^3$, the local second difference only attains $o(1)$ or fractional $O(\Delta x^{1/2})$ spatial error rather than $O(\Delta x)$.
- **Lean witness**: `Papers.arxiv_2105_00601.erratum_c2_consistency_failure` (`ErrataWitnesses.lean`) constructs `c2Bump x = (x - 1/2)^{5/2} (1 - x)` for $x \ge 1/2$ (`0` for $x < 1/2$), proves `ContDiff ℝ 2 c2Bump` (`contDiff_c2Bump`) and satisfaction of `IsQNLSolution` and the interface-aligned PDE (`qnlOpNonlocalInterface`), and proves that at $x_i = 1/2 > \delta = 1/4$ with $\Delta t = \Delta x^2 / 4$ the single-step truncation error is bounded below by $\Omega(\Delta t (\Delta x)^{1/2})$, exceeding $C \Delta t (\Delta x + \Delta t)$ for every $C > 0$.
- **Amended formalization**: `qnl_consistency` and `qnlSec4_consistency` (`Consistency.lean`) assume `ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T)` (and `ContinuousWithinAt (f x) (Icc 0 T) 0`), which yields the uniform $O(\Delta t (\Delta x + \Delta t))$ bound.

### 5. Nonlocal Spatial Order `\eqref{NLerror}` (Section 3, line 365) and Global Order `\eqref{Conv}` (Section 5, line 717)

- **Source location**: `main.tex`, Section 3, `\eqref{NLerror}` (line 365) and Section 5, `\eqref{Conv}` (line 717).
- **Note**: Equation `\eqref{NLerror}` writes $u_i^{n+1} - u(x_i, t^{n+1}) = O(\Delta t)\cdot O(\Delta x)^2 + O(\Delta t^2)$ in the nonlocal region, and `\eqref{Conv}` states the global error bound $|u(x_i, t^n) - u_i^n| \le T \cdot C_\delta (\Delta x^2 + \Delta t)$. However, approximating the integral of $s^2 \gamma_\delta(s) \frac{u(x+s)-2u(x)+u(x-s)}{s^2}$ on each subinterval $[(j-1)\Delta x, j\Delta x]$ by its right-endpoint value at $s = j\Delta x$ commits an $O(\Delta x)$ one-sided quadrature bias whenever $u_{xxxx} \neq 0$ (whereas Theorem 3.1's `\eqref{consistency_error}` on line 242 and line 465 state $O(\Delta t(\Delta x + \Delta t))$, matching the first-order rates in Section 7).
- **Lean witnesses**: `Papers.arxiv_2105_00601.erratum_nonlocal_o_dx2_failure` and `Papers.arxiv_2105_00601.erratum_global_o_dx2_failure` (`OrderErrataWitnesses.lean`) use the $C^3(\mathbb{R})$ (smooth on $[-1, 0]$) stationary solution $u(x, t) = \mathrm{chiBump}(x)$ (`chiBump x = (x+1)^4 (-x)^4` on $[-1, 0]$, `0` outside), which satisfies `IsQNLSolution` and interface alignment at $x = 0$, with $\delta = 1/16$, $\gamma = \mathrm{constKernelProfile}$, and $\Delta t = \Delta x^2/4$. They prove that the nonlocal single-step truncation error at $x_i = -1/2$ is $\ge \frac{1}{80}\Delta t \Delta x$ (`nonlocal_chiBump_truncation_lower`) and that testing the discrete error equation against a $C^3$ bump on $[-9/16, -7/16]$ forces $\max_{n, i} |u(x_i, t^n) - u_i^n| > T \cdot C \cdot (\Delta x^2 + \Delta t)$ for every $C > 0$.
- **Amended formalization**: `nonlocalOp_spatial_consistency`, `qnl_consistency`, `qnlSec4_consistency` (`Consistency.lean`) and `qnl_convergence`, `qnlSec4_convergence` (`Convergence.lean`) establish the sharp $O(\Delta t(\Delta x + \Delta t))$ consistency and $O(\Delta x + \Delta t)$ global convergence bounds.

### 6. Static Discrete Maximum Principle Constancy Claim (Theorem 4.1, ``, Section 4, line 483)

- **Source location**: `main.tex`, Section 4, Theorem `` (lines 478–484).
- **Note**: Theorem 4.1 states that if $(-\mathcal{L}_{\delta,\Delta x}^{qnl})(u(x_j)) \le 0$ on $I_\Omega$, then $\max_{i\in I} u(x_i) \le \max_{i\in I_B} u(x_i)$, and adds: *"Furthermore, equality holds, and $u(x_i)$ is a constant function on stencils $I$."* Two distinct issues prevent the literal constancy conclusion:
  1. Equality $\max_{i \in I} u(x_i) = \max_{i \in I_B} u(x_i)$ holds automatically whenever the weak bound holds (since $I_B \subseteq I$), and does not imply $u$ is constant (any non-constant discrete subharmonic function has its maximum on $I_B$).
  2. Even when an interior node $j_0 \in I_\Omega$ attains $\max_I u$, constancy across all of the nonlocal boundary layer $I_{\Omega_n} = \{1 - r, \dots, 0\}$ requires strict positivity of every subinterval weight `weight2 N γ_δ k` ($1 \le k \le r$); `\eqref{NLKer}` allows $\mathrm{supp}(\gamma) \subset [0, 1/2]$, making outer weights vanish.
- **Lean witnesses**:
  - `Papers.arxiv_2105_00601.erratum_static_dmp_nonconst_subharmonic` (`ErrataWitnesses.lean`) gives $N = 4, r = 2$, `constKernelProfile`, and the affine function $v_k = k$, satisfying $(-\mathcal{L} v)_j = 0 \le 0$ for all $j \in I_\Omega$ (both `discreteQNLOp` and `discreteQNLOpSec4`) and $\max_I v = \max_{I_B} v$, yet non-constant on $I$.
  - `Papers.arxiv_2105_00601.erratum_static_dmp_zero_tail_interior_max` (`ErrataWitnesses.lean`) constructs the `IsQNLProfile` kernel $\gamma_{\text{half}}(s) = 24 \mathbf{1}_{[0, 1/2]}(s)$, $N = r = 2$, and $v_k = -\mathbf{1}_{k = -1}$, which attains its global maximum `0` at $j_0 = 1 \in I_\Omega$ with $(-\mathcal{L} v)_j = 0$ everywhere on $I_\Omega$, yet $v_{-1} = -1 \neq 0 = v_0$.
- **Repaired formalization** (`Stability.lean`): `discreteQNLOp_static_dmp` / `discreteQNLOp_static_dmp_eq` prove the weak inequality and boundary-equality; `discreteQNLOp_static_max_eq_of_interior` proves constancy on `Icc 0 (2 * N)` from an interior maximizer; and `discreteQNLOp_static_const_of_interior_max` / `discreteQNLOpSec4_static_const_of_interior_max` prove constancy on all of $I$ assuming `∀ k ∈ Finset.Icc 1 r, 0 < weight2 N γ_δ k` (which `weight2_pos_of_posOn` verifies whenever $\gamma > 0$ on $(0, 1)$).

### 7. Printed Relation Between CFL Ratios $\lambda_1$ and $\lambda_2$ (Section 6, line 871)

- **Source location**: `main.tex`, Section 6 (lines 773–774 and line 871).
- **Note**: Section 6 defines $\lambda_1 := \Delta t / \Delta x$ and $\lambda_2 := \Delta t / (\Delta x)^2$, then writes $\lambda_2 = \Delta x \, \lambda_1$ on line 871. The actual identity is $\lambda_1 = \Delta x \, \lambda_2$ (which supports the intended conclusion that a bound on $\lambda_2$ forces $\lambda_1$ to be small as $\Delta x \to 0$).
- **Lean witness**: `Papers.arxiv_2105_00601.erratum_cfl_lambda_relation` (`ErrataWitnesses.lean`) checks $N = 2, N_T = 1, T = 1$, where $\lambda_1 = 2$, $\lambda_2 = 4$, and $\Delta x \cdot \lambda_1 = 1 \neq 4$.
- **Amended formalization**: `Papers.arxiv_2105_00601.lambda1_eq_dx_mul_lambda2` (`VonNeumannCFL.lean`) proves $\lambda_1 = \Delta x \cdot \lambda_2$.

## Source & Attribution

- **Title**: *Maximum Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems*
- **Author(s)**: Amanda Gute, Xingjie Helen Li
- **Copyright**: Copyright © 2021 Amanda Gute, Xingjie Helen Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.00601 (`arXiv:2105.00601v1`, 2021-05-02 snapshot; compiled source in `main.tex`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2105_00601.lean`, `Papers/arxiv_2105_00601/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2105_00601`. This formalization is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no extra axioms or external theorem postulates.

- **Covered analytical content**: All definitions, PDE and finite-difference formulations, consistency estimates (Section 3), static and dynamic discrete maximum principles and $\ell^\infty$ stability bounds (Section 4), global convergence estimates (Section 5), Von Neumann Fourier amplification factors and CFL stability bounds (Section 6, including an explicit proof `exists_norm_growthTransitional_gt_one_of_lt_half` showing that the transitional growth factor can exceed `1` at $\lambda_2 = 9/20 < 1/2$), Section 7 analytical benchmark identities (`ex1Exact`, `ex2Exact`) and discrete maximum principle violation witness for the earlier scheme (`origDiscreteQNLOp_violates_dmp`), existence of discrete Euler solutions, intended-domain joint non-vacuity checks, and formal counterexamples to source discrepancies (`## Formalization Notes`).
- **Explicit repairs and hypotheses made precise**:
  - **Kernel first-moment integrability**: `IsQNLProfile.moment_one_integrable` requires `s ↦ s * γ s` to be interval integrable on `[0, 1]` (which implies `moment_two_integrable` on `[0, 1]`), guaranteeing that $\int_0^\delta s \gamma_\delta(s)\,ds$ and `weight1` are well-defined without `intervalIntegral` totalization artifacts (e.g., at $x = 0$ in `transitionalOp` and in the spatial consistency constant $C_\delta$).
  - **Regularity & boundary continuity**: Consistency and convergence are proved for solutions $u \in C^3([-1 - \delta, 1] \times [0, T])$ with forcing `f(x, ·)` continuous within $[0, T]$ at $t = 0$ (extending the open-interval PDE to $t = 0$); a $C^2$ counterexample `erratum_c2_consistency_failure` shows $C^2$ does not suffice.
  - **Interface assignment at $x = 0$**: `\eqref{QNL_op}` assigns $x = 0$ to `transitionalOp` while `\eqref{QNL_FDM}` and Section 3 assign $x_N = 0$ ($i = N$) to `nonlocalOp`. The amended theorems (`qnl_consistency`, `qnl_convergence`) use `qnlOpNonlocalInterface` ($x \le 0$ nonlocal), alongside off-interface consistency (`i ≠ N`) and convergence under `nonlocalOp ... 0 = transitionalOp ... 0` for unmodified `IsQNLSolution`.
  - **Spatial order of accuracy**: Both the single-step nonlocal truncation error and the global $\ell^\infty$ error satisfy $O(\Delta x + \Delta t)$ (`O(\Delta t(\Delta x + \Delta t))` per step), rather than $O(\Delta x^2 + \Delta t)$ (`erratum_nonlocal_o_dx2_failure`, `erratum_global_o_dx2_failure`).
  - **Section 2 vs Section 4 discrete operators & stencil bounds**: Both `discreteQNLOp` (`\eqref{QNL_FDM}`) and `discreteQNLOpSec4` (`\eqref{TMaxP_2}` / `\eqref{DMP_5}`) are formalized; consistency and convergence for `discreteQNLOpSec4` include the domain-closure bound `2 * r ≤ N + 1` (and `2 * r ≤ N + 2` in Section 4 stability) so transitional right-hand stencils stay within $[-1 - \delta, 1]$.
  - **Static DMP constancy**: Global constancy on $I$ from an interior maximum holds unconditionally on `Icc 0 (2 * N)` and across all of $I$ whenever all second-moment subinterval weights `weight2 N γ_δ k` ($1 \le k \le r$) are strictly positive (e.g., for `constKernelProfile` and `linearKernelProfile`).
- **Out of scope**: Numerical finite-difference runs, convergence-rate tables (`Table 1`, `Table 2`), and plots (Figures 1–5 in Sections 6–7) are empirical computations not formalized as theorems.

## Section-to-Module Map

| Paper Section / Topic | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1–2: Kernels, continuous operator, grids, weights, discrete operators | [`KernelAndOperator.lean`](Papers/arxiv_2105_00601/KernelAndOperator.lean) | `IsQNLProfile`, `rescaledKernel`, `nonlocalOp`, `transitionalOp`, `qnlOp`, `IsQNLSolution`, `weight1`, `weight2`, `discreteQNLOp`, `discreteQNLOpSec4`, `origDiscreteQNLOp`, `IsDiscreteQNLSolution` |
| Section 2–3: Interface alignment, integral Taylor quotients, $C^3$ bounds | [`TaylorQuotients.lean`](Papers/arxiv_2105_00601/TaylorQuotients.lean) | `qnlOpNonlocalInterface`, `integral_zero_horizon_mul_rescaledKernel`, `abs_forward_diff_sub_deriv_le`, `abs_second_diff_quot_sub_le`, `abs_euler_time_step_le`, `hasDerivWithinAt_time_pde` |
| Section 3: Spatial and space-time consistency | [`Consistency.lean`](Papers/arxiv_2105_00601/Consistency.lean) | `nonlocalOp_spatial_consistency`, `transitionalOp_spatial_consistency`, `transitionalOpSec4_spatial_consistency`, `localOp_spatial_consistency`, `qnl_consistency`, `qnlSec4_consistency`, `qnl_consistency_of_isQNLSolution_ne` |
| Section 4: Static/dynamic DMP and $\ell^\infty$ stability | [`Stability.lean`](Papers/arxiv_2105_00601/Stability.lean) | `IsDiscreteQNLSolutionSec4`, `weight2_pos_of_posOn`, `discreteQNLOp_static_dmp`, `discreteQNLOp_static_const_of_interior_max`, `discreteQNLOp_dynamic_dmp`, `discreteQNLOpSec4_dynamic_dmp`, `discreteQNLOp_stability_upper`, `discreteQNLOp_stability_abs` |
| Section 5: Global error estimates | [`Convergence.lean`](Papers/arxiv_2105_00601/Convergence.lean) | `qnl_convergence`, `qnlSec4_convergence`, `qnl_convergence_of_isQNLSolution_of_interface_match`, `qnlSec4_convergence_of_isQNLSolution_of_interface_match` |
| Section 6: Von Neumann analysis and CFL conditions | [`VonNeumannCFL.lean`](Papers/arxiv_2105_00601/VonNeumannCFL.lean) | `lambda1`, `lambda2`, `lambda1_eq_dx_mul_lambda2`, `fourierMode`, `growthNonlocal`, `growthTransitional`, `growthLocal`, `fourierMode_*_step_iff`, `norm_growthLocal_le_one_iff`, `norm_growthNonlocal_le_one`, `norm_growthTransitional_le_one`, `exists_norm_growthTransitional_gt_one_of_lt_half` |
| Section 7 & non-vacuity: Benchmarks and inhabitation | [`ExamplesAndCounterexamples.lean`](Papers/arxiv_2105_00601/ExamplesAndCounterexamples.lean) | `ex1Exact_pde`, `ex2Exact_pde`, `ex2Forcing_sign_change`, `origDiscreteQNLOp_violates_dmp`, `exists_isDiscreteQNLSolution`, `intendedDomain_satisfies_qnl_convergence`, `intendedDomain_satisfies_isQNLSolution_convergence` |
| Discrepancy witnesses (Sections 1–4, 6) | [`ErrataWitnesses.lean`](Papers/arxiv_2105_00601/ErrataWitnesses.lean) | `erratum_nlker_normalization`, `erratum_interface_consistency_failure`, `erratum_interface_convergence_failure`, `erratum_c2_consistency_failure`, `erratum_sec2_sec4_operator_mismatch`, `erratum_static_dmp_nonconst_subharmonic`, `erratum_static_dmp_zero_tail_interior_max`, `erratum_cfl_lambda_relation` |
| Discrepancy witnesses ($O(\Delta x^2)$ rate, Sections 3 & 5) | [`OrderErrataWitnesses.lean`](Papers/arxiv_2105_00601/OrderErrataWitnesses.lean) | `erratum_nonlocal_o_dx2_failure`, `erratum_global_o_dx2_failure` |
| Statement discrepancies and repairs | `## Formalization Notes` | Formalized discrepancies and sharp amended statements |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2105_00601'
```
