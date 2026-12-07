# Formalization of `arXiv:2112.02681`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors:** M. Bogoya, S. M. Grudsky, S. Serra-Capizzano, and C. Tablino-Possio
- **Title:** *Fine spectral estimates with applications to the optimally fast solution of large FDE linear systems*
- **Source:** `arXiv:2112.02681` (`FirstEigenvaluePP.tex`; DOI `10.1007/s10543-022-00916-0`)
- **Axioms:** standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and no external axioms or unproven hypotheses.

## Formalization Notes

All citations refer to the compiled LaTeX source `FirstEigenvaluePP.tex`
for M. Bogoya, S. M. Grudsky, S. Serra-Capizzano, and C. Tablino-Possio, *Fine spectral estimates
with applications to the optimally fast solution of large FDE linear systems* (`arXiv:2112.02681`).

### 1. Piecewise definition of the perturbation $p(\sigma)$ in the proof of Theorem 2.2

- **Source location**: `FirstEigenvaluePP.tex`, Section 2.2 (Theorem 2.2), lines 368–371 (`arXiv:2112.02681`).
- **Note**: Lines 368–371 define the auxiliary function $p(\sigma)$ piecewise by
  $$p(\sigma) = \begin{cases} k_2 - g(\sigma), & \sigma \in [-\pi, \pi], \\ k_2 - g(\sigma - 2\pi j), & \sigma \in [\pi j, \pi(j + 2)], \quad j \in \mathbb{Z}. \end{cases}$$
  This literal piecewise formula has two inconsistencies with the properties asserted on lines 341 and 372:
  1. **Parity on $[-\pi, \pi]$**: omitting $|\cdot|$ around $\sigma$ on $[-\pi, \pi]$ breaks evenness on $(-\pi, 0)$ (and at $j = 0$, the second branch on $[0, 2\pi]$ overrides $[-\pi, \pi]$ on $[0, \pi]$ and fails $2\pi$-periodicity on $(\pi, 2\pi]$).
  2. **Branch overlap on $[\pi j, \pi(j + 2)]$**: for every $j \in \mathbb{Z}$, the intervals $[\pi j, \pi(j + 2)]$ and $[\pi(j + 1), \pi(j + 3)]$ overlap on $[\pi(j + 1), \pi(j + 2)]$, where the expressions $k_2 - g(\sigma - 2\pi j)$ and $k_2 - g(\sigma - 2\pi(j + 1))$ evaluate $g$ at points differing by $2\pi$ and are strictly unequal (even strictly inside $(1, \infty)$ where $g(\sigma) = (\sigma^2 - \sigma) / \log \sigma$ requires no continuous extension).
  In addition, lines 352–360 localize $\sigma$ to a compact interval $[0, M]$ to obtain an asymptotic $O(1/n)$ remainder; combining `Papers.arxiv_2112_02681.lowerBoundPerturb` with the global remainder bound `Papers.arxiv_2112_02681.neg_one_div_four_mul_le_remSymbol` yields the explicit non-asymptotic inequality $k_2 - (4n)^{-1} \le n \lambda_{\min}(A_n)$ for every $n \ge 1$.
- **Lean counterexamples** (`Papers/arxiv_2112_02681/LowerBound.lean`):
  - `Papers.arxiv_2112_02681.counterexample_line370_overlap_mismatch` evaluates $\sigma = 5\pi/2 \in [\pi, 3\pi] \cap [2\pi, 4\pi]$, proving that the $j = 1$ branch equals `lowerBoundPerturb (5 * Real.pi / 2)` while the $j = 2$ branch equals `k2`, and that these two branch values are strictly distinct.
  - `Papers.arxiv_2112_02681.counterexample_line369_370_positive_overlap` evaluates $\sigma = \pi/2 \in [-\pi, \pi] \cap [-\pi, \pi]$ ($j = -1$), where both $\sigma > 1$ and $\sigma - 2\pi(-1) = 5\pi/2 > 1$ lie in $(1, \infty)$, proving strict disagreement on the overlap as well as non-evenness of the literal $[-\pi, \pi]$ formula at $-\pi/2$.
- **Repaired formalization** (`Papers/arxiv_2112_02681/LowerBound.lean`):
  Defining `Papers.arxiv_2112_02681.lowerBoundPerturb` globally as $\sigma \mapsto k_2 - \mathrm{gAux}(\arccos(\cos\sigma))$ gives a well-defined continuous, even (`lowerBoundPerturb_neg`), $2\pi$-periodic (`lowerBoundPerturb_periodic`) function agreeing with $k_2 - \mathrm{gAux}(|\sigma|)$ on $[-\pi, \pi]$ (`lowerBoundPerturb_eq_on_Icc`) and having zero mean on $[-\pi, \pi]$ (`integral_lowerBoundPerturb_neg_pi_pi`), yielding the sharp lower bound `Papers.arxiv_2112_02681.le_nat_mul_minEigenvalue_anMatrix` and `Papers.arxiv_2112_02681.th_lbound`.

### 2. Denominator integration range and numerical value of $k_1$ in Theorem 2.1

- **Source location**: `FirstEigenvaluePP.tex`, Section 2.1 (Theorem 2.1), lines 272–273, 297, 300–303, and 377 (`arXiv:2112.02681`).
- **Note**:
  1. Line 272 displays the upper-bound constant $k_1$ as
     $$k_1 = \left\{\int_0^\infty \frac{u^2 - u}{(u^2 - \pi^2)^2}\cdot\frac{\cos^2(u/2)}{\log u}\,du\right\} \left\{\int_0^\pi \frac{\cos^2(u/2)}{(u^2 - \pi^2)^2}\,du\right\}^{-1},$$
     with denominator integrated over $[0, \pi]$. However, in the Parseval normalization step in lines 297 and 300–303, $c_n^{-2}$ converges to $\frac{16}{\pi} \int_0^\infty \frac{\cos^2(u/2)}{(u^2 - \pi^2)^2}\,du = \frac{2}{\pi^2}$, which replaces the $[0, \pi]$ denominator by the full $(0, \infty)$ integral $(8\pi)^{-1}$ and gives the strictly smaller limit constant
     $$k_{1,\mathrm{exact}} = 8\pi \int_0^\infty \frac{u^2 - u}{(u^2 - \pi^2)^2}\cdot\frac{\cos^2(u/2)}{\log u}\,du.$$
     Because $0 < \int_0^\pi \frac{\cos^2(u/2)}{(u^2 - \pi^2)^2}\,du < \int_0^\infty \frac{\cos^2(u/2)}{(u^2 - \pi^2)^2}\,du$, we have $k_{1,\mathrm{exact}} < k_1$, so the asymptotic inequality $n\lambda_1(A_n) \le k_1 + O(1/n)$ on line 270 remains valid, though the equality relating the $c_n^2$ limit in line 297 to the ratio on line 272 does not hold.
  2. Lines 273 and 377 state that $k_1$ can be numerically approximated as $12.9301$. Both $k_{1,\mathrm{exact}}$ and the literal $[0, \pi]$-denominator ratio $k_1$ are strictly smaller (numerically $k_{1,\mathrm{exact}} \approx 5.112$ and $k_1 \approx 7.320$).
  3. In the proof of Theorem 2.1, lines 284–291 and 306 write $\psi_1(A_n)$ for $\psi_1(T_n(a))$, line 306 writes $(n|\theta|)^2 - n|\theta|$ inside $\Phi(n)$ where $|r_n(\theta)| \le n\theta^2 + |\theta|$, and line 308 writes $\cos(u/2)$ instead of $\cos^2(u/2)$; `Papers.arxiv_2112_02681.abs_rayleighI2_le` establishes $|I_2(n)| \le C / n^2$ directly via `abs_remSymbol_le`.
- **Lean witness** (`Papers/arxiv_2112_02681/Enclosure.lean`):
  `Papers.arxiv_2112_02681.counterexample_line273_k1_approx` establishes via certified rational quadrature (`Papers.arxiv_2112_02681.integral_numIntegrand_Ioi_le`, `Papers.arxiv_2112_02681.integral_denomIntegrand_Icc_ge`) that
  $$0 < k_{1,\mathrm{exact}} < 9, \qquad k_1 < 12.5 < 12.9301, \qquad k_{1,\mathrm{exact}} < k_1.$$
- **Repaired formalization** (`Papers/arxiv_2112_02681/UpperBound.lean`, `Papers/arxiv_2112_02681/Enclosure.lean`):
  Both constants are formalized separately (`Papers.arxiv_2112_02681.k1Exact` and `Papers.arxiv_2112_02681.k1`), linked by `Papers.arxiv_2112_02681.k1Exact_lt_k1`, with `Papers.arxiv_2112_02681.integral_denomIntegrand_Ioi_eq` and `Papers.arxiv_2112_02681.tendsto_cnConst_inv_sq_eq` proving the $(8\pi)^{-1}$ Parseval limit, `Papers.arxiv_2112_02681.nat_mul_minEigenvalue_anMatrix_le_exact` and `Papers.arxiv_2112_02681.th_ubound_exact_isBigO` proving the sharp upper bound, and `Papers.arxiv_2112_02681.th_ubound` and `Papers.arxiv_2112_02681.two_sided_minEigenvalue_enclosure` / `Papers.arxiv_2112_02681.two_sided_minEigenvalue_enclosure_literal` proving both upper bounds and two-sided enclosures.

### 3. Minor convention and domain-extension notes

- **Generating symbol and scaling function (`Papers/arxiv_2112_02681/Symbol.lean`)**:
  Lines 228–229 write $f_n(\theta)$ using $|\theta|^{-jh}$ and division by $1 - (n|\theta|)^{-1/n}$; these algebraic identities require $\theta \neq 0$ and $n|\theta| \neq 1$, whereas the defining sum on line 216 extends continuously to $f_n(0) = 0$. Similarly, line 244 defines $g(\sigma) = (\sigma^2 - \sigma) / \log(\sigma)$ without specifying the removable singularity at $\sigma = 1$ or the value at $\sigma = 0$; `Papers.arxiv_2112_02681.gAux` sets $g(1) = 1$ and $g(\sigma) = 0$ for $\sigma \le 0$ so that $g$ is continuous on $\mathbb{R}$ and equals $\int_0^1 \sigma^{1+t}\,dt$ on $(0, \infty)$.
- **Eigenfunction phase and removable singularities (`Papers/arxiv_2112_02681/SimpleLoopTestVector.lean`)**:
  Line 255 writes the eigenfunction with phase $e^{(i/2)(n+1)\theta}$ (corresponding to the 1-indexed trigonometric polynomial $\sum_{k=1}^n w_{k-1} e^{ik\theta}$), whereas the 0-indexed `Matrix.trigPoly` has central phase $e^{i((n-1)/2)\theta}$; the two differ only by the unit-modulus factor $-e^{i\theta}$, so both have identical modulus $|\psi_1|$ and $L^2$ norm. Line 255 also displays a quotient by $\sin((\theta - s)/2)\sin((\theta + s)/2)$ without explicitly marking the removable singularities at $\theta = \pm s$ (where $\cos((n+1)\theta/2) = 0$); `Papers.arxiv_2112_02681.psiOne_eq_formula` guards against these zeroes, while `Papers.arxiv_2112_02681.simpleLoopKernel_eq_sinc` gives the regular `Real.sinc` representation valid on all of $[0, (n + 1)\pi]$ including $u = \pi$ ($\theta = s$).

## Source & Attribution

- **Title**: *Fine spectral estimates with applications to the optimally fast solution of large FDE linear systems*
- **Author(s)**: M. Bogoya, S. M. Grudsky, S. Serra-Capizzano, C. Tablino-Possio
- **Copyright**: Copyright © 2021 M. Bogoya, S. M. Grudsky, S. Serra-Capizzano, C. Tablino-Possio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.02681 (`arXiv:2112.02681v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **all mathematical definitions, analytic estimates, theorems, and proofs** in **Section 1** and **Section 2** (lines 208–383 of `FirstEigenvaluePP.tex`). **Section 3** and **Section 4** (lines 384–564) present numerical experiments (PCG, sine-transform preconditioners, and multigrid iteration counts/eigenvalue tables) and concluding remarks with no formal theorem statements, and are omitted.

## Module Architecture

| Module | Paper Coverage | Key Mathematical Content |
|:--- |:--- |:--- |
| `PaperLib/Analysis/Matrix/ToeplitzSymbol.lean` | Finite Toeplitz spectral framework | `Matrix.toeplitzSymbol`, `Matrix.realToeplitzSymbol`, `Matrix.trigPoly`, Parseval identities, quadratic forms, extreme-eigenvalue bounds, Rayleigh inequality, positive definiteness, `N`-rescaled periodic annihilation, tridiagonal formulas, `Fin 2` witnesses |
| `Papers/arxiv-2112.02681/Symbol.lean` | Section 1 & Section 2 (lines 216, 226–247) | Generating symbol `fnSymbol`, real symmetric positive-definite Toeplitz matrix `anMatrix`, continuous extension `gAux` with `∫₀¹ σ^{1+t} dt` identity, remainder `remSymbol` bounds |
| `Papers/arxiv-2112.02681/SimpleLoopTestVector.lean` | Section 2 (lines 248–263, 299–304) | Discrete Laplacian symbol `aSymbol` and matrix `taMatrix`, shift `simpleLoopShift`, normalization `cnConst → π / √2`, eigenvector `simpleLoopVec` with `minEigenvalue_taMatrix_eq`, eigenfunction `psiOne` (`parseval_psiOne`), rescaled kernel `simpleLoopKernel`, limit `simpleLoopLimitKernel`, `O((n + 1)⁻² (1 + u²)⁻¹)` convergence |
| `Papers/arxiv-2112.02681/UpperBound.lean` | Section 2.1 (lines 266–315) | Dominated convergence for `denomIntegrand` (`∫_{0}^∞ denomIntegrand = (8π)⁻¹`), constants `k1Exact` and `k1` (`k1Exact < k1`), Rayleigh splitting `rayleighI1` / `rayleighI2`, `i2_isBigO`, `nat_mul_minEigenvalue_anMatrix_le_exact`, `th_ubound`, `th_ubound_isBigO` |
| `Papers/arxiv-2112.02681/LowerBound.lean` | Section 2.2 (lines 317–374) | Lower-bound constant `k2` (`2.25 < k2 < 2.35`), global periodic annihilating perturbation `lowerBoundPerturb`, `le_nat_mul_minEigenvalue_anMatrix`, `th_lbound`, `th_lbound_isBigO`, `Fin 2` witness `le_nat_mul_minEigenvalue_anMatrix_two`, overlap/parity counterexamples |
| `Papers/arxiv-2112.02681/Enclosure.lean` | Section 2 (lines 268–274, 376–378) | Certified quadrature bounds (`k1Exact < 9`, `k1 < 12.5 < 12.9301`), `counterexample_line273_k1_approx`, two-sided enclosures `two_sided_minEigenvalue_enclosure` and `two_sided_minEigenvalue_enclosure_literal`, eventual enclosures, `Fin 2` witness `two_sided_minEigenvalue_enclosure_two` |
| `Papers/arxiv-2112.02681.lean` | Umbrella | Re-exports all paper modules (`Symbol`, `SimpleLoopTestVector`, `UpperBound`, `LowerBound`, `Enclosure`) |

## Main Results

- **Generating symbol and remainder (`Symbol.lean`)**: for $n \ge 1$, $A_n = T_n(f_n)$ is real symmetric positive definite (`Papers.arxiv_2112_02681.posDef_anMatrix`) with $-(4n)^{-1} \le n f_n(\theta) - g(n|\theta|) \le n\theta^2$ and $|r_n(\theta)| \le n\theta^2 + |\theta|$ (`Papers.arxiv_2112_02681.neg_one_div_four_mul_le_remSymbol`, `Papers.arxiv_2112_02681.abs_remSymbol_le`).
- **Simple-loop test vector (`SimpleLoopTestVector.lean`)**: `Papers.arxiv_2112_02681.minEigenvalue_taMatrix_eq` proves $\lambda_{\min}(T_n(a)) = 4\sin^2(\pi / (2(n+1)))$ using the normalized unit vector `simpleLoopVec`, while `Papers.arxiv_2112_02681.parseval_psiOne` verifies $\frac{1}{2\pi}\int_{-\pi}^{\pi} |\psi_1(\theta)|^2\,d\theta = 1$.
- **Upper bound (`UpperBound.lean`, Theorem 2.1)**: `Papers.arxiv_2112_02681.nat_mul_minEigenvalue_anMatrix_le_exact` and `Papers.arxiv_2112_02681.th_ubound` prove $n\lambda_{\min}(A_n) \le k_{1,\mathrm{exact}} + C/n \le k_1 + C/n$ for all $n \ge 1$ (`th_ubound_isBigO`, `th_ubound_exact_isBigO`), using the Parseval limit $\int_0^\infty \frac{\cos^2(u/2)}{(u^2-\pi^2)^2}\,du = (8\pi)^{-1}$ (`Papers.arxiv_2112_02681.integral_denomIntegrand_Ioi_eq`).
- **Lower bound (`LowerBound.lean`, Theorem 2.2)**: `Papers.arxiv_2112_02681.le_nat_mul_minEigenvalue_anMatrix` and `Papers.arxiv_2112_02681.th_lbound` prove the non-asymptotic bound $k_2 - (4n)^{-1} \le n\lambda_{\min}(A_n)$ for all $n \ge 1$ (with $2.25 < k_2 < 2.35$ matching $k_2 \approx 2.2945$).
- **Two-sided enclosure and non-vacuity (`Enclosure.lean`)**: `Papers.arxiv_2112_02681.two_sided_minEigenvalue_enclosure`, `Papers.arxiv_2112_02681.two_sided_minEigenvalue_enclosure_eventually_lt_nine`, and `Papers.arxiv_2112_02681.two_sided_minEigenvalue_enclosure_two` combine both bounds, certify $k_{1,\mathrm{exact}} < 9$ and $k_1 < 12.5 < 12.9301$, and instantiate the enclosure on the concrete $2 \times 2$ matrix $A_2$.
